import PvsNP.EnumLoopBlanks

namespace PvsNP
namespace EnumLoop

open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-- 补空白机：走到输入右端，再走回来，多留一格物理空白。 -/
def padBlankTM : TM (Fin 4) (Option Bool) where
  start := 0
  accept := 2
  reject := 3
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then (if g = none then (1, g, Dir.left) else (0, g, Dir.right))
    else if q = 1 then (if g = none then (2, g, Dir.right) else (1, g, Dir.left))
    else (q, g, Dir.stay)

def showCfg {Q : Type} [Repr Q] (c : Cfg Q (Option Bool)) : String :=
  s!"st={repr c.state} left={repr c.left} head={repr c.head} right={repr c.right}"

def untilHalt {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (x : List Bool) :
    ℕ × Cfg Q (Option Bool) :=
  let rec go : ℕ → Cfg Q (Option Bool) → ℕ × Cfg Q (Option Bool)
    | 0, c => (0, c)
    | n + 1, c =>
      if M.halted c then (0, c)
      else
        let p := go n (M.step c)
        (p.1 + 1, p.2)
  go 5000 (M.init x)

theorem pad_walkR :
    ∀ (bs : List Bool) (L : List (Option Bool)) (b : Bool),
      padBlankTM.run (bs.length + 1) ⟨0, L, some b, pack bs⟩ =
        ⟨0, (pack (b :: bs)).reverse ++ L, none, []⟩
  | [], L, b => by simp [padBlankTM, TM.run, TM.step, TM.halted, TM.move]
  | c :: cs, L, b => by
    have hstep : padBlankTM.run 1 ⟨0, L, some b, pack (c :: cs)⟩ =
        ⟨0, some b :: L, some c, pack cs⟩ := by
      simp [padBlankTM, TM.run, TM.step, TM.halted, TM.move, pack_cons]
    have hlen : (c :: cs).length + 1 = 1 + (cs.length + 1) := by
      simp only [List.length_cons]; omega
    rw [hlen, TM.run_add, hstep, pad_walkR cs (some b :: L) c]
    simp [pack_cons, List.reverse_cons, List.append_assoc]

theorem pad_walkL : ∀ (W : List Bool) (a : Bool) (R : List (Option Bool)),
    padBlankTM.run (W.length + 1) ⟨1, pack W, some a, R⟩ =
      ⟨1, [], none, pack (W.reverse) ++ (some a :: R)⟩
  | [], a, R => by simp [padBlankTM, TM.run, TM.step, TM.halted, TM.move]
  | c :: cs, a, R => by
    have hstep : padBlankTM.run 1 ⟨1, pack (c :: cs), some a, R⟩ =
        ⟨1, pack cs, some c, some a :: R⟩ := by
      simp [padBlankTM, TM.run, TM.step, TM.halted, TM.move, pack_cons]
    have hlen : (c :: cs).length + 1 = 1 + (cs.length + 1) := by
      simp only [List.length_cons]; omega
    rw [hlen, TM.run_add, hstep, pad_walkL cs c (some a :: R)]
    simp [pack_cons, List.reverse_cons, List.append_assoc, pack_append]

theorem pad_blank : padBlankTM.blank = none := rfl

/-- 一步：`⟨0, pack x.reverse, none, []⟩` 往左踩一格（`x` 非空）。 -/
theorem pad_step_turn (x : List Bool) (hx : x ≠ []) :
    padBlankTM.run 1 ⟨0, pack (x.reverse), none, ([] : List (Option Bool))⟩ =
      ⟨1, pack (x.dropLast.reverse), some (x.getLast hx), [none]⟩ := by
  have hxr : pack (x.reverse) = some (x.getLast hx) :: pack (x.dropLast.reverse) := by
    conv_lhs => rw [← List.dropLast_append_getLast hx]
    simp [pack_append, List.reverse_append]
  rw [hxr]
  simp [padBlankTM, TM.run, TM.step, TM.halted, TM.move]

/-- 终点：`⟨1, [], none, pack x ++ [none]⟩` 一步回家（多留一格空白）。 -/
theorem pad_step_home (x : List Bool) (hx : x ≠ []) :
    padBlankTM.run 1 ⟨1, [], none, pack x ++ [none]⟩ =
      ⟨2, [none], some (x.head hx), pack (x.tail) ++ [none]⟩ := by
  have hpx : pack x = some (x.head hx) :: pack (x.tail) := by
    cases x with
    | nil => exact absurd rfl hx
    | cons c cs => rfl
  rw [hpx]
  simp [padBlankTM, TM.run, TM.step, TM.halted, TM.move]

/-- 打包对齐：`pack (x.dropLast.reverse) ++ (getLast :: [none]) = pack x ++ [none]`。 -/
theorem pad_pack_home (x : List Bool) (hx : x ≠ []) :
    pack (((x.dropLast).reverse).reverse) ++ (some (x.getLast hx) :: [none]) = pack x ++ [none] := by
  rw [List.reverse_reverse]
  conv_rhs => rw [← List.dropLast_append_getLast hx]
  simp [pack_append, List.append_assoc]

/-- **补空白主定理**：从 `TM.init x`（`x` 非空）出发 `2|x|+2` 步，
落在「在家 + 一格真实空白」上，状态是接受态 `2`。 -/
theorem padBlankTM_run (b : Bool) (bs : List Bool) :
    padBlankTM.run (2 * (b :: bs).length + 2) (padBlankTM.init (b :: bs)) =
      ⟨2, [none], some b, pack bs ++ [none]⟩ := by
  have hx : (b :: bs) ≠ [] := by simp
  have hinit : padBlankTM.init (b :: bs) = ⟨0, [], some b, pack bs⟩ := rfl
  have h1 : padBlankTM.run (bs.length + 1) ⟨0, [], some b, pack bs⟩ =
      ⟨0, pack ((b :: bs).reverse), none, []⟩ := by
    rw [pad_walkR bs [] b, pack_reverse, List.append_nil]
  have h2 := pad_step_turn (b :: bs) hx
  have h3 := pad_walkL ((b :: bs).dropLast).reverse ((b :: bs).getLast hx) [none]
  have h4 := pad_step_home (b :: bs) hx
  have hlen1 : bs.length + 1 = (b :: bs).length := by simp
  have hlen2 : (((b :: bs).dropLast).reverse).length + 1 = (b :: bs).length := by
    simp only [List.length_reverse, List.length_dropLast, List.length_cons]; omega
  have hpack := pad_pack_home (b :: bs) hx
  rw [hinit]
  rw [show 2 * (b :: bs).length + 2
      = (bs.length + 1) + (1 + (((((b :: bs).dropLast).reverse).length + 1) + 1)) by
    rw [hlen1, hlen2]; ring]
  rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3]
  rw [hpack, h4]
  rfl

/-! ## 整链：`padBlankTM ▸ loopTM B` -/

def closeTM (B : TM Qb (Option Bool)) : TM (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool) :=
  padBlankTM.seq (loopTM B)

theorem seqWrap_homeBlanks {Q₁ Q₂ : Type} (q : Q₂) (bs : List Bool) (k : ℕ) :
    seqWrap (Q₁ := Q₁) (homeBlanks q bs k) = homeBlanks (Sum.inr q) bs k := by
  cases bs <;> rfl

/-- `replicate m false = false :: replicate (m-1) false`（`m ≥ 1`）。 -/
theorem replicate_false_cons {m : ℕ} (hm : 1 ≤ m) :
    List.replicate m false = false :: List.replicate (m - 1) false := by
  cases m with
  | zero => omega
  | succ k => rw [show k + 1 - 1 = k by omega, List.replicate_succ]

theorem pad_run_rep {m : ℕ} (hm : 1 ≤ m) :
    padBlankTM.run (2 * m + 2) (padBlankTM.init (List.replicate m false)) =
      (⟨2, [none], some false, pack (List.replicate (m - 1) false) ++ [none]⟩ :
        Cfg (Fin 4) (Option Bool)) := by
  rw [replicate_false_cons hm]
  rw [show 2 * m + 2 = 2 * (false :: List.replicate (m - 1) false).length + 2 by
    simp only [List.length_cons, List.length_replicate]; omega]
  rw [padBlankTM_run]

/-- 补空白机「回家前一刻」：`2m+1` 步时状态 1、头踩在候选区左边那格空白。 -/
theorem pad_run_pre_rep {m : ℕ} (hm : 1 ≤ m) :
    padBlankTM.run (2 * m + 1) (padBlankTM.init (List.replicate m false)) =
      (⟨1, [], none, pack (List.replicate m false) ++ [none]⟩ :
        Cfg (Fin 4) (Option Bool)) := by
  -- 与 `padBlankTM_run` 同一条分解，去掉最后一步
  have hx : List.replicate m false = false :: List.replicate (m - 1) false :=
    replicate_false_cons hm
  set bs := List.replicate (m - 1) false with hbs
  have hinit : padBlankTM.init (false :: bs) = ⟨0, [], some false, pack bs⟩ := rfl
  have h1 : padBlankTM.run (bs.length + 1) ⟨0, [], some false, pack bs⟩ =
      ⟨0, pack ((false :: bs).reverse), none, []⟩ := by
    rw [pad_walkR bs [] false, pack_reverse, List.append_nil]
  have hne : false :: bs ≠ [] := List.cons_ne_nil false bs
  have h2 := pad_step_turn (false :: bs) hne
  have h3 := pad_walkL ((false :: bs).dropLast).reverse ((false :: bs).getLast hne) [none]
  have hlen1 : bs.length + 1 = (false :: bs).length := by simp
  have hlen2 : (((false :: bs).dropLast).reverse).length + 1 = (false :: bs).length := by
    simp only [List.length_reverse, List.length_dropLast, List.length_cons]; omega
  have hpack := pad_pack_home (false :: bs) hne
  have htot : 2 * (false :: bs).length + 1
      = (bs.length + 1) + (1 + ((((false :: bs).dropLast).reverse).length + 1)) := by
    rw [hlen1, hlen2]; ring
  have hmlen : m = (false :: bs).length := by
    rw [hbs]; simp only [List.length_cons, List.length_replicate]; omega
  rw [hx, hmlen, hinit, htot, TM.run_add, h1, TM.run_add, h2]
  exact h3.trans (by rw [hpack])

/-- 补空白机的安全半句：`2m+2` 步之前不停机。 -/
theorem pad_nonhalt (m : ℕ) (hm : 1 ≤ m) :
    ∀ i < 2 * m + 2, (padBlankTM.run i (padBlankTM.init (List.replicate m false))).state
      ≠ padBlankTM.accept ∧ (padBlankTM.run i (padBlankTM.init (List.replicate m false))).state
      ≠ padBlankTM.reject := by
  have hnh : ¬padBlankTM.halted
      (padBlankTM.run (2 * m + 1) (padBlankTM.init (List.replicate m false))) := by
    rw [pad_run_pre_rep hm]
    simp [padBlankTM, TM.halted]
  intro i hi
  have hh := TM.not_halted_run_le padBlankTM (c := padBlankTM.init (List.replicate m false))
    (by omega : i ≤ 2 * m + 1) hnh
  exact ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩

/-- **整链（接受方向）**：从 `TM.init (replicate m false)` 出发，
「补空白 `2m+2` 步 + 交接 `1` 步 + 枚举循环 `K` 步」落到接受态。 -/
theorem closeTM_run_accept (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {b m : ℕ} (hm : 1 ≤ m) (h : CleanHaltsPTB B m b 1)
    {k₀ : ℕ} {s : List Bool} (hinc : incN k₀ (List.replicate m false) = some s)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeBlanks B.start s 1) = homeBlanks B.reject s 1)
    (hsafe : ∀ i < t, (B.run i (homeBlanks B.start s 1)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start s 1)).state ≠ B.reject) :
    ∃ K, K ≤ (2 * m + 2) + 1 + (k₀ * (b + 2 * m + 7) + b + 1) ∧
      (closeTM B).run K ((closeTM B).init (List.replicate m false))
        = seqWrap (Q₁ := Fin 4) (homeBlanks (Sum.inr 4) s 1) ∧
      ∀ i < K, ¬(closeTM B).halted ((closeTM B).run i ((closeTM B).init (List.replicate m false))) := by
  have hex : ∃ (K : ℕ) (s' : List Bool), K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)
        = homeBlanks (Sum.inr 4) s' 1 :=
    loop_some_reject_acceptsPT B hblank hne hsA hsR h hinc ht hbody hsafe
  obtain ⟨K, s', hK, hrun, hsafeK⟩ := hex
  have hentry : (⟨(loopTM B).start, [none], some false,
      pack (List.replicate (m - 1) false) ++ [none]⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool))
      = homeBlanks (Sum.inl B.start) (List.replicate m false) 1 := by
    rw [replicate_false_cons hm]; rfl
  refine ⟨(2 * m + 2) + 1 + K, by omega, ?_, ?_⟩
  · have hbl : padBlankTM.blank = (loopTM B).blank := by
      rw [pad_blank, loopTM_blank]
    have hN : ∀ i < K, ((loopTM B).run i ⟨(loopTM B).start, [none], some false,
        pack (List.replicate (m - 1) false) ++ [none]⟩).state ≠ (loopTM B).accept ∧
        ((loopTM B).run i ⟨(loopTM B).start, [none], some false,
        pack (List.replicate (m - 1) false) ++ [none]⟩).state ≠ (loopTM B).reject := by
      intro i hi
      rw [hentry]
      have hh := hsafeK i hi
      exact ⟨fun hc => hh (Or.inl hc), fun hc => hh (Or.inr hc)⟩
    have hmain := TM.seq_run_accept_from' padBlankTM (loopTM B) hbl
      (padBlankTM.init (List.replicate m false))
      (⟨2, [none], some false, pack (List.replicate (m - 1) false) ++ [none]⟩ :
        Cfg (Fin 4) (Option Bool)) (pad_run_rep hm) (pad_nonhalt m hm) rfl K hN
    rw [show (closeTM B).init (List.replicate m false)
        = ⟨Sum.inl (padBlankTM.init (List.replicate m false)).state,
            (padBlankTM.init (List.replicate m false)).left,
            (padBlankTM.init (List.replicate m false)).head,
            (padBlankTM.init (List.replicate m false)).right⟩ from by
      rw [TM.seq_init]; rfl]
    rw [hmain]
    show seqWrap (Q₁ := Fin 4) ((loopTM B).run K ⟨(loopTM B).start, [none], some false,
        pack (List.replicate (m - 1) false) ++ [none]⟩)
      = seqWrap (Q₁ := Fin 4) (homeBlanks (Sum.inr 4) s' 1)
    rw [hentry]
    exact congrArg (seqWrap (Q₁ := Fin 4)) hrun
  · intro i hi
    have hbl : padBlankTM.blank = (loopTM B).blank := by
      rw [pad_blank, loopTM_blank]
    by_cases hle : i ≤ 2 * m + 2
    · -- 补空白段
      have hstep := TM.seq_run_inl padBlankTM (loopTM B) (List.replicate m false) i
        (fun j hj => pad_nonhalt m hm j (by omega))
      rw [TM.seq_init, hstep]
      rintro (h | h)
      · exact Sum.inl_ne_inr h
      · exact Sum.inl_ne_inr h
    · -- 枚举循环段
      obtain ⟨j, hj⟩ : ∃ j, i = (2 * m + 2) + 1 + j := ⟨i - (2 * m + 2) - 1, by omega⟩
      subst hj
      have hjK : j < K := by omega
      have h1 : (closeTM B).run ((2 * m + 2) + 1) ((closeTM B).init (List.replicate m false))
          = ⟨Sum.inr (loopTM B).start, [none], some false,
              pack (List.replicate (m - 1) false) ++ [none]⟩ := by
        rw [TM.run_succ, TM.seq_run_inl padBlankTM (loopTM B) (List.replicate m false) (2 * m + 2)
          (fun j2 hj2 => pad_nonhalt m hm j2 (by omega))]
        rw [TM.seq_init, pad_run_rep hm]
        rw [TM.seq_step_accept]
      rw [TM.run_add, h1, TM.seq_run_inr padBlankTM (loopTM B) hbl _ _ _ j
        (fun j2 hj2 => by
          rw [hentry]
          have hh := hsafeK j2 (by omega)
          exact ⟨fun hc => hh (Or.inl hc), fun hc => hh (Or.inr hc)⟩)]
      rintro (h | h)
      · exact hsafeK j hjK (Or.inl (Sum.inr.inj h))
      · exact hsafeK j hjK (Or.inr (Sum.inr.inj h))

end EnumLoop
end PvsNP
