import PvsNP.AskLoop

/-!
# F8 · `N` 圈 ask 循环（圈数计数版）+ 空间账

F7 的 `askPair_run` 只做了两圈，而且是 `askRound.seq askRound`（状态类型随圈数嵌套）。
本文件改成**单状态空间 + 圈数计数**：

* 状态 `Sum.inl (k, s')`（`k : Fin (N+1)` 已完成圈数、`s'` 是 `askRound` 的状态），
  或 `Sum.inr 0`（接受）/`Sum.inr 1`（拒绝）；
* `δ` 在 `askRound` 的接受态（`Sum.inr 1`，即写回可续态）处：计数 `+1` 并回到
  `askRound.start`（带子停在「答案格 + 余带」上，正是下一圈入口）；计数满 `N` 则进接受态。

于是「N 圈真跑」是一条 `run` 语句，步数 = 第一圈步数 `+ 1 + (N-1)×(每圈步数+1)`。

空间账（F7 §5 的修正）：每圈把右带 `+1` 格，所以**不是**「循环不涨格」；
精确账是 `cells = 1 + |r_N|`，配合「每圈 +1」的增长假设即得
`cells ≤ 1 + |x| + N`（线性于圈数），再复合 `N ≤ |x|^d` 得多项式界。

零 sorry / 零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/

namespace PvsNP

namespace AskLoopN

open TM
open AskSingle (Ctl)

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]

/-- `askRound` 的状态类型。 -/
abbrev SL (Q Qs : Type) := (Q ⊕ Ctl Qs) ⊕ Fin 4

/-- 循环机状态：`(已完成圈数, 内部状态)` 或停机标签（`0` 接受、`1` 拒绝）。 -/
abbrev LSt (N : ℕ) (Q Qs : Type) := (Fin (N+1) × SL Q Qs) ⊕ Fin 2

/-- **N 圈 ask 循环**：圈尾（`askRound` 的接受态）把计数 `+1` 并回到入口；计数满则接受。 -/
def askLoopN (N : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ) :
    TM (LSt N Q Qs) Γ where
  start := Sum.inl (0, (AskLoop.askRound M ask S ans).start)
  accept := Sum.inr 0
  reject := Sum.inr 1
  blank := (AskLoop.askRound M ask S ans).blank
  inp := M.inp
  δ := fun q c =>
    match q with
    | Sum.inl p =>
      if p.2 = Sum.inr (1 : Fin 4) then
        if hp : p.1.val + 1 < N then
          (Sum.inl (⟨p.1.val + 1, by omega⟩, (AskLoop.askRound M ask S ans).start), c, Dir.stay)
        else
          (Sum.inr (0 : Fin 2), c, Dir.stay)
      else
        match (AskLoop.askRound M ask S ans).δ p.2 c with
        | (s', a', d) => (Sum.inl (p.1, s'), a', d)
    | Sum.inr t => (Sum.inr t, c, Dir.stay)

/-- `run` 的一步展开。 -/
theorem TM.run_succ' {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n+1) c = M.run n (M.step c) := rfl

/-- 同一带子、同一方向、同一空白符下的 `move`，状态可随意改名。 -/
theorem move_map {Q Q' Γ : Type} (M : TM Q Γ) (M' : TM Q' Γ)
    (hblank : M'.blank = M.blank) (f : Q → Q') (s : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (d : Dir) :
    M'.move (f s) l a r d
      = ⟨f (M.move s l a r d).state, (M.move s l a r d).left, (M.move s l a r d).head,
          (M.move s l a r d).right⟩ := by
  cases d with
  | stay => rfl
  | left => cases l <;> simp [TM.move, hblank]
  | right => cases r <;> simp [TM.move, hblank]

/-- `askRound` 的接受/拒绝态就是 `Sum.inr 1` / `Sum.inr 3`。 -/
theorem askRound_accept_eq (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ) :
    (AskLoop.askRound M ask S ans).accept = Sum.inr (1 : Fin 4) := rfl

theorem askRound_reject_eq (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ) :
    (AskLoop.askRound M ask S ans).reject = Sum.inr (3 : Fin 4) := rfl

/-- `askRound` 的入口态就是两层 `Sum.inl`。 -/
theorem askRound_start_eq (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ) :
    (AskLoop.askRound M ask S ans).start = Sum.inl (Sum.inl M.start) := rfl

section Basic

variable (N : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ)

/-- 停机 ⟺ 状态是 `Sum.inr` 标签（`0` 接受、`1` 拒绝）。 -/
theorem halted_iff (c : Cfg (LSt N Q Qs) Γ) :
    (askLoopN N M ask S ans).halted c ↔
      c.state = Sum.inr (0 : Fin 2) ∨ c.state = Sum.inr (1 : Fin 2) := by
  simp only [TM.halted, askLoopN]

theorem not_halted_inl (k : Fin (N+1)) (s' : SL Q Qs) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (askLoopN N M ask S ans).halted ⟨Sum.inl (k, s'), l, a, r⟩ := by
  rw [halted_iff]
  rintro (h | h) <;> exact Sum.inl_ne_inr h

/-- 循环机的空白符就是 `M.blank`。 -/
theorem blank_eq : (askLoopN N M ask S ans).blank = M.blank := rfl

/-- 入口格局（内部状态写成 `Sum.inl (Sum.inl ·)`，方便接过 `askRound` 的引理）。 -/
theorem init_eq (x : List Bool) :
    (askLoopN N M ask S ans).init x
      = ⟨Sum.inl (0, Sum.inl (Sum.inl (M.init x).state)),
          (M.init x).left, (M.init x).head, (M.init x).right⟩ := by
  cases x <;> rfl

end Basic

/-! ## 1. 提升：内部一步 = `askRound` 一步 -/

section Lift

variable (N : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ)

set_option maxHeartbeats 400000 in
theorem step_lift (k : Fin (N+1)) (c : Cfg (SL Q Qs) Γ)
    (hnh : ¬ (AskLoop.askRound M ask S ans).halted c) :
    (askLoopN N M ask S ans).step ⟨Sum.inl (k, c.state), c.left, c.head, c.right⟩
      = ⟨Sum.inl (k, ((AskLoop.askRound M ask S ans).step c).state),
          ((AskLoop.askRound M ask S ans).step c).left, ((AskLoop.askRound M ask S ans).step c).head,
          ((AskLoop.askRound M ask S ans).step c).right⟩ := by
  have hne : c.state ≠ Sum.inr (1 : Fin 4) := by
    intro h; exact hnh (Or.inl (h.trans (askRound_accept_eq M ask S ans).symm))
  have hL : ¬ (askLoopN N M ask S ans).halted ⟨Sum.inl (k, c.state), c.left, c.head, c.right⟩ :=
    not_halted_inl N M ask S ans k c.state c.left c.head c.right
  rw [TM.step, TM.step, if_neg hL, if_neg hnh]
  simp only [askLoopN, hne, if_false]
  exact move_map (AskLoop.askRound M ask S ans) (askLoopN N M ask S ans) rfl
    (fun s' => Sum.inl (k, s')) _ _ _ _ _

set_option maxHeartbeats 400000 in
theorem run_lift (n : ℕ) (k : Fin (N+1)) (c : Cfg (SL Q Qs) Γ)
    (hn : ∀ i < n, ¬ (AskLoop.askRound M ask S ans).halted ((AskLoop.askRound M ask S ans).run i c)) :
    (askLoopN N M ask S ans).run n ⟨Sum.inl (k, c.state), c.left, c.head, c.right⟩
      = ⟨Sum.inl (k, ((AskLoop.askRound M ask S ans).run n c).state),
          ((AskLoop.askRound M ask S ans).run n c).left,
          ((AskLoop.askRound M ask S ans).run n c).head,
          ((AskLoop.askRound M ask S ans).run n c).right⟩ := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [TM.run_succ' (askLoopN N M ask S ans), TM.run_succ' (AskLoop.askRound M ask S ans)]
    rw [step_lift N M ask S ans k c (hn 0 (Nat.zero_lt_succ n))]
    exact ih ((AskLoop.askRound M ask S ans).step c) (fun i hi => by
      rw [← TM.run_succ' (AskLoop.askRound M ask S ans)]
      exact hn (i+1) (by omega))

end Lift

/-! ## 2. 一圈（任意计数、任意内部起始格局） -/

section Round

variable (N : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ)

/-- 一圈的步数（= `askRound` 整趟步数）。 -/
abbrev Tr (t kb bb : ℕ) : ℕ := (t + 1 + (kb + 2) + (1 + bb + 1)) + 1 + 1

set_option maxHeartbeats 1000000 in
/-- **一圈真跑**（计数 `k` 任意、内部起始格局 `c` 任意）：`askRound` 整趟原地提升。 -/
theorem round_run_from (k : Fin (N+1)) (c : Cfg Q Γ) (t kb bb : ℕ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c))
    (hask : (M.run t c).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t c).left, a ≠ M.blank)
    (hlen : (M.run t c).left.length = kb)
    (hhead : (M.run t c).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < bb →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run bb ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩) :
    ∃ r' : List Γ,
      (askLoopN N M ask S ans).run (Tr t kb bb)
          ⟨Sum.inl (k, Sum.inl (Sum.inl c.state)), c.left, c.head, c.right⟩
        = ⟨Sum.inl (k, Sum.inr (1 : Fin 4)), [], ans, r'⟩ := by
  obtain ⟨r', hrun⟩ :=
    AskLoop.askRound_run_from M ask S c t kb bb ans h hask hacc hrej hbuf hlen hhead hbl hb hrest
  have hno :=
    AskLoop.askRound_noHalt_from M ask S c t kb bb ans h hask hacc hrej hbuf hlen hhead hbl hb hrest
  refine ⟨r', ?_⟩
  rw [run_lift N M ask S ans (Tr t kb bb) k
    ⟨Sum.inl (Sum.inl c.state), c.left, c.head, c.right⟩ (fun j hj => ?_)]
  · simp only [hrun]
  · exact fun hh => hh.elim (hno j hj).1 (hno j hj).2

set_option maxHeartbeats 1000000 in
/-- **一圈不停机**（`Tr` 步内不落接受/拒绝）。 -/
theorem round_noHalt_from (k : Fin (N+1)) (c : Cfg Q Γ) (t kb bb : ℕ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c))
    (hask : (M.run t c).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t c).left, a ≠ M.blank)
    (hlen : (M.run t c).left.length = kb)
    (hhead : (M.run t c).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < bb →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run bb ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩) :
    ∀ i < Tr t kb bb, ¬ (askLoopN N M ask S ans).halted
      ((askLoopN N M ask S ans).run i
        ⟨Sum.inl (k, Sum.inl (Sum.inl c.state)), c.left, c.head, c.right⟩) := by
  intro i hi
  have hno :=
    AskLoop.askRound_noHalt_from M ask S c t kb bb ans h hask hacc hrej hbuf hlen hhead hbl hb hrest
  rw [run_lift N M ask S ans i k ⟨Sum.inl (Sum.inl c.state), c.left, c.head, c.right⟩
    (fun j hj => fun hh => hh.elim (hno j (lt_trans hj hi)).1 (hno j (lt_trans hj hi)).2)]
  exact not_halted_inl N M ask S ans k
    ((AskLoop.askRound M ask S ans).run i ⟨Sum.inl (Sum.inl c.state), c.left, c.head, c.right⟩).state
    _ _ _

end Round

/-! ## 3. 圈间交接（圈尾一步：计数 `+1` 回到入口，或进接受态） -/

section Handoff

variable (N : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ)

/-- 圈尾交接（还有下一圈）：计数 `+1`，带子不动，回到 `askRound` 入口。 -/
theorem handoff_more (k k' : Fin (N+1)) (hk : k.val + 1 < N) (hkk : k'.val = k.val + 1)
    (l : List Γ) (a : Γ) (r : List Γ) :
    (askLoopN N M ask S ans).step ⟨Sum.inl (k, Sum.inr (1 : Fin 4)), l, a, r⟩
      = ⟨Sum.inl (k', Sum.inl (Sum.inl M.start)), l, a, r⟩ := by
  have hL := not_halted_inl N M ask S ans k (Sum.inr (1 : Fin 4)) l a r
  rw [TM.step, if_neg hL]
  simp only [askLoopN, if_pos (rfl : (Sum.inr (1 : Fin 4) : SL Q Qs) = Sum.inr 1), dif_pos hk,
    askRound_start_eq, TM.move]
  have hstate : (Sum.inl ((⟨k.val + 1, by omega⟩ : Fin (N+1)),
      (Sum.inl (Sum.inl M.start) : SL Q Qs)) : LSt N Q Qs) = Sum.inl (k', Sum.inl (Sum.inl M.start)) :=
    congrArg Sum.inl (Prod.ext (Fin.ext hkk.symm) rfl)
  rw [hstate]

/-- 圈尾交接（最后一圈）：进接受态，带子不动。 -/
theorem handoff_final (k : Fin (N+1)) (hk : ¬ k.val + 1 < N)
    (l : List Γ) (a : Γ) (r : List Γ) :
    (askLoopN N M ask S ans).step ⟨Sum.inl (k, Sum.inr (1 : Fin 4)), l, a, r⟩
      = ⟨Sum.inr (0 : Fin 2), l, a, r⟩ := by
  have hL := not_halted_inl N M ask S ans k (Sum.inr (1 : Fin 4)) l a r
  rw [TM.step, if_neg hL]
  simp only [askLoopN, if_pos (rfl : (Sum.inr (1 : Fin 4) : SL Q Qs) = Sum.inr 1), dif_neg hk,
    TM.move]

end Handoff

/-! ## 4. 停机拼接 + 多圈迭代 -/

/-- 停机沿 `run` 拼接：前段不停、后段不停 ⇒ 整段不停。 -/
theorem nohalt_concat {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c c' : Cfg Q Γ} {a b : ℕ}
    (h1 : M.run a c = c') (hn1 : ∀ i < a, ¬ M.halted (M.run i c))
    (hn2 : ∀ i < b, ¬ M.halted (M.run i c')) :
    ∀ i < a + b, ¬ M.halted (M.run i c) := by
  intro i hi
  by_cases hia : i < a
  · exact hn1 i hia
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ i)
    rw [TM.run_add, h1]
    exact hn2 j (by omega)

section Iter

variable (N : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ)

set_option maxHeartbeats 1000000 in
/-- **多圈迭代**：从计数 `N-1-n` 起再跑 `n` 圈，落到计数 `N-1`；`n*(Tr+1)` 步，且全程不停机。 -/
theorem iter (t kb bb : ℕ) (hbl : M.blank = S.blank)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < bb →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run bb ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩)
    (h₂ : ∀ r' : List Γ,
      (∀ i < t, (M.run i ⟨M.start, [], ans, r'⟩).state ≠ ask ∧
        ¬ M.halted (M.run i ⟨M.start, [], ans, r'⟩)) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).state = ask ∧
      (∀ a ∈ (M.run t ⟨M.start, [], ans, r'⟩).left, a ≠ M.blank) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).left.length = kb ∧
      (M.run t ⟨M.start, [], ans, r'⟩).head ≠ M.blank) :
    ∀ (n : ℕ) (hn : n ≤ N - 1) (r : List Γ),
      ∃ r', (askLoopN N M ask S ans).run (n * (Tr t kb bb + 1))
          ⟨Sum.inl (⟨N-1-n, by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r⟩
        = ⟨Sum.inl (⟨N-1, by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r'⟩ ∧
      ∀ i < n * (Tr t kb bb + 1), ¬ (askLoopN N M ask S ans).halted
        ((askLoopN N M ask S ans).run i
          ⟨Sum.inl (⟨N-1-n, by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r⟩) := by
  intro n
  induction n with
  | zero =>
    intro hn r
    refine ⟨r, ?_, ?_⟩
    · rw [Nat.zero_mul]
      exact congrArg (fun s => (⟨s, [], ans, r⟩ : Cfg (LSt N Q Qs) Γ))
        (congrArg Sum.inl (Prod.ext
          (Fin.ext (by simp only [Fin.val_mk, Prod.fst]; omega)) rfl))
    · intro i hi
      rw [Nat.zero_mul] at hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro hn r
    have hn' : n ≤ N - 1 := by omega
    -- 一圈：从计数 `N-1-(n+1)` 起跑
    obtain ⟨r', hround⟩ :=
      round_run_from N M ask S ans ⟨N-1-(n+1), by omega⟩ ⟨M.start, [], ans, r⟩ t kb bb
        (h₂ r).1 (h₂ r).2.1 hacc hrej (h₂ r).2.2.1 (h₂ r).2.2.2.1 (h₂ r).2.2.2.2 hbl hb hrest
    -- 交接一步（计数 → `N-1-n`）
    have hk : (⟨N-1-(n+1), by omega⟩ : Fin (N+1)).val + 1 < N := by
      simp only [Fin.val_mk]; omega
    have hkk : (⟨N-1-n, by omega⟩ : Fin (N+1)).val
        = (⟨N-1-(n+1), by omega⟩ : Fin (N+1)).val + 1 := by
      simp only [Fin.val_mk]; omega
    have hhand := handoff_more N M ask S ans ⟨N-1-(n+1), by omega⟩ ⟨N-1-n, by omega⟩ hk hkk
      [] ans r'
    have h1 : (askLoopN N M ask S ans).run (Tr t kb bb + 1)
        ⟨Sum.inl (⟨N-1-(n+1), by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r⟩
        = ⟨Sum.inl (⟨N-1-n, by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r'⟩ := by
      rw [TM.run_add (M := askLoopN N M ask S ans) (Tr t kb bb) 1, hround]
      show (askLoopN N M ask S ans).step
        ⟨Sum.inl (⟨N-1-(n+1), by omega⟩, Sum.inr (1 : Fin 4)), [], ans, r'⟩ = _
      exact hhand
    have hn1 : ∀ i < Tr t kb bb + 1, ¬ (askLoopN N M ask S ans).halted
        ((askLoopN N M ask S ans).run i
          ⟨Sum.inl (⟨N-1-(n+1), by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r⟩) := by
      intro i hi
      by_cases hlt : i < Tr t kb bb
      · exact round_noHalt_from N M ask S ans ⟨N-1-(n+1), by omega⟩ ⟨M.start, [], ans, r⟩ t kb bb
          (h₂ r).1 (h₂ r).2.1 hacc hrej (h₂ r).2.2.1 (h₂ r).2.2.2.1 (h₂ r).2.2.2.2 hbl hb hrest
          i hlt
      · have hi2 : i = Tr t kb bb := by omega
        subst hi2
        rw [hround]
        exact not_halted_inl N M ask S ans ⟨N-1-(n+1), by omega⟩ (Sum.inr (1 : Fin 4)) [] ans r'
    -- 剩余 n 圈（从余带 `r'` 起）
    obtain ⟨rF, hrun, hno⟩ := ih hn' r'
    refine ⟨rF, ?_, ?_⟩
    · have hsteps : (n + 1) * (Tr t kb bb + 1) = (Tr t kb bb + 1) + n * (Tr t kb bb + 1) := by
        rw [Nat.succ_mul, add_comm]
      rw [hsteps, TM.run_add, h1]
      exact hrun
    · intro i hi
      have hi' : i < (Tr t kb bb + 1) + n * (Tr t kb bb + 1) := by
        rw [add_comm, ← Nat.succ_mul]; exact hi
      exact nohalt_concat (askLoopN N M ask S ans) h1 hn1 hno i hi'

end Iter

/-! ## 5. 主定理：`N` 圈真跑 + 全程不停机 -/

section Main

variable (N : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ)

set_option maxHeartbeats 1000000 in
/-- **`N` 圈真跑（一台机器一条 `run`）**：第一圈从 `init x` 起，
总步数 `Tr₁ + 1 + (N-1)*(Tr+1)`，落接受态 `Sum.inr 0`，带子 `⟨[], ans, r_N⟩`。 -/
theorem askLoopN_run (hN : 1 ≤ N) (x : List Bool) (t₁ kb₁ bb₁ : ℕ)
    (h₁ : ∀ i < t₁, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask₁ : (M.run t₁ (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf₁ : ∀ a ∈ (M.run t₁ (M.init x)).left, a ≠ M.blank)
    (hlen₁ : (M.run t₁ (M.init x)).left.length = kb₁)
    (hhead₁ : (M.run t₁ (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb₁ : ∀ (r' : List Γ) (i : ℕ), i < bb₁ →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest₁ : ∀ r' : List Γ, S.run bb₁ ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩)
    (t kb bb : ℕ)
    (h₂ : ∀ r' : List Γ,
      (∀ i < t, (M.run i ⟨M.start, [], ans, r'⟩).state ≠ ask ∧
        ¬ M.halted (M.run i ⟨M.start, [], ans, r'⟩)) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).state = ask ∧
      (∀ a ∈ (M.run t ⟨M.start, [], ans, r'⟩).left, a ≠ M.blank) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).left.length = kb ∧
      (M.run t ⟨M.start, [], ans, r'⟩).head ≠ M.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < bb →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run bb ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩) :
    ∃ rN : List Γ,
      (askLoopN N M ask S ans).run
          (Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1))
          ((askLoopN N M ask S ans).init x)
        = ⟨Sum.inr (0 : Fin 2), [], ans, rN⟩ := by
  by_cases hN1 : N = 1
  · -- 只有一圈
    obtain ⟨r₁, hround⟩ :=
      round_run_from N M ask S ans (0 : Fin (N+1)) (M.init x) t₁ kb₁ bb₁ h₁ hask₁ hacc hrej
        hbuf₁ hlen₁ hhead₁ hbl hb₁ hrest₁
    refine ⟨r₁, ?_⟩
    have hk : ¬ ((0 : Fin (N+1)).val + 1 < N) := by
      simp only [Fin.val_zero]; omega
    have hT : Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1) = Tr t₁ kb₁ bb₁ + 1 := by
      rw [show N - 1 = 0 by omega, Nat.zero_mul, Nat.add_zero]
    rw [hT, TM.run_add (M := askLoopN N M ask S ans) (Tr t₁ kb₁ bb₁) 1, init_eq, hround]
    show (askLoopN N M ask S ans).step ⟨Sum.inl ((0 : Fin (N+1)), Sum.inr (1 : Fin 4)), [], ans, r₁⟩ = _
    exact handoff_final N M ask S ans (0 : Fin (N+1)) hk [] ans r₁
  · -- `N ≥ 2`
    have hN2 : 2 ≤ N := by omega
    obtain ⟨r₀, hround⟩ :=
      round_run_from N M ask S ans (0 : Fin (N+1)) (M.init x) t₁ kb₁ bb₁ h₁ hask₁ hacc hrej
        hbuf₁ hlen₁ hhead₁ hbl hb₁ hrest₁
    have hk0 : ((0 : Fin (N+1)).val + 1 < N) := by
      simp only [Fin.val_zero]; omega
    have hkk0 : (⟨N-1-(N-2), by omega⟩ : Fin (N+1)).val = (0 : Fin (N+1)).val + 1 := by
      simp only [Fin.val_zero, Fin.val_mk]; omega
    have hhand := handoff_more N M ask S ans (0 : Fin (N+1)) ⟨N-1-(N-2), by omega⟩ hk0 hkk0
      [] ans r₀
    have h1 : (askLoopN N M ask S ans).run (Tr t₁ kb₁ bb₁ + 1)
        ((askLoopN N M ask S ans).init x)
        = ⟨Sum.inl (⟨N-1-(N-2), by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r₀⟩ := by
      rw [TM.run_add (M := askLoopN N M ask S ans) (Tr t₁ kb₁ bb₁) 1, init_eq, hround]
      show (askLoopN N M ask S ans).step ⟨Sum.inl ((0 : Fin (N+1)), Sum.inr (1 : Fin 4)), [], ans, r₀⟩ = _
      exact hhand
    -- 中间 `N-2` 圈
    obtain ⟨rF, hrun, -⟩ :=
      iter N M ask S ans t kb bb hbl hacc hrej hb hrest h₂ (N-2) (by omega) r₀
    -- 最后一圈（从余带 `rF` 起）+ 圈尾交接
    obtain ⟨rG, hroundF⟩ :=
      round_run_from N M ask S ans ⟨N-1, by omega⟩ ⟨M.start, [], ans, rF⟩ t kb bb
        (h₂ rF).1 (h₂ rF).2.1 hacc hrej (h₂ rF).2.2.1 (h₂ rF).2.2.2.1 (h₂ rF).2.2.2.2 hbl hb hrest
    have hkF : ¬ ((⟨N-1, by omega⟩ : Fin (N+1)).val + 1 < N) := by
      simp only [Fin.val_mk]; omega
    have hlast : (askLoopN N M ask S ans).run (Tr t kb bb + 1)
        ⟨Sum.inl (⟨N-1, by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, rF⟩
        = ⟨Sum.inr (0 : Fin 2), [], ans, rG⟩ := by
      rw [TM.run_add (M := askLoopN N M ask S ans) (Tr t kb bb) 1, hroundF]
      show (askLoopN N M ask S ans).step
        ⟨Sum.inl (⟨N-1, by omega⟩, Sum.inr (1 : Fin 4)), [], ans, rG⟩ = _
      exact handoff_final N M ask S ans ⟨N-1, by omega⟩ hkF [] ans rG
    refine ⟨rG, ?_⟩
    have hT : Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1)
        = Tr t₁ kb₁ bb₁ + 1 + (N - 2) * (Tr t kb bb + 1) + (Tr t kb bb + 1) := by
      rw [show N - 1 = (N - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      ring
    rw [hT]
    rw [TM.run_add (M := askLoopN N M ask S ans)
      (Tr t₁ kb₁ bb₁ + 1 + (N - 2) * (Tr t kb bb + 1)) (Tr t kb bb + 1)]
    rw [TM.run_add (M := askLoopN N M ask S ans) (Tr t₁ kb₁ bb₁ + 1) ((N - 2) * (Tr t kb bb + 1))]
    rw [h1, hrun, hlast]

set_option maxHeartbeats 1000000 in
/-- **全程不停机**：`Tr₁ + 1 + (N-1)*(Tr+1)` 步内不落接受/拒绝。 -/
theorem askLoopN_noHalt (hN : 1 ≤ N) (x : List Bool) (t₁ kb₁ bb₁ : ℕ)
    (h₁ : ∀ i < t₁, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask₁ : (M.run t₁ (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf₁ : ∀ a ∈ (M.run t₁ (M.init x)).left, a ≠ M.blank)
    (hlen₁ : (M.run t₁ (M.init x)).left.length = kb₁)
    (hhead₁ : (M.run t₁ (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb₁ : ∀ (r' : List Γ) (i : ℕ), i < bb₁ →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest₁ : ∀ r' : List Γ, S.run bb₁ ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩)
    (t kb bb : ℕ)
    (h₂ : ∀ r' : List Γ,
      (∀ i < t, (M.run i ⟨M.start, [], ans, r'⟩).state ≠ ask ∧
        ¬ M.halted (M.run i ⟨M.start, [], ans, r'⟩)) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).state = ask ∧
      (∀ a ∈ (M.run t ⟨M.start, [], ans, r'⟩).left, a ≠ M.blank) ∧
      (M.run t ⟨M.start, [], ans, r'⟩).left.length = kb ∧
      (M.run t ⟨M.start, [], ans, r'⟩).head ≠ M.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < bb →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hrest : ∀ r' : List Γ, S.run bb ⟨S.start, [], M.blank, r'⟩ = ⟨S.accept, [], M.blank, r'⟩) :
    ∀ i < Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1),
      ¬ (askLoopN N M ask S ans).halted ((askLoopN N M ask S ans).run i ((askLoopN N M ask S ans).init x)) := by
  by_cases hN1 : N = 1
  · obtain ⟨r₁, hround⟩ :=
      round_run_from N M ask S ans (0 : Fin (N+1)) (M.init x) t₁ kb₁ bb₁ h₁ hask₁ hacc hrej
        hbuf₁ hlen₁ hhead₁ hbl hb₁ hrest₁
    have hn1 : ∀ i < Tr t₁ kb₁ bb₁ + 1,
        ¬ (askLoopN N M ask S ans).halted ((askLoopN N M ask S ans).run i
          ((askLoopN N M ask S ans).init x)) := by
      intro i hi
      by_cases hlt : i < Tr t₁ kb₁ bb₁
      · rw [init_eq]
        exact round_noHalt_from N M ask S ans (0 : Fin (N+1)) (M.init x) t₁ kb₁ bb₁
          h₁ hask₁ hacc hrej hbuf₁ hlen₁ hhead₁ hbl hb₁ hrest₁ i hlt
      · have hi2 : i = Tr t₁ kb₁ bb₁ := by omega
        subst hi2
        rw [init_eq]
        rw [hround]
        exact not_halted_inl N M ask S ans (0 : Fin (N+1)) (Sum.inr (1 : Fin 4)) [] ans r₁
    intro i hi
    have hT : Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1) = Tr t₁ kb₁ bb₁ + 1 := by
      rw [show N - 1 = 0 by omega, Nat.zero_mul, Nat.add_zero]
    rw [hT] at hi
    exact hn1 i hi
  · have hN2 : 2 ≤ N := by omega
    obtain ⟨r₀, hround⟩ :=
      round_run_from N M ask S ans (0 : Fin (N+1)) (M.init x) t₁ kb₁ bb₁ h₁ hask₁ hacc hrej
        hbuf₁ hlen₁ hhead₁ hbl hb₁ hrest₁
    have hk0 : ((0 : Fin (N+1)).val + 1 < N) := by
      simp only [Fin.val_zero]; omega
    have hkk0 : (⟨N-1-(N-2), by omega⟩ : Fin (N+1)).val = (0 : Fin (N+1)).val + 1 := by
      simp only [Fin.val_zero, Fin.val_mk]; omega
    have hhand := handoff_more N M ask S ans (0 : Fin (N+1)) ⟨N-1-(N-2), by omega⟩ hk0 hkk0
      [] ans r₀
    have h1 : (askLoopN N M ask S ans).run (Tr t₁ kb₁ bb₁ + 1)
        ((askLoopN N M ask S ans).init x)
        = ⟨Sum.inl (⟨N-1-(N-2), by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r₀⟩ := by
      rw [TM.run_add (M := askLoopN N M ask S ans) (Tr t₁ kb₁ bb₁) 1, init_eq, hround]
      show (askLoopN N M ask S ans).step ⟨Sum.inl ((0 : Fin (N+1)), Sum.inr (1 : Fin 4)), [], ans, r₀⟩ = _
      exact hhand
    have hn1 : ∀ i < Tr t₁ kb₁ bb₁ + 1,
        ¬ (askLoopN N M ask S ans).halted ((askLoopN N M ask S ans).run i
          ((askLoopN N M ask S ans).init x)) := by
      intro i hi
      by_cases hlt : i < Tr t₁ kb₁ bb₁
      · rw [init_eq]
        exact round_noHalt_from N M ask S ans (0 : Fin (N+1)) (M.init x) t₁ kb₁ bb₁
          h₁ hask₁ hacc hrej hbuf₁ hlen₁ hhead₁ hbl hb₁ hrest₁ i hlt
      · have hi2 : i = Tr t₁ kb₁ bb₁ := by omega
        subst hi2
        rw [init_eq]
        rw [hround]
        exact not_halted_inl N M ask S ans (0 : Fin (N+1)) (Sum.inr (1 : Fin 4)) [] ans r₀
    obtain ⟨rF, hrun, hno⟩ :=
      iter N M ask S ans t kb bb hbl hacc hrej hb hrest h₂ (N-2) (by omega) r₀
    have hkF : ¬ ((⟨N-1, by omega⟩ : Fin (N+1)).val + 1 < N) := by
      simp only [Fin.val_mk]; omega
    -- 最后一段：`Tr+1` 步（最后一圈 + 圈尾交接），从计数 `N-1` 起
    have hnF : ∀ i < Tr t kb bb + 1, ¬ (askLoopN N M ask S ans).halted
        ((askLoopN N M ask S ans).run i
          ⟨Sum.inl (⟨N-1, by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, rF⟩) := by
      intro i hi
      by_cases hlt : i < Tr t kb bb
      · exact round_noHalt_from N M ask S ans ⟨N-1, by omega⟩ ⟨M.start, [], ans, rF⟩ t kb bb
          (h₂ rF).1 (h₂ rF).2.1 hacc hrej (h₂ rF).2.2.1 (h₂ rF).2.2.2.1 (h₂ rF).2.2.2.2 hbl hb hrest
          i hlt
      · have hi2 : i = Tr t kb bb := by omega
        subst hi2
        obtain ⟨r₀', hr₀'⟩ := round_run_from N M ask S ans ⟨N-1, by omega⟩
          ⟨M.start, [], ans, rF⟩ t kb bb (h₂ rF).1 (h₂ rF).2.1 hacc hrej (h₂ rF).2.2.1
          (h₂ rF).2.2.2.1 (h₂ rF).2.2.2.2 hbl hb hrest
        rw [hr₀']
        exact not_halted_inl N M ask S ans ⟨N-1, by omega⟩ (Sum.inr (1 : Fin 4)) [] ans r₀'
    -- 第二段+第三段共 `(N-2)*(Tr+1) + (Tr+1)` 步
    have hpost : ∀ i < (N - 2) * (Tr t kb bb + 1) + (Tr t kb bb + 1),
        ¬ (askLoopN N M ask S ans).halted
          ((askLoopN N M ask S ans).run i
            ⟨Sum.inl (⟨N-1-(N-2), by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r₀⟩) := by
      have hc := nohalt_concat (askLoopN N M ask S ans) (c := _) (c' := _) (a := (N-2)*(Tr t kb bb + 1))
        (b := Tr t kb bb + 1)
        (show (askLoopN N M ask S ans).run ((N - 2) * (Tr t kb bb + 1))
            ⟨Sum.inl (⟨N-1-(N-2), by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, r₀⟩
            = ⟨Sum.inl (⟨N-1, by omega⟩, Sum.inl (Sum.inl M.start)), [], ans, rF⟩ from hrun)
        hno hnF
      exact hc
    have hTs : Tr t₁ kb₁ bb₁ + 1 + (N - 1) * (Tr t kb bb + 1)
        = Tr t₁ kb₁ bb₁ + 1 + (N - 2) * (Tr t kb bb + 1) + (Tr t kb bb + 1) := by
      rw [show N - 1 = (N - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      ring
    intro i hi
    rw [hTs] at hi
    by_cases hseg : i < Tr t₁ kb₁ bb₁ + 1
    · exact hn1 i hseg
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : Tr t₁ kb₁ bb₁ + 1 ≤ i)
      rw [TM.run_add, h1]
      exact hpost j (by omega)

end Main

/-! ## 6. 空间账（F7 §5 的修正） -/

section Space

variable (N : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (ans : Γ)

/-- **出口格数**（无条件、精确）：`cells = 1 + |r_N|`。 -/
theorem space_of_run (x : List Bool) (rN : List Γ) (T : ℕ)
    (hRun : (askLoopN N M ask S ans).run T ((askLoopN N M ask S ans).init x)
      = ⟨Sum.inr (0 : Fin 2), [], ans, rN⟩) :
    AskSpace.cells ((askLoopN N M ask S ans).run T ((askLoopN N M ask S ans).init x))
      = 1 + rN.length := by
  rw [hRun]
  simp [AskSpace.cells]

/-- **空间账（线性于圈数）**：若右带每圈 +1 累计到 `|r_N| = |x| + N`，则
`cells = 1 + |x| + N`。 -/
theorem space_linear (x : List Bool) (rN : List Γ) (T : ℕ)
    (hRun : (askLoopN N M ask S ans).run T ((askLoopN N M ask S ans).init x)
      = ⟨Sum.inr (0 : Fin 2), [], ans, rN⟩)
    (h : rN.length = x.length + N) :
    AskSpace.cells ((askLoopN N M ask S ans).run T ((askLoopN N M ask S ans).init x))
      = 1 + x.length + N := by
  rw [space_of_run N M ask S ans x rN T hRun, h]
  omega

/-- 上界版（只需 `|r_N| ≤ |x| + N`）。 -/
theorem space_le (x : List Bool) (rN : List Γ) (T : ℕ)
    (hRun : (askLoopN N M ask S ans).run T ((askLoopN N M ask S ans).init x)
      = ⟨Sum.inr (0 : Fin 2), [], ans, rN⟩)
    (h : rN.length ≤ x.length + N) :
    AskSpace.cells ((askLoopN N M ask S ans).run T ((askLoopN N M ask S ans).init x))
      ≤ 1 + x.length + N := by
  rw [space_of_run N M ask S ans x rN T hRun]
  omega

set_option maxHeartbeats 400000 in
/-- **多项式合成引理**（给 F4 的自指账兜底）：若圈数多项式有界 `N ≤ |x|^d` 且增长
`|r_N| ≤ |x| + N`，则总格数 `≤ 1 + |x| + |x|^d` —— 仍是多项式。 -/
theorem space_poly (x : List Bool) (rN : List Γ) (T d : ℕ)
    (hRun : (askLoopN N M ask S ans).run T ((askLoopN N M ask S ans).init x)
      = ⟨Sum.inr (0 : Fin 2), [], ans, rN⟩)
    (hN : N ≤ x.length ^ d)
    (h : rN.length ≤ x.length + N) :
    AskSpace.cells ((askLoopN N M ask S ans).run T ((askLoopN N M ask S ans).init x))
      ≤ 1 + x.length + x.length ^ d := by
  have h1 := space_le N M ask S ans x rN T hRun h
  omega

end Space

/-! ## 7. 小例（`decide`）：三圈 27 步 -/

section Smoke

/-- 三圈（`oneAsk`、`idleAcc`、`ans = true`、输入 `[true]`）：
第一圈 8 步 + 交接 1 + 后两圈各 9 步 = **27 步**，落接受态，带子 `⟨[], true, [true,true,true]⟩`
（每圈把答案格留下 ⇒ 右带 +1 格，`cells = 4 = 1 + 3`）。 -/
example :
    (askLoopN 3 AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).run 27
        ((askLoopN 3 AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).init [true])
      = (⟨Sum.inr 0, [], true, [true, true, true]⟩ :
          Cfg (LSt 3 (Fin 4) (Fin 3)) Bool) := by
  decide

/-- 两圈对照（沿用 F7 `askPair_run` 的步数 `8+1+9 = 18`）。 -/
example :
    (askLoopN 2 AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).run 18
        ((askLoopN 2 AskDevice.Smoke.oneAsk 2 AskWriteBack.Smoke.idleAcc true).init [true])
      = (⟨Sum.inr 0, [], true, [true, true]⟩ :
          Cfg (LSt 2 (Fin 4) (Fin 3)) Bool) := by
  decide

end Smoke

end AskLoopN

end PvsNP

#print axioms PvsNP.AskLoopN.round_run_from
#print axioms PvsNP.AskLoopN.round_noHalt_from
#print axioms PvsNP.AskLoopN.handoff_more
#print axioms PvsNP.AskLoopN.iter
#print axioms PvsNP.AskLoopN.askLoopN_run
#print axioms PvsNP.AskLoopN.askLoopN_noHalt
#print axioms PvsNP.AskLoopN.space_of_run
#print axioms PvsNP.AskLoopN.space_linear
#print axioms PvsNP.AskLoopN.space_poly
