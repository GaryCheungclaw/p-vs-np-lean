import PvsNP.EnumLoopBlanks

/-!
# T7 · 收尾闭环：把入口那一格空白补上，让真 `Bpar` 从输入编码跑到接受/拒绝

`EnumLoopBlanks.lean` 把枚举循环的所有主定理重述到 `homeBlanks q bs tail`（候选区右边有
`tail` 格**真实存在**的物理空白），真验证器 `Bpar` 取 `tail = 1`。剩的缺口只有一个：
`TM.init` 出来的带子**永远没有那一格物理空白**（§1 把这件事证死），而
`homeAt q bs → homeBlanks q bs 1` 是假命题（`homeBlanks_one_ne_homeAt`）。
本文件正面补这一格：

* §2 `padBlankTM`：**补空白前置机**（走到输入右端 → 往左踩一格造出那格空白 → 走回左端 →
  回家），`2|x|+2` 步把 `TM.init x` 搬到 `homeBlanks 2 x 1`（`padBlankTM_run_homeBlanks`）。
* §3 整链 `closeTM B = padBlankTM ▸ loopTM B`：从 `TM.init (replicate m false)` 一路跑到
  接受 / 拒绝（`closeTM_run_from_handoff` 桥 + 两个方向的落地定理）。
* §4 `#eval` 实测：m=1、m=2 各一对（一组走接受、一组走拒绝），带子形状与步数写在注释里。

为什么只能走「造机」这条路、不能「编码里留一格」：见 §1 的 `init_no_none_in_right`
——`TM.init x` 的右文逐字是 `x.tail.map M.inp`，而 `loopTM B` 的 `inp = some`，
所以右文里一个 `none` 都不会有；`homeBlanks q bs 1` 的右文末格偏偏**必须是** `none`。
编码层再怎么排也排不出来，只能靠「头往左踩一格」这一步把空白**写进**右文。
-/

namespace PvsNP
namespace EnumLoop

open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. 编码层做不到：`TM.init` 的右文里没有 `none` -/

/-- `map some` 出来的带子永远不以「一格真实空白」收尾（逐格全是 `some`）。 -/
theorem map_some_ne_pack_append_none :
    ∀ (t u : List Bool), t.map (some : Bool → Option Bool) ≠ pack u ++ [none]
  | [], u => by cases u <;> simp [pack_cons]
  | c :: cs, u => by
    cases u with
    | nil => simp
    | cons d ds =>
      intro h
      simp only [List.map_cons, pack_cons, List.cons_append, List.cons.injEq] at h
      exact map_some_ne_pack_append_none cs ds h.2

/-- **硬事实：`TM.init` 落不出「在家 + 一格空白」**（`bs` 非空时）。
所以「输入编码留一格」在编码层无解：`TM.init` 的右文逐格是 `inp` 的像，
`inp = some` 时一个 `none` 都不会有；而 `homeBlanks q · 1` 的右文末格偏偏必须是 `none`。 -/
theorem init_no_none_in_right (B : TM Qb (Option Bool)) (b : Bool) (bs : List Bool)
    (q : Qb ⊕ Fin 6) :
    (loopTM B).init (b :: bs) ≠ homeBlanks q (b :: bs) 1 := by
  intro h
  have hr := congrArg Cfg.right h
  simp only [TM.init, homeBlanks_cons] at hr
  exact map_some_ne_pack_append_none bs bs hr

/-! ## 2. 补空白前置机 `padBlankTM` -/

/-- 补空白机。状态：`0` 往右走、`1` 往左走、`2` = 接受、`3` = 拒绝（不用）。
读 `none` 就是「走到空白上了」，翻向；第二次读 `none` 就是「走到左端外」，
往右踩回去（这一步把空白写进左文）并停机。 -/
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

theorem pad_blank : padBlankTM.blank = none := rfl

theorem pad_accept_ne_reject : padBlankTM.accept ≠ padBlankTM.reject := by decide

/-- 走右段（镜像 `par_scan_gen_b1`）：`|bs|+1` 步走到右端空白上，状态还是 `0`。 -/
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

/-- 走左段（镜像 `par_rewind`）：`|W|+1` 步之后头落在**前面那格空白**上（状态 `1`）。 -/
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
    rw [hlen, TM.run_add, hstep, pad_walkL cs c (some a :: R), List.reverse_cons, pack_append]
    simp [pack_cons, List.append_assoc]

/-- 一步：往左踩一格（`x` 非空）——右文里那格 `none` 就是这一步造出来的。 -/
theorem pad_step_turn (x : List Bool) (hx : x ≠ []) :
    padBlankTM.run 1 ⟨0, pack (x.reverse), none, ([] : List (Option Bool))⟩ =
      ⟨1, pack (x.dropLast.reverse), some (x.getLast hx), [none]⟩ := by
  have hxr : pack (x.reverse) = some (x.getLast hx) :: pack (x.dropLast.reverse) := by
    conv_lhs => rw [← List.dropLast_append_getLast hx]
    simp [List.reverse_append]
  rw [hxr]
  simp [padBlankTM, TM.run, TM.step, TM.halted, TM.move]

/-- 终点：`⟨1, [], none, pack x ++ [none]⟩` 一步回家，落在「在家 + 一格空白」上。 -/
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
  have hx : (b :: bs) ≠ [] := List.cons_ne_nil b bs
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

/-- 同一台机的**接口形**：终点逐字就是 `homeBlanks 2 x 1`（`EnumLoopBlanks` 的入口形状）。 -/
theorem padBlankTM_run_homeBlanks (b : Bool) (bs : List Bool) :
    padBlankTM.run (2 * (b :: bs).length + 2) (padBlankTM.init (b :: bs)) =
      homeBlanks (2 : Fin 4) (b :: bs) 1 :=
  padBlankTM_run b bs

/-- `replicate m false = false :: replicate (m-1) false`（`m ≥ 1`）。 -/
theorem replicate_false_cons {m : ℕ} (hm : 1 ≤ m) :
    List.replicate m false = false :: List.replicate (m - 1) false := by
  cases m with
  | zero => omega
  | succ k => rw [show k + 1 - 1 = k by omega, List.replicate_succ]

/-- 补空白（候选区形）：`TM.init (replicate m false)` → 接受态上的「在家 + 一格空白」。 -/
theorem pad_run_rep {m : ℕ} (hm : 1 ≤ m) :
    padBlankTM.run (2 * m + 2) (padBlankTM.init (List.replicate m false)) =
      (⟨2, [none], some false, pack (List.replicate (m - 1) false) ++ [none]⟩ :
        Cfg (Fin 4) (Option Bool)) := by
  rw [replicate_false_cons hm]
  rw [show 2 * m + 2 = 2 * (false :: List.replicate (m - 1) false).length + 2 by
    simp only [List.length_cons, List.length_replicate]; omega]
  rw [padBlankTM_run]

/-- 补空白「回家前一刻」：`2m+1` 步时状态 `1`、头踩在候选区左边那格空白（不停机）。 -/
theorem pad_run_pre_rep {m : ℕ} (hm : 1 ≤ m) :
    padBlankTM.run (2 * m + 1) (padBlankTM.init (List.replicate m false)) =
      (⟨1, [], none, pack (List.replicate m false) ++ [none]⟩ :
        Cfg (Fin 4) (Option Bool)) := by
  have hx : List.replicate m false = false :: List.replicate (m - 1) false :=
    replicate_false_cons hm
  set bs := List.replicate (m - 1) false with hbs
  have hne : false :: bs ≠ [] := List.cons_ne_nil false bs
  have hinit : padBlankTM.init (false :: bs) = ⟨0, [], some false, pack bs⟩ := rfl
  have h1 : padBlankTM.run (bs.length + 1) ⟨0, [], some false, pack bs⟩ =
      ⟨0, pack ((false :: bs).reverse), none, []⟩ := by
    rw [pad_walkR bs [] false, pack_reverse, List.append_nil]
  have h2 := pad_step_turn (false :: bs) hne
  have h3 := pad_walkL ((false :: bs).dropLast).reverse ((false :: bs).getLast hne) [none]
  have hlen1 : bs.length + 1 = (false :: bs).length := by simp
  have hlen2 : (((false :: bs).dropLast).reverse).length + 1 = (false :: bs).length := by
    simp only [List.length_reverse, List.length_dropLast, List.length_cons]; omega
  have hpack := pad_pack_home (false :: bs) hne
  have hmlen : m = (false :: bs).length := by
    rw [hbs]; simp only [List.length_cons, List.length_replicate]; omega
  have htot : 2 * (false :: bs).length + 1
      = (bs.length + 1) + (1 + ((((false :: bs).dropLast).reverse).length + 1)) := by
    rw [hlen1, hlen2]; ring
  rw [hx, hmlen, hinit, htot, TM.run_add, h1, TM.run_add, h2]
  exact h3.trans (by rw [hpack])

/-- **补空白机的安全半句**：`2m+2` 步之前从不停机。 -/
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

/-! ## 3. 整链闭环 `closeTM B = padBlankTM ▸ loopTM B` -/

/-- 整条链：先补空白、再枚举。`TM.seq` 一进 `padBlankTM.accept` 就把带子交给 `loopTM B`。 -/
def closeTM (B : TM Qb (Option Bool)) : TM (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool) :=
  padBlankTM.seq (loopTM B)

/-- 把 `N` 那半边的「在家 + 空白」格局抬进 `Q₁ ⊕ Q₂`（`TM.seq` 右半边的形状）。 -/
theorem seqWrap_homeBlanks {Q₁ Q₂ : Type} (q : Q₂) (bs : List Bool) (k : ℕ) :
    seqWrap (Q₁ := Q₁) (homeBlanks q bs k) = homeBlanks (Sum.inr q) bs k := by
  cases bs <;> rfl

/-- `seqWrap` 只动状态（`Sum.inr`）。 -/
theorem seqWrap_state {Q₁ Q₂ Γ : Type} (c : Cfg Q₂ Γ) :
    (seqWrap (Q₁ := Q₁) c).state = Sum.inr c.state := rfl

/-- 抬进 `Q₁ ⊕ Q₂` 之后停机 ⟺ `N` 自己停机（`TM.seq` 的 accept/reject 就是 `Sum.inr` 那两个）。 -/
theorem seq_halted_seqWrap {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ (Option Bool)) (N : TM Q₂ (Option Bool)) (c : Cfg Q₂ (Option Bool)) :
    (M.seq N).halted (seqWrap (Q₁ := Q₁) c) ↔ N.halted c := by
  simp only [TM.halted, TM.seq, seqWrap]
  constructor
  · rintro (h | h)
    · exact Or.inl (Sum.inr.inj h)
    · exact Or.inr (Sum.inr.inj h)
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])

/-- 同上，但格局写成展开的字面形状（`TM.seq` 右半段 run 的出口就是这个形状）。 -/
theorem seq_halted_inr {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ (Option Bool)) (N : TM Q₂ (Option Bool)) (c : Cfg Q₂ (Option Bool)) :
    (M.seq N).halted (⟨Sum.inr c.state, c.left, c.head, c.right⟩ :
      Cfg (Q₁ ⊕ Q₂) (Option Bool)) ↔ N.halted c :=
  seq_halted_seqWrap M N c

/-- **只要求「不落拒绝」的 `TM.seq` 右半段推进**（早接受也吃得下：接受态是吸收态）。
这是 `TM.seq_run_inr` 的弱前提版，反向定理 `loop_accepts_onlyPT` 只给得出「不拒绝」。 -/
theorem seq_run_inr_noReject {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ (Option Bool)) (N : TM Q₂ (Option Bool)) (hbl : M.blank = N.blank)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    ∀ (s : ℕ), (∀ i < s, (N.run i ⟨N.start, l, a, r⟩).state ≠ N.reject) →
      (M.seq N).run s ⟨Sum.inr N.start, l, a, r⟩ =
        ⟨Sum.inr (N.run s ⟨N.start, l, a, r⟩).state, (N.run s ⟨N.start, l, a, r⟩).left,
          (N.run s ⟨N.start, l, a, r⟩).head, (N.run s ⟨N.start, l, a, r⟩).right⟩
  | 0, _ => rfl
  | s + 1, h => by
    have hprev := seq_run_inr_noReject M N hbl l a r s (fun i hi => h i (by omega))
    have hs := h s (by omega)
    rw [TM.run_succ (M := M.seq N) s, hprev]
    by_cases hacc : (N.run s ⟨N.start, l, a, r⟩).state = N.accept
    · have hC : (M.seq N).halted
          ⟨Sum.inr (N.run s ⟨N.start, l, a, r⟩).state, (N.run s ⟨N.start, l, a, r⟩).left,
            (N.run s ⟨N.start, l, a, r⟩).head, (N.run s ⟨N.start, l, a, r⟩).right⟩ :=
        Or.inl (by show Sum.inr (N.run s ⟨N.start, l, a, r⟩).state = Sum.inr N.accept; rw [hacc])
      rw [TM.step_of_halted (M.seq N) hC, TM.run_succ N s, TM.step_of_halted N (Or.inl hacc)]
    · rw [TM.seq_step_inr M N hacc hs hbl, TM.run_succ N s]

/-- 交接那一刻的逐字形状：补空白 `2m+2` 步 + `TM.seq` 的交接 `1` 步。 -/
theorem closeTM_step_handoff (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) :
    (closeTM B).run ((2 * m + 2) + 1) ((closeTM B).init (List.replicate m false))
      = (⟨Sum.inr (loopTM B).start, [none], some false,
          pack (List.replicate (m - 1) false) ++ [none]⟩ :
          Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool)) := by
  simp only [closeTM]
  rw [TM.run_succ, TM.seq_run_inl padBlankTM (loopTM B) (List.replicate m false) (2 * m + 2)
    (fun j hj => pad_nonhalt m hm j (by omega)), pad_run_rep hm]
  rw [show (⟨2, [none], some false, pack (List.replicate (m - 1) false) ++ [none]⟩ :
      Cfg (Fin 4) (Option Bool)).state = padBlankTM.accept from rfl]
  rw [TM.seq_step_accept]

/-- 枚举机入口格局的逐字形状：`⟨start, [none], some false, pack (m-1 位) ++ [none]⟩`
就是 `homeBlanks (inl start) (replicate m false) 1`。 -/
theorem loop_entry_home (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) :
    (⟨(loopTM B).start, [none], some false,
        pack (List.replicate (m - 1) false) ++ [none]⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool))
      = homeBlanks (Sum.inl B.start) (List.replicate m false) 1 := by
  rw [replicate_false_cons hm]
  rfl

/-- 交接那一刻的格局逐字就是枚举机的**入口形状**（抬进 `Q₁ ⊕ Q₂` 之后）。 -/
theorem closeTM_handoff_is_entry (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) :
    (⟨Sum.inr (loopTM B).start, [none], some false,
        pack (List.replicate (m - 1) false) ++ [none]⟩ :
        Cfg (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool))
      = seqWrap (Q₁ := Fin 4) (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) := by
  rw [seqWrap_homeBlanks, replicate_false_cons hm]
  rfl

/-- **整链桥（带子层）**：补空白 `2m+2` 步 → 交接 `1` 步 → 枚举 `K` 步，终点 `seqWrap c`。
前提只要枚举段「不落拒绝」（早接受无妨）。 -/
theorem closeTM_run_from_handoff (B : TM Qb (Option Bool)) {m K : ℕ} (hm : 1 ≤ m)
    (c : Cfg (Qb ⊕ Fin 6) (Option Bool))
    (hrun : (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) = c)
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject) :
    (closeTM B).run ((2 * m + 2) + 1 + K) ((closeTM B).init (List.replicate m false))
      = seqWrap (Q₁ := Fin 4) c := by
  have hbl : padBlankTM.blank = (loopTM B).blank := by rw [pad_blank]; rfl
  rw [show (2 * m + 2) + 1 + K = ((2 * m + 2) + 1) + K by omega, TM.run_add,
    closeTM_step_handoff B m hm]
  simp only [closeTM]
  have hN : ∀ i < K, ((loopTM B).run i ⟨(loopTM B).start, [none], some false,
      pack (List.replicate (m - 1) false) ++ [none]⟩).state ≠ (loopTM B).reject := by
    intro i hi
    rw [loop_entry_home B m hm]
    exact hnr i hi
  rw [seq_run_inr_noReject padBlankTM (loopTM B) hbl [none] (some false)
    (pack (List.replicate (m - 1) false) ++ [none]) K hN, loop_entry_home B m hm, hrun]
  rfl

/-- **整链安全半句（全程不停机）**：枚举段 `K` 步内不停机 ⇒ 整条链 `2m+3+K` 步内不停机。 -/
theorem closeTM_safe (B : TM Qb (Option Bool)) {m K : ℕ} (hm : 1 ≤ m)
    (hsafe : ∀ i < K, ¬(loopTM B).halted
      ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) 1))) :
    ∀ i < (2 * m + 2) + 1 + K,
      ¬(closeTM B).halted ((closeTM B).run i ((closeTM B).init (List.replicate m false))) := by
  have hbl : padBlankTM.blank = (loopTM B).blank := by rw [pad_blank]; rfl
  intro i hi
  by_cases hle : i ≤ 2 * m + 2
  · simp only [closeTM]
    have hsi := TM.seq_run_inl padBlankTM (loopTM B) (List.replicate m false) i
      (fun j hj => pad_nonhalt m hm j (by omega))
    rw [hsi]
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  · obtain ⟨j, hj⟩ : ∃ j, i = (2 * m + 2) + 1 + j := ⟨i - (2 * m + 2) - 1, by omega⟩
    subst hj
    have hjK : j < K := by omega
    rw [show (2 * m + 2) + 1 + j = ((2 * m + 2) + 1) + j by omega, TM.run_add,
      closeTM_step_handoff B m hm]
    simp only [closeTM]
    rw [TM.seq_run_inr padBlankTM (loopTM B) hbl _ _ _ j]
    · rw [loop_entry_home B m hm]
      exact fun hh => hsafe j hjK
        ((seq_halted_inr padBlankTM (loopTM B)
          ((loopTM B).run j (homeBlanks (Sum.inl B.start) (List.replicate m false) 1))).1 hh)
    · intro j2 hj2
      rw [loop_entry_home B m hm]
      have hh := hsafe j2 (by omega)
      exact ⟨fun h1 => hh (Or.inl h1), fun h1 => hh (Or.inr h1)⟩

/-- 枚举段不会在 `K` 步之前落**拒绝**态（拒绝是吸收态：真拒了终点就不会是接受）。 -/
theorem loop_noReject_of_run (B : TM Qb (Option Bool)) {m K : ℕ} {s : List Bool}
    (hrun : (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)
      = homeBlanks (Sum.inr 4) s 1) :
    ∀ i ≤ K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ Sum.inr 2 := by
  intro i hi hst
  have hhalt : (loopTM B).halted
      ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)) :=
    Or.inr hst
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
  have hfrozen : (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)
      = (loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) := by
    rw [hd, TM.run_add]
    exact TM.run_of_halted (loopTM B) hhalt d
  rw [hfrozen] at hrun
  have := congrArg Cfg.state hrun
  rw [homeBlanks_state_self, hst] at this
  simp at this

/-- 整条链的接受态 / 拒绝态逐字（`TM.seq` 把状态抬进 `Sum.inr`）。 -/
theorem closeTM_accept_eq (B : TM Qb (Option Bool)) :
    (closeTM B).accept = Sum.inr (Sum.inr (4 : Fin 6)) := rfl

theorem closeTM_reject_eq (B : TM Qb (Option Bool)) :
    (closeTM B).reject = Sum.inr (Sum.inr (2 : Fin 6)) := rfl

/-- **整链安全半句（不落拒绝）**：全程 `2m+3+K` 步里从不进拒绝态
（早接受无妨：接受是吸收态，终点仍是接受）。 -/
theorem closeTM_noReject (B : TM Qb (Option Bool)) {m K : ℕ} (hm : 1 ≤ m) {s : List Bool}
    (hrun : (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)
      = homeBlanks (Sum.inr 4) s 1) :
    ∀ i ≤ (2 * m + 2) + 1 + K,
      ((closeTM B).run i ((closeTM B).init (List.replicate m false))).state
        ≠ (closeTM B).reject := by
  have hno := loop_noReject_of_run B hrun
  have hbl : padBlankTM.blank = (loopTM B).blank := by rw [pad_blank]; rfl
  intro i hi
  by_cases hle : i ≤ 2 * m + 2
  · have hsi := TM.seq_run_inl padBlankTM (loopTM B) (List.replicate m false) i
      (fun j hj => pad_nonhalt m hm j (by omega))
    simp only [closeTM]
    rw [hsi]
    exact Sum.inl_ne_inr
  · by_cases h3 : i = (2 * m + 2) + 1
    · subst h3
      rw [closeTM_step_handoff B m hm]
      exact fun h => Sum.inl_ne_inr (Sum.inr.inj h)
    · obtain ⟨j, hj⟩ : ∃ j, i = ((2 * m + 2) + 1) + j :=
        ⟨i - ((2 * m + 2) + 1), by omega⟩
      have hjK : j ≤ K := by
        have h2 := hi
        rw [hj] at h2
        omega
      rw [hj, TM.run_add, closeTM_step_handoff B m hm]
      simp only [closeTM]
      rw [seq_run_inr_noReject padBlankTM (loopTM B) hbl [none] (some false)
        (pack (List.replicate (m - 1) false) ++ [none]) j
        (fun j2 hj2 => by
          rw [loop_entry_home B m hm]
          exact fun hh => hno j2 (by omega) hh)]
      rw [loop_entry_home B m hm,
        show (padBlankTM.seq (loopTM B)).reject = Sum.inr (Sum.inr (2 : Fin 6)) from rfl]
      intro h
      exact hno j hjK (Sum.inr.inj h)

/-! ## 4. 接受方向（真 `Bpar`） -/

/-- **接受方向**：某个候选被 `Bpar` 拒 ⇒ 整条链从 `TM.init (replicate m false)` 跑到接受态。
两条安全半句：① 补空白 + 交接那 `2m+3` 步里**从不停机**；
② 全程**从不落拒绝态**（早接受无妨：接受是吸收态，终点仍是接受）。 -/
theorem closeTM_run_accept_Bpar (m : ℕ) (hm : 1 ≤ m) {k₀ : ℕ} {s : List Bool}
    (hinc : incN k₀ (List.replicate m false) = some s) (hlen : s.length = m)
    (hne : s ≠ []) (hp : parFrom false s = true) :
    ∃ (K : ℕ) (s' : List Bool),
      K ≤ (2 * m + 2) + 1 + (k₀ * (2 * m + 2 + 2 * m + 7) + (2 * m + 2) + 1) ∧
      (closeTM Bpar).run K ((closeTM Bpar).init (List.replicate m false))
        = seqWrap (Q₁ := Fin 4) (homeBlanks (Sum.inr 4) s' 1) ∧
      (∀ i < (2 * m + 2) + 1,
        ¬(closeTM Bpar).halted ((closeTM Bpar).run i ((closeTM Bpar).init (List.replicate m false)))) ∧
      (∀ i ≤ K, ((closeTM Bpar).run i ((closeTM Bpar).init (List.replicate m false))).state
        ≠ (closeTM Bpar).reject) := by
  have hex : ∃ (K : ℕ) (s' : List Bool),
      K ≤ k₀ * (2 * m + 2 + 2 * m + 7) + (2 * m + 2) + 1 ∧
      (loopTM Bpar).run K (homeBlanks (Sum.inl Bpar.start) (List.replicate m false) 1)
        = homeBlanks (Sum.inr 4) s' 1 :=
    loop_accepts_of_Bpar_reject m hm hinc hlen hne hp
  obtain ⟨K, s', hK, hrun⟩ := hex
  have hno : ∀ i ≤ K, ((loopTM Bpar).run i
      (homeBlanks (Sum.inl Bpar.start) (List.replicate m false) 1)).state ≠ Sum.inr 2 :=
    loop_noReject_of_run Bpar hrun
  have hrunC := closeTM_run_from_handoff Bpar hm (homeBlanks (Sum.inr 4) s' 1) hrun
    (fun i _ hh => hno i (by omega) hh)
  refine ⟨(2 * m + 2) + 1 + K, s', by omega, hrunC, ?_, ?_⟩
  · -- ① 补空白 + 交接段不停机
    intro i hi
    by_cases h2 : i ≤ 2 * m + 2
    · have hsi := TM.seq_run_inl padBlankTM (loopTM Bpar) (List.replicate m false) i
        (fun j hj => pad_nonhalt m hm j (by omega))
      simp only [closeTM]
      rw [hsi]
      rintro (h | h) <;> exact Sum.inl_ne_inr h
    · have hi' : i = (2 * m + 2) + 1 := by omega
      subst hi'
      rw [closeTM_step_handoff Bpar m hm]
      rintro (h | h) <;> exact Sum.inl_ne_inr (Sum.inr.inj h)
  · intro i hi
    exact closeTM_noReject Bpar hm hrun i (by omega)

/-! ## 5. 拒绝方向：全部候选被接受 ⇒ 枚举跑满、整条链拒绝 -/

/-- 接受所有的内层机（「无解」那一侧的诚实实例：每个候选都通过验证）。 -/
def Bacc : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun _ g => (1, g, Dir.stay)

theorem Bacc_blank : Bacc.blank = none := rfl

/-- `Bacc` 的「全接受」接口：`1` 步接受、带子一动不动（尾随空白仍是 `1` 格）。 -/
theorem Bacc_accepts (m : ℕ) : ∀ (bs : List Bool), bs.length = m →
    (∃ t, t ≤ 1 ∧ Bacc.run t (homeBlanks Bacc.start bs 1) = homeBlanks Bacc.accept bs 1 ∧
      ∀ i < t, (Bacc.run i (homeBlanks Bacc.start bs 1)).state ≠ Bacc.accept ∧
        (Bacc.run i (homeBlanks Bacc.start bs 1)).state ≠ Bacc.reject) := by
  intro bs hlen
  refine ⟨1, by omega, ?_, ?_⟩
  · cases bs <;> simp [Bacc, homeBlanks, TM.run, TM.step, TM.halted, TM.move]
  · intro i hi
    interval_cases i
    · cases bs <;> simp [Bacc, homeBlanks, TM.run]

/-- **拒绝方向**：`m ≥ 1`、每个候选都被接受 ⇒ 枚举跑满 `2^m` 个候选、计数器溢出、
整条链从输入编码跑到**拒绝**态，且全程不停机。 -/
theorem closeTM_run_reject_Bacc (m : ℕ) (hm : 1 ≤ m) :
    ∃ K, K ≤ (2 * m + 2) + 1 + ((2 ^ m - 1) * (1 + 2 * m + 7) + 1 + 1 + (m + 1)) ∧
      (closeTM Bacc).run K ((closeTM Bacc).init (List.replicate m false))
        = seqWrap (Q₁ := Fin 4) (⟨Sum.inr 2, List.replicate m (some false) ++ [none], none,
            ([] : List (Option Bool))⟩ : Cfg (Fin 3 ⊕ Fin 6) (Option Bool)) ∧
      ∀ i < K, ¬(closeTM Bacc).halted
        ((closeTM Bacc).run i ((closeTM Bacc).init (List.replicate m false))) := by
  have hex : ∃ (K : ℕ),
      K ≤ (2 ^ m - 1) * (1 + 2 * m + 7) + 1 + 1 + (m + 1) ∧
      (loopTM Bacc).run K (homeBlanks (Sum.inl Bacc.start) (List.replicate m false) 1)
        = ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none,
            List.replicate (1 - 1) none⟩ ∧
      ∀ i < K, ¬(loopTM Bacc).halted
        ((loopTM Bacc).run i (homeBlanks (Sum.inl Bacc.start) (List.replicate m false) 1)) :=
    loop_nonePT Bacc rfl 1 m 1 hm (Bacc_accepts m)
  obtain ⟨K, hK, hrun, hsafe⟩ := hex
  have hrun' : (loopTM Bacc).run K (homeBlanks (Sum.inl Bacc.start) (List.replicate m false) 1)
      = (⟨Sum.inr 2, List.replicate m (some false) ++ [none], none,
          ([] : List (Option Bool))⟩ : Cfg (Fin 3 ⊕ Fin 6) (Option Bool)) := by
    simpa using hrun
  refine ⟨(2 * m + 2) + 1 + K, by omega, ?_, ?_⟩
  · exact closeTM_run_from_handoff Bacc hm _ hrun'
      (fun i hi hst => hsafe i hi (Or.inr hst))
  · exact closeTM_safe Bacc hm hsafe

/-! ## 6. `#eval` 实测（真机真跑，注释里是跑出来的形状） -/

/-- 一直跑到停机（或跑到上限 `4000` 步），返回（步数，终点格局）。 -/
def untilHalt {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (x : List Bool) :
    ℕ × Cfg Q (Option Bool) :=
  let rec go : ℕ → Cfg Q (Option Bool) → ℕ × Cfg Q (Option Bool)
    | 0, c => (0, c)
    | n + 1, c =>
      if M.halted c then (0, c)
      else
        let p := go n (M.step c)
        (p.1 + 1, p.2)
  go 4000 (M.init x)

/-- 格局的可打印样子（状态、左文、头、右文逐字）。 -/
def showCfg {Q : Type} [Repr Q] (c : Cfg Q (Option Bool)) : String :=
  s!"st={repr c.state} | left={repr c.left} | head={repr c.head} | right={repr c.right}"

/-! 实测记录（2026-11-26，本文件 `lake env lean` 真跑；`st` 是复合状态空间
`Fin 4 ⊕ (· ⊕ Fin 6)` 里的状态，`Sum.inr (Sum.inr 4)` = `closeTM.accept`）:

* 接受组（真 `Bpar`，候选 = `replicate m false`，第一个奇校验候选 `[true,false,…]` 被拒）:
  - `Bpar m=1`: **19 步** | `st=Sum.inr (Sum.inr 4)` | `left=[none]` | `head=some true` | `right=[none]`
    ⇒ 逐字 `homeBlanks (Sum.inr 4) [true] 1`；步数账 `(2·1+2)+1+14 = 19`（枚举段 14 步）
  - `Bpar m=2`: **25 步** | `st=Sum.inr (Sum.inr 4)` | `left=[none]` | `head=some true` | `right=[some false, none]`
    ⇒ 逐字 `homeBlanks (Sum.inr 4) [true,false] 1`；步数账 `(2·2+2)+1+18 = 25`（枚举段 18 步）
* 拒绝组（`Bacc` 全接受 ⇒ 跑满 `2^m` 个候选、计数器溢出）:
  - `Bacc m=1`: **15 步** | `st=Sum.inr (Sum.inr 2)` | `left=[some false, none]` | `head=none` | `right=[]`
    ⇒ 逐字 `⟨Sum.inr 2, replicate 1 (some false) ++ [none], none, []⟩`；步数账 `(2·1+2)+1+10 = 15`
  - `Bacc m=2`: **32 步** | `st=Sum.inr (Sum.inr 2)` | `left=[some false, some false, none]` | `head=none` | `right=[]`
    ⇒ 逐字 `⟨Sum.inr 2, replicate 2 (some false) ++ [none], none, []⟩`；步数账 `(2·2+2)+1+25 = 32`
-/

-- 接受组（真 `Bpar`，奇偶判据：有奇校验候选 ⇒ 该候选被拒 ⇒ 枚举循环接受）
#eval (let r := untilHalt (closeTM Bpar) [false]
       s!"Bpar m=1: {r.1} 步 | {showCfg r.2}")
#eval (let r := untilHalt (closeTM Bpar) [false, false]
       s!"Bpar m=2: {r.1} 步 | {showCfg r.2}")

-- 拒绝组（`Bacc` 全接受 ⇒ 枚举跑满 2^m 个候选、计数器溢出 ⇒ 循环拒绝）
#eval (let r := untilHalt (closeTM Bacc) [false]
       s!"Bacc m=1: {r.1} 步 | {showCfg r.2}")
#eval (let r := untilHalt (closeTM Bacc) [false, false]
       s!"Bacc m=2: {r.1} 步 | {showCfg r.2}")

/-! ## 7. 公理审计 -/

#print axioms padBlankTM_run
#print axioms padBlankTM_run_homeBlanks
#print axioms pad_nonhalt
#print axioms closeTM_run_from_handoff
#print axioms closeTM_safe
#print axioms closeTM_noReject
#print axioms closeTM_run_accept_Bpar
#print axioms closeTM_run_reject_Bacc
#print axioms init_no_none_in_right

end EnumLoop
end PvsNP
