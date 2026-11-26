import PvsNP.EnumInner

/-!
# T7 收口（乙路线）：右端尾随空白等价 + 商空间判定 + 端到端总装

`EnumInner §7` 的账：真验证器 `Bpar` 跑完纸带右端多一格 `none`，落在
`homeBlanks q bs 1`（`homeAt` 的右文末尾补一格空白），于是 `loop_decides` 那一串
（假设 `hbody : B.run t (homeAt B.start bs) = homeAt B.accept bs`）一条都接不上。

本文件走**乙路线**：不重述 loop 的定理，而是先证一条**通用引理** —— `TM` 的单步（因而
`run`）保持「右文尾部多补若干格 `none`」这个等价；然后把判定结论搬到**商空间**：

* 若某条 run 落在 `homeAt (inr 4) s`，则整个 run 的形状都可以换成 `homeBlanks`；
* 反之 `homeBlanks (inr 4) s k` 与 `homeAt (inr 4) s` 在等价意义下同一件事；
* 「停在接受态」这一步在等价下是不变量（`state` 逐字相等，所以 `halted` 也一致）——
  这正是把 `Bpar` 这类机器直接喂进来的接口。

## 等价是什么

`stripNone r`：去掉列表 `r` 末尾连续的 `none`（只去**末尾**，中间的空白保留）。

```
TailEq c c'  ⟺  state、left、head 逐字相等 ∧ stripNone c.right = stripNone c'.right
```

`TM.move` 的语义保证：机器只有把头**踩到右边**才会读到新格，而「新格」就是空白
`M.blank = none`；所以把右端补若干格空白，机器读到的内容和行为完全一样 —— 这就是
`tailEq_step`（单步保持）与 `tailEq_run`（整段 run 保持）。

## 交付

| 定理 | 说什么 |
|---|---|
| `tailEq_step` | 单步保持 `TailEq`（需 `M.blank = none`）|
| `tailEq_run` | `run` 保持 `TailEq` |
| `tailEq_halt_iff` | 等价的两个格局停机性一致 |
| `stop_shape_iff` | 落在（等价意义下）`homeAt (inr 4) ·` ⟺ 停在某个 `homeBlanks (inr 4) · k`（商空间判定形状）|
| `loop_accept_transfer` | 「在家」起点接受 ⇒ 「在家 + 一格空白」起点也接受（形状变 `homeBlanks · k`）|
| `loop_accepts_of_reject_padded` | 存在被拒候选 ⇒ **补空白起点**也接受（正面喂真验证器）|
| `loopTM_run_m1` / `loopTM_run_m2` | 真 `Bpar`：14 步 / 18 步的实测形状 |
| `seq_chain_run` | `initWorkTM ▸ loopTM` 总装：`2 + 1 + K` 步 |
| `e2e_m1` / `e2e_m2` | 总装实例：17 步 / 21 步 |

零 sorry、零 admit；`decide` 走的是内核归约，不用编译期求值那种捷径。
`#eval` 实测见 §6。
-/

namespace PvsNP
namespace EnumQuot

open PvsNP.Count
open PvsNP.EnumLoop

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. 右端尾随空白：`stripNone` 与它的一组引理 -/

/-- 去掉列表**末尾**连续的 `none`（中间的空白保留）。 -/
def stripNone : List (Option Bool) → List (Option Bool)
  | [] => []
  | a :: r => if stripNone r = [] then (if a = none then [] else [a]) else a :: stripNone r

theorem stripNone_nil : stripNone [] = [] := rfl

theorem stripNone_cons (a : Option Bool) (r : List (Option Bool)) :
    stripNone (a :: r) =
      (if stripNone r = [] then (if a = none then [] else [a]) else a :: stripNone r) := rfl

/-- `stripNone` 为空 ⟺ 头和尾部都「干净」。 -/
theorem stripNone_cons_nil_iff (a : Option Bool) (r : List (Option Bool)) :
    stripNone (a :: r) = [] ↔ a = none ∧ stripNone r = [] := by
  rw [stripNone_cons]
  by_cases ht : stripNone r = []
  · rw [if_pos ht]
    by_cases ha : a = none
    · simp [ha, ht]
    · simp [ha, ht]
  · rw [if_neg ht]
    simp [ht]

/-- 右端补一格空白：`stripNone` 不变。 -/
theorem stripNone_append_none (l : List (Option Bool)) :
    stripNone (l ++ [none]) = stripNone l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.cons_append, stripNone_cons, stripNone_cons, ih]

/-- 右端补 `k` 格空白：`stripNone` 不变。 -/
theorem stripNone_append_replicate (r : List (Option Bool)) (k : ℕ) :
    stripNone (r ++ List.replicate k none) = stripNone r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ]
    rw [show r ++ (none :: List.replicate k none)
        = (r ++ [none]) ++ List.replicate k none from
      (List.append_assoc r [none] (List.replicate k none)).symm]
    rw [ih (r ++ [none]), stripNone_append_none]

/-- 全空白的列表，`stripNone` 为空。 -/
theorem stripNone_all_none : ∀ (l : List (Option Bool)), (∀ x ∈ l, x = none) → stripNone l = []
  | [], _ => rfl
  | a :: t, h => by
    have ha : a = none := h a (by simp)
    have ht : ∀ x ∈ t, x = none := fun x hx => h x (by simp [hx])
    exact (stripNone_cons_nil_iff a t).mpr ⟨ha, stripNone_all_none t ht⟩

/-- `stripNone` 为空 ⇒ 整条列表全是空白。 -/
theorem all_none_of_stripNone_nil : ∀ (r : List (Option Bool)), stripNone r = [] → ∀ x ∈ r, x = none
  | [], _, x, hx => by simp at hx
  | a :: t, h, x, hx => by
    obtain ⟨ha, ht⟩ := (stripNone_cons_nil_iff a t).mp h
    have htall := all_none_of_stripNone_nil t ht
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact htall x hx'

/-- 标准形：任何列表 = 去掉尾随空白后的样子 + 若干格空白。 -/
theorem exists_pad : ∀ (r : List (Option Bool)), ∃ k, r = stripNone r ++ List.replicate k none
  | [] => ⟨0, by simp [stripNone]⟩
  | a :: t => by
    obtain ⟨k, hk⟩ := exists_pad t
    by_cases ht : stripNone t = []
    · have hrep : t = List.replicate k none := by rw [hk, ht]; simp
      rw [stripNone_cons, if_pos ht]
      by_cases ha : a = none
      · refine ⟨k + 1, ?_⟩
        rw [hrep, ha]
        simp [List.replicate_succ]
      · refine ⟨k, ?_⟩
        rw [hrep, if_neg ha]
        simp
    · rw [stripNone_cons, if_neg ht]
      refine ⟨k, ?_⟩
      rw [show (a :: stripNone t) ++ List.replicate k none
          = a :: (stripNone t ++ List.replicate k none) from rfl, ← hk]

/-- 补空白后的「去头」形状。 -/
theorem stripNone_tail_pad (s : List (Option Bool)) (k : ℕ) :
    (s ++ List.replicate k none).tail =
      (if s = [] then (List.replicate k none).tail else s.tail ++ List.replicate k none) := by
  cases s <;> rfl

theorem stripNone_tail_replicate (k : ℕ) :
    stripNone (List.replicate k none).tail = [] := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [List.replicate_succ]
    exact stripNone_all_none _ (by
      intro x hx
      obtain ⟨_, _, rfl⟩ := List.mem_replicate.mp hx
      rfl)

/-- 补空白后的「去头 + 去尾随空白」，与补多少格无关。 -/
theorem stripNone_tail_pad_strip (s : List (Option Bool)) (k : ℕ) :
    stripNone (s ++ List.replicate k none).tail =
      (if s = [] then [] else stripNone s.tail) := by
  rw [stripNone_tail_pad]
  by_cases hs : s = []
  · rw [if_pos hs, if_pos hs]
    exact stripNone_tail_replicate k
  · rw [if_neg hs, if_neg hs, stripNone_append_replicate]

/-- 尾部的 `stripNone` 只取决于 `stripNone`（补多少格空白都一样）。 -/
theorem stripNone_tail_congr {r r' : List (Option Bool)} (h : stripNone r' = stripNone r) :
    stripNone r'.tail = stripNone r.tail := by
  obtain ⟨k', hk'⟩ := exists_pad r'
  obtain ⟨k, hk⟩ := exists_pad r
  have hr' : r' = stripNone r ++ List.replicate k' none := by rw [hk', h]
  have hr : r = stripNone r ++ List.replicate k none := hk
  rw [hr']
  conv_rhs => rw [hr]
  rw [stripNone_tail_pad_strip, stripNone_tail_pad_strip]

/-- 前面加一格符号：`stripNone` 只取决于尾部。 -/
theorem stripNone_cons_congr {r r' : List (Option Bool)} (a : Option Bool)
    (h : stripNone r' = stripNone r) : stripNone (a :: r') = stripNone (a :: r) := by
  rw [stripNone_cons, stripNone_cons, h]

/-- 两个非空列表 `stripNone` 相同 ⇒ 头符号相同。 -/
theorem stripNone_head_eq {x y : Option Bool} {t t' : List (Option Bool)}
    (h : stripNone (y :: t') = stripNone (x :: t)) : x = y := by
  rw [stripNone_cons, stripNone_cons] at h
  by_cases ht : stripNone t = []
  · by_cases ht' : stripNone t' = []
    · rw [if_pos ht, if_pos ht'] at h
      cases x with
      | none => cases y with
        | none => rfl
        | some b => simp at h
      | some a => cases y with
        | none => simp at h
        | some b => simpa using h.symm
    · rw [if_pos ht, if_neg ht'] at h
      cases x <;> simp_all
  · by_cases ht' : stripNone t' = []
    · rw [if_neg ht, if_pos ht'] at h
      cases y <;> simp_all
    · rw [if_neg ht, if_neg ht'] at h
      exact (List.cons.inj h).1.symm

/-- 右移一步时读到的「新格」：右文空则写空白，否则右文的头。 -/
def rhead (b : Option Bool) : List (Option Bool) → Option Bool
  | [] => b
  | x :: _ => x

/-- 右移一步之后的右文：右文空则仍空，否则右文的尾。 -/
def rtail : List (Option Bool) → List (Option Bool)
  | [] => []
  | _ :: t => t

/-- 右移一步的显式形状。 -/
theorem move_right_eq {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (s : Q)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    M.move s l a r Dir.right = ⟨s, a :: l, rhead M.blank r, rtail r⟩ := by
  cases r <;> rfl

/-- 右文 `stripNone` 相同 ⇒ 右移一步的「新格 + 新右文」也 `stripNone` 相同。 -/
theorem stripNone_rhead_rtail {b : Option Bool} (hb : b = none) {r r' : List (Option Bool)}
    (h : stripNone r' = stripNone r) :
    rhead b r' = rhead b r ∧ stripNone (rtail r') = stripNone (rtail r) := by
  cases r with
  | nil =>
    cases r' with
    | nil => exact ⟨rfl, rfl⟩
    | cons y t =>
      have h' : stripNone (y :: t) = [] := h
      obtain ⟨hy, ht⟩ := (stripNone_cons_nil_iff y t).mp h'
      refine ⟨?_, ?_⟩
      · show y = b; rw [hy, hb]
      · show stripNone t = stripNone []; rw [ht]; rfl
  | cons x t =>
    cases r' with
    | nil =>
      have h' : stripNone (x :: t) = [] := h.symm
      obtain ⟨hx, ht⟩ := (stripNone_cons_nil_iff x t).mp h'
      refine ⟨?_, ?_⟩
      · show b = x; rw [hb, hx]
      · show stripNone [] = stripNone t; rw [ht]; rfl
    | cons y t' =>
      refine ⟨?_, ?_⟩
      · show y = x
        exact (stripNone_head_eq h).symm
      · show stripNone t' = stripNone t
        exact stripNone_tail_congr h

/-! ## 2. 等价关系 `TailEq` 与「单步保持」 -/

/-- 「同一台带子，只差右端若干格尾随空白」。 -/
def TailEq {Q : Type} (c c' : Cfg Q (Option Bool)) : Prop :=
  c.state = c'.state ∧ c.left = c'.left ∧ c.head = c'.head ∧
    stripNone c.right = stripNone c'.right

theorem tailEq_refl {Q : Type} (c : Cfg Q (Option Bool)) : TailEq c c :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem tailEq_symm {Q : Type} {c c' : Cfg Q (Option Bool)} (h : TailEq c c') : TailEq c' c :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem tailEq_trans {Q : Type} {c c' c'' : Cfg Q (Option Bool)}
    (h : TailEq c c') (h' : TailEq c' c'') : TailEq c c'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

/-- 等价的格局停机性一致（`halted` 只看状态）。 -/
theorem tailEq_halt_iff {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {c c' : Cfg Q (Option Bool)} (h : TailEq c c') : (M.halted c ↔ M.halted c') := by
  have hs : c.state = c'.state := h.1
  rw [TM.halted, TM.halted, hs]

/-- **单步保持尾随空白等价**：`M.blank = none` 时，两格局单步之后仍等价。 -/
theorem tailEq_step {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hb : M.blank = none) {c c' : Cfg Q (Option Bool)} (h : TailEq c c') :
    TailEq (M.step c) (M.step c') := by
  obtain ⟨st, l, hd, r⟩ := c
  obtain ⟨st', l', hd', r'⟩ := c'
  obtain ⟨hst, hl, hhd, hr⟩ := h
  subst hst hl hhd
  by_cases hh : M.halted (⟨st, l, hd, r⟩ : Cfg Q (Option Bool))
  · have hh' : M.halted (⟨st, l, hd, r'⟩ : Cfg Q (Option Bool)) := by
      rw [TM.halted] at hh ⊢
      exact hh
    rw [TM.step, TM.step]
    simp only [hh, hh', ↓reduceIte]
    exact ⟨rfl, rfl, rfl, hr⟩
  · have hh' : ¬ M.halted (⟨st, l, hd, r'⟩ : Cfg Q (Option Bool)) := by
      rw [TM.halted] at hh ⊢
      exact hh
    rw [TM.step, TM.step]
    simp only [hh, hh', ↓reduceIte]
    show TailEq (M.move (M.δ st hd).1 l (M.δ st hd).2.1 r (M.δ st hd).2.2)
                (M.move (M.δ st hd).1 l (M.δ st hd).2.1 r' (M.δ st hd).2.2)
    rcases hd3 : M.δ st hd with ⟨s, a, d⟩
    cases d with
    | stay => exact ⟨rfl, rfl, rfl, hr⟩
    | left =>
      cases l with
      | nil => exact ⟨rfl, rfl, rfl, (stripNone_cons_congr a hr.symm).symm⟩
      | cons b t => exact ⟨rfl, rfl, rfl, (stripNone_cons_congr a hr.symm).symm⟩
    | right =>
      obtain ⟨hhead, hstrip⟩ := stripNone_rhead_rtail hb hr.symm
      rw [move_right_eq, move_right_eq]
      exact ⟨rfl, rfl, hhead.symm, hstrip.symm⟩

/-- **整段 run 保持尾随空白等价**。 -/
theorem tailEq_run {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hb : M.blank = none) {c c' : Cfg Q (Option Bool)} (h : TailEq c c') :
    ∀ n : ℕ, TailEq (M.run n c) (M.run n c') := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [TM.run_succ, TM.run_succ]
    exact tailEq_step M hb ih

/-- 「在家」格局的右文全是 `some`（逐字），因此 `stripNone` 不动它。 -/
theorem stripNone_pack : ∀ (l : List Bool), stripNone (pack l) = pack l
  | [] => rfl
  | b :: t => by
    rw [pack_cons, stripNone_cons, stripNone_pack t]
    cases t with
    | nil => simp
    | cons _ _ => simp

theorem stripNone_homeAt_right {Q : Type} (q : Q) (bs : List Bool) :
    stripNone (homeAt q bs).right = (homeAt q bs).right := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    show stripNone (pack rest) = pack rest
    exact stripNone_pack rest

/-- **`homeBlanks` 与 `homeAt` 等价**：只差右端那几格空白。 -/
theorem tailEq_homeBlanks {Q : Type} (q : Q) (bs : List Bool) (k : ℕ) :
    TailEq (homeBlanks q bs k) (homeAt q bs) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · cases bs <;> rfl
  · show stripNone ((homeAt q bs).right ++ List.replicate k none) = stripNone (homeAt q bs).right
    rw [stripNone_append_replicate]

/-! ## 3. 判定结论搬到商空间 -/

/-- 四格逐字对上的格局就是 `homeBlanks`。 -/
theorem cfg_eq_homeBlanks {Q : Type} {q : Q} {s : List Bool} {c : Cfg Q (Option Bool)} {k : ℕ}
    (hst : c.state = q) (hl : c.left = (homeAt q s).left) (hhd : c.head = (homeAt q s).head)
    (hr : c.right = (homeAt q s).right ++ List.replicate k none) : c = homeBlanks q s k := by
  obtain ⟨st, l, hd, r⟩ := c
  simp only at hst hl hhd hr
  subst hst hl hhd hr
  rfl

/-- 与 `homeAt q s` 等价的格局，必然是某个 `homeBlanks q s k`（标准形）。 -/
theorem exists_homeBlanks_of_tailEq {Q : Type} {c : Cfg Q (Option Bool)} {q : Q} {s : List Bool}
    (h : TailEq c (homeAt q s)) : ∃ k, c = homeBlanks q s k := by
  obtain ⟨hst, hl, hhd, hstr⟩ := h
  obtain ⟨k, hk⟩ := exists_pad c.right
  have hright : c.right = (homeAt q s).right ++ List.replicate k none := by
    rw [hk, hstr, stripNone_homeAt_right]
  exact ⟨k, cfg_eq_homeBlanks (hst.trans (homeAt_state_self q s)) hl hhd hright⟩

/-- **商空间判定形状**：落在与 `homeAt (inr 4) ·` 等价的格局 ⟺ 停在某个 `homeBlanks (inr 4) · k`。

注意：右边**不能**把 `k` 钉死成 `1` —— 同一条轨迹上尾随空白的格数可以不同
（`Bpar` 恰是 `k = 1`，而逐字干净的验证器是 `k = 0`）。所以「商空间」是带存在量词的。 -/
theorem stop_shape_iff (B : TM Qb (Option Bool)) (c₀ : Cfg (Qb ⊕ Fin 6) (Option Bool)) :
    (∃ (K : ℕ) (s : List Bool), TailEq ((loopTM B).run K c₀) (homeAt (Sum.inr 4) s)) ↔
      (∃ (K : ℕ) (s : List Bool) (k : ℕ), (loopTM B).run K c₀ = homeBlanks (Sum.inr 4) s k) := by
  constructor
  · rintro ⟨K, s, h⟩
    obtain ⟨k, hk⟩ := exists_homeBlanks_of_tailEq h
    exact ⟨K, s, k, hk⟩
  · rintro ⟨K, s, k, hk⟩
    exact ⟨K, s, by rw [hk]; exact tailEq_homeBlanks _ _ _⟩

/-- **等价下的接受态转移**：从「在家」起点接受 ⇒ 从「在家 + 一格空白」起点也接受
（形状变成 `homeBlanks · k`，`k` 由标准形给出）。 -/
theorem loop_accept_transfer (B : TM Qb (Option Bool)) (bs : List Bool) {K : ℕ} {s : List Bool}
    (hK : (loopTM B).run K (homeAt (Sum.inl B.start) bs) = homeAt (Sum.inr 4) s) :
    ∃ k, (loopTM B).run K (homeBlanks (Sum.inl B.start) bs 1) = homeBlanks (Sum.inr 4) s k := by
  have hsim : TailEq ((loopTM B).run K (homeBlanks (Sum.inl B.start) bs 1))
      ((loopTM B).run K (homeAt (Sum.inl B.start) bs)) :=
    tailEq_run (loopTM B) (loopTM_blank B) (tailEq_homeBlanks _ _ _) K
  rw [hK] at hsim
  exact exists_homeBlanks_of_tailEq hsim

/-- 拒绝方向同上。 -/
theorem loop_reject_transfer (B : TM Qb (Option Bool)) (bs : List Bool) {K : ℕ} {s : List Bool}
    (hK : (loopTM B).run K (homeAt (Sum.inl B.start) bs) = homeAt (Sum.inr 2) s) :
    ∃ k, (loopTM B).run K (homeBlanks (Sum.inl B.start) bs 1) = homeBlanks (Sum.inr 2) s k := by
  have hsim : TailEq ((loopTM B).run K (homeBlanks (Sum.inl B.start) bs 1))
      ((loopTM B).run K (homeAt (Sum.inl B.start) bs)) :=
    tailEq_run (loopTM B) (loopTM_blank B) (tailEq_homeBlanks _ _ _) K
  rw [hK] at hsim
  obtain ⟨hst, hl, hhd, hstr⟩ := hsim
  obtain ⟨k, hk⟩ := exists_pad ((loopTM B).run K (homeBlanks (Sum.inl B.start) bs 1)).right
  have hright : ((loopTM B).run K (homeBlanks (Sum.inl B.start) bs 1)).right
      = (homeAt (Sum.inr 2 : Qb ⊕ Fin 6) s).right ++ List.replicate k none := by
    rw [hk, hstr, stripNone_homeAt_right]
  exact ⟨k, cfg_eq_homeBlanks (hst.trans (homeAt_state_self _ s)) hl hhd hright⟩

/-- **正面喂真验证器**：`InnerOK`（逐字接口）下，存在被拒候选 ⇒ **补一格空白的起点**也接受。 -/
theorem loop_accepts_of_reject_padded (B : TM Qb (Option Bool)) {m b : ℕ} (h : InnerOK B m b)
    {k₀ : ℕ} {s : List Bool} (hinc : incN k₀ (List.replicate m false) = some s)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s) = homeAt B.reject s)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s)).state ≠ B.accept ∧
                       (B.run i (homeAt B.start s)).state ≠ B.reject) :
    ∃ (K : ℕ) (s' : List Bool) (k : ℕ),
      (loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)
        = homeBlanks (Sum.inr 4) s' k := by
  obtain ⟨K, s', -, hK⟩ := loop_some_reject_accepts B h hinc ht hbody hsafe
  obtain ⟨k, hk⟩ := loop_accept_transfer B (List.replicate m false) hK
  exact ⟨K, s', k, hk⟩

/-! ## 4. 真验证器 `Bpar` 的具体轨迹（`#eval` 数字见 §6） -/

/-- `Bpar` 做内层机、候选 `[false]`：`m = 1` 的第一轮接受，第二轮拒（找到见证）。
14 步 = 4（`Bpar` 读满 1 位）+ 1（交接）+ 4（自增 `0 → 1`）+ 4（`Bpar` 读 `1`）+ 1（交接）。 -/
theorem loopTM_run_m1 :
    (loopTM Bpar).run 14 (homeAt (Sum.inl Bpar.start) [false])
      = homeBlanks (Sum.inr 4) [true] 1 := by
  decide

/-- 前 `14` 步都不在 `loopTM` 的两个停机态（安全半句）。 -/
theorem loopTM_safe_m1 : ∀ i < 14, ¬(loopTM Bpar).halted
    ((loopTM Bpar).run i (homeAt (Sum.inl Bpar.start) [false])) := by
  intro i hi
  interval_cases i <;> decide

/-- `Bpar`、候选 `[false, false]`：`m = 2` 的第一轮接受（偶），第二轮 `[true,false]` 拒。
18 步 = 6 + 1 + 4 + 6 + 1。 -/
theorem loopTM_run_m2 :
    (loopTM Bpar).run 18 (homeAt (Sum.inl Bpar.start) [false, false])
      = homeBlanks (Sum.inr 4) [true, false] 1 := by
  decide

theorem loopTM_safe_m2 : ∀ i < 18, ¬(loopTM Bpar).halted
    ((loopTM Bpar).run i (homeAt (Sum.inl Bpar.start) [false, false])) := by
  intro i hi
  interval_cases i <;> decide

/-! ## 5. 端到端总装：`initWorkTM ▸ loopTM` -/

/-- **总装（形状带空白版）**：`initWorkTM` 前置 `2` 步 → `TM.seq` 交接 `1` 步 →
`loopTM` 跑 `K` 步（终点是 `homeBlanks (inr 4) · k₀`），共 `2 + 1 + K` 步。

与 `initWork_seq_loop` 的差别只有一处：终点接受形状从逐字 `homeAt` 换成 `homeBlanks`
（`initWorkTM_run` 的出口仍是逐字 `homeAt`，所以前半段原样用）。 -/
theorem seq_chain_run (m K k₀ : ℕ) (s : List Bool)
    (hK : (loopTM Bpar).run K (homeAt (Sum.inl Bpar.start) (List.replicate m false))
      = homeBlanks (Sum.inr 4) s k₀)
    (hsafe : ∀ i < K, ¬(loopTM Bpar).halted
      ((loopTM Bpar).run i (homeAt (Sum.inl Bpar.start) (List.replicate m false)))) :
    ((initWorkTM Bpar).seq (loopTM Bpar)).run (2 + 1 + K)
        (((initWorkTM Bpar).seq (loopTM Bpar)).init (List.replicate m false))
      = seqWrap (homeBlanks (Sum.inr 4 : Fin 7 ⊕ Fin 6) s k₀) := by
  have hbl : (initWorkTM Bpar).blank = (loopTM Bpar).blank := by
    rw [initWorkTM_blank, loopTM_blank]
  have hacc : (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).state
      = (initWorkTM Bpar).accept := by
    rw [initWorkTM_accept]
    exact homeAt_state_self _ _
  have hN : ∀ i < K, ((loopTM Bpar).run i ⟨(loopTM Bpar).start,
      (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).left,
      (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).head,
      (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).right⟩).state
        ≠ (loopTM Bpar).accept ∧
      ((loopTM Bpar).run i ⟨(loopTM Bpar).start,
      (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).left,
      (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).head,
      (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).right⟩).state
        ≠ (loopTM Bpar).reject := by
    intro i hi
    have hcfg : (⟨(loopTM Bpar).start,
        (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).left,
        (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).head,
        (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).right⟩ :
          Cfg (Fin 7 ⊕ Fin 6) (Option Bool))
        = homeAt (Sum.inl Bpar.start) (List.replicate m false) := by
        rw [show (loopTM Bpar).start = (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) from rfl]
        exact homeAt_eta _ _
    rw [hcfg]
    have hh := hsafe i hi
    exact ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
  have hmain := TM.seq_run_accept_from' (initWorkTM Bpar) (loopTM Bpar) hbl
    ((initWorkTM Bpar).init (List.replicate m false))
    (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false))
    (initWorkTM_run Bpar _) (initWorkTM_nonhalt Bpar _) hacc K hN
  rw [TM.seq_init]
  rw [show ((initWorkTM Bpar).init (List.replicate m false)).state = (initWorkTM Bpar).start from
    init_state _ _] at hmain
  rw [hmain]
  have hcfg : (⟨(loopTM Bpar).start,
      (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).left,
      (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).head,
      (homeAt (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) (List.replicate m false)).right⟩ :
        Cfg (Fin 7 ⊕ Fin 6) (Option Bool))
      = homeAt (Sum.inl Bpar.start) (List.replicate m false) := by
        rw [show (loopTM Bpar).start = (Sum.inl Bpar.start : Fin 7 ⊕ Fin 6) from rfl]
        exact homeAt_eta _ _
  rw [hcfg, hK]
  rfl

/-- 总装实例 `m = 1`：17 步 = 2（前置）+ 1（交接）+ 14（循环）。 -/
theorem e2e_m1 :
    ((initWorkTM Bpar).seq (loopTM Bpar)).run 17
        (((initWorkTM Bpar).seq (loopTM Bpar)).init [false])
      = seqWrap (homeBlanks (Sum.inr 4 : Fin 7 ⊕ Fin 6) [true] 1) :=
  seq_chain_run 1 14 1 [true] loopTM_run_m1 loopTM_safe_m1

/-- 总装实例 `m = 2`：21 步 = 2 + 1 + 18。 -/
theorem e2e_m2 :
    ((initWorkTM Bpar).seq (loopTM Bpar)).run 21
        (((initWorkTM Bpar).seq (loopTM Bpar)).init [false, false])
      = seqWrap (homeBlanks (Sum.inr 4 : Fin 7 ⊕ Fin 6) [true, false] 1) :=
  seq_chain_run 2 18 1 [true, false] loopTM_run_m2 loopTM_safe_m2

/-- **总装安全半句（`m = 1`）**：17 步之前既不到接受态也不到拒绝态
（复合机的两个停机态是 `inr (inr 4)` / `inr (inr 2)`）。 -/
theorem e2e_safe_m1 : ∀ i < 17,
    (((initWorkTM Bpar).seq (loopTM Bpar)).run i
        (((initWorkTM Bpar).seq (loopTM Bpar)).init [false])).state
      ≠ ((initWorkTM Bpar).seq (loopTM Bpar)).accept ∧
    (((initWorkTM Bpar).seq (loopTM Bpar)).run i
        (((initWorkTM Bpar).seq (loopTM Bpar)).init [false])).state
      ≠ ((initWorkTM Bpar).seq (loopTM Bpar)).reject := by
  intro i hi
  interval_cases i <;> decide

/-- 总装安全半句（`m = 2`）。 -/
theorem e2e_safe_m2 : ∀ i < 21,
    (((initWorkTM Bpar).seq (loopTM Bpar)).run i
        (((initWorkTM Bpar).seq (loopTM Bpar)).init [false, false])).state
      ≠ ((initWorkTM Bpar).seq (loopTM Bpar)).accept ∧
    (((initWorkTM Bpar).seq (loopTM Bpar)).run i
        (((initWorkTM Bpar).seq (loopTM Bpar)).init [false, false])).state
      ≠ ((initWorkTM Bpar).seq (loopTM Bpar)).reject := by
  intro i hi
  interval_cases i <;> decide

/-! ## 6. `#eval` 实测 -/

/-- 显示格局（给 `#eval` 用）。 -/
def showCfg {Q : Type} [ToString Q] (c : Cfg Q (Option Bool)) : String :=
  s!"{c.state} | {c.left} ⟨{c.head}⟩ {c.right}"

section Eval

/-! ### 实测记录（2026-11-26 本机，`lean-toolchain` 见仓库根）

**（1）单步/整段保持等价**：`Bpar`、`m = 1`，从「在家」与「在家 + 一格空白」各跑 10 步：
两条轨迹都打出 `(inl 1) | [(some true), none] ⟨none⟩ []`；`state` 相等 → `true`；
`stripNone` 后右文相等 → `true`。

**（2）商空间判定**：`m = 2` 第 18 步形状 `(inr 4) | [none] ⟨(some true)⟩ [(some false), none]`；
`state == inr 4` → `true`；`== homeBlanks (inr 4) [true,false] 1` → `true`；
`== homeAt (inr 4) [true,false]` → **`false`**（这就是乙路线要修的那一格）。

**（3）端到端**：`m = 1` 第 17 步 `(inr (inr 4)) | [none] ⟨(some true)⟩ [none]`，
第 16 步 state = `Sum.inr (Sum.inl 6)`（`Bpar` 拒绝态、还没交接）；
`m = 2` 第 21 步 `(inr (inr 4)) | [none] ⟨(some true)⟩ [(some false), none]`，
第 20 步 state = `Sum.inr (Sum.inl 6)`。步数账：`2 + 1 + 14 = 17` / `2 + 1 + 18 = 21`。

**公理**（`#print axioms`）：`tailEq_halt_iff` 零公理；其余只带 `propext`
（`loop_accepts_of_reject_padded`、`seq_chain_run` 额外带 `Classical.choice` / `Quot.sound`，
都在 gate 白名单内）。没有 `sorryAx`。 -/

-- (1) 单步/整段保持等价：`Bpar` 从「在家」与「在家 + 一格空白」各跑 10 步
#eval showCfg ((loopTM Bpar).run 10 (homeAt (Sum.inl Bpar.start) [false]))
#eval showCfg ((loopTM Bpar).run 10 (homeBlanks (Sum.inl Bpar.start) [false] 1))
#eval ((loopTM Bpar).run 10 (homeAt (Sum.inl Bpar.start) [false])).state
    == ((loopTM Bpar).run 10 (homeBlanks (Sum.inl Bpar.start) [false] 1)).state
#eval (stripNone ((loopTM Bpar).run 10 (homeAt (Sum.inl Bpar.start) [false])).right)
    == (stripNone ((loopTM Bpar).run 10 (homeBlanks (Sum.inl Bpar.start) [false] 1)).right)

-- (2) 商空间判定：`m = 2` 在第 18 步的形状 / 是否等于 `homeBlanks`
#eval showCfg ((loopTM Bpar).run 18 (homeAt (Sum.inl Bpar.start) [false, false]))
#eval ((loopTM Bpar).run 18 (homeAt (Sum.inl Bpar.start) [false, false])).state
    == (Sum.inr 4 : Fin 7 ⊕ Fin 6)
#eval ((loopTM Bpar).run 18 (homeAt (Sum.inl Bpar.start) [false, false])
    == homeBlanks (Sum.inr 4) [true, false] 1)
#eval ((loopTM Bpar).run 18 (homeAt (Sum.inl Bpar.start) [false, false])
    == homeAt (Sum.inr 4) [true, false])

-- (3) 端到端：17 步 / 21 步的形状与步数账
#eval showCfg (((initWorkTM Bpar).seq (loopTM Bpar)).run 17
    (((initWorkTM Bpar).seq (loopTM Bpar)).init [false]))
#eval showCfg (((initWorkTM Bpar).seq (loopTM Bpar)).run 21
    (((initWorkTM Bpar).seq (loopTM Bpar)).init [false, false]))
#eval (((initWorkTM Bpar).seq (loopTM Bpar)).run 16
    (((initWorkTM Bpar).seq (loopTM Bpar)).init [false])).state
#eval (((initWorkTM Bpar).seq (loopTM Bpar)).run 20
    (((initWorkTM Bpar).seq (loopTM Bpar)).init [false, false])).state

end Eval

/-! ## 7. 公理审计 -/

#print axioms tailEq_step
#print axioms tailEq_run
#print axioms tailEq_halt_iff
#print axioms exists_homeBlanks_of_tailEq
#print axioms stop_shape_iff
#print axioms loop_accept_transfer
#print axioms loop_reject_transfer
#print axioms loop_accepts_of_reject_padded
#print axioms loopTM_run_m1
#print axioms loopTM_safe_m1
#print axioms loopTM_run_m2
#print axioms loopTM_safe_m2
#print axioms seq_chain_run
#print axioms e2e_m1
#print axioms e2e_m2
#print axioms e2e_safe_m1
#print axioms e2e_safe_m2

end EnumQuot
end PvsNP
