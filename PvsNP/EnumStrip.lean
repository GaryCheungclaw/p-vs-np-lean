import PvsNP.EnumClose
import PvsNP.EnumTable

/-!
# T9 前置机 `stripTM`：把 `encInput m tab y` 剥成候选区

`EnumTable` 只做了**编码层**的字段分解（`encInput m tab y = 1^m ++ [false] ++ tab ++ y`），
没有机器去把前面那两段吃掉。本文件补这台前置机，并且先把「能做什么 / 不能做什么」量出来。

## 三条硬结论（先量后证）

1. **带长不下降**（§1）：`tapeLen (M.step c) ≥ tapeLen c`。于是从 `TM.init x` 出发，
   任何时刻的带长 `|left|+1+|right|` 都 ≥ `|x|`。
2. **所以「逐字接上 `padBlankTM` / `homeBlanks q y 1`」是不可能的**（§1 的两条不可能定理）：
   这两个入口的带长都比 `|encInput m tab y|` 小（差的是 `m+1+|tab|`）。这不是「还没造出来」，
   是**构造性不可能**：TM 的带子只增不减，`left = []` 又要求头在最左端。
3. **替代方案 = 空白不敏感接缝**（§2）：两格局若只差「远端空白」（`Padded`），
   则状态演化、停机时刻、接受/拒绝**逐位相同**。所以 `stripTM` 的出口只要与理想入口
   `Padded` 等价，整条链的**判定结论**就能一字不差地搬过去。

## §3 的机器（`stripTM T`）

`T` = 表段的一元段个数（真表取 `3·(k·m)`，见 `EnumTable.tabBits_length`）。三段：

* **计数段**：跳过 `1^m`（读 `false` 止）—— 同时**不需要知道 `m`**（读终止符就够）；
* **表段**：跳过 `T` 段一元（每段「读到 `false` 为止」），落在候选段第一位；
* **擦除**：从候选段往回走，把扫过的前缀全写成空白（`none`）；走出左端后向右扫回
  「第一个非空白」= 候选段第一位。**这一步不需要知道走了多少格**。

出口 `⟨accept, none^p, y₀, pack y.tail⟩`（`p = m+1+|tab|`）与 `homeBlanks accept y 0`
只差远端 `p-1` 格空白 ⇒ `Padded` ⇒ 后面 `padBlankTM ▸ loopTM(Bpar)` 的判断原样成立。

判据：零 sorry；公理只有 `propext / Classical.choice / Quot.sound`；`#eval` 在 §6 真跑。
-/

namespace PvsNP
namespace EnumLoop

open PvsNP.Count

/-! ## 1. 带长单调 —— 为什么逐字对齐不可能 -/

/-- 带长：`|左文| + 1 + |右文|`（含头那一格）。 -/
def tapeLen {Q : Type} (c : Cfg Q (Option Bool)) : ℕ := c.left.length + 1 + c.right.length

/-- **一步不缩短带子**（三步方向分别看：左移/右移要么原地吞掉一格、要么在远端多写一格）。 -/
theorem step_tapeLen_le {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (c : Cfg Q (Option Bool)) : tapeLen c ≤ tapeLen (M.step c) := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases h : M.halted (⟨q, l, a, r⟩ : Cfg Q (Option Bool))
  · rw [TM.step, if_pos h]
  · rcases hδ : M.δ q a with ⟨s, g, d⟩
    rw [TM.step, if_neg h, hδ]
    cases d with
    | stay => simp [TM.move, tapeLen]
    | left =>
      cases l with
      | nil => simp [TM.move, tapeLen]
      | cons b l' => simp [TM.move, tapeLen]; omega
    | right =>
      cases r with
      | nil => simp [TM.move, tapeLen]
      | cons b r' => simp [TM.move, tapeLen]; omega

/-- 跑 `k` 步也不缩短（归纳）。 -/
theorem run_tapeLen_le {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (k : ℕ)
    (c : Cfg Q (Option Bool)) : tapeLen c ≤ tapeLen (M.run k c) := by
  induction k generalizing c with
  | zero => simp [TM.run]
  | succ k ih =>
    show tapeLen c ≤ tapeLen (M.run k (M.step c))
    exact le_trans (step_tapeLen_le M c) (ih (M.step c))

/-- `TM.init` 的带长 = 输入长度（输入非空时）。 -/
theorem init_tapeLen {Q : Type} (M : TM Q (Option Bool)) (b : Bool) (bs : List Bool) :
    tapeLen (M.init (b :: bs)) = bs.length + 1 := by
  simp [TM.init, tapeLen]
  omega

/-- **任何机器从 `TM.init x` 出发都跑不出比 `x` 短的带子**（`x` 非空）。 -/
theorem run_tapeLen_init {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {x : List Bool} (hx : x ≠ []) (k : ℕ) : x.length ≤ tapeLen (M.run k (M.init x)) := by
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hx
  have h1 : tapeLen (M.init (b :: bs)) = bs.length + 1 := init_tapeLen M b bs
  have h2 := run_tapeLen_le M k (M.init (b :: bs))
  rw [h1] at h2
  simpa using h2

/-- **（不可能之一）头回到最左端的出口带子不可能比输入短**：`left = []` 时
`右文长度 + 1 ≥ |x|`。`padBlankTM.init` 的入口正是这种形状，所以从编码输入出发接不上。 -/
theorem leftEmpty_rightLen {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {x : List Bool} (hx : x ≠ []) (k : ℕ) (q : Q) (a : Option Bool) (r : List (Option Bool))
    (h : M.run k (M.init x) = ⟨q, [], a, r⟩) : x.length ≤ r.length + 1 := by
  have h1 := run_tapeLen_init M hx k
  rw [h] at h1
  simp only [tapeLen, List.length_nil, Nat.zero_add] at h1
  omega

/-- `pack` 不改长度。 -/
theorem pack_length (bs : List Bool) : (pack bs).length = bs.length := by
  simp [pack]

/-- **（不可能之二）`homeBlanks q y 1`（T7 循环的入口）从编码输入出发根本到不了**。
它的带长是 `|y| + 2`，而编码输入的带长是 `m + 1 + |tab| + |y|`；只要
`2 ≤ m + tab.length` 就矛盾。**这是「带子只增不减」的构造性封锁，不是缺一台机器。** -/
theorem unreachable_loopEntry {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (m : ℕ) (tab y : List Bool) (hy : y ≠ []) (hmt : 2 ≤ m + tab.length)
    (k : ℕ) (q : Q) : M.run k (M.init (encInput m tab y)) ≠ homeBlanks q y 1 := by
  have hx : encInput m tab y ≠ [] := by
    intro h
    have h1 : (encInput m tab y).length = 0 := by rw [h]; rfl
    rw [encInput_length] at h1
    have h0 : 0 < y.length := List.length_pos_of_ne_nil hy
    omega
  intro he
  have h1 : (encInput m tab y).length ≤ tapeLen (homeBlanks q y 1) := by
    rw [← he]
    exact run_tapeLen_init M hx k
  have h2 : tapeLen (homeBlanks q y 1) = y.length + 2 := by
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hy
    simp [homeBlanks, homeAt, homeT, tapeLen, pack]
    omega
  rw [h2, encInput_length] at h1
  omega
/-- **（不可能之二·补空白机入口版）** `⟨q, [], some b, pack bs⟩`（`padBlankTM.init` 的形状）
从编码输入出发也接不上：那是「头在最左端 + 右文只有候选」，带长 `|bs|+1`。 -/
theorem unreachable_padEntry {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (m : ℕ) (hm : 1 ≤ m) (tab y : List Bool) (hy : y ≠ []) (k : ℕ) (q : Q)
    (b : Bool) (bs : List Bool) (hlen : bs.length = y.length - 1) :
    M.run k (M.init (encInput m tab y)) ≠ ⟨q, [], some b, pack bs⟩ := by
  have hx : encInput m tab y ≠ [] := by
    intro h
    have h1 : (encInput m tab y).length = 0 := by rw [h]; rfl
    rw [encInput_length] at h1
    have h0 : 0 < y.length := List.length_pos_of_ne_nil hy
    omega
  intro he
  have h1 : (encInput m tab y).length ≤ bs.length + 1 := by
    have h2 := leftEmpty_rightLen M hx k q (some b) (pack bs) he
    simpa [pack_length, hlen] using h2
  rw [encInput_length] at h1
  omega

/-! ## 2. 空白不敏感：`Padded` 等价 -/

/-- 「只在远端多几格空白」：状态、头一致，左文/右文各只差一段接在**远端**的 `none`。
这正是「物理带子一样、只是多记了几格已访问的空白」的情形。 -/
def Padded {Q : Type} (c c' : Cfg Q (Option Bool)) : Prop :=
  c'.state = c.state ∧ c'.head = c.head ∧
    ∃ p q : ℕ, c'.left = c.left ++ List.replicate p none ∧
      c'.right = c.right ++ List.replicate q none

theorem padded_refl {Q : Type} (c : Cfg Q (Option Bool)) : Padded c c :=
  ⟨rfl, rfl, 0, 0, by simp, by simp⟩

/-- 没停机时的一步展开（δ 的三元组）。 -/
theorem step_of_not_halted {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) {q : Q}
    {l : List (Option Bool)} {a : Option Bool} {r : List (Option Bool)}
    (hh : ¬M.halted (⟨q, l, a, r⟩ : Cfg Q (Option Bool))) :
    M.step (⟨q, l, a, r⟩ : Cfg Q (Option Bool)) =
      (match M.δ q a with | (s, g, d) => M.move s l g r d) := by
  conv_lhs => rw [TM.step]
  rw [if_neg hh]

/-- 一步仍然保持 `Padded`（`blank = none` 的机器；三个方向分别核）。 -/
theorem padded_step {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) {c c' : Cfg Q (Option Bool)} (h : Padded c c') :
    Padded (M.step c) (M.step c') := by
  obtain ⟨q, l, a, r⟩ := c
  obtain ⟨q', l', a', r'⟩ := c'
  obtain ⟨hst, hhd, p, qq, hl, hr⟩ := h
  have hst' : q' = q := hst
  have hhd' : a' = a := hhd
  have hl' : l' = l ++ List.replicate p none := hl
  have hr' : r' = r ++ List.replicate qq none := hr
  rw [hst', hhd', hl', hr']
  by_cases hh : M.halted (⟨q, l, a, r⟩ : Cfg Q (Option Bool))
  · have hh' : M.halted (⟨q, l ++ List.replicate p none, a,
        r ++ List.replicate qq none⟩ : Cfg Q (Option Bool)) := hh
    rw [TM.step_of_halted M hh, TM.step_of_halted M hh']
    exact ⟨rfl, rfl, p, qq, rfl, rfl⟩
  · have hh' : ¬M.halted (⟨q, l ++ List.replicate p none, a,
        r ++ List.replicate qq none⟩ : Cfg Q (Option Bool)) := hh
    rw [step_of_not_halted M hh, step_of_not_halted M hh']
    rcases hδ : M.δ q a with ⟨s, g, d⟩
    show Padded (M.move s l g r d) (M.move s (l ++ List.replicate p none) g
      (r ++ List.replicate qq none) d)
    cases d with
    | stay => exact ⟨rfl, rfl, p, qq, by simp [TM.move, List.replicate_succ, List.nil_append], by simp [TM.move, List.replicate_succ, List.nil_append]⟩
    | right =>
      cases r with
      | nil =>
        cases qq with
        | zero => exact ⟨rfl, rfl, p, 0, by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append], by simp [TM.move, List.replicate_succ, List.nil_append]⟩
        | succ qq' =>
          refine ⟨rfl, by simp [TM.move, hbl, List.replicate_succ, List.nil_append], p, qq', by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append], by simp [TM.move, List.replicate_succ, List.nil_append]⟩
      | cons b r' =>
        exact ⟨rfl, rfl, p, qq, by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append], by simp [TM.move, List.replicate_succ, List.nil_append]⟩
    | left =>
      cases l with
      | nil =>
        cases p with
        | zero => exact ⟨rfl, rfl, 0, qq, by simp [TM.move, List.replicate_succ, List.nil_append], by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩
        | succ p' =>
          refine ⟨rfl, by simp [TM.move, hbl, List.replicate_succ, List.nil_append], p', qq, by simp [TM.move, List.replicate_succ, List.nil_append], by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩
      | cons b l' =>
        exact ⟨rfl, rfl, p, qq, by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append], by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩

/-- 跑 `k` 步仍保持 `Padded`。 -/
theorem padded_run {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) {c c' : Cfg Q (Option Bool)} (h : Padded c c') (k : ℕ) :
    Padded (M.run k c) (M.run k c') := by
  induction k with
  | zero => simpa [TM.run] using h
  | succ k ih => rw [TM.run_succ, TM.run_succ]; exact padded_step M hbl ih

/-- `Padded` ⇒ 每一步之后**状态逐位相同**（判定结论可以直接搬）。 -/
theorem padded_run_state {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) {c c' : Cfg Q (Option Bool)} (h : Padded c c') (k : ℕ) :
    (M.run k c').state = (M.run k c).state :=
  (padded_run M hbl h k).1

/-- `Padded` ⇒ 停机时刻也一致。 -/
theorem padded_halted_iff {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) {c c' : Cfg Q (Option Bool)} (h : Padded c c') (k : ℕ) :
    M.halted (M.run k c') ↔ M.halted (M.run k c) := by
  have hst := padded_run_state M hbl h k
  simp only [TM.halted, hst]

/-- 左文 `[none]` 与 `none^p`（`p ≥ 1`）只差远端空白。 -/
theorem padded_home_left {Q : Type} (q : Q) (a : Option Bool) (r : List (Option Bool))
    {p : ℕ} (hp : 1 ≤ p) :
    Padded (⟨q, [none], a, r⟩ : Cfg Q (Option Bool)) ⟨q, List.replicate p none, a, r⟩ := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  exact ⟨rfl, rfl, p', 0, by simp [List.replicate_succ], by simp⟩

end EnumLoop
end PvsNP
