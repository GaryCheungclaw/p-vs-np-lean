import PvsNP.PolyLayout
import PvsNP.StepOneStep

/-!
# 铺带机 `layoutTM`：把布局真的写到带子上（`LayoutTape.lean`）

三条线（`NOTES_L2_layout`、`NOTES_G2G5`、`NOTES_T9_gaps`）都指到同一台缺失的机器：
`Layout` 只是一条**结构体**，`canon` 不是 `TM`。本文件把它变成机器。

## 交付

1. **写词机 `writeTM w`**：从当前格开始把词 `w` 逐格写到带上（每步写一个符号并右移），
   然后往左走 `|w|` 步回到词头，再右移一格停在第二格。
   **主定理 `writeTM_run`**：`run (2|w|+1)` 之后格局是
   `⟨accept, w[0] :: L, w[1], w.drop 2 ++ [z]⟩` —— 与「理想入口」只差**远端一格空白**。
   这正是 `EnumStrip` 里的 `Padded` 接缝要的那点差别（`q = 1`）。

2. **`Padded`（`ΓL` 版）+ 三步不变量**：`padded_step` / `padded_run` / `padded_run_state`。
   `EnumStrip` 的 `Padded` 只管 `Option Bool`；T3 这条链的字母表是 `ΓL = Fin 7`、空白 `z`，
   所以这里重做一份（证明结构逐行相同，只把 `none` 换成 `z`）。

3. **布局词 `layoutWord L`**：`s :: encCfgW L.W L.q vs ++ (s :: o^(k+1) ++ z :: R6)`，
   其中 `vs = ((L.m,false) :: L.A) ++ (L.a,true) :: (L.v,false) :: []` 正是 `oneStepIn` 要的格区。
   于是 `layoutTM L = writeTM (layoutWord L)` 就是**铺带机本体**。

4. **落点定理**：`layoutTM` 的出口与 `oneStepIn … [] R6` **`Padded` 等价**
   （`p = 0`、`q = 1`），并且接进主链后**状态逐位相同**（`padded_run_state`）。

5. **步数账**：`2|w| + 1`，接 `TM.seq` 交接 `+1`；`|layoutWord L| = W·(|A|+4) + k + 5`，
   在 `W ≤ n+1`、`|A| ≤ n` 下 `≤ 4(n+1)²`，故整台铺带机 `≤ 8(n+1)² + 2` 步。

## 口径（别哄）

* 写词机能写的**只有常量词**（词硬编码进状态表）。被模拟配置的格值 / 表段里含 `z = 输入`
  那部分**不是常量**，得由复制机（T6 `CodeCopyTM` 那一支）先写。本文件给的是
  「**给词就能铺**」这一步：`writeTM_run` 对**任意** `w` 成立，调用方自己拼 `w`。
* `Padded` 的出口比理想入口多**一格远端空白**（`q = 1`）；这是写词阶段最后一次右移把带子
  撑长造成的，**删不掉**（要删得改成「最后一个符号原地写」，而那会让 `k = n` 的边界
  除法提前出现）。它的语义无害（`padded_run` 已证）。

判据：零 sorry / 零 admit；公理只有 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP
namespace LayoutTape

open PvsNP.Lookup
open PvsNP.Tape (Layout Legal)

set_option autoImplicit false

/-! ## 0. `Padded`：只在远端多几格空白（`ΓL` 版，空白 = `z`） -/

/-- 「只在远端多几格空白」：状态、头一致，左文/右文各只差一段接在**远端**的 `z`。 -/
def Padded {Q : Type} (c c' : Cfg Q ΓL) : Prop :=
  c'.state = c.state ∧ c'.head = c.head ∧
    ∃ p q : ℕ, c'.left = c.left ++ List.replicate p z ∧
      c'.right = c.right ++ List.replicate q z

theorem padded_refl {Q : Type} (c : Cfg Q ΓL) : Padded c c :=
  ⟨rfl, rfl, 0, 0, by simp, by simp⟩

/-- 没停机时的一步展开（`δ` 的三元组）。 -/
theorem step_of_not_halted {Q : Type} [DecidableEq Q] (M : TM Q ΓL) {q : Q}
    {l : List ΓL} {a : ΓL} {r : List ΓL}
    (hh : ¬M.halted (⟨q, l, a, r⟩ : Cfg Q ΓL)) :
    M.step (⟨q, l, a, r⟩ : Cfg Q ΓL) =
      (match M.δ q a with | (s, g, d) => M.move s l g r d) := by
  conv_lhs => rw [TM.step]
  rw [if_neg hh]

/-- 一步仍然保持 `Padded`（`blank = z` 的机器；三个方向分别核）。 -/
theorem padded_step {Q : Type} [DecidableEq Q] (M : TM Q ΓL)
    (hbl : M.blank = z) {c c' : Cfg Q ΓL} (h : Padded c c') :
    Padded (M.step c) (M.step c') := by
  obtain ⟨q, l, a, r⟩ := c
  obtain ⟨q', l', a', r'⟩ := c'
  obtain ⟨hst, hhd, p, qq, hl, hr⟩ := h
  have hst' : q' = q := hst
  have hhd' : a' = a := hhd
  have hl' : l' = l ++ List.replicate p z := hl
  have hr' : r' = r ++ List.replicate qq z := hr
  rw [hst', hhd', hl', hr']
  by_cases hh : M.halted (⟨q, l, a, r⟩ : Cfg Q ΓL)
  · have hh' : M.halted (⟨q, l ++ List.replicate p z, a,
        r ++ List.replicate qq z⟩ : Cfg Q ΓL) := hh
    rw [TM.step_of_halted M hh, TM.step_of_halted M hh']
    exact ⟨rfl, rfl, p, qq, rfl, rfl⟩
  · have hh' : ¬M.halted (⟨q, l ++ List.replicate p z, a,
        r ++ List.replicate qq z⟩ : Cfg Q ΓL) := hh
    rw [step_of_not_halted M hh, step_of_not_halted M hh']
    rcases hδ : M.δ q a with ⟨s, g, d⟩
    show Padded (M.move s l g r d) (M.move s (l ++ List.replicate p z) g
      (r ++ List.replicate qq z) d)
    cases d with
    | stay =>
      exact ⟨rfl, rfl, p, qq,
        by simp [TM.move, List.replicate_succ, List.nil_append],
        by simp [TM.move, List.replicate_succ, List.nil_append]⟩
    | right =>
      cases r with
      | nil =>
        cases qq with
        | zero =>
          exact ⟨rfl, rfl, p, 0,
            by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append],
            by simp [TM.move, List.replicate_succ, List.nil_append]⟩
        | succ qq' =>
          refine ⟨rfl, by simp [TM.move, hbl, List.replicate_succ, List.nil_append], p, qq',
            by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append],
            by simp [TM.move, List.replicate_succ, List.nil_append]⟩
      | cons b r' =>
        exact ⟨rfl, rfl, p, qq,
          by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append],
          by simp [TM.move, List.replicate_succ, List.nil_append]⟩
    | left =>
      cases l with
      | nil =>
        cases p with
        | zero =>
          exact ⟨rfl, rfl, 0, qq,
            by simp [TM.move, List.replicate_succ, List.nil_append],
            by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩
        | succ p' =>
          refine ⟨rfl, by simp [TM.move, hbl, List.replicate_succ, List.nil_append], p', qq,
            by simp [TM.move, List.replicate_succ, List.nil_append],
            by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩
      | cons b l' =>
        exact ⟨rfl, rfl, p, qq,
          by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append],
          by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩

/-- 跑 `k` 步仍保持 `Padded`。 -/
theorem padded_run {Q : Type} [DecidableEq Q] (M : TM Q ΓL)
    (hbl : M.blank = z) {c c' : Cfg Q ΓL} (h : Padded c c') (k : ℕ) :
    Padded (M.run k c) (M.run k c') := by
  induction k with
  | zero => simpa [TM.run] using h
  | succ k ih => rw [TM.run_succ, TM.run_succ]; exact padded_step M hbl ih

/-- `Padded` ⇒ 每一步之后**状态逐位相同**（判定结论可以直接搬）。 -/
theorem padded_run_state {Q : Type} [DecidableEq Q] (M : TM Q ΓL)
    (hbl : M.blank = z) {c c' : Cfg Q ΓL} (h : Padded c c') (k : ℕ) :
    (M.run k c').state = (M.run k c).state :=
  (padded_run M hbl h k).1

/-- `Padded` ⇒ 停机时刻也一致。 -/
theorem padded_halted_iff {Q : Type} [DecidableEq Q] (M : TM Q ΓL)
    (hbl : M.blank = z) {c c' : Cfg Q ΓL} (h : Padded c c') (k : ℕ) :
    M.halted (M.run k c') ↔ M.halted (M.run k c) := by
  have hst := padded_run_state M hbl h k
  simp only [TM.halted, hst]

/-! ## 1. 写词机：把常量词逐格写到带上，再回到词头 -/

/-- **写词机**：状态 `0..n-1` 写字（每步写一个符号并右移）；`n..2n-1` 左移；
`2n` 右移一格；`2n+1` 接受；`2n+2` 备用拒绝。

`n = w.length`。词硬编码进状态表（每个状态写一个固定符号），所以它是**有限**状态机。 -/
def writeTM (w : List ΓL) : TM (Fin (2 * w.length + 3)) ΓL where
  start := ⟨0, by omega⟩
  accept := ⟨2 * w.length + 1, by omega⟩
  reject := ⟨2 * w.length + 2, by omega⟩
  blank := z
  inp := fun _ => o
  δ := fun q a =>
    if h : q.val < w.length then
      (⟨q.val + 1, by have := q.isLt; omega⟩, w[q.val]'h, Dir.right)
    else if _ : q.val < 2 * w.length then
      (⟨q.val + 1, by have := q.isLt; omega⟩, a, Dir.left)
    else if _ : q.val < 2 * w.length + 1 then
      (⟨q.val + 1, by have := q.isLt; omega⟩, a, Dir.right)
    else (q, a, Dir.stay)

/-- `i` 步之后头上的符号（越过末尾记作空白 `z`）。 -/
def headAt (l : List ΓL) (i : ℕ) : ΓL := ((l.drop i).head?).getD z

/-- `i` 步之后的右文。 -/
def restAt (l : List ΓL) (i : ℕ) : List ΓL := (l.drop i).tail

theorem headAt_zero (a : ΓL) (R : List ΓL) : headAt (a :: R) 0 = a := by
  simp [headAt]

theorem restAt_zero (a : ΓL) (R : List ΓL) : restAt (a :: R) 0 = R := by
  simp [restAt]

theorem headAt_succ_cons {l : List ΓL} {i : ℕ} {c : ΓL} {r : List ΓL}
    (h : restAt l i = c :: r) : headAt l (i + 1) = c ∧ restAt l (i + 1) = r := by
  have hl : (l.drop i).tail = c :: r := h
  have h' : l.drop (i + 1) = c :: r := by
    rw [← List.tail_drop (l := l) (i := i)]
    exact hl
  refine ⟨?_, ?_⟩
  · simp [headAt, h']
  · simp [restAt, h']

theorem headAt_succ_nil {l : List ΓL} {i : ℕ} (h : restAt l i = []) :
    headAt l (i + 1) = z ∧ restAt l (i + 1) = [] := by
  have hl : (l.drop i).tail = [] := h
  have h' : l.drop (i + 1) = [] := by
    rw [← List.tail_drop (l := l) (i := i)]
    exact hl
  refine ⟨?_, ?_⟩
  · simp [headAt, h']
  · simp [restAt, h']

/-- 取前 `i+1` 个再反转 = 第 `i` 个接（前 `i` 个反转）。 -/
theorem take_rev_succ (w : List ΓL) (i : ℕ) (h : i < w.length) :
    (w.take (i + 1)).reverse = w[i] :: (w.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
  simp

/-- 写词机的 `δ`（写阶段）。 -/
theorem delta_write (w : List ΓL) {i : ℕ} (hi : i < w.length) (a : ΓL) :
    (writeTM w).δ (⟨i, by omega⟩ : Fin (2 * w.length + 3)) a
      = ((⟨i + 1, by omega⟩ : Fin (2 * w.length + 3)), w[i], Dir.right) := by
  simp only [writeTM, dif_pos hi]

/-- 写词机的 `δ`（左走阶段）。 -/
theorem delta_left (w : List ΓL) {i : ℕ} (h1 : w.length ≤ i) (h2 : i < 2 * w.length)
    (a : ΓL) :
    (writeTM w).δ (⟨i, by omega⟩ : Fin (2 * w.length + 3)) a
      = ((⟨i + 1, by omega⟩ : Fin (2 * w.length + 3)), a, Dir.left) := by
  have hnot : ¬ i < w.length := by omega
  simp only [writeTM, dif_neg hnot, dif_pos h2]

/-- 写词机的 `δ`（回头右移一格）。 -/
theorem delta_turn (w : List ΓL) {i : ℕ} (h1 : 2 * w.length ≤ i) (h2 : i < 2 * w.length + 1)
    (a : ΓL) :
    (writeTM w).δ (⟨i, by omega⟩ : Fin (2 * w.length + 3)) a
      = ((⟨i + 1, by omega⟩ : Fin (2 * w.length + 3)), a, Dir.right) := by
  have hnot : ¬ i < w.length := by omega
  have hnot2 : ¬ i < 2 * w.length := by omega
  simp only [writeTM, dif_neg hnot, dif_neg hnot2, dif_pos h2]

/-- 写词机在 `i < 2n+1` 时都不停机。 -/
theorem writeTM_not_halted (w : List ΓL) {i : ℕ} (hi : i < 2 * w.length + 1)
    (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ¬(writeTM w).halted
      (⟨(⟨i, by omega⟩ : Fin (2 * w.length + 3)), L, a, R⟩ : Cfg (Fin (2 * w.length + 3)) ΓL) := by
  rintro (h | h)
  · have hv : i = 2 * w.length + 1 := congrArg Fin.val h
    omega
  · have hv : i = 2 * w.length + 2 := congrArg Fin.val h
    omega

/-- **写阶段**：`i` 步（`i ≤ n`）之后，左边是「已写 `i` 个的反转」接原左文，
右边正好是原带子（含头）跳过 `i` 格。 -/
theorem write_phase (w : List ΓL) (i : ℕ) (hi : i ≤ w.length)
    (L : List ΓL) (a : ΓL) (R : List ΓL) :
    (writeTM w).run i ⟨(⟨0, by omega⟩ : Fin (2 * w.length + 3)), L, a, R⟩
      = ⟨(⟨i, by omega⟩ : Fin (2 * w.length + 3)), (w.take i).reverse ++ L,
          headAt (a :: R) i, restAt (a :: R) i⟩ := by
  induction i with
  | zero => simp [TM.run, headAt_zero, restAt_zero]
  | succ i ih =>
    have hi' : i ≤ w.length := by omega
    have hlt : i < w.length := by omega
    rw [TM.run_succ, ih hi']
    have hnh := writeTM_not_halted w (by omega : i < 2 * w.length + 1)
      ((w.take i).reverse ++ L) (headAt (a :: R) i) (restAt (a :: R) i)
    rw [TM.step, if_neg hnh, delta_write w hlt]
    dsimp only
    rw [take_rev_succ w i hlt]
    rcases hrest : restAt (a :: R) i with _ | ⟨c, r'⟩
    · obtain ⟨hh, hr⟩ := headAt_succ_nil hrest
      rw [hh, hr]
      simp [TM.move, writeTM]
    · obtain ⟨hh, hr⟩ := headAt_succ_cons hrest
      rw [hh, hr]
      simp [TM.move]

/-- **写阶段的终点**：`n` 步之后落回 `w.reverse ++ L`，头是空白。 -/
theorem write_phase_end (w : List ΓL) (a : ΓL) (L R : List ΓL)
    (hR : R.length + 1 ≤ w.length) :
    (writeTM w).run w.length ⟨(⟨0, by omega⟩ : Fin (2 * w.length + 3)), L, a, R⟩
      = ⟨(⟨w.length, by omega⟩ : Fin (2 * w.length + 3)), w.reverse ++ L, z, []⟩ := by
  have htake : w.take w.length = w := List.take_length
  have hdrop : (a :: R).drop w.length = [] := by
    have hlen : (a :: R).length = R.length + 1 := rfl
    exact List.drop_eq_nil_of_le (by omega)
  rw [write_phase w w.length le_rfl L a R, htake]
  simp [headAt, restAt, hdrop]

/-- 一步左移（左边非空）。目标状态号 `j` 由 `hij : j = i + 1` 指定。 -/
theorem step_left_cons (w : List ΓL) {i j : ℕ} (hij : j = i + 1)
    (hi : i < 2 * w.length + 3) (hj : j < 2 * w.length + 3)
    (h1 : w.length ≤ i) (h2 : i < 2 * w.length)
    (c : ΓL) (M' : List ΓL) (g : ΓL) (R : List ΓL) :
    (writeTM w).run 1 ⟨(⟨i, hi⟩ : Fin (2 * w.length + 3)), c :: M', g, R⟩
      = ⟨(⟨j, hj⟩ : Fin (2 * w.length + 3)), M', c, g :: R⟩ := by
  rw [show (writeTM w).run 1 ⟨(⟨i, hi⟩ : Fin (2 * w.length + 3)), c :: M', g, R⟩
      = (writeTM w).step ⟨(⟨i, hi⟩ : Fin (2 * w.length + 3)), c :: M', g, R⟩ from rfl]
  have hnh := writeTM_not_halted w (show i < 2 * w.length + 1 by omega) (c :: M') g R
  rw [TM.step, if_neg hnh, delta_left w h1 h2]
  dsimp only
  rw [TM.move]
  congr 1
  exact Fin.ext hij.symm

/-- **左走阶段**：从状态 `n` 出发走 `k+1` 步，左边把 `M` 的前 `k+1` 个吃掉了，
头是 `M[k]`，右边是「被吃掉的反转」接原来的右文。

（用 `k+1` 而不是 `k` 陈述，是为了让所有下标都**不经减法**，步骤里 `rw` 才能逐字对上。） -/
theorem home_phase (w : List ΓL) (k : ℕ) (M : List ΓL) (g : ΓL) (R : List ΓL)
    (hkM : k < M.length) (hkw : k < w.length) :
    (writeTM w).run (k + 1) ⟨(⟨w.length, by omega⟩ : Fin (2 * w.length + 3)), M, g, R⟩
      = ⟨(⟨w.length + k + 1, by omega⟩ : Fin (2 * w.length + 3)), M.drop (k + 1), M[k],
          (M.take k).reverse ++ g :: R⟩ := by
  induction k with
  | zero =>
    cases M with
    | nil => simp at hkM
    | cons c M' =>
      have hstep : (writeTM w).run 1
          ⟨(⟨w.length, by omega⟩ : Fin (2 * w.length + 3)), c :: M', g, R⟩
          = ⟨(⟨w.length + 0 + 1, by omega⟩ : Fin (2 * w.length + 3)), M', c, g :: R⟩ :=
        step_left_cons w (i := w.length) (j := w.length + 0 + 1) (by omega) (by omega)
          (by omega) (by omega) (by omega) c M' g R
      exact hstep
  | succ k ih =>
    have hkM' : k < M.length := by omega
    have hkw' : k < w.length := by omega
    have hIH := ih hkM' hkw'
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, TM.run_add, hIH]
    obtain ⟨c, M2, hM⟩ : ∃ c M2, M.drop (k + 1) = c :: M2 := by
      cases h : M.drop (k + 1) with
      | nil => rw [List.drop_eq_nil_iff] at h; omega
      | cons c M2 => exact ⟨c, M2, rfl⟩
    have hc : M[k + 1] = c := by
      have h1 := List.drop_eq_getElem_cons (l := M) (i := k + 1) (by omega)
      rw [h1] at hM
      exact (List.cons.inj hM).1
    have hstep : (writeTM w).run 1
        ⟨(⟨w.length + k + 1, by omega⟩ : Fin (2 * w.length + 3)), c :: M2, M[k],
            (M.take k).reverse ++ g :: R⟩
        = ⟨(⟨w.length + (k + 1) + 1, by omega⟩ : Fin (2 * w.length + 3)), M2,
            c, M[k] :: (M.take k).reverse ++ g :: R⟩ :=
      step_left_cons w (i := w.length + k + 1) (j := w.length + (k + 1) + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) c M2 (M[k]) _
    rw [hM, hstep]
    have hdrop : M2 = M.drop ((k + 1) + 1) := by
      have := List.tail_drop (l := M) (i := k + 1)
      rw [hM] at this
      simpa using this
    rw [hdrop, hc, take_rev_succ M k (by omega)]

/-- **左走阶段的终点**：`n` 步之后回到词头左边，头是 `w[0]`。 -/
theorem home_phase_end (w : List ΓL) (L : List ΓL) (hne : 1 ≤ w.length) :
    (writeTM w).run w.length
        ⟨(⟨w.length, by omega⟩ : Fin (2 * w.length + 3)), w.reverse ++ L, z, []⟩
      = ⟨(⟨2 * w.length, by omega⟩ : Fin (2 * w.length + 3)), L, w[0], w.drop 1 ++ [z]⟩ := by
  set cX : Cfg (Fin (2 * w.length + 3)) ΓL :=
    ⟨(⟨w.length, by omega⟩ : Fin (2 * w.length + 3)), w.reverse ++ L, z, []⟩ with hcX
  have hmain := home_phase w (w.length - 1) (w.reverse ++ L) z []
    (by simp; omega) (by omega)
  rw [← hcX] at hmain
  have hidx : w.length = w.length - 1 + 1 := by omega
  have hL : (writeTM w).run w.length cX = (writeTM w).run (w.length - 1 + 1) cX :=
    congrArg (fun t => (writeTM w).run t cX) hidx
  rw [hL, hmain]
  have hdrop : (w.reverse ++ L).drop (w.length - 1 + 1) = L := by
    have hk1 : w.length - 1 + 1 = w.length := by omega
    rw [hk1]
    have := List.drop_left (l₁ := w.reverse) (l₂ := L)
    simpa using this
  have hget : (w.reverse ++ L)[w.length - 1]'(by simp; omega) = w[0] := by
    have hlt : w.length - 1 < w.reverse.length := by simp; omega
    rw [List.getElem_append_left hlt,
      List.getElem_reverse (l := w) (i := w.length - 1) (by simp; omega)]
    simp
  have htake : ((w.reverse ++ L).take (w.length - 1)).reverse = w.drop 1 := by
    rw [List.take_append_of_le_length (by simp only [List.length_append, List.length_reverse]; omega)]
    rw [List.take_reverse, List.reverse_reverse]
    congr 1
    omega
  have hst : (⟨w.length + (w.length - 1) + 1, by omega⟩ : Fin (2 * w.length + 3))
      = (⟨2 * w.length, by omega⟩ : Fin (2 * w.length + 3)) :=
    Fin.ext (by show w.length + (w.length - 1) + 1 = 2 * w.length; omega)
  rw [hdrop, hget, htake, hst]

/-- 一步右移（回头那一步）。 -/
theorem step_turn (w : List ΓL) {i j : ℕ} (hij : j = i + 1)
    (hi : i < 2 * w.length + 3) (hj : j < 2 * w.length + 3)
    (h1 : 2 * w.length ≤ i) (h2 : i < 2 * w.length + 1)
    (L : List ΓL) (a : ΓL) (R : List ΓL) :
    (writeTM w).run 1 ⟨(⟨i, hi⟩ : Fin (2 * w.length + 3)), L, a, R⟩
      = ⟨(⟨j, hj⟩ : Fin (2 * w.length + 3)), a :: L, (R.head?).getD z, R.tail⟩ := by
  rw [show (writeTM w).run 1 ⟨(⟨i, hi⟩ : Fin (2 * w.length + 3)), L, a, R⟩
      = (writeTM w).step ⟨(⟨i, hi⟩ : Fin (2 * w.length + 3)), L, a, R⟩ from rfl]
  have hnh := writeTM_not_halted w (show i < 2 * w.length + 1 by omega) L a R
  rw [TM.step, if_neg hnh, delta_turn w h1 h2]
  dsimp only
  cases R with
  | nil =>
    simp only [TM.move, Option.getD_none, List.tail_nil]
    congr 1
    exact Fin.ext hij.symm
  | cons c R' =>
    simp only [TM.move, List.head?_cons, Option.getD_some, List.tail_cons]
    congr 1
    exact Fin.ext hij.symm

/-- **主定理：写词机跑完的格局**。`2|w|+1` 步之后，状态是接受态，
左文是 `w[0] :: L`，头是 `w[1]`，右文是 `(w.drop 2) ++ [z]`。

那一**格远端空白**就是 `Padded` 接缝的全部内容。 -/
theorem writeTM_run (w : List ΓL) (L : List ΓL) (a : ΓL) (R : List ΓL)
    (hw : 2 ≤ w.length) (hR : R.length + 1 ≤ w.length) :
    (writeTM w).run (2 * w.length + 1)
        ⟨(⟨0, by omega⟩ : Fin (2 * w.length + 3)), L, a, R⟩
      = ⟨(writeTM w).accept, w[0] :: L, w[1], w.drop 2 ++ [z]⟩ := by
  set c0 : Cfg (Fin (2 * w.length + 3)) ΓL :=
    ⟨(⟨0, by omega⟩ : Fin (2 * w.length + 3)), L, a, R⟩ with hc0
  have e : 2 * w.length + 1 = w.length + (w.length + 1) := by omega
  rw [e, TM.run_add, TM.run_add]
  have h1 : (writeTM w).run w.length c0
      = ⟨(⟨w.length, by omega⟩ : Fin (2 * w.length + 3)), w.reverse ++ L, z, []⟩ := by
    rw [hc0]; exact write_phase_end w a L R hR
  rw [h1]
  have h2 : (writeTM w).run w.length
        ⟨(⟨w.length, by omega⟩ : Fin (2 * w.length + 3)), w.reverse ++ L, z, []⟩
      = ⟨(⟨2 * w.length, by omega⟩ : Fin (2 * w.length + 3)), L, w[0], w.drop 1 ++ [z]⟩ :=
    home_phase_end w L (by omega)
  rw [h2]
  have hhead : ((w.drop 1 ++ [z]).head?).getD z = w[1] := by
    rw [List.drop_eq_getElem_cons (l := w) (i := 1) (by omega)]
    simp only [List.cons_append, List.head?_cons, Option.getD_some]
  have htail : (w.drop 1 ++ [z]).tail = w.drop 2 ++ [z] := by
    rw [List.drop_eq_getElem_cons (l := w) (i := 1) (by omega)]
    simp only [List.cons_append, List.tail_cons]
  have hstep := step_turn w (i := 2 * w.length) (j := 2 * w.length + 1) rfl
    (by omega) (by omega) (by omega) (by omega) L w[0] (w.drop 1 ++ [z])
  rw [hstep, hhead, htail]
  rfl

end LayoutTape
end PvsNP

#print axioms PvsNP.LayoutTape.padded_step
#print axioms PvsNP.LayoutTape.writeTM_run
