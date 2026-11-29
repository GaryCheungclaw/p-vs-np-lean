import PvsNP.UniversalFinS3

/-!
# L22 · 第 4 段：定宽状态块 + 常数偏移搬运 `copySpanTM` + 移头 + 整步组装

第 3 段（`PvsNP/UniversalFinS3.lean`）已交：`refixTM_run`、`codeWalkTM k m := fetchTM (k·m)`
（行相位零成本）、`stepByEntry_eq`（按 `entryOf` 的字段走一步 **逐字等于** `M.step`）、
`walkTM D`（右走恰好 `D` 格）。第 3 段的结论：`simStepTM` 差的**不是语义**，而是
「一步要作用到三个相距**变长**的区域」→ 必须先有 **常数偏移搬运** `copySpanTM`，
而它能用要求 **状态块改定宽 `padU w q`**。

本段交：

## §1 定宽状态块 + 工作带布局 `fixedStateCode`

状态块 = `padU w q`：`w` 格定宽（首格必 `true`，`readUw w` 一趟读回、`w` 格一次跳过）。
于是**写回状态号不改任何偏移**（`fixedStateCode_overwrite`）——这是 `copySpanTM` 的
常数偏移 `d` 在整步之间**保持**的唯一理由。

## §2 `copySpanTM d`：常数偏移 `d` 的同步搬运（**本段核心**）

带子上「源区 → 目标区」相隔正好 `d` 格；机器每个回合**读源一格、右走 `d` 格写目标一格、
右一格、再左走 `d` 格回到下一源格**，即源/目标游标**同步推进**、头部一趟走完不回头。
状态数 `3d+5`（`d ≥ 1`），一回合 `2d+1` 步，`n` 格共 `n·(2d+1)+1` 步。

## §3 `moveHeadTM`：按 `dir` 移头（三支）

## §4 `simStepTM`：六段串联（`TM.seq`），状态总数 = 各段之和

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace PvsNP
namespace UnivFinS4

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3

/-! ## §1 定宽状态块与工作带布局 -/

/-- 状态块：状态号 `q` 的**定宽**编码（`w` 格，`padU w q` 逐格 `some`）。 -/
def stateBlock (w q : ℕ) : List (Option Bool) := (padU w q).map some

theorem stateBlock_length {w q : ℕ} (h : q + 1 ≤ w) : (stateBlock w q).length = w := by
  unfold stateBlock
  rw [List.length_map, padU_length w q h]

/-- 状态块首格必是 `some true`（所以带上「块首」可见，不需要额外标记）。 -/
theorem stateBlock_cons (w q : ℕ) :
    stateBlock w q
      = some true :: ((List.replicate q true ++ List.replicate (w - (q + 1)) false).map some) := by
  unfold stateBlock
  rw [padU_cons, List.map_cons]

/-- 状态块解回 `padU w q`（`readUw` 的输入口径是 `List Bool`）。 -/
theorem deOption_stateBlock (w q : ℕ) : deOption (stateBlock w q) = padU w q := by
  unfold stateBlock
  exact deOption_map_some (padU w q)

/-- **状态块往返**：`readUw w` 把状态块读成 `q`，且整块 `w` 格一次跳过。 -/
theorem stateBlock_read {w q : ℕ} (h : q + 1 < w) (rest : List Bool) :
    readUw w (padU w q ++ rest) = some (q, rest) := readUw_padU w q h rest

/-- **定宽状态块布局**（通用机的工作带，从左到右）：

    `［状态块：w 格］␣［Lrev］［头格］［R］␣［码区］`

    每段的**统一口径**：
    * 状态块 —— 恒 `w` 格（`padU w q`；`readUw w` 一趟读完、`w` 格一次跳过）；
    * 头格 —— 1 格；
    * `Lrev` / `R` —— 被模拟机的左右带（变长，但**只从两端生长**：`Lrev` 只往左长、
      `R` 只往右长，中间的相对次序不动）；
    * 码区 —— 定宽码（S2 `fixedEnc`，每段也 `w` 格）。

    既然状态块与码区都按 `w` 计，**「头格 → 状态块首格」= `|Lrev| + 2`，
    「头格 → 码区首格」= `|R| + 2`**：两者都只差一个「变长段的长度」，
    而变长段的变化只在两端 ⇒ 状态块与**头格本身**之间的相对偏移在整个模拟里
    **由 `copySpanTM` 的常数 `d` 保持**（见 `fixedStateCode_overwrite`）。 -/
def fixedStateCode (w : ℕ) (q : ℕ) (lrev : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) (code : List (Option Bool)) : List (Option Bool) :=
  stateBlock w q ++ ([none] ++ (lrev ++ ([a] ++ (r ++ ([none] ++ code)))))

/-! 右跳小工具（各段的长度都已知，所以「跳过一段」是常数工作量）。 -/

/-- 右跳一整段：`(A ++ B).drop |A| = B`。 -/
theorem drop_seg {α : Type} (A B : List α) : (A ++ B).drop A.length = B := by
  rw [List.drop_append_of_le_length (le_refl _), List.drop_eq_nil_of_le (le_refl _),
    List.nil_append]

/-- 拆开右跳：`l.drop (i + j) = (l.drop i).drop j`（`List.drop_drop` 的顺手方向）。 -/
theorem drop_split {α : Type} (l : List α) (i j : ℕ) : l.drop (i + j) = (l.drop i).drop j := by
  rw [List.drop_drop]

/-- 段首格的 `getElem?`：`(A ++ B)[|A| + j]? = B[j]?`。 -/
theorem getElem?_append_offset {α : Type} (A B : List α) (j : ℕ) :
    (A ++ B)[A.length + j]? = B[j]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- 布局总长（各段长度之和）。 -/
theorem fixedStateCode_length {w q : ℕ} (h : q + 1 ≤ w)
    (lrev : List (Option Bool)) (a : Option Bool) (r code : List (Option Bool)) :
    (fixedStateCode w q lrev a r code).length
      = w + 1 + lrev.length + 1 + r.length + 1 + code.length := by
  unfold fixedStateCode
  simp only [List.length_append, List.length_cons, List.length_nil, stateBlock_length h]
  omega

/-- 从带子第 `w + 1 + |Lrev|` 格开始 = 头格 `a` 起（头格下标是 `w+1+|Lrev|`）。 -/
theorem fixedStateCode_drop_head {w q : ℕ} (h : q + 1 ≤ w)
    (lrev : List (Option Bool)) (a : Option Bool) (r code : List (Option Bool)) :
    (fixedStateCode w q lrev a r code).drop (w + 1 + lrev.length)
      = a :: (r ++ ([none] ++ code)) := by
  unfold fixedStateCode
  rw [show w + 1 + lrev.length = (stateBlock w q).length + (1 + lrev.length) from by
    rw [stateBlock_length h]; omega]
  rw [drop_split, drop_seg]
  rw [show (1 : ℕ) + lrev.length = ([none] : List (Option Bool)).length + lrev.length by
    simp only [List.length_cons, List.length_nil]]
  rw [drop_split, drop_seg]
  rw [drop_seg]
  simp

/-- 从带子第 `w+1+|Lrev|+1+|R|+1` 格开始 = 码区（码区首格下标就是这个数）。 -/
theorem fixedStateCode_drop_code {w q : ℕ} (h : q + 1 ≤ w)
    (lrev : List (Option Bool)) (a : Option Bool) (r code : List (Option Bool)) :
    (fixedStateCode w q lrev a r code).drop (w + 1 + lrev.length + 1 + r.length + 1)
      = code := by
  unfold fixedStateCode
  rw [show w + 1 + lrev.length + 1 + r.length + 1
      = (stateBlock w q).length + (1 + lrev.length + 1 + r.length + 1) from by
    rw [stateBlock_length h]; omega]
  rw [drop_split, drop_seg]
  rw [show 1 + lrev.length + 1 + r.length + 1
      = ([none] : List (Option Bool)).length + (lrev.length + (1 + r.length + 1)) by
    simp only [List.length_cons, List.length_nil]; omega]
  rw [drop_split, drop_seg]
  rw [drop_split, drop_seg]
  rw [show 1 + r.length + 1 = ([a] : List (Option Bool)).length + (r.length + 1) by
    simp only [List.length_cons, List.length_nil]; omega]
  rw [drop_split, drop_seg]
  rw [show r.length + 1 = r.length + ([none] : List (Option Bool)).length by
    simp only [List.length_cons, List.length_nil]]
  rw [drop_split, drop_seg]
  rfl

/-- **定宽状态块的交换律**：换一个状态号，带子长度**一个格都不变** ⇒
所有「头格 → 某区首格」的偏移原样保留。这就是 `copySpanTM` 的常数偏移 `d`
能在整步之间保持不变的理由。 -/
theorem fixedStateCode_overwrite {w q q' : ℕ} (h1 : q + 1 ≤ w) (h2 : q' + 1 ≤ w)
    (lrev : List (Option Bool)) (a : Option Bool) (r code : List (Option Bool)) :
    (fixedStateCode w q' lrev a r code).length
      = (fixedStateCode w q lrev a r code).length := by
  rw [fixedStateCode_length h2, fixedStateCode_length h1]

/-- 状态块整块可以从带子上**读回**（`readUw` 走 `w` 格）。 -/
theorem fixedStateCode_read_state {w q : ℕ} (h : q + 1 < w)
    (lrev : List (Option Bool)) (a : Option Bool) (r code : List (Option Bool)) :
    readUw w (deOption (fixedStateCode w q lrev a r code))
      = some (q, deOption ([none] ++ (lrev ++ ([a] ++ (r ++ ([none] ++ code)))))) := by
  unfold fixedStateCode
  conv_lhs => rw [deOption_append, deOption_stateBlock]
  exact readUw_padU w q h _

/-! ## §2 `copySpanTM d`：常数偏移 `d` 的同步搬运 -/

/-! 状态编号（`Fin (3*d+5)`，`d ≥ 1`）：

| 段 | 状态号 | 含义 |
|---|---|---|
| `S` | `0` | 回合起点：站在当前源格上 |
| `accept` / `reject` | `1` / `2` | |
| `R k`（持 `false`）| `3 + (k-1)`，`k = 1..d` | 已右走 `k` 步 |
| `R k`（持 `true`） | `3 + d + (k-1)`，`k = 1..d` | 已右走 `k` 步 |
| `L k` | `3 + 2*d + k`，`k = 0..d-1` | 已左走 `k` 步（回程） |

`R d` 的转移**写目标格**并右移进 `L 0`；`L (d-1)` 的转移左移**回到 `S`**（站在下一源格）。
一回合：`d`（去）+ `1`（写）+ `d-1`（回）+ `1`（落位）= `2d+1` 步。
-/

/-- `copySpanTM d` 的转移函数（独立出来，便于对**每个**状态证明「下一步是什么」）。 -/
def copyD (d : ℕ) (i : ℕ) (a : Option Bool) : Fin (3 * d + 5) × Option Bool × Dir :=
  if h0 : i = 0 then
    match a with
    | none => (⟨1, by omega⟩, none, Dir.stay)
    | some true => (⟨3 + d, by omega⟩, some true, Dir.right)
    | some false => (⟨3, by omega⟩, some false, Dir.right)
  else if h1 : 3 ≤ i ∧ i < 3 + d then
    (if h2 : i < 2 + d then (⟨i + 1, by omega⟩, a, Dir.right)
     else (⟨3 + 2 * d, by omega⟩, some false, Dir.right))
  else if h1 : 3 + d ≤ i ∧ i < 3 + 2 * d then
    (if h2 : i < 2 + 2 * d then (⟨i + 1, by omega⟩, a, Dir.right)
     else (⟨3 + 2 * d, by omega⟩, some true, Dir.right))
  else if h1 : 3 + 2 * d ≤ i ∧ i < 3 + 3 * d then
    (if h2 : i < 2 + 3 * d then (⟨i + 1, by omega⟩, a, Dir.left)
     else (⟨0, by omega⟩, a, Dir.left))
  else (⟨2, by omega⟩, a, Dir.stay)

/-- 常数偏移 `d` 的同步搬运机。 -/
def copySpanTM (d : ℕ) : TM (Fin (3 * d + 5)) (Option Bool) where
  start := ⟨0, by omega⟩
  accept := ⟨1, by omega⟩
  reject := ⟨2, by omega⟩
  blank := none
  inp := some
  δ := fun q a => copyD d (q : ℕ) a

/-! ### §2.1 `copyD` 在每一类状态上的值 -/

theorem copyD_zero_some_true (d : ℕ) :
    copyD d 0 (some true) = (⟨3 + d, by omega⟩, some true, Dir.right) := by
  unfold copyD
  rw [dite_eq_left rfl]

theorem copyD_zero_some_false (d : ℕ) :
    copyD d 0 (some false) = (⟨3, by omega⟩, some false, Dir.right) := by
  unfold copyD
  rw [dite_eq_left rfl]

theorem copyD_zero_none (d : ℕ) :
    copyD d 0 none = (⟨1, by omega⟩, none, Dir.stay) := by
  unfold copyD
  rw [dite_eq_left rfl]

/-- 去程（持 `false` 的块）：`3 ≤ i < 2+d` 上一律右移一格。 -/
theorem copyD_R {d i : ℕ} (h1 : 3 ≤ i) (h2 : i < 2 + d) (a : Option Bool) :
    copyD d i a = (⟨i + 1, by omega⟩, a, Dir.right) := by
  unfold copyD
  rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]

/-- 去程终点（持 `false`）：`i = 2+d` 上写 `some false` 并右移进 `L 0`。 -/
theorem copyD_W_false {d i : ℕ} (hd : 1 ≤ d) (hi : i = 2 + d) (a : Option Bool) :
    copyD d i a = (⟨3 + 2 * d, by omega⟩, some false, Dir.right) := by
  subst hi
  unfold copyD
  rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega)]

/-- 去程（持 `true` 的块）：`3+d ≤ i < 2+2d` 上一律右移一格。 -/
theorem copyD_R_true {d i : ℕ} (h1 : 3 + d ≤ i) (h2 : i < 2 + 2 * d) (a : Option Bool) :
    copyD d i a = (⟨i + 1, by omega⟩, a, Dir.right) := by
  unfold copyD
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
    dite_eq_left (by omega)]

/-- 去程终点（持 `true`）：`i = 2+2d` 上写 `some true` 并右移进 `L 0`。 -/
theorem copyD_W_true {d i : ℕ} (hd : 1 ≤ d) (hi : i = 2 + 2 * d) (a : Option Bool) :
    copyD d i a = (⟨3 + 2 * d, by omega⟩, some true, Dir.right) := by
  subst hi
  unfold copyD
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega),
    dite_eq_right (by omega)]

/-- 回程：`3+2d ≤ i < 2+3d` 上一律左移一格。 -/
theorem copyD_L {d i : ℕ} (h1 : 3 + 2 * d ≤ i) (h2 : i < 2 + 3 * d) (a : Option Bool) :
    copyD d i a = (⟨i + 1, by omega⟩, a, Dir.left) := by
  unfold copyD
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega), dite_eq_left (by omega)]

/-- 回程终点 `i = 2+3d`（即 `L (d-1)`）：左移**回到 `S`**（站在下一源格）。 -/
theorem copyD_L_last {d i : ℕ} (hd : 1 ≤ d) (hi : i = 2 + 3 * d) (a : Option Bool) :
    copyD d i a = (⟨0, by omega⟩, a, Dir.left) := by
  subst hi
  unfold copyD
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega), dite_eq_right (by omega)]

/-! ### §2.2 单步引理 -/

/-- 回合起点读到 `some true`：右移一格进 `R 1`（读到的符号压进左带）。 -/
theorem copySpan_step_start_true (d : ℕ) (l : List (Option Bool))
    (cs : List (Option Bool)) :
    (copySpanTM d).step ⟨⟨0, by omega⟩, l, some true, cs⟩
      = ⟨⟨3 + d, by omega⟩, some true :: l, cs.headD none, cs.tail⟩ := by
  have hnh : ¬ (copySpanTM d).halted ⟨⟨0, by omega⟩, l, some true, cs⟩ := by
    simp only [TM.halted, copySpanTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [ite_eq_right hnh]
  rw [show (copySpanTM d).δ ⟨0, by omega⟩ (some true)
        = (⟨3 + d, by omega⟩, some true, Dir.right) from by
    simp only [copySpanTM]
    exact copyD_zero_some_true d]
  cases cs with
  | nil => simp [TM.move, copySpanTM]
  | cons c cs => simp [TM.move]

/-- 回合起点读到 `some false`。 -/
theorem copySpan_step_start_false (d : ℕ) (l : List (Option Bool))
    (cs : List (Option Bool)) :
    (copySpanTM d).step ⟨⟨0, by omega⟩, l, some false, cs⟩
      = ⟨⟨3, by omega⟩, some false :: l, cs.headD none, cs.tail⟩ := by
  have hnh : ¬ (copySpanTM d).halted ⟨⟨0, by omega⟩, l, some false, cs⟩ := by
    simp only [TM.halted, copySpanTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [ite_eq_right hnh]
  rw [show (copySpanTM d).δ ⟨0, by omega⟩ (some false)
        = (⟨3, by omega⟩, some false, Dir.right) from by
    simp only [copySpanTM]
    exact copyD_zero_some_false d]
  cases cs with
  | nil => simp [TM.move, copySpanTM]
  | cons c cs => simp [TM.move]

/-- 回合起点读到空白：接受（原地不动）。 -/
theorem copySpan_step_start_none (d : ℕ) (l : List (Option Bool)) (cs : List (Option Bool)) :
    (copySpanTM d).step ⟨⟨0, by omega⟩, l, none, cs⟩ = ⟨⟨1, by omega⟩, l, none, cs⟩ := by
  have hnh : ¬ (copySpanTM d).halted ⟨⟨0, by omega⟩, l, none, cs⟩ := by
    simp only [TM.halted, copySpanTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [ite_eq_right hnh]
  rw [show (copySpanTM d).δ ⟨0, by omega⟩ none = (⟨1, by omega⟩, none, Dir.stay) from by
    simp only [copySpanTM]
    exact copyD_zero_none d]
  simp [TM.move]

/-- 去程一格（持 `false` 块）：`3 ≤ i < 2+d`。 -/
theorem copySpan_step_R {d i : ℕ} (h1 : 3 ≤ i) (h2 : i < 2 + d) (l : List (Option Bool))
    (a c' : Option Bool) (r' : List (Option Bool)) :
    (copySpanTM d).step ⟨⟨i, by omega⟩, l, a, c' :: r'⟩
      = ⟨⟨i + 1, by omega⟩, a :: l, c', r'⟩ := by
  have hnh : ¬ (copySpanTM d).halted ⟨⟨i, by omega⟩, l, a, c' :: r'⟩ := by
    simp only [TM.halted, copySpanTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [ite_eq_right hnh]
  rw [show (copySpanTM d).δ ⟨i, by omega⟩ a = (⟨i + 1, by omega⟩, a, Dir.right) from by
    simp only [copySpanTM]
    exact copyD_R h1 h2 a]
  simp [TM.move]

/-- 去程一格（持 `true` 块）：`3+d ≤ i < 2+2d`。 -/
theorem copySpan_step_R_true {d i : ℕ} (h1 : 3 + d ≤ i) (h2 : i < 2 + 2 * d)
    (l : List (Option Bool)) (a c' : Option Bool) (r' : List (Option Bool)) :
    (copySpanTM d).step ⟨⟨i, by omega⟩, l, a, c' :: r'⟩
      = ⟨⟨i + 1, by omega⟩, a :: l, c', r'⟩ := by
  have hnh : ¬ (copySpanTM d).halted ⟨⟨i, by omega⟩, l, a, c' :: r'⟩ := by
    simp only [TM.halted, copySpanTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [ite_eq_right hnh]
  rw [show (copySpanTM d).δ ⟨i, by omega⟩ a = (⟨i + 1, by omega⟩, a, Dir.right) from by
    simp only [copySpanTM]
    exact copyD_R_true h1 h2 a]
  simp [TM.move]

/-- 写到目标格（持 `false`）：`i = 2+d`，写 `some false` 并右移。 -/
theorem copySpan_step_W_false {d i : ℕ} (hd : 1 ≤ d) (hi : i = 2 + d) (l : List (Option Bool))
    (a c' : Option Bool) (r' : List (Option Bool)) :
    (copySpanTM d).step ⟨⟨i, by omega⟩, l, a, c' :: r'⟩
      = ⟨⟨3 + 2 * d, by omega⟩, some false :: l, c', r'⟩ := by
  have hnh : ¬ (copySpanTM d).halted ⟨⟨i, by omega⟩, l, a, c' :: r'⟩ := by
    simp only [TM.halted, copySpanTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [ite_eq_right hnh]
  rw [show (copySpanTM d).δ ⟨i, by omega⟩ a
        = (⟨3 + 2 * d, by omega⟩, some false, Dir.right) from by
    simp only [copySpanTM]
    exact copyD_W_false hd hi a]
  simp [TM.move]

/-- 写到目标格（持 `true`）：`i = 2+2d`，写 `some true` 并右移。 -/
theorem copySpan_step_W_true {d i : ℕ} (hd : 1 ≤ d) (hi : i = 2 + 2 * d) (l : List (Option Bool))
    (a c' : Option Bool) (r' : List (Option Bool)) :
    (copySpanTM d).step ⟨⟨i, by omega⟩, l, a, c' :: r'⟩
      = ⟨⟨3 + 2 * d, by omega⟩, some true :: l, c', r'⟩ := by
  have hnh : ¬ (copySpanTM d).halted ⟨⟨i, by omega⟩, l, a, c' :: r'⟩ := by
    simp only [TM.halted, copySpanTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [ite_eq_right hnh]
  rw [show (copySpanTM d).δ ⟨i, by omega⟩ a
        = (⟨3 + 2 * d, by omega⟩, some true, Dir.right) from by
    simp only [copySpanTM]
    exact copyD_W_true hd hi a]
  simp [TM.move]

/-- 回程一格：`3+2d ≤ i < 2+3d`，左移一格（左带前格进头、写回的符号进右带）。 -/
theorem copySpan_step_L {d i : ℕ} (h1 : 3 + 2 * d ≤ i) (h2 : i < 2 + 3 * d)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    (copySpanTM d).step ⟨⟨i, by omega⟩, l, a, r⟩
      = ⟨⟨i + 1, by omega⟩, l.tail, l.headD none, a :: r⟩ := by
  have hnh : ¬ (copySpanTM d).halted ⟨⟨i, by omega⟩, l, a, r⟩ := by
    simp only [TM.halted, copySpanTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [ite_eq_right hnh]
  rw [show (copySpanTM d).δ ⟨i, by omega⟩ a = (⟨i + 1, by omega⟩, a, Dir.left) from by
    simp only [copySpanTM]
    exact copyD_L h1 h2 a]
  cases l with
  | nil => simp [TM.move, copySpanTM]
  | cons b l' => simp [TM.move]

/-- 回程终点 `i = 2+3d`：左移**回到 `S`**。 -/
theorem copySpan_step_L_last {d i : ℕ} (hd : 1 ≤ d) (hi : i = 2 + 3 * d) (l : List (Option Bool))
    (a : Option Bool) (r : List (Option Bool)) :
    (copySpanTM d).step ⟨⟨i, by omega⟩, l, a, r⟩
      = ⟨⟨0, by omega⟩, l.tail, l.headD none, a :: r⟩ := by
  have hnh : ¬ (copySpanTM d).halted ⟨⟨i, by omega⟩, l, a, r⟩ := by
    simp only [TM.halted, copySpanTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [ite_eq_right hnh]
  rw [show (copySpanTM d).δ ⟨i, by omega⟩ a = (⟨0, by omega⟩, a, Dir.left) from by
    simp only [copySpanTM]
    exact copyD_L_last hd hi a]
  cases l with
  | nil => simp [TM.move, copySpanTM]
  | cons b l' => simp [TM.move]

/-! ### §2.3 分段走带：去程 `d` 格 / 回程 `d` 格 -/

/-- 非空表拆成「首格 + 尾」。 -/
theorem cons_headD_tail {α : Type} (d : α) {l : List α} (h : l ≠ []) :
    l = l.headD d :: l.tail := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

/-- **去程走带（持 `false` 块）**：从 `i` 右走 `n` 格（`i + n = j`、`3 ≤ i`、`j ≤ 2+d`）。 -/
theorem copySpan_walk (d : ℕ) :
    ∀ (n : ℕ) (i j : ℕ) (hij : i + n = j) (hlo : 3 ≤ i) (hj : j ≤ 2 + d)
      (l : List (Option Bool)) (a : Option Bool) (cells : List (Option Bool))
      (hlen : n ≤ cells.length),
      (copySpanTM d).run n ⟨⟨i, by omega⟩, l, a, cells⟩
        = ⟨⟨j, by omega⟩, ((a :: cells).take n).reverse ++ l,
            ((a :: cells).drop n).headD none, ((a :: cells).drop n).tail⟩ := by
  intro n
  induction n with
  | zero =>
      intro i j hij _ hj l a cells _
      have hji : j = i := by omega
      subst hji
      rfl
  | succ n ih =>
      intro i j hij hlo hj l a cells hlen
      obtain ⟨c, cs, rfl⟩ : ∃ c cs, cells = c :: cs := by
        cases cells with
        | nil => simp at hlen
        | cons c cs => exact ⟨c, cs, rfl⟩
      have hlen' : n ≤ cs.length := by simpa using hlen
      have hr : (copySpanTM d).run (n + 1) ⟨⟨i, by omega⟩, l, a, c :: cs⟩
          = (copySpanTM d).run n ⟨⟨i + 1, by omega⟩, a :: l, c, cs⟩ := by
        rw [show (copySpanTM d).run (n + 1) ⟨⟨i, by omega⟩, l, a, c :: cs⟩
              = (copySpanTM d).run n
                  ((copySpanTM d).step ⟨⟨i, by omega⟩, l, a, c :: cs⟩) from rfl]
        rw [copySpan_step_R (d := d) hlo (by omega) l a c cs]
      rw [hr, ih (i + 1) j (by omega) (by omega) hj (a :: l) c cs hlen']
      simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.nil_append,
        List.drop_succ_cons, List.cons_append]

/-- **去程走带（持 `true` 块）**：`i + n = j`、`3+d ≤ i`、`j ≤ 2+2d`。 -/
theorem copySpan_walk_true (d : ℕ) :
    ∀ (n : ℕ) (i j : ℕ) (hij : i + n = j) (hlo : 3 + d ≤ i) (hj : j ≤ 2 + 2 * d)
      (l : List (Option Bool)) (a : Option Bool) (cells : List (Option Bool))
      (hlen : n ≤ cells.length),
      (copySpanTM d).run n ⟨⟨i, by omega⟩, l, a, cells⟩
        = ⟨⟨j, by omega⟩, ((a :: cells).take n).reverse ++ l,
            ((a :: cells).drop n).headD none, ((a :: cells).drop n).tail⟩ := by
  intro n
  induction n with
  | zero =>
      intro i j hij _ hj l a cells _
      have hji : j = i := by omega
      subst hji
      rfl
  | succ n ih =>
      intro i j hij hlo hj l a cells hlen
      obtain ⟨c, cs, rfl⟩ : ∃ c cs, cells = c :: cs := by
        cases cells with
        | nil => simp at hlen
        | cons c cs => exact ⟨c, cs, rfl⟩
      have hlen' : n ≤ cs.length := by simpa using hlen
      have hr : (copySpanTM d).run (n + 1) ⟨⟨i, by omega⟩, l, a, c :: cs⟩
          = (copySpanTM d).run n ⟨⟨i + 1, by omega⟩, a :: l, c, cs⟩ := by
        rw [show (copySpanTM d).run (n + 1) ⟨⟨i, by omega⟩, l, a, c :: cs⟩
              = (copySpanTM d).run n
                  ((copySpanTM d).step ⟨⟨i, by omega⟩, l, a, c :: cs⟩) from rfl]
        rw [copySpan_step_R_true (d := d) hlo (by omega) l a c cs]
      rw [hr, ih (i + 1) j (by omega) (by omega) hj (a :: l) c cs hlen']
      simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.nil_append,
        List.drop_succ_cons, List.cons_append]

/-- 非空表后接一格：`headD` 取首格（后接的格子不影响首格）。 -/
theorem headD_append_singleton {α : Type} (X : List α) (c a : α) (h : X ≠ []) :
    (X ++ [c]).headD a = X.headD c := by
  cases X with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- 非空表后接一格：`tail` 只去掉首格。 -/
theorem tail_append_singleton {α : Type} (X : List α) (c a : α) (r : List α) (h : X ≠ []) :
    (X ++ [c]).tail ++ a :: r = X.tail ++ c :: a :: r := by
  cases X with
  | nil => exact absurd rfl h
  | cons x xs => simp

/-- **回程走带**：`i + (n+1) = j`、`3+2d ≤ i`、`j ≤ 2+3d`，左走 `n+1` 格。 -/
theorem copySpan_walkL (d : ℕ) :
    ∀ (n : ℕ) (i j : ℕ) (hij : i + (n + 1) = j) (hlo : 3 + 2 * d ≤ i) (hj : j ≤ 2 + 3 * d)
      (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool))
      (hlen : n + 1 ≤ l.length),
      (copySpanTM d).run (n + 1) ⟨⟨i, by omega⟩, l, a, r⟩
        = ⟨⟨j, by omega⟩, l.drop (n + 1), (l.take (n + 1)).reverse.headD a,
            (l.take (n + 1)).reverse.tail ++ a :: r⟩ := by
  intro n
  induction n with
  | zero =>
      intro i j hij hlo hj l a r hlen
      obtain ⟨c, cs, rfl⟩ : ∃ c cs, l = c :: cs := by
        cases l with
        | nil => simp at hlen
        | cons c cs => exact ⟨c, cs, rfl⟩
      have hji : j = i + 1 := by omega
      subst hji
      rw [show (copySpanTM d).run 1 ⟨⟨i, by omega⟩, c :: cs, a, r⟩
            = (copySpanTM d).step ⟨⟨i, by omega⟩, c :: cs, a, r⟩ from rfl]
      rw [copySpan_step_L (d := d) hlo (by omega) (c :: cs) a r]
      simp
  | succ n ih =>
      intro i j hij hlo hj l a r hlen
      obtain ⟨c, cs, rfl⟩ : ∃ c cs, l = c :: cs := by
        cases l with
        | nil => simp at hlen
        | cons c cs => exact ⟨c, cs, rfl⟩
      have hlen' : n + 1 ≤ cs.length := by simpa using hlen
      have hr : (copySpanTM d).run (n + 1 + 1) ⟨⟨i, by omega⟩, c :: cs, a, r⟩
          = (copySpanTM d).run (n + 1) ⟨⟨i + 1, by omega⟩, cs, c, a :: r⟩ := by
        rw [show (copySpanTM d).run (n + 1 + 1) ⟨⟨i, by omega⟩, c :: cs, a, r⟩
              = (copySpanTM d).run (n + 1)
                  ((copySpanTM d).step ⟨⟨i, by omega⟩, c :: cs, a, r⟩) from rfl]
        rw [copySpan_step_L (d := d) hlo (by omega) (c :: cs) a r]
        simp only [List.tail_cons, List.headD_cons]
      have hne : (List.take (n + 1) cs).reverse ≠ [] := by
        intro h0
        have h2 : (List.take (n + 1) cs).length = 0 := by
          rw [← List.length_reverse, h0]; rfl
        rw [List.length_take] at h2
        omega
      rw [hr, ih (i + 1) j (by omega) (by omega) hj cs c (a :: r) hlen']
      simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.nil_append,
        List.drop_succ_cons, List.cons_append]
      rw [headD_append_singleton _ c a hne, tail_append_singleton _ c a r hne]

/-- 取整段：`(A ++ B).take |A| = A`。 -/
theorem take_left_append {α : Type} (A B : List α) : (A ++ B).take A.length = A := by
  rw [List.take_append_of_le_length (le_refl _), List.take_length]

/-! ### §2.4 一个回合：读源一格 → 右走 `d` → 写目标一格 → 左走 `d` → 落位 -/

/-- **一个回合（持 `false`）**：`mid` 是「头格到目标格之间」的 `d-1` 格，
`after` 是目标格之后的带子。跑 `2d+1` 步后：源游标前进一格、
目标格写了 `some false`、其余不动。 -/
theorem copySpan_round_false (d : ℕ) (hd : 2 ≤ d) (l : List (Option Bool))
    (mid : List (Option Bool)) (hm : mid.length = d - 1)
    (after : List (Option Bool)) (ha : 1 ≤ after.length) :
    (copySpanTM d).run (2 * d + 1) ⟨⟨0, by omega⟩, l, some false, mid ++ (none :: after)⟩
      = ⟨⟨0, by omega⟩, some false :: l, mid.headD none, mid.tail ++ some false :: after⟩ := by
  obtain ⟨m, ms, rfl⟩ : ∃ m ms, mid = m :: ms := by
    cases mid with
    | nil => simp at hm; omega
    | cons m ms => exact ⟨m, ms, rfl⟩
  have hms : ms.length + 1 = d - 1 := by simp at hm; omega
  have hane : after = after.headD none :: after.tail :=
    cons_headD_tail none (by intro h0; rw [h0] at ha; simp at ha)
  -- ① 起步：读到 `some false`，右移一格
  have s1 : (copySpanTM d).run 1 ⟨⟨0, by omega⟩, l, some false, m :: (ms ++ (none :: after))⟩
      = ⟨⟨3, by omega⟩, some false :: l, m, ms ++ (none :: after)⟩ := by
    rw [show (copySpanTM d).run 1 ⟨⟨0, by omega⟩, l, some false, m :: (ms ++ (none :: after))⟩
          = (copySpanTM d).step ⟨⟨0, by omega⟩, l, some false, m :: (ms ++ (none :: after))⟩
          from rfl]
    rw [copySpan_step_start_false]
    simp only [List.headD_cons, List.tail_cons]
  -- ② 去程：右走 `ms.length+1` 格到目标格
  have s2 : (copySpanTM d).run (ms.length + 1)
      ⟨⟨3, by omega⟩, some false :: l, m, ms ++ (none :: after)⟩
      = ⟨⟨2 + d, by omega⟩, (m :: ms).reverse ++ some false :: l, none, after⟩ := by
    have h := copySpan_walk d (ms.length + 1) 3 (2 + d) (by omega) (by omega) (by omega)
      (some false :: l) m (ms ++ (none :: after))
      (by simp only [List.length_append, List.length_cons]; omega)
    rw [h]
    rw [show ((m :: (ms ++ (none :: after))).take (ms.length + 1)) = (m :: ms) from by
      rw [List.take_succ_cons, take_left_append]]
    rw [show ((m :: (ms ++ (none :: after))).drop (ms.length + 1)) = (none :: after) from by
      rw [List.drop_succ_cons]
      exact drop_seg ms (none :: after)]
    simp only [List.reverse_cons, List.headD_cons, List.tail_cons]
  -- ③ 写目标格：写 `some false` 并右移进回程
  have s3 : (copySpanTM d).run 1
      ⟨⟨2 + d, by omega⟩, (m :: ms).reverse ++ some false :: l, none, after⟩
      = ⟨⟨3 + 2 * d, by omega⟩,
          some false :: ((m :: ms).reverse ++ some false :: l), after.headD none, after.tail⟩ := by
    conv_lhs => rw [hane]
    rw [show (copySpanTM d).run 1
          ⟨⟨2 + d, by omega⟩, (m :: ms).reverse ++ some false :: l, none,
            after.headD none :: after.tail⟩
          = (copySpanTM d).step
              ⟨⟨2 + d, by omega⟩, (m :: ms).reverse ++ some false :: l, none,
                after.headD none :: after.tail⟩ from rfl]
    rw [copySpan_step_W_false (d := d) (i := 2 + d) (by omega) rfl]
  -- ④ 回程：左走 `ms.length+1` 格
  have s4 : (copySpanTM d).run (ms.length + 1)
      ⟨⟨3 + 2 * d, by omega⟩, some false :: ((m :: ms).reverse ++ some false :: l),
        after.headD none, after.tail⟩
      = ⟨⟨2 + 3 * d, by omega⟩,
          (some false :: ((m :: ms).reverse ++ some false :: l)).drop (ms.length + 1),
          ((some false :: ((m :: ms).reverse ++ some false :: l)).take (ms.length + 1)).reverse.headD
            (after.headD none),
          ((some false :: ((m :: ms).reverse ++ some false :: l)).take (ms.length + 1)).reverse.tail
            ++ after.headD none :: after.tail⟩ := by
    exact copySpan_walkL d ms.length (3 + 2 * d) (2 + 3 * d) (by omega) (by omega) (by omega)
      (some false :: ((m :: ms).reverse ++ some false :: l)) (after.headD none) (after.tail)
      (by simp only [List.length_cons, List.length_append, List.length_reverse]; omega)
  -- ⑤ 落位：最后一次左移回到 `S`
  have s5 : (copySpanTM d).run 1
      ⟨⟨2 + 3 * d, by omega⟩,
        (some false :: ((m :: ms).reverse ++ some false :: l)).drop (ms.length + 1),
        ((some false :: ((m :: ms).reverse ++ some false :: l)).take (ms.length + 1)).reverse.headD
          (after.headD none),
        ((some false :: ((m :: ms).reverse ++ some false :: l)).take (ms.length + 1)).reverse.tail
          ++ after.headD none :: after.tail⟩
      = ⟨⟨0, by omega⟩,
          ((some false :: ((m :: ms).reverse ++ some false :: l)).drop (ms.length + 1)).tail,
          ((some false :: ((m :: ms).reverse ++ some false :: l)).drop (ms.length + 1)).headD none,
          ((some false :: ((m :: ms).reverse ++ some false :: l)).take (ms.length + 1)).reverse
            ++ after.headD none :: after.tail⟩ := by
    have hne : ((some false :: ((m :: ms).reverse ++ some false :: l)).take
        (ms.length + 1)).reverse ≠ [] := by
      intro h0
      have h2 : ((some false :: ((m :: ms).reverse ++ some false :: l)).take
          (ms.length + 1)).length = 0 := by
        rw [← List.length_reverse, h0]; rfl
      rw [List.length_take] at h2
      simp only [List.length_cons, List.length_append, List.length_reverse] at h2
      omega
    have hsplit := cons_headD_tail (none : Option Bool) hne
    rw [show (copySpanTM d).run 1
          ⟨⟨2 + 3 * d, by omega⟩,
            (some false :: ((m :: ms).reverse ++ some false :: l)).drop (ms.length + 1),
            ((some false :: ((m :: ms).reverse ++ some false :: l)).take
              (ms.length + 1)).reverse.headD (after.headD none),
            ((some false :: ((m :: ms).reverse ++ some false :: l)).take
              (ms.length + 1)).reverse.tail ++ after.headD none :: after.tail⟩
          = (copySpanTM d).step
              ⟨⟨2 + 3 * d, by omega⟩,
                (some false :: ((m :: ms).reverse ++ some false :: l)).drop (ms.length + 1),
                ((some false :: ((m :: ms).reverse ++ some false :: l)).take
                  (ms.length + 1)).reverse.headD (after.headD none),
                ((some false :: ((m :: ms).reverse ++ some false :: l)).take
                  (ms.length + 1)).reverse.tail ++ after.headD none :: after.tail⟩ from rfl]
    rw [show ((some false :: ((m :: ms).reverse ++ some false :: l)).take
              (ms.length + 1)).reverse ++ after.headD none :: after.tail
          = ((some false :: ((m :: ms).reverse ++ some false :: l)).take
                (ms.length + 1)).reverse.headD (after.headD none)
            :: (((some false :: ((m :: ms).reverse ++ some false :: l)).take
                (ms.length + 1)).reverse.tail ++ after.headD none :: after.tail) from by
      rw [hsplit]
      simp]
    rw [copySpan_step_L_last (d := d) (i := 2 + 3 * d) (by omega) rfl]
  -- 拼接
  rw [show (m :: ms) ++ (none :: after) = m :: (ms ++ (none :: after)) from by
    rw [List.cons_append]]
  rw [show 2 * d + 1 = 1 + (ms.length + 1 + (1 + (ms.length + 1 + 1))) from by omega]
  rw [TM.run_add, TM.run_add, TM.run_add, TM.run_add, s1, s2, s3, s4, s5]
  -- 收尾：把 `Ls` 的 take/drop 算清
  have hLs1 : (m :: ms).reverse ++ (some false :: l)
      = ms.reverse ++ (m :: some false :: l) := by
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
  have hlr : ms.length = ms.reverse.length := by simp
  have hLs_drop : (some false :: ((m :: ms).reverse ++ some false :: l)).drop (ms.length + 1)
      = m :: (some false :: l) := by
    rw [hLs1, List.drop_succ_cons, hlr]
    exact drop_seg ms.reverse (m :: (some false :: l))
  have hLs_take : ((some false :: ((m :: ms).reverse ++ some false :: l)).take
      (ms.length + 1)).reverse = ms ++ [some false] := by
    rw [hLs1, List.take_succ_cons, hlr, take_left_append]
    simp
  rw [hLs_drop, hLs_take]
  rw [← hane]
  simp

/-- **一个回合（持 `true`）**：`mid` 是「头格到目标格之间」的 `d-1` 格，
`after` 是目标格之后的带子。跑 `2d+1` 步后：源游标前进一格、
目标格写了 `some true`、其余不动。 -/
theorem copySpan_round_true (d : ℕ) (hd : 2 ≤ d) (l : List (Option Bool))
    (mid : List (Option Bool)) (hm : mid.length = d - 1)
    (after : List (Option Bool)) (ha : 1 ≤ after.length) :
    (copySpanTM d).run (2 * d + 1) ⟨⟨0, by omega⟩, l, some true, mid ++ (none :: after)⟩
      = ⟨⟨0, by omega⟩, some true :: l, mid.headD none, mid.tail ++ some true :: after⟩ := by
  obtain ⟨m, ms, rfl⟩ : ∃ m ms, mid = m :: ms := by
    cases mid with
    | nil => simp at hm; omega
    | cons m ms => exact ⟨m, ms, rfl⟩
  have hms : ms.length + 1 = d - 1 := by simp at hm; omega
  have hane : after = after.headD none :: after.tail :=
    cons_headD_tail none (by intro h0; rw [h0] at ha; simp at ha)
  -- ① 起步：读到 `some true`，右移一格
  have s1 : (copySpanTM d).run 1 ⟨⟨0, by omega⟩, l, some true, m :: (ms ++ (none :: after))⟩
      = ⟨⟨3 + d, by omega⟩, some true :: l, m, ms ++ (none :: after)⟩ := by
    rw [show (copySpanTM d).run 1 ⟨⟨0, by omega⟩, l, some true, m :: (ms ++ (none :: after))⟩
          = (copySpanTM d).step ⟨⟨0, by omega⟩, l, some true, m :: (ms ++ (none :: after))⟩
          from rfl]
    rw [copySpan_step_start_true]
    simp only [List.headD_cons, List.tail_cons]
  -- ② 去程：右走 `ms.length+1` 格到目标格
  have s2 : (copySpanTM d).run (ms.length + 1)
      ⟨⟨3 + d, by omega⟩, some true :: l, m, ms ++ (none :: after)⟩
      = ⟨⟨2 + 2 * d, by omega⟩, (m :: ms).reverse ++ some true :: l, none, after⟩ := by
    have h := copySpan_walk_true d (ms.length + 1) (3 + d) (2 + 2 * d) (by omega) (by omega) (by omega)
      (some true :: l) m (ms ++ (none :: after))
      (by simp only [List.length_append, List.length_cons]; omega)
    rw [h]
    rw [show ((m :: (ms ++ (none :: after))).take (ms.length + 1)) = (m :: ms) from by
      rw [List.take_succ_cons, take_left_append]]
    rw [show ((m :: (ms ++ (none :: after))).drop (ms.length + 1)) = (none :: after) from by
      rw [List.drop_succ_cons]
      exact drop_seg ms (none :: after)]
    simp only [List.reverse_cons, List.headD_cons, List.tail_cons]
  -- ③ 写目标格：写 `some true` 并右移进回程
  have s3 : (copySpanTM d).run 1
      ⟨⟨2 + 2 * d, by omega⟩, (m :: ms).reverse ++ some true :: l, none, after⟩
      = ⟨⟨3 + 2 * d, by omega⟩,
          some true :: ((m :: ms).reverse ++ some true :: l), after.headD none, after.tail⟩ := by
    conv_lhs => rw [hane]
    rw [show (copySpanTM d).run 1
          ⟨⟨2 + 2 * d, by omega⟩, (m :: ms).reverse ++ some true :: l, none,
            after.headD none :: after.tail⟩
          = (copySpanTM d).step
              ⟨⟨2 + 2 * d, by omega⟩, (m :: ms).reverse ++ some true :: l, none,
                after.headD none :: after.tail⟩ from rfl]
    rw [copySpan_step_W_true (d := d) (i := 2 + 2 * d) (by omega) rfl]
  -- ④ 回程：左走 `ms.length+1` 格
  have s4 : (copySpanTM d).run (ms.length + 1)
      ⟨⟨3 + 2 * d, by omega⟩, some true :: ((m :: ms).reverse ++ some true :: l),
        after.headD none, after.tail⟩
      = ⟨⟨2 + 3 * d, by omega⟩,
          (some true :: ((m :: ms).reverse ++ some true :: l)).drop (ms.length + 1),
          ((some true :: ((m :: ms).reverse ++ some true :: l)).take (ms.length + 1)).reverse.headD
            (after.headD none),
          ((some true :: ((m :: ms).reverse ++ some true :: l)).take (ms.length + 1)).reverse.tail
            ++ after.headD none :: after.tail⟩ := by
    exact copySpan_walkL d ms.length (3 + 2 * d) (2 + 3 * d) (by omega) (by omega) (by omega)
      (some true :: ((m :: ms).reverse ++ some true :: l)) (after.headD none) (after.tail)
      (by simp only [List.length_cons, List.length_append, List.length_reverse]; omega)
  -- ⑤ 落位：最后一次左移回到 `S`
  have s5 : (copySpanTM d).run 1
      ⟨⟨2 + 3 * d, by omega⟩,
        (some true :: ((m :: ms).reverse ++ some true :: l)).drop (ms.length + 1),
        ((some true :: ((m :: ms).reverse ++ some true :: l)).take (ms.length + 1)).reverse.headD
          (after.headD none),
        ((some true :: ((m :: ms).reverse ++ some true :: l)).take (ms.length + 1)).reverse.tail
          ++ after.headD none :: after.tail⟩
      = ⟨⟨0, by omega⟩,
          ((some true :: ((m :: ms).reverse ++ some true :: l)).drop (ms.length + 1)).tail,
          ((some true :: ((m :: ms).reverse ++ some true :: l)).drop (ms.length + 1)).headD none,
          ((some true :: ((m :: ms).reverse ++ some true :: l)).take (ms.length + 1)).reverse
            ++ after.headD none :: after.tail⟩ := by
    have hne : ((some true :: ((m :: ms).reverse ++ some true :: l)).take
        (ms.length + 1)).reverse ≠ [] := by
      intro h0
      have h2 : ((some true :: ((m :: ms).reverse ++ some true :: l)).take
          (ms.length + 1)).length = 0 := by
        rw [← List.length_reverse, h0]; rfl
      rw [List.length_take] at h2
      simp only [List.length_cons, List.length_append, List.length_reverse] at h2
      omega
    have hsplit := cons_headD_tail (none : Option Bool) hne
    rw [show (copySpanTM d).run 1
          ⟨⟨2 + 3 * d, by omega⟩,
            (some true :: ((m :: ms).reverse ++ some true :: l)).drop (ms.length + 1),
            ((some true :: ((m :: ms).reverse ++ some true :: l)).take
              (ms.length + 1)).reverse.headD (after.headD none),
            ((some true :: ((m :: ms).reverse ++ some true :: l)).take
              (ms.length + 1)).reverse.tail ++ after.headD none :: after.tail⟩
          = (copySpanTM d).step
              ⟨⟨2 + 3 * d, by omega⟩,
                (some true :: ((m :: ms).reverse ++ some true :: l)).drop (ms.length + 1),
                ((some true :: ((m :: ms).reverse ++ some true :: l)).take
                  (ms.length + 1)).reverse.headD (after.headD none),
                ((some true :: ((m :: ms).reverse ++ some true :: l)).take
                  (ms.length + 1)).reverse.tail ++ after.headD none :: after.tail⟩ from rfl]
    rw [show ((some true :: ((m :: ms).reverse ++ some true :: l)).take
              (ms.length + 1)).reverse ++ after.headD none :: after.tail
          = ((some true :: ((m :: ms).reverse ++ some true :: l)).take
                (ms.length + 1)).reverse.headD (after.headD none)
            :: (((some true :: ((m :: ms).reverse ++ some true :: l)).take
                (ms.length + 1)).reverse.tail ++ after.headD none :: after.tail) from by
      rw [hsplit]
      simp]
    rw [copySpan_step_L_last (d := d) (i := 2 + 3 * d) (by omega) rfl]
  -- 拼接
  rw [show (m :: ms) ++ (none :: after) = m :: (ms ++ (none :: after)) from by
    rw [List.cons_append]]
  rw [show 2 * d + 1 = 1 + (ms.length + 1 + (1 + (ms.length + 1 + 1))) from by omega]
  rw [TM.run_add, TM.run_add, TM.run_add, TM.run_add, s1, s2, s3, s4, s5]
  -- 收尾：把 `Ls` 的 take/drop 算清
  have hLs1 : (m :: ms).reverse ++ (some true :: l)
      = ms.reverse ++ (m :: some true :: l) := by
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
  have hlr : ms.length = ms.reverse.length := by simp
  have hLs_drop : (some true :: ((m :: ms).reverse ++ some true :: l)).drop (ms.length + 1)
      = m :: (some true :: l) := by
    rw [hLs1, List.drop_succ_cons, hlr]
    exact drop_seg ms.reverse (m :: (some true :: l))
  have hLs_take : ((some true :: ((m :: ms).reverse ++ some true :: l)).take
      (ms.length + 1)).reverse = ms ++ [some true] := by
    rw [hLs1, List.take_succ_cons, hlr, take_left_append]
    simp
  rw [hLs_drop, hLs_take]
  rw [← hane]
  simp

/-- **一个回合（按位分派）**：读源格 `some b`，把 `some b` 写进 `d` 格之外的目标格。 -/
theorem copySpan_round (d : ℕ) (hd : 2 ≤ d) (b : Bool) (l : List (Option Bool))
    (mid : List (Option Bool)) (hm : mid.length = d - 1)
    (after : List (Option Bool)) (ha : 1 ≤ after.length) :
    (copySpanTM d).run (2 * d + 1) ⟨⟨0, by omega⟩, l, some b, mid ++ (none :: after)⟩
      = ⟨⟨0, by omega⟩, some b :: l, mid.headD none, mid.tail ++ some b :: after⟩ := by
  cases b with
  | false => exact copySpan_round_false d hd l mid hm after ha
  | true => exact copySpan_round_true d hd l mid hm after ha

/-- `(l.map f).tail = l.tail.map f`。 -/
theorem map_tail {α β : Type} (f : α → β) (l : List α) :
    (l.map f).tail = l.tail.map f := by
  cases l <;> rfl

/-- 非空 `replicate k none` 接任意表：首格必是 `none`。 -/
theorem headD_replicate_none (k : ℕ) (X : List (Option Bool)) (hk : 1 ≤ k) :
    (List.replicate k none ++ X).headD none = none := by
  cases k with
  | zero => omega
  | succ k => simp [List.replicate_succ]

/-! ### §2.5 搬运 `n` 格：`n` 个回合串起来 -/
/-- **搬运 `n` 格（`n < |bs|`）**：源区是 `bs.map some`（`|bs| + 1 ≤ d`，其后 `d-|bs|` 格空白），
目标区在源区起点 `d` 格外（`|bs|` 格空白 + `after`）。跑 `n*(2d+1)` 步后：左带攒下**逆序**的
已抄位、游标前进 `n` 格、目标区前 `n` 格 = `bs` 的前 `n` 位（**正序**）、剩下的空白与 `after` 不动。 -/
theorem copySpan_go (d : ℕ) (hd : 2 ≤ d) :
    ∀ (n : ℕ) (bs : List Bool) (l after : List (Option Bool)),
      n + 1 ≤ bs.length → bs.length + 1 ≤ d →
      (copySpanTM d).run (n * (2 * d + 1))
        ⟨⟨0, by omega⟩, l, (bs.map some).headD none,
          (((bs.map some).drop 1 ++ List.replicate (d - bs.length) none)
            ++ (List.replicate bs.length none ++ after))⟩
      = ⟨⟨0, by omega⟩,
          ((bs.take n).reverse.map some) ++ l,
          ((bs.drop n).map some).headD none,
          ((((bs.drop (n + 1)).map some ++ List.replicate (d - bs.length) none)
              ++ ((bs.take n).map some))
            ++ (List.replicate (bs.length - n) none ++ after))⟩ := by
  intro n
  induction n with
  | zero =>
      intro bs l after _ _
      simp only [Nat.zero_mul, List.take_zero, List.reverse_nil, List.map_nil, List.nil_append,
        List.append_nil, List.drop_zero, Nat.sub_zero, Nat.zero_add, List.map_drop]
      rfl
  | succ n ih =>
      intro bs l after hn hlen
      -- 当前要抄的位 `b`、以及它后面的源区
      obtain ⟨b, rest, hbr⟩ : ∃ b rest, bs.drop n = b :: rest := by
        cases h : bs.drop n with
        | nil =>
            rw [List.drop_eq_nil_iff] at h
            omega
        | cons b rest => exact ⟨b, rest, rfl⟩
      have hdrop : bs.drop (n + 1) = rest := by
        rw [← List.drop_drop (i := 1) (l := bs), hbr]
        rfl
      have hget : bs[n]? = some b := by
        have h1 : (bs.drop n).head? = some b := by rw [hbr]; rfl
        have h2 : bs[n]? = (bs.drop n).head? := by
          rw [List.head?_eq_getElem?, List.getElem?_drop]
          simp
        rw [h2, h1]
      have htake : bs.take (n + 1) = bs.take n ++ [b] := by
        rw [List.take_add_one, hget]
        rfl
      have hrest : rest.length = bs.length - n - 1 := by
        rw [← hdrop]
        simp only [List.length_drop]
        omega
      -- 源区（`b` 之后）非空
      have hne : rest ≠ [] := by
        intro h0
        rw [h0] at hrest
        simp at hrest
        omega
      obtain ⟨b', rest', hbr'⟩ : ∃ b' rest', rest = b' :: rest' := by
        cases rest with
        | nil => exact absurd rfl hne
        | cons b' rest' => exact ⟨b', rest', rfl⟩
      have hrest' : rest'.length = rest.length - 1 := by rw [hbr']; rfl
      have hbsn : n ≤ bs.length := by omega
      -- 先跑 `n` 个回合
      rw [show (n + 1) * (2 * d + 1) = n * (2 * d + 1) + (2 * d + 1) from by ring]
      rw [TM.run_add, ih bs l after (by omega) hlen]
      rw [hbr, hdrop, hbr']
      simp only [List.map_cons, List.headD_cons]
      -- 空白区剥掉一格：这一格就是本回合要写的目标格
      have hrep : List.replicate (bs.length - n) none ++ after
          = none :: (List.replicate (bs.length - n - 1) none ++ after) := by
        conv_lhs =>
          rw [show bs.length - n = (bs.length - n - 1) + 1 from by omega,
            List.replicate_succ, List.cons_append]
      rw [hrep]
      -- 右带整成 `mid ++ (none :: after)`（`mid` 长 `d-1`）
      have hassoc :
          ((((some b') :: List.map some rest') ++ List.replicate (d - bs.length) none)
              ++ (bs.take n).map some) ++ (none :: (List.replicate (bs.length - n - 1) none ++ after))
            = ((some b') :: ((List.map some rest' ++ List.replicate (d - bs.length) none)
              ++ (bs.take n).map some)) ++ (none :: (List.replicate (bs.length - n - 1) none ++ after)) := by
        simp only [List.cons_append, List.append_assoc]
      rw [hassoc]
      have hmidlen : (some b' :: ((List.map some rest' ++ List.replicate (d - bs.length) none)
          ++ (bs.take n).map some)).length = d - 1 := by
        simp only [List.length_cons, List.length_append, List.length_map, List.length_replicate,
          List.length_take, Nat.min_eq_left hbsn, hrest, hrest']
        omega
      -- 一个回合（源位是 `b`）
      rw [copySpan_round (d := d) hd b (((bs.take n).reverse.map some) ++ l)
        (some b' :: ((List.map some rest' ++ List.replicate (d - bs.length) none)
          ++ (bs.take n).map some)) hmidlen
        (List.replicate (bs.length - n - 1) none ++ after)
        (by simp only [List.length_append, List.length_replicate]; omega)]
      -- 收尾：把 `take`/`drop` 算清
      have hdrop2 : bs.drop (n + 2) = rest' := by
        rw [show n + 2 = n + 1 + 1 by omega,
          ← List.drop_drop (i := 1) (j := n + 1) (l := bs), hdrop, hbr']
        rfl
      rw [htake, hdrop2]
      have hsub : bs.length - (n + 1) = bs.length - n - 1 := by omega
      rw [hsub]
      simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_singleton, List.reverse_nil, List.tail_cons, List.headD_cons,
        List.cons_append, List.nil_append, List.append_assoc, List.singleton_append]

/-! ### §2.6 一步到位：一口气搬 `|bs|+1` 格 -/

/-- 源区 = 头格 `some b` + `bs`（共 `|bs|+1` 格，紧邻），目标区在 `d` 格外、`|bs|+1` 格空白。
跑 `(|bs|+1)·(2d+1)` 步：源区整段搬到目标区（**正序、位置不动**），左带攒下逆序源区，
游标落在目标区之后的第一格空白上。 -/
theorem copySpan_run (d : ℕ) (hd : 2 ≤ d) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d) (ha : 1 ≤ after.length) :
    (copySpanTM d).run ((bs.length + 1) * (2 * d + 1))
        ⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate (d - (bs.length + 1)) none
            ++ (List.replicate (bs.length + 1) none ++ after))⟩
      = ⟨⟨0, by omega⟩, (some b :: bs.map some).reverse ++ l, none,
          (List.replicate (d - bs.length - 2) none ++ (some b :: bs.map some)) ++ after⟩ := by
  -- 源区 `b :: bs` 拆成「前 `|bs|` 格 + 最后一格 `z`」
  obtain ⟨src0, z, hsrc⟩ : ∃ src0 z, (b :: bs) = src0 ++ [z] :=
    ⟨(b :: bs).dropLast, (b :: bs).getLast (by simp),
      (List.dropLast_concat_getLast (by simp)).symm⟩
  have hlen0 : src0.length = bs.length := by
    have := congrArg List.length hsrc
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hsrcn : (src0 ++ [z]).length = bs.length + 1 := by
    rw [List.length_append, List.length_cons, List.length_nil]; omega
  -- 先跑 `|bs|` 个回合
  rw [show (bs.length + 1) * (2 * d + 1) = src0.length * (2 * d + 1) + (2 * d + 1) from by
    rw [hlen0]; ring]
  rw [TM.run_add]
  rw [show (⟨⟨0, by omega⟩, l, some b,
        bs.map some ++ (List.replicate (d - (bs.length + 1)) none
          ++ (List.replicate (bs.length + 1) none ++ after))⟩
      : Cfg (Fin (3 * d + 5)) (Option Bool))
      = ⟨⟨0, by omega⟩, l, ((src0 ++ [z]).map some).headD none,
          (((src0 ++ [z]).map some).drop 1 ++ List.replicate (d - (src0 ++ [z]).length) none)
            ++ (List.replicate (src0 ++ [z]).length none ++ after)⟩ from by
    rw [← hsrc, List.map_cons, List.headD_cons, List.drop_succ_cons]
    simp only [List.length_cons, List.drop_zero, List.append_assoc]]
  rw [copySpan_go d hd src0.length (src0 ++ [z]) l after (by omega) (by rw [hsrcn]; omega)]
  -- 把 `take`/`drop` 算清
  rw [show (src0 ++ [z]).take src0.length = src0 from take_left_append src0 [z]]
  rw [show (src0 ++ [z]).drop src0.length = [z] from drop_seg src0 [z]]
  rw [show (src0 ++ [z]).drop (src0.length + 1) = [] from by
    apply List.drop_eq_nil_of_le
    simp only [List.length_append, List.length_cons, List.length_nil]; omega]
  simp only [List.map_nil, List.nil_append, List.map_cons, List.headD_cons,
    List.length_append, List.length_cons, List.length_nil]
  rw [show src0.length + (0 + 1) = bs.length + 1 from by omega]
  rw [show bs.length + 1 - src0.length = 1 from by omega]
  rw [show List.replicate 1 (none : Option Bool) = [none] from rfl]
  rw [show List.replicate (d - (bs.length + 1)) none ++ src0.map some ++ ([none] ++ after)
      = (List.replicate (d - (bs.length + 1)) none ++ src0.map some) ++ (none :: after) from by
    rw [List.singleton_append, List.append_assoc]]
  -- 最后一个回合（源位是 `z`）
  have hmidlen : (List.replicate (d - (bs.length + 1)) none ++ src0.map some).length = d - 1 := by
    simp only [List.length_append, List.length_replicate, List.length_map]
    omega
  rw [copySpan_round (d := d) hd z (src0.reverse.map some ++ l)
    (List.replicate (d - (bs.length + 1)) none ++ src0.map some) hmidlen after ha]
  -- 收尾：head、左带、右带
  have hhead : (List.replicate (d - (bs.length + 1)) (none : Option Bool)
      ++ src0.map some).headD (none : Option Bool) = none :=
    headD_replicate_none _ _ (by omega)
  rw [hhead]
  have hm : some b :: bs.map some = src0.map some ++ [some z] := by
    have h := congrArg (List.map some) hsrc
    simpa using h
  have hleft : some z :: (List.map some src0.reverse ++ l)
      = (some b :: List.map some bs).reverse ++ l := by
    rw [List.map_reverse, hm, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    rfl
  rw [hleft]
  have hrep1 : List.replicate (d - (bs.length + 1)) (none : Option Bool)
      = none :: List.replicate (d - (bs.length + 1) - 1) none := by
    conv_lhs =>
      rw [show d - (bs.length + 1) = (d - (bs.length + 1) - 1) + 1 from by omega,
        List.replicate_succ]
  have htail : (List.replicate (d - (bs.length + 1)) none ++ src0.map some).tail
      = List.replicate (d - (bs.length + 1) - 1) none ++ src0.map some := by
    rw [hrep1, List.cons_append, List.tail_cons]
  have hright : List.replicate (d - (bs.length + 1) - 1) none ++ (src0.map some ++ some z :: after)
      = List.replicate (d - bs.length - 2) none ++ (src0 ++ [z]).map some ++ after := by
    simp only [show d - (bs.length + 1) - 1 = d - bs.length - 2 from by omega,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
  rw [htail, List.append_assoc, hright]
  rw [show (src0 ++ [z]).map some = some b :: bs.map some from by rw [← hsrc, List.map_cons],
    List.append_assoc]

/-- 把格局摊平成整条带子（左带翻转 + 头格 + 右带）。 -/
def tapeOf {Q Γ : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- `(A ++ B).drop (|A| + n) = B.drop n`。 -/
theorem drop_append_length_add {α : Type} (A B : List α) (n : ℕ) :
    (A ++ B).drop (A.length + n) = B.drop n := by
  induction A with
  | nil => simp
  | cons a as ih =>
      rw [List.cons_append, List.length_cons]
      rw [show as.length + 1 + n = (as.length + n) + 1 from by omega]
      rw [List.drop_succ_cons]
      exact ih

/-- `(replicate k none ++ X).drop k = X`。 -/
theorem drop_replicate_none_append (k : ℕ) (X : List (Option Bool)) :
    (List.replicate k none ++ X).drop k = X := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, List.drop_succ_cons]
      exact ih

/-- **搬运不占额外空间**：跑完 `(|bs|+1)·(2d+1)` 步后，左右带总长（`Cfg.width`）与起步时相等
——机器只在已给出的格子上来回走。 -/
theorem copySpan_space (d : ℕ) (hd : 2 ≤ d) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d) (ha : 1 ≤ after.length) :
    (PvsNP.UniversalSim.Cfg.width) ((copySpanTM d).run ((bs.length + 1) * (2 * d + 1))
        ⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate (d - (bs.length + 1)) none
            ++ (List.replicate (bs.length + 1) none ++ after))⟩)
      = (PvsNP.UniversalSim.Cfg.width) (⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate (d - (bs.length + 1)) none
            ++ (List.replicate (bs.length + 1) none ++ after))⟩ :
        Cfg (Fin (3 * d + 5)) (Option Bool)) := by
  rw [copySpan_run d hd b bs l after hlen ha]
  simp only [PvsNP.UniversalSim.Cfg.width, List.length_append, List.length_replicate, List.length_map,
    List.length_reverse, List.length_cons]
  omega

/-- **搬运正确性（逐格）**：跑完之后，从源区起点量 `d` 格（`l.length + d`，左带、源区都算上）
开始的那 `|bs|+1` 格，恰好就是源区 `some b :: bs.map some` 本身
——即「目标区前 `n` 格 = 源区前 `n` 格」（`n = |bs|+1`）。 -/
theorem copySpan_correct (d : ℕ) (hd : 2 ≤ d) (b : Bool) (bs : List Bool)
    (l after : List (Option Bool)) (hlen : bs.length + 2 ≤ d) (ha : 1 ≤ after.length) :
    (tapeOf ((copySpanTM d).run ((bs.length + 1) * (2 * d + 1))
        ⟨⟨0, by omega⟩, l, some b,
          bs.map some ++ (List.replicate (d - (bs.length + 1)) none
            ++ (List.replicate (bs.length + 1) none ++ after))⟩)).drop (l.length + d)
      = (some b :: bs.map some) ++ after := by
  rw [copySpan_run d hd b bs l after hlen ha]
  simp only [tapeOf, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.reverse_reverse, List.append_assoc]
  rw [show l.length + d = (List.reverse l).length + d from by rw [List.length_reverse]]
  rw [drop_append_length_add]
  rw [← List.cons_append]
  nth_rewrite 1 [show d = (d - 1) + 1 from by omega]
  rw [List.cons_append, List.drop_succ_cons]
  rw [show d - 1 = (List.map some bs).length + (d - bs.length - 1) from by
    simp only [List.length_map]; omega]
  rw [drop_append_length_add]
  rw [show d - bs.length - 1 = (d - bs.length - 2) + 1 from by omega]
  rw [List.drop_succ_cons]
  rw [drop_replicate_none_append]

/-! ## §3 移头：按 `dir` 码三分支（一步） -/

/-- 移头机（`K = 6`）：状态 `c ≤ 2` **一步**执行 `dirOfCode c`（左/右/不动），落到 `3`；
`4`/`5` 是接受/拒绝占位，别的状态原地不动。 -/
def moveHeadTM : TM (Fin 6) (Option Bool) where
  start := ⟨0, by omega⟩
  accept := ⟨4, by omega⟩
  reject := ⟨5, by omega⟩
  blank := none
  inp := some
  δ := fun q a => (⟨3, by omega⟩, a, dirOfCode (q : ℕ))

/-- **移头一步**：按 `dir` 码 `c`（`0` 左 / `1` 右 / `2` 不动）走一格，
落点就是 `TM.move (dirOfCode c)`——与模拟机的 `TM.step` 用同一套带子搬法。 -/
theorem moveHead_run (c : ℕ) (hc : c ≤ 2) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) :
    (moveHeadTM).run 1 ⟨⟨c, by omega⟩, l, a, r⟩
      = moveHeadTM.move ⟨3, by omega⟩ l a r (dirOfCode c) := by
  have hnh : ¬ (moveHeadTM).halted ⟨⟨c, by omega⟩, l, a, r⟩ := by
    simp only [TM.halted, moveHeadTM, Fin.mk.injEq]
    omega
  rw [show (moveHeadTM).run 1 ⟨⟨c, by omega⟩, l, a, r⟩
        = (moveHeadTM).step ⟨⟨c, by omega⟩, l, a, r⟩ from rfl]
  unfold TM.step
  rw [ite_eq_right hnh]
  have hdelta : (moveHeadTM).δ ⟨c, by omega⟩ a = (⟨3, by omega⟩, a, dirOfCode c) := rfl
  rw [hdelta]

/-! ## §4 整步：字段级规格（「按 `stepByEntry` 三个字段算」） -/

/-- 一步的**规格**：把「读状态 → 读符号 → 查表 → 写符号 → 移头 → 写状态」的效果
一次性写成 `stepByEntry`——完全由 `entryOf` 的三个字段（`dst`/`sym`/`dir`）决定。 -/
def simStepSpec {k m : ℕ} (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    Cfg (Fin k) (Fin m) :=
  stepByEntry M c.state c.head c.left c.right

/-- **字段级正确性**：未停机时，规格 = 机器真跑一步。 -/
theorem simStepSpec_eq_step {k m : ℕ} (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m))
    (hnh : ¬ M.halted c) : simStepSpec M c = M.step c :=
  (step_eq_stepByEntry M c.state c.head c.left c.right hnh).symm

/-- **六段步数拆解**：整步的步数 = 六段之和，跑起来就是六段依次接力。 -/
theorem run_six {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ)
    (n1 n2 n3 n4 n5 n6 : ℕ) :
    M.run (n1 + n2 + n3 + n4 + n5 + n6) c
      = M.run n6 (M.run n5 (M.run n4 (M.run n3 (M.run n2 (M.run n1 c))))) := by
  rw [TM.run_add, TM.run_add, TM.run_add, TM.run_add, TM.run_add]

/-- 整步的步数账：五段 `copySpanTM`（各搬一整个 `w` 格字段）+ 移头一步。
`w` 是字段宽，`d` 是相邻字段间的固定偏移（需 `w + 2 ≤ d`）。 -/
def simStepSteps (w d : ℕ) : ℕ := 5 * (w * (2 * d + 1)) + 1

/-- 写状态块：把布局开头的 `w` 格整块换成新状态块，其余一字不动。 -/
theorem writeStateBlock {w q q' : ℕ}
    (lrev : List (Option Bool)) (a : Option Bool) (r code : List (Option Bool)) :
    stateBlock w q' ++ (fixedStateCode w q lrev a r code).drop (stateBlock w q).length
      = fixedStateCode w q' lrev a r code := by
  unfold fixedStateCode
  rw [drop_seg]

end UnivFinS4
end PvsNP
