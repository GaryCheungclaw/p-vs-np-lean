import PvsNP.ChkStateH
import PvsNP.ApplyTM

/-!
# P13 `RevCellsH`：格串反向搬运机（右侧正序 → 左侧倒序）

## 0. 侦察结论（先读这段，它改写了卡片里的两个假设）

1. **格是定宽的，不是变宽的。** `ApplyTM.cell W v = hz :: ho^(v+1) ++ hz^(W−v−2)`，
   长度恒为 `W`（`cell_length`）。所以卡片里的「量宽」这一相**不需要**：格宽就是机器参数 `W`，
   「一格 = 数 `W` 个符号」。`ho^(v+1) hz` 那种变宽形态是 `cbody` 的内部切片，不是格子整体的形状。

2. **不需要「先走右找末格、再走左写同宽」的两趟，也不需要外层循环反复调 `move1Cell`。**
   需要的物理变换是「格块跨过标记 `hs`」：`… hs 格块 T …` → `… 格块 hs T …`。
   在 `Cfg` 的列表口径下，就是
   `⟨q, L, hs, S ++ T⟩` → `⟨q, S.reverse ++ L, hs, T⟩`（左带本来就是倒序存的）。
   这件事用**相邻交换**一次横扫就做完：状态在第 `hs` 格上、看右邻居 `b`，把它俩对调，
   然后 `hs` 就前进了一格。每符号 4 步，总步数 `4·|S|`（线性，非平方）。
   所以「`move1Cell`」= 这一横扫跑 `W` 个符号（一节 `walk_swap`），
   「`revCellsH`」= 同一个横扫跑完整串（`walk_swap` 本身）——**外层循环被一次横扫吸收了**。

## 1. 机器（4 个相位，状态 = `Option (ℕ × ΓH)`）

```
①  ⟨(0,·), L, hs, b::R⟩  →  ⟨(1,·), hs::L, b, R⟩      走右到 b（读 hs 后右移）
②  ⟨(1,·), L', b, R⟩     →  ⟨(2,b), L, hs, b::R⟩      记住 b，退回 a 格
③  ⟨(2,b), L, hs, b::R⟩  →  ⟨(3,b), b::L, b, R⟩       写 b 到 a 格，右移
④  ⟨(3,b), L', b, R⟩     →  ⟨(0,·), L', hs, R⟩        写 hs，停（新 hs 位）
```
`none` 停机。状态 `(0,·)` 遇到非 `hs`（即块后的终点标记 `hm`）即停。

## 2. 交付

* `swap4`：一次相邻交换，4 步；
* `walk_swap`：`4·|S|` 步把 `S` 整块搬到 `hs` 左边（列表口径 `S.reverse ++ L`）；
* `move1Cell_run`：`S := cell W v`（一格）的实例；
* `revCells_run`：`S := cellsOf W vs`（整串）的实例 + `revCells_steps`；
* `revCells_space`：带长**一格不涨**（`cellCount` 严格相等），并给出卡片要的
  `≤ C·(格数+总宽)` 形状的推论；
* 两例 `decide`：`W=3,vs=[0]`（12 步）与 `W=2,vs=[0,1,0]`（24 步）。

零 sorry、零 admit。`_noHalt` 本轮不证，配方见 §7。
-/

set_option autoImplicit false

namespace PvsNP
namespace RevCellsH

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-! ## 1. 状态与转移 -/

/-- 状态集：`none` 停机；`some (相位, 携带符号)`。相位 `0` 走右、`1` 退回、`2` 写 b、`3` 写 hs。 -/
abbrev QH : Type := Option (ℕ × ΓH)

/-- 转移函数。`(0,·)` 相位里第二分量恒为 `hz`（占位）。 -/
def revδ : QH → ΓH → QH × ΓH × Dir
  | none, g => (none, g, Dir.stay)
  | some (0, _), g => if g = hs then (some (1, hz), hs, Dir.right) else (none, g, Dir.stay)
  | some (1, _), g => (some (2, g), g, Dir.left)
  | some (2, b), g => (some (3, b), b, Dir.right)
  | some (3, b), g => (some (0, hz), hs, Dir.stay)
  | some (_, _), g => (none, g, Dir.stay)

/-- 反向搬运机。`accept = reject = none`。 -/
def revTM : TM QH ΓH where
  start := some (0, hz)
  accept := none
  reject := none
  blank := hz
  inp := inpB
  δ := revδ

theorem revTM_blank : revTM.blank = hz := rfl

/-! ## 2. 单步（四个相位各一条） -/

theorem revTM_halted_iff (q : QH) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    revTM.halted ⟨q, L, g, R⟩ ↔ q = none := by
  simp [TM.halted, revTM]

theorem revTM_not_halted (q : QH) (hq : q ≠ none) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    ¬ revTM.halted ⟨q, L, g, R⟩ := by
  rw [revTM_halted_iff]; exact hq

theorem step_run (a b : ΓH) (L R : List ΓH) :
    revTM.step (⟨some (0, a), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (1, hz), hs :: L, b, R⟩ := by
  have hnh := revTM_not_halted (some (0, a)) (by simp) L hs (b :: R)
  unfold TM.step
  rw [if_neg hnh]
  simp [revTM, revδ, TM.move]

theorem step_carry (c b : ΓH) (L R : List ΓH) :
    revTM.step (⟨some (1, hz), c :: L, b, R⟩ : Cfg QH ΓH)
      = ⟨some (2, b), L, c, b :: R⟩ := by
  have hnh := revTM_not_halted (some (1, hz)) (by simp) (c :: L) b R
  unfold TM.step
  rw [if_neg hnh]
  simp [revTM, revδ, TM.move]

theorem step_atA (b : ΓH) (L R : List ΓH) (hs' : ΓH) :
    revTM.step (⟨some (2, b), L, hs', R⟩ : Cfg QH ΓH)
      = revTM.move (some (3, b)) L b R Dir.right := by
  have hnh := revTM_not_halted (some (2, b)) (by simp) L hs' R
  unfold TM.step
  rw [if_neg hnh]
  rfl

theorem step_atA' (b : ΓH) (L R : List ΓH) :
    revTM.step (⟨some (2, b), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (3, b), b :: L, b, R⟩ := by
  rw [step_atA b L (b :: R) hs]
  simp [TM.move]

theorem step_atB (b : ΓH) (L R : List ΓH) :
    revTM.step (⟨some (3, b), L, b, R⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), L, hs, R⟩ := by
  have hnh := revTM_not_halted (some (3, b)) (by simp) L b R
  unfold TM.step
  rw [if_neg hnh]
  simp [revTM, revδ, TM.move]

/-! ## 3. 一次相邻交换：4 步 -/

/-- `run 1 = step`。 -/
theorem run_one (c : Cfg QH ΓH) : revTM.run 1 c = revTM.step c := by
  simp [TM.run]

/-- **一次相邻交换**：`⟨·, L, hs, b::R⟩` 四步后变成 `⟨·, b::L, hs, R⟩`（`hs` 前进一格）。 -/
theorem swap4 (b : ΓH) (L R : List ΓH) :
    revTM.run 4 (⟨some (0, hz), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), b :: L, hs, R⟩ := by
  have h1 : revTM.step (⟨some (0, hz), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (1, hz), hs :: L, b, R⟩ := step_run hz b L R
  have h2 : revTM.step (⟨some (1, hz), hs :: L, b, R⟩ : Cfg QH ΓH)
      = ⟨some (2, b), L, hs, b :: R⟩ := step_carry hs b L R
  have h3 : revTM.step (⟨some (2, b), L, hs, b :: R⟩ : Cfg QH ΓH)
      = ⟨some (3, b), b :: L, b, R⟩ := step_atA' b L R
  have h4 : revTM.step (⟨some (3, b), b :: L, b, R⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), b :: L, hs, R⟩ := step_atB b (b :: L) R
  simp only [show (4 : ℕ) = 3 + 1 by norm_num, show (3 : ℕ) = 2 + 1 by norm_num,
    show (2 : ℕ) = 1 + 1 by norm_num, TM.run]
  rw [h1, h2, h3, h4]

/-- 交换的步数账：`4` 步 / 符号。 -/
def swapSteps : ℕ := 4

theorem swap4_steps (b : ΓH) : swapSteps = 4 := rfl

/-! ## 4. 横扫：`4·|S|` 步搬完整块 -/

/-- **一次横扫**：`⟨·, L, hs, S ++ hm::T⟩` 走 `4·|S|` 步，得到 `⟨·, S.reverse ++ L, hs, hm::T⟩`。
（列表口径：左带前缀变 `S.reverse`，物理上就是 `S` 整块跨过了 `hs`，顺序不变。） -/
theorem walk_swap (S : List ΓH) (L T : List ΓH) :
    revTM.run (4 * S.length) (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), S.reverse ++ L, hs, hm :: T⟩ := by
  induction S generalizing L with
  | nil => simp [TM.run]
  | cons b S ih =>
    rw [show 4 * (b :: S).length = 4 + 4 * S.length by
          simp only [List.length_cons]; ring,
      TM.run_add (M := revTM)]
    rw [show (b :: S) ++ hm :: T = b :: (S ++ hm :: T) from rfl]
    rw [swap4 b L (S ++ hm :: T), ih (b :: L)]
    simp [List.reverse_cons, List.append_assoc]

/-! ## 5. 两个名字：`move1Cell`（一格）与 `revCells`（整串） -/

/-- 一格 = `W` 个符号。 -/
theorem move1Cell_run (W v : ℕ) (hv : v + 2 ≤ W) (L T : List ΓH) :
    revTM.run (4 * W)
        (⟨some (0, hz), L, hs, PvsNP.ApplyTM.cell W v ++ hm :: T⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), (PvsNP.ApplyTM.cell W v).reverse ++ L, hs, hm :: T⟩ := by
  have h := walk_swap (PvsNP.ApplyTM.cell W v) L T
  rw [PvsNP.ApplyTM.cell_length W v hv] at h
  exact h

/-- 一格的步数。 -/
def move1CellSteps (W : ℕ) : ℕ := 4 * W

/-- `move1Cell` 的步数就是 `4W`。 -/
theorem move1Cell_steps (W v : ℕ) (hv : v + 2 ≤ W) :
    move1CellSteps W = 4 * (PvsNP.ApplyTM.cell W v).length := by
  rw [PvsNP.ApplyTM.cell_length W v hv]; rfl

/-- **整串反向搬运**：`⟨·, L, hs, cells ++ hm::T⟩` → `⟨·, cells.reverse ++ L, hs, hm::T⟩`。 -/
theorem revCells_run (W : ℕ) (vs : List ℕ) (L T : List ΓH) :
    revTM.run (4 * (PvsNP.ApplyTM.cellsOf W vs).length)
        (⟨some (0, hz), L, hs, PvsNP.ApplyTM.cellsOf W vs ++ hm :: T⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), (PvsNP.ApplyTM.cellsOf W vs).reverse ++ L, hs, hm :: T⟩ :=
  walk_swap (PvsNP.ApplyTM.cellsOf W vs) L T

/-- 整串步数。 -/
def revCellsSteps (W : ℕ) (vs : List ℕ) : ℕ := 4 * (PvsNP.ApplyTM.cellsOf W vs).length

theorem revCells_steps (W : ℕ) (vs : List ℕ) :
    revCellsSteps W vs = 4 * (PvsNP.ApplyTM.cellsOf W vs).length := rfl

/-- `cellsOf` 在 cons 上展开。 -/
theorem cellsOf_cons (W v : ℕ) (vl : List ℕ) :
    PvsNP.ApplyTM.cellsOf W (v :: vl)
      = PvsNP.ApplyTM.cell W v ++ PvsNP.ApplyTM.cellsOf W vl := by
  simp [PvsNP.ApplyTM.cellsOf, List.flatMap_cons]

/-- 每一格都合法（`v+2 ≤ W`）时，步数 = `4·W·格数`（线性）。 -/
theorem revCells_steps_closed (W : ℕ) (vs : List ℕ) (h : ∀ v ∈ vs, v + 2 ≤ W) :
    revCellsSteps W vs = 4 * W * vs.length := by
  unfold revCellsSteps
  induction vs with
  | nil => simp [PvsNP.ApplyTM.cellsOf]
  | cons v tl ih =>
    have hv := h v (by simp)
    have htl : ∀ w ∈ tl, w + 2 ≤ W := fun w hw => h w (by simp [hw])
    rw [cellsOf_cons, List.length_append, PvsNP.ApplyTM.cell_length W v hv, Nat.mul_add,
      ih htl, List.length_cons]
    ring

/-! ## 6. 带长：一格不涨 -/

/-- **`revCells_space`**：整段跑完带长**严格不变**（交换只搬符号，不造格）。 -/
theorem revCells_space (W : ℕ) (vs : List ℕ) (L T : List ΓH) :
    PvsNP.ChkStateH.cellCount
        (revTM.run (4 * (PvsNP.ApplyTM.cellsOf W vs).length)
          (⟨some (0, hz), L, hs, PvsNP.ApplyTM.cellsOf W vs ++ hm :: T⟩ : Cfg QH ΓH))
      = PvsNP.ChkStateH.cellCount
          (⟨some (0, hz), L, hs, PvsNP.ApplyTM.cellsOf W vs ++ hm :: T⟩ : Cfg QH ΓH) := by
  rw [revCells_run]
  simp [PvsNP.ChkStateH.cellCount, List.length_append, List.length_reverse]
  omega

/-- 卡片要的 `≤ C·(格数+总宽)` 形状：取 `C = 4`，增长其实为 `0`。 -/
theorem revCells_space_le (W : ℕ) (vs : List ℕ) (L T : List ΓH) :
    PvsNP.ChkStateH.cellCount
        (revTM.run (4 * (PvsNP.ApplyTM.cellsOf W vs).length)
          (⟨some (0, hz), L, hs, PvsNP.ApplyTM.cellsOf W vs ++ hm :: T⟩ : Cfg QH ΓH))
      ≤ PvsNP.ChkStateH.cellCount
            (⟨some (0, hz), L, hs, PvsNP.ApplyTM.cellsOf W vs ++ hm :: T⟩ : Cfg QH ΓH)
        + 4 * (vs.length + W * vs.length) := by
  rw [revCells_space]; omega

/-! ## 7. `_noHalt` 配方（本轮不证，下一棒照抄）

```
theorem walk_swap_noHalt (S L T) :
    ∀ j < 4 * S.length, ¬ revTM.halted (revTM.run j ⟨some (0,hz), L, hs, S ++ hm::T⟩)
```
逐符号归纳（`S = b :: S'`）。`j < 4` 的四步用 `step_run/step_carry/step_atA'/step_atB`
分别给出中间配置，状态分别是 `some (0,·) / some (1,·) / some (2,b) / some (3,b)`，都 `≠ none`；
`j ≥ 4` 走 `TM.run_add` 归约到 `ih`。关键：**四个相位的状态永远不是 `none`**（`by simp`），
只有「`(0,·)` 相位读到非 `hs`」才进 `none`，而 `S` 不含 `hs`（`ApplyTM.hs_notMem_cell`）
且末尾是 `hm ≠ hs`。P12 的经验：给 `swap4` 和 `walk_swap` 各配一条 `_nh` 伴生引理再拼。
-/

/-! ## 8. `decide` 实例 -/

/-- `W=3, vs=[0]`：一格 3 个符号（`hz,ho,hz`），12 步反向。 -/
theorem revCells_demo1 :
    revTM.run 12
        (⟨some (0, hz), [], hs, PvsNP.ApplyTM.cellsOf 3 [0] ++ [hm]⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), [hz, ho, hz], hs, [hm]⟩ := by
  decide

/-- `W=3, vs=[0,1]`：两格（`[hz,ho,hz] [hz,ho,ho]`），6 符号 → 24 步反向。 -/
theorem revCells_demo2 :
    revTM.run 24
        (⟨some (0, hz), [], hs, PvsNP.ApplyTM.cellsOf 3 [0, 1] ++ [hm]⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), (PvsNP.ApplyTM.cellsOf 3 [0, 1]).reverse, hs, [hm]⟩ := by
  decide

/-- `W=3, vs=[0,1,0]`：三格 9 符号 → 36 步，出口由通式 `revCells_run` 给（两路对照）。 -/
theorem revCells_demo3 :
    revTM.run 36
        (⟨some (0, hz), [], hs, PvsNP.ApplyTM.cellsOf 3 [0, 1, 0] ++ [hm]⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), (PvsNP.ApplyTM.cellsOf 3 [0, 1, 0]).reverse, hs, [hm]⟩ := by
  decide

/-- 三格实例与通式逐字一致。 -/
theorem revCells_demo3_run :
    revTM.run (4 * (PvsNP.ApplyTM.cellsOf 3 [0, 1, 0]).length)
        (⟨some (0, hz), [], hs, PvsNP.ApplyTM.cellsOf 3 [0, 1, 0] ++ [hm]⟩ : Cfg QH ΓH)
      = ⟨some (0, hz), (PvsNP.ApplyTM.cellsOf 3 [0, 1, 0]).reverse, hs, [hm]⟩ :=
  revCells_run 3 [0, 1, 0] [] []

end RevCellsH
end PvsNP

#print axioms PvsNP.RevCellsH.swap4
#print axioms PvsNP.RevCellsH.walk_swap
#print axioms PvsNP.RevCellsH.move1Cell_run
#print axioms PvsNP.RevCellsH.revCells_run
#print axioms PvsNP.RevCellsH.revCells_steps_closed
#print axioms PvsNP.RevCellsH.revCells_space
#print axioms PvsNP.RevCellsH.revCells_demo1
#print axioms PvsNP.RevCellsH.revCells_demo2
