/-
# L7dw · Savitch 第三刀：`Cfg.space → doublingSpace` 的位到带格桥

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## `Cfg.space` 数的是什么（先读，别假设）

`PvsNP/SpaceSim.lean:24` 的定义**逐字**是

```
def Cfg.space (c : Cfg Q Γ) : ℕ := c.left.length + 1 + c.right.length
```

即 **整条带**：读写头左边的格数 + 头所在那一格（`+1`）+ 右边的格数。
**不是**只数左带或只数右带，而是「左 + 头格 + 右」。

## 栈机带面怎么对上（换算公式）

`SavitchStackTM.MSt` 三件事：`stack`（栈面，最近格在前）、`scratch`（草稿段）、
`pend`（本相位待写队列）。把它装成标准格局 `Cfg` 时：

* `stack` → `Cfg.left`（同为 nearest-cell-first 约定）；
* `scratch` → `Cfg.right`;
* 头格取一个固定符号（这里用 `SG.bl`）；
* **`pend` 不上带**：按交接卡，它是有限状态里的待写队列（下一层把它编码进 `Q`）。
  所以它**不该**计入 `Cfg.space`，本文件的换算也**不**数它。

于是换算公式是

```
spaceOfStack s = s.stack.length + 1 + s.scratch.length = Cfg.space (toCfg s)
```

与 `Cfg.space` 的口径**逐字一致**（`spaceOfStack_eq`，`rfl` 级）。**没有差**：
`Cfg.space` 数整条带（左 + 头 + 右），这里三项恰好对应 `stack + 头格 + scratch`。

## 空间账（Savitch 的 `O(log² n)`）

`downRun` 每层压一帧 `frameWidth n = frameBits n + 1` 格，`scratch` 全程不动。
从空栈、空草稿起下潜 `d` 层：

```
Cfg.space = d * (frameBits n + 1) + 1        （downRun_space_closed）
```

而 `doublingSpace d n = (d + 1) * (frameBits n + 1)`，比它多一整帧的控制位，
所以 `Cfg.space ≤ doublingSpace d n`（`space_of_downRun_empty`）。
取满深 `d = doublingDepth n` 即 Savitch 预算 `doublingSpace (doublingDepth n) n`，
再由 `doublingSpace_log_sq` 收成 `4 (log₂ n + 2)²`。
-/

import PvsNP.SavitchStackTM
import PvsNP.SpaceSim

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchSpaceBridge

open SavitchStackTM

/-! ## §1 栈带面 → `Cfg.space` 的换算 -/

/-- **栈机带面占格数**，口径 = `Cfg.space`（`left + 1 + right`）。
`pend` 在有限状态里，不数。 -/
def spaceOfStack (s : MSt) : ℕ := s.stack.length + 1 + s.scratch.length

/-- 把栈带面装成标准格局：`stack → left`、头格记 `bl`、`scratch → right`。 -/
def toCfg (s : MSt) : Cfg Unit SG := ⟨(), s.stack, SG.bl, s.scratch⟩

/-- **换算公式（逐字对齐）**：`spaceOfStack` 就是 `Cfg.space`，`rfl` 级。 -/
theorem spaceOfStack_eq (s : MSt) : spaceOfStack s = Cfg.space (toCfg s) := rfl

/-- 小自检：`stack = [md]`、头格、空右带 ⇒ 2 格。 -/
example : spaceOfStack (⟨[], [SG.md], []⟩) = 2 := rfl

/-! ## §2 带面轨迹：`downRun` 不动 `scratch`，栈上恰 `d` 帧 -/

/-- **`downRun` 保持草稿段不动**（压帧/擦相都不碰 `scratch`）。 -/
theorem downRun_scratch (n l r c d : ℕ) (s : MSt) :
    (downRun n l r c d s).scratch = s.scratch := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
      rw [downRun_succ, (push_run n l r c (downRun n l r c d s)).2.2]
      exact ih s

/-- **`Cfg.space` 闭式**：从空栈、空草稿起下潜 `d` 层，带面恰 `d * (frameBits n + 1) + 1` 格。 -/
theorem downRun_space_closed (n l r c d : ℕ) :
    Cfg.space (toCfg (downRun n l r c d ⟨[], [], []⟩))
      = d * (frameBits n + 1) + 1 := by
  rw [← spaceOfStack_eq]
  unfold spaceOfStack
  rw [downRun_stack n l r c d ⟨[], [], []⟩,
      downRun_scratch n l r c d ⟨[], [], []⟩]
  simp only [List.length_append, List.length_nil, Nat.add_zero]
  rw [downRun_cells]

/-- `d = 0` 的边界：只有头格，共 1 格。 -/
example : Cfg.space (toCfg (downRun 4 0 0 0 0 ⟨[], [], []⟩)) = 1 := by
  rw [downRun_space_closed]; simp

/-! ## §3 预算：`Cfg.space ≤ doublingSpace` -/

/-- **单深度入预算**：下潜 `d` 层后 `Cfg.space ≤ doublingSpace d n`。
账：`d (frameBits+1) + 1 ≤ (d+1)(frameBits+1)`——多出的那一整帧就是控制位。 -/
theorem space_of_downRun_empty (n l r c d : ℕ) :
    Cfg.space (toCfg (downRun n l r c d ⟨[], [], []⟩)) ≤ doublingSpace d n := by
  rw [downRun_space_closed]
  unfold doublingSpace
  rw [Nat.succ_mul]
  have h1 : 1 ≤ frameBits n + 1 := by omega
  omega

/-- **验收定理**：栈机在任意深度 `d ≤ doublingDepth n` 处，`Cfg.space ≤ doublingSpace`。
取整条递归的预算 `doublingSpace (doublingDepth n) n`（`doublingSpace` 对首参单调）。 -/
theorem space_le_doubling (n l r c d : ℕ) (hd : d ≤ doublingDepth n) :
    Cfg.space (toCfg (downRun n l r c d ⟨[], [], []⟩))
      ≤ doublingSpace (doublingDepth n) n := by
  refine le_trans (space_of_downRun_empty n l r c d) ?_
  unfold doublingSpace
  exact Nat.mul_le_mul (Nat.succ_le_succ hd) (le_refl (frameBits n + 1))

/-! ## §4 整条路径收口：Savitch `O(log² n)` -/

/-- **Savitch 空间上界（整条 `depthLoop` 路径一条定理）**：
下潜到 `doublingDepth n` 层，带面 `Cfg.space` 既 ≤ `doublingSpace (doublingDepth n) n`，
也 ≤ `4 (log₂ n + 2)²`，即 `O(log² n)`。 -/
theorem savitch_space_bound (n l r c : ℕ) :
    Cfg.space (toCfg (downRun n l r c (doublingDepth n) ⟨[], [], []⟩))
        ≤ doublingSpace (doublingDepth n) n
    ∧ Cfg.space (toCfg (downRun n l r c (doublingDepth n) ⟨[], [], []⟩))
        ≤ 4 * (Nat.log2 n + 2) * (Nat.log2 n + 2) := by
  refine ⟨space_le_doubling n l r c (doublingDepth n) le_rfl, ?_⟩
  exact le_trans (space_le_doubling n l r c (doublingDepth n) le_rfl)
    (doublingSpace_log_sq n)

/-! ## §5 公理自检 -/

#print axioms spaceOfStack_eq
#print axioms downRun_scratch
#print axioms downRun_space_closed
#print axioms space_of_downRun_empty
#print axioms space_le_doubling
#print axioms savitch_space_bound

end SavitchSpaceBridge
end PvsNP
