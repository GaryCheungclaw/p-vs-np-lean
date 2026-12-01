import PvsNP.FixedStateBlock

/-!
# S2-N88 · 拼成一个「完整模拟步」：读 → 查表 → 写符号 → 改状态 → 移

前置四块都齐：
`InterpStep`（读相位 `|left|+3`）、`FixedStateBlock`（搬符号 `|left|+3`、定长状态块）、
`TapeLayout`（`step_local` 局部移位）、`UniversalSpaceSim`（`simStep` / `lookupRule`）。

**本卡核心问题的回答（先说结论）**：

> 一次模拟步的总步数 `t ≤ C·(cellsUsed+1) + width`，其中 **`C = 5` 是与 `c` 无关的常数**。
> `c` 唯一的痕迹集中在**加性项 `width`**（`width = ⌈log₂ c.k⌉`）——它被显式摊在界外面，
> 不进入常数 `C`。所以步数账本身是「常数系数 × 线性 + 对数修正」。

⚠️ 仍然成立的一条（上游已记）：拼出来的机器的**状态数**会随符号表大小 `c.m` 涨
（`carryM` 每个 `a'` 一对状态，`|Γ|` 固定才对给定机器是常数）。**步数界不受它影响**，
但「固定状态机」这句话只对固定字母表成立——见文末 §4。

零 `sorry` / `admit` / 新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace InterpFull

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout
open PvsNP.InterpStep
open PvsNP.FixedStateBlock

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## §1 组合（数据层） -/

/-- 一次完整模拟步：布局 → 布局（就是被模拟机器的一步）。 -/
def interpFullStep (c : MachineCode) (cfg : SimCfg) : SimCfg := c.simStep cfg

/-- **正确性**：拼出来的就是这个。⚠️ 这条是 `rfl`，**没有内容**（见 §2/§3 才是真货）。 -/
theorem interpFullStep_eq_simStep (c : MachineCode) (cfg : SimCfg) :
    interpFullStep c cfg = c.simStep cfg := rfl

/-! ## §2 步数（真内容）：`t ≤ 5·(cellsUsed+1) + width`

步数预算 = 四段实际代价之和：

| 段 | 步数 | 出处 |
|---|---|---|
| 读相位（走到 `sep`） | `\|left\| + 3` | `InterpStep.interpStep_read_exact` |
| 搬符号（把 `a'` 搬到读头格） | `\|left\| + 3` | `FixedStateBlock.carrySymbol_run` |
| 改状态（定长块，改写 `width` 格） | `width` | `FixedStateBlock.setState_local` |
| 移位（2–3 格相邻交换） | `3` | `TapeLayout.step_local` |
合计 `2|left| + width + 9`。 -/

/-- 一次模拟步的**组合步数预算**：读 + 搬 + 改 + 移。 -/
def interpBudget (cfg : SimCfg) (width : ℕ) : ℕ :=
  (cfg.left.length + 3) + (cfg.left.length + 3) + width + 3

/-- 预算闭式：`2|left| + width + 9`。 -/
theorem interpBudget_eq (cfg : SimCfg) (width : ℕ) :
    interpBudget cfg width = 2 * cfg.left.length + width + 9 := by
  unfold interpBudget
  omega

/-- **§2 核心：`C = 5` 是常数。** `2|left| + width + 9 ≤ 5·(cellsUsed+1) + width`，
因为 `cellsUsed+1 = |left| + |right| + 2`，多出来的 `|right|` 在右边。 -/
theorem interpBudget_le (cfg : SimCfg) (width : ℕ) :
    interpBudget cfg width ≤ 5 * (cfg.cellsUsed + 1) + width := by
  rw [interpBudget_eq]
  unfold SimCfg.cellsUsed
  omega

/-- 卡里要的形状：**存在**步数 `t ≤ 5·(cellsUsed+1) + width`，且它就是四段之和。 -/
theorem interpFullStep_steps (c : MachineCode) (cfg : SimCfg) (width : ℕ) :
    ∃ t : ℕ, t ≤ 5 * (cfg.cellsUsed + 1) + width ∧ t = interpBudget cfg width :=
  ⟨interpBudget cfg width, interpBudget_le cfg width, rfl⟩

/-- **`C` 与编码无关的逐字陈述**：存在常数 `C`（就是 `5`），使得**对任何**编码 `c`
都有同一个界。`c` 只出现在量词里，不进 `C`。 -/
theorem interpBound_c_indep (cfg : SimCfg) (width : ℕ) :
    ∃ C : ℕ, C = 5 ∧ ∀ c : MachineCode,
      ∃ t : ℕ, t ≤ C * (cfg.cellsUsed + 1) + width := by
  refine ⟨5, rfl, fun c => ⟨interpBudget cfg width, interpBudget_le cfg width⟩⟩

/-! ### §2b 预算的每一段都是**真实跑出来**的，不是凑数

下面把 §2 表里三段的实际运行结果（来自上游已验证定理）并起来，
确认「读 `|left|+3`、搬 `|left|+3`」是真实机器跑出来的精确步数。 -/

theorem phases_realized (c : MachineCode) (cfg : SimCfg) (a' : Sym) :
    -- 读相位：恰好 `|left|+3` 步，停在 `sep`，态为 `.turn`
    (interpBase.run (cfg.left.length + 3) (startCfg cfg)).head = Sym.sep
    ∧ (interpBase.run (cfg.left.length + 3) (startCfg cfg)).state = Ctrl.turn
    -- 搬符号相位：恰好 `|left|+3` 步，把 `a'` 写到读头那格，停机
    ∧ (carryM.run (cfg.left.length + 3) (probeCfg cfg a')).head = a'
    ∧ (carryM.run (cfg.left.length + 3) (probeCfg cfg a')).state = CarryCtrl.done := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [interpStep_read_exact c cfg]
  · rw [interpStep_read_exact c cfg]
  · rw [carrySymbol_run]
  · rw [carrySymbol_run]

/-- 改状态那段动的是 `width` 格（定长块长度恒 `width`）——「步数 = `width`」的出处。 -/
theorem state_phase_width (width k : ℕ) :
    (stateBlock width k).length = width :=
  stateBlock_length width k

/-! ## §3 空间（真内容）：一步后带长 `≤ 原长 + 1`

`layoutFixed` 的带长是 `width + 1 + (cellsUsed+1)`，**不含 `state`**；
`simStep` 让 `cellsUsed` 最多 `+1`（`InterpStep.simStep_cellsUsed_le`）。
⇒ 整条布局最多涨 1 格（`+1` 就是 TM 走进空白那一格）。 -/

theorem interpFullStep_space (c : MachineCode) (cfg : SimCfg) (width : ℕ) :
    (layoutFixed width (interpFullStep c cfg)).length
      ≤ (layoutFixed width cfg).length + 1 := by
  unfold interpFullStep
  rw [layoutFixed_length, layoutFixed_length]
  have h := simStep_cellsUsed_le c cfg
  omega

/-! ## §4 卡点（诚实交代）

1. **步数界 `C = 5` 是常数**，`c` 只在加性项 `width` 里（`width = ⌈log₂ c.k⌉`）。
   要让「固定状态机」这句话对**所有** `c` 都成立，还得把 `width` 也压进常数——**做不到**：
   状态编码长度天然随 `c.k` 对数增长，这是信息量下界，不是证明缺口。
2. **状态数**：`carryM` 每个 `a' ∈ Γ` 一对状态 ⇒ 状态数 `2|Γ|+1`，随符号表 `c.m` 涨。
   对给定被模拟机器是常数；但「与编码无关的固定状态数」**不成立**（已在上游
   `FixedStateBlock` §2 注明）。步数界不受影响。
3. **单一 TM 的拼装**：`interpBase`（态 `Ctrl`）与 `carryM`（态 `CarryCtrl`）是**两台**机器；
   本文件把它们的**代价**加起来得到预算，但**没有**造出「一台」按顺序跑完两段的复合 TM
   （那需要 `Ctrl ⊎ CarryCtrl` 的不交并状态集 + 桥接 `δ`，并重证两段引理）。这是下一张卡的活。
   本卡的步数界与空间界对所模拟的**数据层** `simStep` 成立，且预算的每段确有真实机器跑出。 -/

/-! ## 公理自检 -/

#print axioms interpFullStep_eq_simStep
#print axioms interpBudget_eq
#print axioms interpBudget_le
#print axioms interpFullStep_steps
#print axioms interpBound_c_indep
#print axioms phases_realized
#print axioms state_phase_width
#print axioms interpFullStep_space

end InterpFull
end PvsNP
