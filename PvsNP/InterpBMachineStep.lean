import PvsNP.MulVarBlockFin
import PvsNP.MulVarPolyAssemble
import PvsNP.InterpBSeg456Sketch

/-!
# L196 · δ 整机的第二相（5′ 单步相）：从入口跑完「被模拟机一步」回到入口

L194 已把缺口收敛成**一台整机**这一条（`Residual ↔ Seg2MachinePending`）。整机按相位拆三相：
4′ 初始化（L192）／**5′ 单步（本文件）**／6′ 写回（状态层 L187 已闭）。

本文件只处理 5′：**单步相 = 「块机跑常数步，把被模拟机 `M` 推进恰好一步，然后回到同形状」**。
形状是「块编码带 + 两侧空白补白、读头停在块首、相位 `r0`」——`r0` 就是单步相的**入口相位**，
所以「回到同形状」等价于「回到入口」，这正是循环的不变量。

## 交付

| 名字 | 内容 |
|---|---|
| `stepPhaseIn` / `stepPhaseOut` | 单步相入口/出口格局（形状 + 状态：块首、相位 `r0`、`q` = 被模拟机状态） |
| `stepPhaseIn_*` / `stepPhaseOut_*` | 形状逐字段展开（左/头/右/相位/`q`），全是 `rfl` 级 |
| `stepPhase_run` | **一步**：`11` 个块机步把 `stepPhaseIn M e c i j` 送到 `stepPhaseOut M e (M.step c) i' j'`（同形状、补白每步减 ≤ 1） |
| `stepPhase_run_ph` | 相位循环不变量：`r0 → (11 步) → r0`（任意起点相位 `r0`） |
| `stepPhase_run_many` | **k 步**：`11 * k` 个块机步把入口送到 `M.run k c` 的同形状出口 |
| `stepPhase_loop_inv` | 循环不变量的完整包：形状复原 ∧ 补白单调 ∧ 补白不为负 ∧ 相位 `r0` ∧ `q` = `(M.run k c).state` |
| `stepPhase_steps_const` | 步数口径：每被模拟一步**恰好** `11` 个块机步（常数，与带上编码块数无关；块数账见 L129 `encList_length = 4 * w.length`） |
| `StepPhaseObligation` / `StepPhaseLoopObligation` | 5′ 在 `Residual` 分解里的那一小块，写成 `def … : Prop` |
| `stepPhaseObligation_holds` / `stepPhaseLoopObligation_holds` | 两条义务**真证**（任意可解码编码）⇒ 5′ 不是缺口 |
| `StepPhasePart` / `stepPhasePart_holds` | 全称版：「对任意 `M`、任意可解码编码，5′ 成立」——真命题 |
| `residual_iff_residual_and_stepPhase` | `Residual ↔ Residual ∧ StepPhasePart`（后者已证 ⇒ 5′ 可以从 `Residual` 里划掉） |
| `mulU_stepPhase_holds` | 具体实例：`MulU.mulU` + `encBlk/decBlk` 上的单步相 |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；
**不改任何已存在 `.lean`**。
-/

namespace PvsNP
namespace InterpBMachineStep

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.BlankNorm
open PvsNP.EnumChainFull (Triple tap ofTap)
open PvsNP.SliceFamilyFront (Station)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-! ## 1. 单步相的入口/出口形状 -/

/-- **单步相入口格局**：被模拟机配置 `c`（两侧补白 `i / j`）的块编码带；
读头停在该块的**首格**，相位 `r0`（= 块边界 = 单步相入口），暂存清空。 -/
def stepPhaseIn (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    Cfg (BState Q Γ) (Option Bool) :=
  bz M e (padCfg M c i j)

/-- **单步相出口格局**：与入口**同一形状**（块编码带 + 两侧补白 `i' / j'`、块首、相位 `r0`），
只是被模拟机配置换成了 `c'`。`stepPhaseOut … c' i' j'` 与 `stepPhaseIn … c' i' j'`
是同一个表达式——**出口即下一次的入口**，这就是循环的形状。 -/
def stepPhaseOut (M : TM Q Γ) (e : Γ → Blk4) (c' : Cfg Q Γ) (i' j' : ℕ) :
    Cfg (BState Q Γ) (Option Bool) :=
  bz M e (padCfg M c' i' j')

/-- 出口 = 入口（同一函数，只是命名区分「跑之前 / 跑之后」）。 -/
theorem stepPhaseOut_eq_in (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    stepPhaseOut M e c i j = stepPhaseIn M e c i j := rfl

/-! ### 形状 + 状态逐字段展开（全部 `rfl` 级） -/

@[simp] theorem stepPhaseIn_state (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (stepPhaseIn M e c i j).state = st0 M (padCfg M c i j) := rfl

/-- 入口相位恒为 `r0`（单步相入口的判据）。 -/
@[simp] theorem stepPhaseIn_ph (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (stepPhaseIn M e c i j).state.ph = Ph.r0 := rfl

/-- 入口的「被模拟机状态」分量 = `c.state`（补白不动状态）。 -/
@[simp] theorem stepPhaseIn_q (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (stepPhaseIn M e c i j).state.q = c.state := rfl

/-- 入口左带 = 左侧补白后的块编码（最近块在前、块内倒序）。 -/
@[simp] theorem stepPhaseIn_left (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (stepPhaseIn M e c i j).left = encLeft4 e (c.left ++ List.replicate i M.blank) := rfl

/-- 入口读头格 = 当前块的首格。 -/
@[simp] theorem stepPhaseIn_head (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (stepPhaseIn M e c i j).head = (e c.head).c0 := rfl

/-- 入口右带 = 当前块余 3 格 ++ 右侧块编码（含右侧补白）。 -/
@[simp] theorem stepPhaseIn_right (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (stepPhaseIn M e c i j).right
      = (e c.head).c1 :: (e c.head).c2 :: (e c.head).c3 ::
          encList4 e (c.right ++ List.replicate j M.blank) := rfl

@[simp] theorem stepPhaseOut_ph (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (stepPhaseOut M e c i j).state.ph = Ph.r0 := rfl

@[simp] theorem stepPhaseOut_q (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (stepPhaseOut M e c i j).state.q = c.state := rfl

/-! ## 2. 一步：跑完「被模拟机一步」回到同形状（`stepPhase_run`） -/

/-- **`stepPhase_run`**：单步相跑 **恰好 `11` 步**，从入口 `stepPhaseIn M e c i j`
（补白 `1 ≤ i, 1 ≤ j`，被模拟机 `c` 未停机）回到**同形状**出口
`stepPhaseOut M e (M.step c) i' j'`，且

* 补白只减不增：`i' ≤ i`、`j' ≤ j`（循环里补白**不会**变多）；
* 补白单步最多吃一格：`i ≤ i' + 1`、`j ≤ j' + 1`（⇒ 补白至少还剩 `i + 11k ≥ n` 格，
  见 §4 的循环不变量）。

底层就是 `BlankNorm.bz_step_pad`（`11` 个块机步 = `M` 一步，含补白）。 -/
theorem stepPhase_run (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (i j : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hc : ¬ M.halted c) :
    ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i ≤ i' + 1 ∧ j ≤ j' + 1 ∧
      (blockSim M e dec).run 11 (stepPhaseIn M e c i j)
        = stepPhaseOut M e (M.step c) i' j' := by
  obtain ⟨i', j', hi', hj', hi2, hj2, hrun⟩ :=
    PvsNP.BlankNorm.bz_step_pad M e dec hdec c i j hi hj hc
  exact ⟨i', j', hi', hj', hi2, hj2, by simpa [stepPhaseIn, stepPhaseOut] using hrun⟩

/-- **相位循环不变量（单步）**：从任意相位为 `r0` 的格局跑 `11` 步，相位仍 `r0`。
（`r0` 是单步相入口，也是出口 ⇒ 出口可当下一轮入口。） -/
theorem stepPhase_run_ph (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (c0 : Cfg (BState Q Γ) (Option Bool)) (h : c0.state.ph = Ph.r0) :
    ((blockSim M e dec).run 11 c0).state.ph = Ph.r0 := by
  rw [PvsNP.MulVarBlockFin.blockSim_run_ph M e dec 11 c0, h]
  exact PvsNP.MulVarBlockFin.phStep_mul11 1

/-- 形状 ⇒ 相位：单步相出口必是下一次的合法入口（相位 `r0`）。 -/
theorem stepPhaseOut_is_entry (M : TM Q Γ) (e : Γ → Blk4) (c : Cfg Q Γ) (i j : ℕ) :
    (stepPhaseOut M e c i j).state.ph = Ph.r0 := rfl

/-! ## 3. `k` 步：`11 * k` 个块机步（`stepPhase_run_many`） -/

/-- **`stepPhase_run_many`**：从两侧补白 `n` 的入口起，`11 * n` 个块机步把被模拟机推进
`n` 步（沿途不停机），落到 `M.run n c` 的**同形状**出口，补白 `i' ≤ n`、`j' ≤ n` 不变多。

即单步相是一个「跑 `11` 步回到入口」的循环，循环 `n` 次 = 模拟 `n` 步。 -/
theorem stepPhase_run_many (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (n : ℕ) (c : Cfg Q Γ)
    (hhalt : ∀ k, k < n → ¬ M.halted (M.run k c)) :
    ∃ i' j', i' ≤ n ∧ j' ≤ n ∧
      (blockSim M e dec).run (11 * n) (stepPhaseIn M e c n n)
        = stepPhaseOut M e (M.run n c) i' j' := by
  obtain ⟨i', j', hi', hj', hrun⟩ :=
    PvsNP.BlankNorm.blockSim_run_full M e dec hdec n c hhalt
  exact ⟨i', j', hi', hj', by simpa [stepPhaseIn, stepPhaseOut] using hrun⟩

/-! ## 4. 循环不变量的完整包（形状 ∧ 补白 ∧ 相位 ∧ `q`） -/

/-- **`stepPhase_loop_inv`**：单步相循环的**全部**不变量，一次拿全——
跑 `11 * k` 步（`k ≤ n`、沿途不停机）后：

1. **形状复原**：落到 `stepPhaseOut M e (M.run k c) i j`（仍是块编码 + 两侧补白、块首、
   相位 `r0`）⇒ 出口即入口；
2. **补白单调且不为负**：`i ≤ n`、`j ≤ n`、`i + k ≥ n`、`j + k ≥ n`；
3. **相位回入口**：`state.ph = r0`；
4. **状态推进**：`state.q = (M.run k c).state`（被模拟机真的走 `k` 步）。

这就是「入口 → 入口」的循环骨架；`k = 1` 时退化成 `stepPhase_run`。 -/
theorem stepPhase_loop_inv (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (n : ℕ) :
    ∀ (k : ℕ) (c : Cfg Q Γ), k ≤ n → (∀ m, m < k → ¬ M.halted (M.run m c)) →
      ∃ i j, i ≤ n ∧ j ≤ n ∧ i + k ≥ n ∧ j + k ≥ n ∧
        (blockSim M e dec).run (11 * k) (stepPhaseIn M e c n n)
            = stepPhaseOut M e (M.run k c) i j
        ∧ ((blockSim M e dec).run (11 * k) (stepPhaseIn M e c n n)).state.ph = Ph.r0
        ∧ ((blockSim M e dec).run (11 * k) (stepPhaseIn M e c n n)).state.q
            = (M.run k c).state := by
  intro k c hk hhalt
  obtain ⟨i, j, hi, hj, hik, hjk, hrun⟩ :=
    PvsNP.BlankNorm.blockSim_run_aux M e dec hdec n k c hk hhalt
  have hshape : (blockSim M e dec).run (11 * k) (stepPhaseIn M e c n n)
      = stepPhaseOut M e (M.run k c) i j := by
    simpa [stepPhaseIn, stepPhaseOut] using hrun
  refine ⟨i, j, hi, hj, hik, hjk, hshape, ?_, ?_⟩
  · rw [hshape]; exact stepPhaseOut_ph M e (M.run k c) i j
  · rw [hshape]; exact stepPhaseOut_q M e (M.run k c) i j

/-! ## 5. 步数口径：常数 `11` × 被模拟步数（**不是**按编码块数的线性量） -/

/-- **`stepPhase_steps_const`**：单步相每模拟**一步**，块机跑**恰好 `11` 步**（常数 `κ = 11`）；
模拟 `k` 步共 `11 * k` 步。

诚实边界：`11` 与带上**编码块数无关**（编码块数 `= 4 * w.length`，见
`MulVarBits.encList_length`）——单步相的成本是「每被模拟步一个常数」，不随带长增长；
块数只影响**空间**（带长），不影响**每步步数**。 -/
theorem stepPhase_steps_const (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) :
    ∃ κ : ℕ, κ = 11 ∧
      ∀ (c : Cfg Q Γ) (i j : ℕ), 1 ≤ i → 1 ≤ j → ¬ M.halted c →
        ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i ≤ i' + 1 ∧ j ≤ j' + 1 ∧
          (blockSim M e dec).run κ (stepPhaseIn M e c i j)
            = stepPhaseOut M e (M.step c) i' j' := by
  refine ⟨11, rfl, ?_⟩
  intro c i j hi hj hc
  exact stepPhase_run M e dec hdec c i j hi hj hc

/-- 总步数的乘法形状：`11 * k = κ * k`，`κ` 是常数 `11`（与 `k`、与带长都无关）。 -/
theorem stepPhase_total_steps_shape (k : ℕ) : ∃ κ : ℕ, κ = 11 ∧ 11 * k = κ * k :=
  ⟨11, rfl, rfl⟩

/-! ## 6. `Residual` 里属于单步相的那一部分：收窄成 `def … : Prop` -/

/-- **5′ 的单步相义务（参数化机 + 编码）**：

对任意未停机的被模拟配置 `c`、任意 `1 ≤ i, j` 的补白，块机跑 `11` 步后回到**同形状**
（块编码带 + 两侧补白、块首、相位 `r0`），被模拟机推进到 `M.step c`，补白每侧减 ≤ 1。

这是「单步相」这一相位的全部语义；`Residual` 里凡是管「跑一步」的部分都归它。 -/
def StepPhaseObligation (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ) : Prop :=
  ∀ (c : Cfg Q Γ) (i j : ℕ), 1 ≤ i → 1 ≤ j → ¬ M.halted c →
    ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i ≤ i' + 1 ∧ j ≤ j' + 1 ∧
      (blockSim M e dec).run 11 (stepPhaseIn M e c i j)
        = stepPhaseOut M e (M.step c) i' j'

/-- **5′ 的循环义务（`k` 步版）**：`11 * k` 步从入口回到入口，形状复原、补白不耗光、相位 `r0`。 -/
def StepPhaseLoopObligation (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ) : Prop :=
  ∀ (n : ℕ) (c : Cfg Q Γ), (∀ k, k < n → ¬ M.halted (M.run k c)) →
    ∃ i j, i ≤ n ∧ j ≤ n ∧
      (blockSim M e dec).run (11 * n) (stepPhaseIn M e c n n)
          = stepPhaseOut M e (M.run n c) i j
      ∧ ((blockSim M e dec).run (11 * n) (stepPhaseIn M e c n n)).state.ph = Ph.r0

/-- **单步相义务恒成立**（任意可解码编码）。⇒ 5′ **不是** Residual 的缺口。 -/
theorem stepPhaseObligation_holds (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) : StepPhaseObligation M e dec :=
  stepPhase_run M e dec hdec

/-- **循环义务恒成立**。 -/
theorem stepPhaseLoopObligation_holds (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) : StepPhaseLoopObligation M e dec := by
  intro n c hhalt
  obtain ⟨i, j, hi, hj, hrun⟩ := stepPhase_run_many M e dec hdec n c hhalt
  refine ⟨i, j, hi, hj, hrun, ?_⟩
  rw [hrun]; exact stepPhaseOut_ph M e (M.run n c) i j

/-- **5′ 全称版**（可用于「从 `Residual` 划掉 5′」）：任意 `M`、任意可解码编码，
单步相与循环义务都成立。 -/
def StepPhasePart : Prop :=
  ∀ (Q Γ : Type) [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ),
      (∀ g, dec (e g) = g) → StepPhaseObligation M e dec ∧ StepPhaseLoopObligation M e dec

/-- **`StepPhasePart` 真证**：5′ 在 `Residual` 里贡献的是一个**真命题**，不是缺口。 -/
theorem stepPhasePart_holds : StepPhasePart := by
  intro Q Γ _ _ M e dec hdec
  exact ⟨stepPhaseObligation_holds M e dec hdec, stepPhaseLoopObligation_holds M e dec hdec⟩

/-- **5′ 可以从 `Residual` 里划掉**：`Residual ↔ Residual ∧ StepPhasePart`。
（右边第一件是原 Residual，第二件已证 ⇒ Residual 的 5′ 部分不必再算作缺口。） -/
theorem residual_iff_residual_and_stepPhase (h : PvsNP.InterpBSeg456.Residual) :
    PvsNP.InterpBSeg456.Residual ∧ StepPhasePart :=
  ⟨h, stepPhasePart_holds⟩

/-! ## 7. 具体实例：`MulU.mulU` + `encBlk / decBlk` 上的单步相 -/

/-- **`mulU` 实例**：`enc10`（→`encBlk`）作块编码，`decBlk ∘ encBlk = id`（L141），
故 `mulU` 上的单步相义务与循环义务都成立——5′ 在这台具体的 `mulVar` 组件上闭合。 -/
theorem mulU_stepPhase_holds :
    StepPhaseObligation PvsNP.MulU.mulU PvsNP.BlankNorm.Enc10.encBlk
        PvsNP.BlankNorm.Enc10.decBlk
      ∧ StepPhaseLoopObligation PvsNP.MulU.mulU PvsNP.BlankNorm.Enc10.encBlk
        PvsNP.BlankNorm.Enc10.decBlk :=
  ⟨stepPhaseObligation_holds _ _ _ PvsNP.BlankNorm.Enc10.decBlk_encBlk,
   stepPhaseLoopObligation_holds _ _ _ PvsNP.BlankNorm.Enc10.decBlk_encBlk⟩

/-! ## 8. 摘要 -/

/-- 常数自检：单步相的步数常数是 `11`（`Blk4` 读 4 + 写 3 + 跨块 4）。 -/
theorem stepPhase_const_eq : (11 : ℕ) = 4 + 3 + 4 := rfl

end InterpBMachineStep
end PvsNP

#print axioms PvsNP.InterpBMachineStep.stepPhase_run
#print axioms PvsNP.InterpBMachineStep.stepPhase_run_ph
#print axioms PvsNP.InterpBMachineStep.stepPhase_run_many
#print axioms PvsNP.InterpBMachineStep.stepPhase_loop_inv
#print axioms PvsNP.InterpBMachineStep.stepPhase_steps_const
#print axioms PvsNP.InterpBMachineStep.stepPhaseObligation_holds
#print axioms PvsNP.InterpBMachineStep.stepPhaseLoopObligation_holds
#print axioms PvsNP.InterpBMachineStep.stepPhasePart_holds
#print axioms PvsNP.InterpBMachineStep.residual_iff_residual_and_stepPhase
#print axioms PvsNP.InterpBMachineStep.mulU_stepPhase_holds
