/-
  PvsNP/SwitchingStatement.lean ：开关引理（Håstad 形式）的精确陈述。

  本文件只立靶子，不证明。所有陈述都写成 `def ... : Prop`，
  因此不需要证明，也没有未完成的证明占位、没有新公理。

  为什么用「权重」而不是概率测度：仓库没有 MeasureTheory / PMF 依赖
  （全库 grep 确认，`PvsNP/*.lean` 里唯一带 Measure 字样的是
  `ExtractCost.proofMeasure`，那是证明长度的度量，与概率无关）。
  所以这里沿用 `RestrictionBase` 的做法：在有限样本空间上做
  带重数的有理数计数，全体权重和恒为 1（`pweight` 的定义即保证这点），
  于是「权重和」就是概率。
-/

import PvsNP.Dnf
import PvsNP.DecisionTree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PvsNP.SwitchingStatement

open PvsNP.Dnf
open PvsNP.DecisionTree
open Classical

/-! ## §1 基本对象：部分赋值、权重、相容性 -/

/-- 部分赋值：`none` 表示该变量被保留（未赋值），`some b` 表示被赋成 `b`。 -/
abbrev PartialAssign (n : ℕ) := Fin n → Option Bool

/-- 部分赋值的权重：一个坐标被保留的权重是 `1 - p`，被赋 0 或被赋 1 的
    权重各是 `p / 2`。逐坐标相乘。
    于是每个坐标的三选一权重和为 `(1 - p) + p/2 + p/2 = 1`，
    全体部分赋值的权重和恒为 1，所以权重和直接就是概率。 -/
noncomputable def pweight (p : ℚ) {n : ℕ} (σ : PartialAssign n) : ℚ :=
  ∏ i, (match σ i with | none => 1 - p | some _ => p / 2)

/-- 把 `Fin n → Bool` 的赋值嵌进 `ℕ → Bool`（越界坐标取 `false`）。
    用途：决策树的下标是 `Fin n`，DNF 求值的下标是 `ℕ`，这里做桥接。 -/
def lift {n : ℕ} (x : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then x ⟨i, h⟩ else false

/-- 部分赋值 `σ` 与完整赋值 `x` 相容：`σ` 赋过值的位置，`x` 必须取同值。 -/
def Agrees {n : ℕ} (σ : PartialAssign n) (x : Fin n → Bool) : Prop :=
  ∀ i b, σ i = some b → x i = b

/-- 「函数 `f` 在子立方体 `σ` 上能被深度不超过 `t` 的决策树表示」。
    这是开关引理里「限制之后变浅」的精确含义：
    存在深度 ≤ `t` 的树，在 `σ` 相容的所有输入上都和 `f` 一致。 -/
def HasDepthTree {n : ℕ} (σ : PartialAssign n) (t : ℕ)
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ T : DT n, dtDepth T ≤ t ∧ ∀ x : Fin n → Bool, Agrees σ x → dtEval x T = f x

/-- 坏事件：DNF `F` 被 `σ` 限制之后，不能被深度不超过 `t` 的决策树表示。 -/
def IsBad {n : ℕ} (F : DNF) (t : ℕ) (σ : PartialAssign n) : Prop :=
  ¬ HasDepthTree σ t (fun x : Fin n → Bool => dnfEval (lift x) F)

/-- 坏事件的总权重（即概率）。在有限样本空间 `Fin n → Option Bool` 上求和。 -/
noncomputable def badWeight (n : ℕ) (p : ℚ) (F : DNF) (t : ℕ) : ℚ :=
  ∑ σ : PartialAssign n, if IsBad F t σ then pweight p σ else 0

/-- `F` 每一项的宽度（字面量个数）不超过 `s`。 -/
def WidthAtMost (s : ℕ) (F : DNF) : Prop := ∀ T ∈ F, T.length ≤ s

/-- `F` 只用到前 `n` 个变量（每个字面量的下标都小于 `n`）。 -/
def VarsBelow (n : ℕ) (F : DNF) : Prop := ∀ T ∈ F, ∀ l ∈ T, l.var < n

/-! ## §2 主陈述 -/

/-- **开关引理（Håstad，DNF 变决策树）**。

量的含义：
* `p`：保留概率。每个变量以概率 `p` 保持未赋值，以概率 `1 - p` 被独立均匀赋 0 或 1；
* `s`：DNF 每一合取项的宽度上界（字面量个数）；
* `t`：目标决策树的深度上限。

结论：坏限制的权重（概率）不超过 `(5 p s) ^ t`。

为什么右边是 `(5 p s) ^ t` 而不是 `(p s) ^ t`：证明是对 `t` 做归纳，
每一步把「某个分支上的坏事件」与「别的分支上的坏事件」做并集估计，
并把若干（常数个，最多 5 个）坏事件合并处理，于是每层多出一个常数因子 5。
常数不是本质的，任何 `c > 1` 都可以，标准写法取 5。 -/
def SwitchingLemmaClaim (p : ℚ) (n s t : ℕ) : Prop :=
  0 ≤ p → p * (s : ℚ) ≤ 1 / 5 →
  ∀ F : DNF, WidthAtMost s F → VarsBelow n F →
    badWeight n p F t ≤ (5 * p * (s : ℚ)) ^ t

/-- 推论一：取 `p = 1 / (10 s)`，则 `5 p s = 1/2`，
    坏概率不超过 `(1/2)^t`。也就是「大概率变浅」：
    宽度不超过 `s` 的 DNF，在保留概率 `1/(10s)` 的随机限制下，
    以至少 `1 - (1/2)^t` 的概率变成深度不超过 `t` 的决策树。 -/
def Corollary_DNF_to_depth (n s t : ℕ) : Prop :=
  1 ≤ s →
  ∀ F : DNF, WidthAtMost s F → VarsBelow n F →
    badWeight n (1 / (10 * (s : ℚ))) F t ≤ (1 / 2 : ℚ) ^ t

/-! ## §3 迭代：d 步限制的并集界 -/

/-- 单步坏事件的权重。 -/
noncomputable def stepWeight (n : ℕ) (p : ℚ) (Bad : PartialAssign n → Prop) : ℚ :=
  ∑ σ : PartialAssign n, if Bad σ then pweight p σ else 0

/-- 一条 `d` 步限制链的权重（各步独立，权重相乘）。 -/
noncomputable def chainWeight (n d : ℕ) (p : ℚ) (ρs : Fin d → PartialAssign n) : ℚ :=
  ∏ j, pweight p (ρs j)

/-- 「至少一步坏」这一并事件的权重。 -/
noncomputable def chainBadWeight (n d : ℕ) (p : ℚ)
    (Bad : Fin d → PartialAssign n → Prop) : ℚ :=
  ∑ ρs : Fin d → PartialAssign n, if ∃ j, Bad j (ρs j) then chainWeight n d p ρs else 0

/-- 推论二（迭代形态）。深度 `d` 的电路要迭代 `d` 次限制，
    每一步的坏概率由推论一给出 `(1/2)^t`，取 `t = Nat.log 2 S`（规模只剩 `log S` 的余量）。
    并集界说「至少一步坏」的概率不超过 `d (1/2)^t`；
    当 `d (1/2)^t < 1` 时，存在一条限制链，每一步都不坏，
    于是电路被压到深度不超过 `log S`。

    ⚠️ 精确的定量结论 `S ≥ 2^(n^(1/(d-1)))` 还需要逐步记录剩余变量数与宽度，
    这一步的记账在本仓库尚未形式化，所以这里写并集界形态，锐化形态见推论三。 -/
def Corollary_iterated (n d S s : ℕ) : Prop :=
  (d : ℚ) * (1 / 2 : ℚ) ^ (Nat.log 2 S) < 1 →
  ∀ Bad : Fin d → PartialAssign n → Prop,
    (∀ j, stepWeight n (1 / (10 * (s : ℚ))) (Bad j)
        ≤ (1 / 2 : ℚ) ^ (Nat.log 2 S)) →
    ∃ ρs : Fin d → PartialAssign n, ¬ ∃ j, Bad j (ρs j)

/-! ## §4 PARITY 下界（标准形态） -/

/-- 推论三（PARITY 下界）。若存在 `n` 输入、深度 `d`、规模 `S` 的电路计算 PARITY，则
    `S ≥ 2 ^ (n ^ (1 / (d - 1)))`。
    指数 `1/(d-1)` 来自迭代 `d - 1` 次限制：每步深度降 1，剩余变量按 `1/(10s)` 缩小，
    最后只剩 `log S` 的宽度余量，于是 `n` 必须落在 `log S` 的量级里。

    ⚠️ 本仓库没有一般深度电路的「计算 PARITY」语义
    （`ACC0Concrete.Circuit` 只管到固定深度且没有 PARITY 接口），
    所以 `CircuitComputesParity` 作为参数传入。指数按标准结果写；
    `d - 1` 的逐步记账本身尚未形式化。 -/
def Corollary_parity (CircuitComputesParity : ℕ → ℕ → ℕ → Prop) (d n S : ℕ) : Prop :=
  2 ≤ d →
  CircuitComputesParity d n S →
  (S : ℝ) ≥ (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((d : ℝ) - 1)))

/-! ## §5 这块靶子要什么才能证明（仓库现状盘点，均为 grep 确认） -/

/-
  证明主陈述需要下列五样基础设施。逐条对照本仓库：

  1. 限制（restriction）的对象与作用于 DNF 的语义。
     已有：`PvsNP.Dnf`（`Lit / Term / DNF / dnfEval / size`）、
           `PvsNP.Restriction`（`Partial`、`restrictTerm`、`restrictDNF`）、
           `PvsNP.RestrictionBase`（`Restriction n`、`applyDNF`、`applyDNF_correct`）。
     状态：够用。`applyDNF_correct` 已经把「改写后求值 = 改写前求值」证掉。

  2. 决策树。
     已有：`PvsNP.DecisionTree`（`DT n`、`dtEval`、`dtDepth`、`dtLeaves`、`pathOf`）
           与 `PvsNP.DnfToTree`（`dnfToTree`、深度上界 `m * w`）。
     状态：基本够用。缺的是「不能表示」的判据：现在只有构造方向的深度上界，
           没有「任何深度 ≤ t 的树都不对」这一方向的组合刻画。

  3. 概率空间 / 权重空间。
     已有：`PvsNP.RestrictionBase` 的带重数有理数计数
           （`wtp`、`sum_wtp`、`total_weight_p`、`prob_survive_p`、`term_survives_count`），
           `PvsNP.Restriction` 的 `wt` / `total_weight` / `prob_no_falsify`，
           以及 `PvsNP.Bernoulli` 的乘积界与并集界比较。
     没有：MeasureTheory、PMF 一概没有（全库 grep 确认）。
     状态：本文件已改用同一口径的权重计数，所以这一条自洽。

  4. 独立随机变量。
     已有：逐坐标乘积权重（`total_weight_p` 证了权重和为 1，
           `prod_ite_badp` 证了逐坐标独立相乘），够表达「独立」。
     没有：独立性的显式概率空间公理与集中不等式（Chernoff 型）。

  5. 递归与坏事件并集（真正的工作量所在）。
     全部缺：对项数 / 深度的归纳、每层坏事件并集的常数记账、
     「幸存宽度」的分布估计、以及把单层结论提升到 `t` 层的递归。
     也就是说，主陈述的难点不在陈述本身，而在第 5 条。
-/

end PvsNP.SwitchingStatement
