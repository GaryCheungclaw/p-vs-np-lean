/-
  PvsNP/OpenGaps.lean  （S2-N124 · 「还差什么」的单一事实来源）

  这个文件**不证新数学**。它只做两件事：

  1. 把散落在各文件注释里的**未完成缺口**，每一条写成 `def … : Prop`
     （只登记，不断言——沿用 `Algebrizing_not_impl_relativizing` 的惯例）；
  2. 证几条**同义反复级别**的桥：把「缺口的名字」接到库里已经机检的结论上。

  口径（先说清楚，别被文件名骗）：

  * 本仓库**没有**证明 P ≠ NP，没有证明 AW 定理，也没有把 Savitch 机检掉；
  * 相对化：`∃B, P^B ≠ NP^B` 无条件（`bgs_separation`）；
    坍缩方向 `∃A, P^A = NP^A` 只差一格 `SliceGapFor codeOracle2`；
  * 代数化：`algebrization_barrier_of_alg_collapse_world` 是**条件式**，
    前提「存在代数坍缩世界」在本库里没有任何存在性结果；
  * 查询下界：只有「差异必被问到」与平凡界 `1 ≤ 查询数 ≤ t`。

  本文件里出现的每一条 `theorem` 都是真证（`Iff.rfl` / 一次 `exact` / 一次 `simp`），
  没有一条声称「某个缺口已解决」。

  零 `sorry` / `admit` / 新 `axiom`；只新建本文件，不改任何已存在文件。
  引用的定理名都先 `grep` 过（见各条注释里的文件:行）。
-/
import PvsNP.RelativizationBarrier
import PvsNP.AlgBarrierConditional
import PvsNP.AlgOracleSpace
import PvsNP.AlgQueryLower
import PvsNP.SavitchCore

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 六块缺口（五条缺口，① 拆成三块）

每块 = 一个 `Prop`。**定义不是断言**：它们一个都没被证，也不许被当成已解决。 -/

/-- 缺口①（相对化·坍缩方向）：`SliceGapFor codeOracle2`。
    逐字含义 = 「那一族可数多个切片语言都在 PSPACE 里」（`SliceGapProbe.lean` §1 的双向机检）。

    **挡住**：`∃ A, P^A = NP^A` 的无条件化。
    已机检：`SliceGapOpen ⇒ 坍缩`（`exists_collapse_of_sliceGap`，`RelativizationBarrier.lean:182`）。 -/
def SliceGapOpen : Prop := SliceGapFor codeOracle2

/-- 缺口①-b（Savitch 抬升·递归栈机器）：给定邻接 `adj` 与「(u,v,n) 的输入编码」`encode`，
    需要一台 `SpaceDecider` 判定 `Reachable adj u v`。

    **挡住**：把 `SliceGapFor` 的每一格变成真机器（= `NPSPACE ⊆ PSPACE` 的机器层）。

    注意：这里只登记「机器存在」这一层，预算写成多项式轮廓；
    `log²` 的精确预算是缺口①-c 的账。图论核心本身已机检
    （`reachable_iff_doubling_log`、`doublingSpace_log_sq`、`stack_bits_le`，`SavitchCore.lean`）。 -/
def SavitchStackMachineOpen (adj : ℕ → List ℕ) (encode : ℕ → ℕ → ℕ → List Bool) : Prop :=
  ∃ s : SpaceDecider, ∀ (u v n : ℕ), u < n → v < n →
    (acceptsInSpace s.M (encode u v n) ((encode u v n).length ^ s.d + s.d) = true
      ↔ Reachable adj u v)

/-- 缺口①-c（空间账的桥）：`spaceOf d` = 第 `d` 层递归时模拟对象的格局空间，
    `frameOf d` = 同一层压在带上的帧位数。义务是：任一不深于 `doublingDepth n` 的层，
    二者之和 ≤ `doublingSpace (doublingDepth n) n`（`log²` 预算）。

    **挡住**：把 `Cfg.space` 的逐格局账接到 `doublingSpace` 上（Savitch 的「空间」那一半）。

    本库有**位数账**（`stack_bits_le`）与参数化三步空间账（`SpaceAccount.lean` 的
    `TM.acceptsInSpace_of_run`），但缺「位 → 带格」的编码函数与逐格局不变式。
    本 `def` 是那条义务的**形状**，不是对某个具体编码的断言。 -/
def SavitchSpaceAccountingOpen (spaceOf frameOf : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ d : ℕ, d ≤ doublingDepth n → spaceOf d + frameOf d ≤ doublingSpace (doublingDepth n) n

/-- 缺口③-1（代数求值机）：`algOracleBit p nbits m f` 这台 oracle 还没实现成 `SpaceDecider`。

    **挡住**：`algOracleBit ∈ PSPACE`（`ALGEBRAIZATION.md` 缺口 ① 的机器层）。

    纯数学心脏已经机检：`foldSum_eq_eval`、`algOracleBit_eq_foldSum`（`AlgOracleSpace.lean:219/234`）、
    空间账 `enumSpace_poly_in_m`（`:290`）。缺的只是「把它做成一台机器」。
    预算这里只写多项式轮廓；精确的 `O(m + log p)` 账在 `enumSpace` 一侧已算好。 -/
def AlgOracleEvaluatorOpen (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) : Prop :=
  ∃ s : SpaceDecider, ∀ w : List Bool,
    acceptsInSpace s.M w (w.length ^ s.d + s.d) = algOracleBit p nbits m f w

/-- 缺口③-2（非平凡查询下界）：给定一个「下界函数」`g`，要求它**严格超出平凡界**
    （存在 `t` 使 `2 ≤ g t`），且任何 `t` 步内区分两个代数 oracle 的运行都要问至少 `g t` 个不同串。

    **挡住**：`¬ Algebrizing (P ≠ NP)` 里 AW 下界的实质（`2^m` 级 / `Ω(m)` 位）。

    本库只证到 **平凡界**：`1 ≤ 查询数 ≤ t`（`diff_queries_between_one_and_t`，`AlgQueryLower.lean:336`）。
    把 `g` 留成参数，是因为「候选下界长什么样」本身就是要找的东西，不能替它断言。 -/
def AlgQueryLowerBoundOpen (g : ℕ → ℕ) : Prop :=
  (∀ t : ℕ, 1 ≤ g t) ∧ (∃ t : ℕ, 2 ≤ g t) ∧
    ∀ (Q Γ : Type) [DecidableEq Q] (M : OTM Q Γ)
      (p nbits m : ℕ) [Fact p.Prime] (f h : (Fin m → Bool) → Bool)
      (t : ℕ) (c : OCfg Q Γ),
      M.orun (algOracleBit p nbits m f) t c ≠ M.orun (algOracleBit p nbits m h) t c →
      g t ≤ ((M.unfold t c).asked (algOracleBit p nbits m f)).toFinset.card

/-- 缺口③-3（代数坍缩世界）：存在某个**代数** oracle 处 `P = NP`。

    **挡住**：`¬ Algebrizing sepStatement` 的无条件化（即真正的 AW 屏障）。

    已有的是**条件式**主定理：这条成立 ⇒ 不可代数化证明
    （`algebrization_barrier_of_alg_collapse_world`，`AlgBarrierConditional.lean:159`）。
    本库里**没有**任何东西推出这条成立；而且软版 `Algebrizing` 偏弱（`AlgClasses.§4`），
    这条前提的形状本身还在讨论中。 -/
def AlgCollapseWorldOpen : Prop :=
  ∃ A : List Bool → Bool, AlgCollapseWitness A ∧ OracleP A = OracleNP A

/-! ## §2 桥（真证，7 条）

每条只有一步：把「缺口名字」接到已有定理上，或者证明「平凡零件填不上这个洞」。
**没有一条**声称缺口已关闭。 -/

/-- 桥①：`SliceGapOpen` 就是 `SliceGapFor codeOracle2`（定义展开，`rfl`）。 -/
theorem sliceGapOpen_iff : SliceGapOpen ↔ SliceGapFor codeOracle2 :=
  Iff.rfl

/-- 桥①-a：**填上这一格就得到坍缩**。转发 `exists_collapse_of_sliceGap`。 -/
theorem collapse_of_sliceGapOpen (h : SliceGapOpen) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  exists_collapse_of_sliceGap h

/-- 桥①-b：**若全世界都不坍缩，这一格必假**（逆否形状）。
    转发 `not_sliceGapFor_codeOracle2_of_no_collapse`（`RelativizationBarrier.lean:188`）。
    注意：`bgs_separation` 只给**一个**分离世界，推不出这里的前件——所以这条桥
    不能倒过来当成「BGS 已经否掉缺口」。 -/
theorem no_collapse_blocks_sliceGapOpen
    (h : ∀ A : List Bool → Bool, OracleP A ≠ OracleNP A) : ¬ SliceGapOpen :=
  not_sliceGapFor_codeOracle2_of_no_collapse h

/-- 桥③-a：**有代数坍缩世界 ⇒ 不可代数化证明**。转发条件式主定理。 -/
theorem alg_barrier_of_collapseWorldOpen (h : AlgCollapseWorldOpen) :
    ¬ Algebrizing sepStatement :=
  algebrization_barrier_of_alg_collapse_world h

/-- 桥③-b：逆否——**若 `P ≠ NP` 可代数化证明，则不存在代数坍缩世界**。
    转发 `no_alg_collapse_of_algebrizing`（`AlgBarrierConditional.lean:185`）。 -/
theorem no_collapseWorld_of_algebrizing (h : Algebrizing sepStatement) :
    ¬ AlgCollapseWorldOpen :=
  no_alg_collapse_of_algebrizing h

/-- 桥④：**平凡界填不上查询缺口**。`g ≡ 1` 不满足「严格超出平凡界」那一支，
    所以缺口③-2 不是靠 `one_le_distinct_queries_of_differs` 就能关掉的。 -/
theorem trivial_bound_does_not_close_query_gap :
    ¬ AlgQueryLowerBoundOpen (fun _ => 1) := by
  rintro ⟨-, ⟨t, ht⟩, -⟩
  simp at ht

/-- 桥⑤：Savitch 的预算在 `k = log₂ n + 1` 时确为 `log²`。
    转发 `doublingSpace_log_sq`（`SavitchCore.lean:359`）——这是①-c 要接的**右边**。 -/
theorem savitch_budget_log_sq (n : ℕ) :
    doublingSpace (doublingDepth n) n
      ≤ 4 * (Nat.log2 n + 2) * (Nat.log2 n + 2) :=
  doublingSpace_log_sq n

/-! ## §3 现有零件（只 `#check`，不重证）

下面这些是「缺口两侧」已经机检的东西。看清楚哪边有、哪边没有。 -/

-- 缺口①的定义体与消费者
#check @PvsNP.SliceGapFor
#check @PvsNP.SliceGapOpen
#check @PvsNP.codeOracle2
#check @PvsNP.exists_collapse_of_sliceGap
#check @PvsNP.not_sliceGapFor_codeOracle2_of_no_collapse

-- 缺口①-b/①-c：Savitch 的图论核心与位数账（机器层**不在**这里）
#check @PvsNP.Reachable
#check @PvsNP.Dbl
#check @PvsNP.reachable_iff_doubling_log
#check @PvsNP.doublingSpace
#check @PvsNP.doublingDepth
#check @PvsNP.doublingSpace_log_sq
#check @PvsNP.stack_bits_le
#check @PvsNP.savitch_graph_space

-- 缺口③-1：求值的纯数学账（机器层**不在**这里）
#check @PvsNP.foldSum
#check @PvsNP.foldSum_eq_eval
#check @PvsNP.algOracleBit_eq_foldSum
#check @PvsNP.enumSpace
#check @PvsNP.enumSpace_poly_in_m

-- 缺口③-2：唯一已证的「下界」是平凡界
#check @PvsNP.one_le_distinct_queries_of_differs
#check @PvsNP.diff_queries_between_one_and_t

-- 缺口③-3：条件式屏障与它的逆否
#check @PvsNP.AlgCollapseWitness
#check @PvsNP.algebrization_barrier_of_alg_collapse_world
#check @PvsNP.no_alg_collapse_of_algebrizing

/-! ## §4 自检：本文件新增定理的公理 -/

#print axioms PvsNP.sliceGapOpen_iff
#print axioms PvsNP.collapse_of_sliceGapOpen
#print axioms PvsNP.trivial_bound_does_not_close_query_gap

end PvsNP
