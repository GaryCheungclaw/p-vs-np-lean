/-
  PvsNP/SecondStepLedger.lean  （S2-N114 · 第二步总账）

  这个文件**不证新数学**，只做三件事：

  1. 把三道屏障的代表性头条**并排**列出来（`#check` 过得了的才算数）；
  2. 证 4 条**把它们接起来**的连接定理（全部真证，没有 `#check` 冒充定理）；
  3. 用 `#print axioms` 自检本文件新增的每一条。

  口径（先说清楚，别被标题骗）：
  * 本仓库**没有**证明 P ≠ NP，也没有证明「代数化屏障」或「AW 定理」；
  * 相对化：`∃B, P^B ≠ NP^B` 无条件；`∃A, P^A = NP^A` 只差一格 `SliceGapFor codeOracle2`；
  * 自然证明：`natural_barrier_dag_minimal` 是「一层数据 + 一层安全 ⇒ False」，
    前提仍是两条（`LayerBarrierData` 与 `SecureAgainstSmallDag`），不是无条件屏障；
  * 代数化：`algebrization_barrier_of_one_alg_world` 是**条件式**——
    要先有一个**代数世界**坍缩，才能推出 `¬ Algebrizing sepStatement`。

  ⚠️ 名字更正（机检过）：交接卡里的 `PvsNP.NaturalFinal.natural_barrier_dag_closed`
  与 `PvsNP.AlgBarrierConditional.algebrization_barrier_of_one_alg_world` 都**不存在**；
  实际名字分别是 `PvsNP.Natural.natural_barrier_dag_closed`（`NaturalFinal.lean:229`，
  命名空间是 `PvsNP.Natural`）与 `PvsNP.algebrization_barrier_of_one_alg_world`
  （`AlgBarrierConditional.lean:131`，命名空间是 `PvsNP`）。下文的 `#check` 用的是实际名字。

  零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.Verifier
import PvsNP.RelativizationBarrier
import PvsNP.CollapseExactD0Final
import PvsNP.NaturalFinal
import PvsNP.NaturalMinimal
import PvsNP.AlgBarrierConditional
import PvsNP.AlgWorldSeparation

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 第一步（闭合塌缩定理）—— 只 `#check` 不重证

第一步的塌缩**不是**无条件的：`bgs_collapse` 吃一条显式前提 `UpspaceSliceGap`
（`Collapse.lean:109` 的 `def`）。本文件只把它挂号，不重新证明。 -/

-- 封面那条：前提显式化后的 BGS 塌缩
#check @PvsNP.bgs_collapse

/-! ## §2 ① 相对化屏障（BGS） -/

-- ∃ B, P^B ≠ NP^B —— **无条件**（`Verifier.lean:75`）
#check @PvsNP.bgs_separation

-- 第一步的另一半：`SliceGapFor codeOracle2` ⇒ ∃ A, P^A = NP^A（`RelativizationBarrier.lean:182`）
#check @PvsNP.exists_collapse_of_sliceGap

-- `PSPACE ⊆ P^{codeOracle2}` —— **无条件**（`CollapseExactD0Final.lean:388`）
#check @PvsNP.pspace_subset_OracleP_unconditional_final

-- 那一格的逐字定义（`TqbfRoute.lean:130`）
#check @PvsNP.SliceGapFor

/-! ## §3 ② 自然证明屏障

注意命名空间：`natural_barrier_dag_closed` 在 `PvsNP.Natural`（`NaturalFinal.lean:229`），
不是卡里写的 `PvsNP.NaturalFinal`。 -/

-- 旧头条：六件假设（含 `Constructive`、`h0`、`∀c` 安全）⇒ False
#check @PvsNP.Natural.natural_barrier_dag_closed

-- 最小版：一层数据 + 一层安全 ⇒ False（`NaturalMinimal.lean:141`）
#check @PvsNP.NaturalMinimal.natural_barrier_dag_minimal

-- 严格更弱的具体反例：一层数据成立、`Large` 假（`NaturalMinimal.lean:361`）
#check @PvsNP.NaturalMinimal.strict_weaker_counterexample

-- 旧假设 ⇒ 一层数据（`Constructive` / `h0` 不进证明，`NaturalMinimal.lean:177`）
#check @PvsNP.NaturalMinimal.layerData_of_closed_hypotheses

-- 去掉 `Constructive` 与 `h0` 的旧头条（`NaturalMinimal.lean:218`）
#check @PvsNP.NaturalMinimal.natural_barrier_dag_closed_no_constructive

/-! ## §4 ③ 代数化屏障（条件式！）

`algebrization_barrier_of_one_alg_world` 的命名空间是 `PvsNP`，不是 `PvsNP.AlgBarrierConditional`。 -/

-- 条件式主定理：一个**代数**世界坍缩 ⇒ `¬ Algebrizing sepStatement`（`AlgBarrierConditional.lean:131`）
#check @PvsNP.algebrization_barrier_of_one_alg_world

-- 「坍缩见证落在 algOracleBit 的像里」这个前提（`AlgBarrierConditional.lean:71`，D11 后带 `0 < nbits`）
#check @PvsNP.AlgCollapseWitness

-- 守门定理：见证里必有正位宽（`AlgBarrierConditional.lean:90`）
#check @PvsNP.algCollapseWitness_ne_zero

-- ∃ 形式：存在某个代数坍缩世界 ⇒ 不可代数化证明（`AlgBarrierConditional.lean:159`）
#check @PvsNP.algebrization_barrier_of_alg_collapse_world

-- 严格版谓词（补 `0 < nbits`，`AlgWorldSeparation.lean:30`）
#check @PvsNP.AlgebrizingPos

-- 退化性诊断（**不是成就**）：软版 `Algebrizing` 连 `fun _ => False` 都收
#check @PvsNP.algebrizing_not_impl_relativizing_trivially

-- 卡 ③ 原样形状不可满足（`AlgWorldSeparation.lean:177`）
#check @PvsNP.separation_shape_unsatisfiable

/-! ## §5 连接定理（真证，4 条）

下面四条是本文件唯一的数学内容；全部只有两三个证明步骤，作用是把三块零件接起来。 -/

/-- **连接①（相对化 ⇒ 坍塌命题不相对化）**：BGS 给出一个 `P^B ≠ NP^B` 的世界，
    所以「P^A = NP^A 对所有 A 成立」这个命题族**不**相对化。
    也就是说，任何相对化的论证都不可能把 `P = NP` 证成无条件。

    这就是 BGS 屏障的第二半：不是「相对化不能碰 P vs NP」这种口号，
    而是一条机检事实：`Relativizing (fun A => OracleP A = OracleNP A)` 假。 -/
theorem relativization_gives_alg_collapse_free :
    ¬ Relativizing (fun A : List Bool → Bool => OracleP A = OracleNP A) := by
  intro h
  obtain ⟨B, hB⟩ := bgs_separation
  exact hB (h B)

/-- **连接②（自然屏障的对外版）**：任意一层数据 + 该层的尺寸敏感安全 ⇒ 矛盾。
    这正是 `natural_barrier_dag_minimal` 的量词抬升（把 `C c m` 从参数变成 `∀`），
    用途是给外部读者一条「不点名 `C`」的陈述。 -/
theorem natural_barrier_excludes_poly_test :
    ∀ (C : Natural.Property) (c m : ℕ),
      NaturalMinimal.LayerBarrierData C c m →
        Natural.SecureAgainstSmallDag C c m → False :=
  fun C c m hdata hsec => NaturalMinimal.natural_barrier_dag_minimal C c m hdata hsec

/-- **连接③（代数化屏障的必要性，写成 `↔`；D11 硬化版）**：
    在**严格版** `AlgebrizingPos`（带 `0 < nbits`，`AlgWorldSeparation.lean:30`）下，
    「`P ≠ NP` 不可代数化证明」**当且仅当**存在一个**非退化**代数坍缩世界
    （坍缩见证落在 `algOracleBit` 的像里，且位宽为正）。

    两个方向都机检：
    * ←：有正位宽代数坍缩世界 ⇒ `¬ AlgebrizingPos`（见证直接交给 `AlgebrizingPos`
      的定义，与 `bgs_separation` 的分离世界相撞）；沿链也给出 `¬ Algebrizing`
      （`algebrization_barrier_of_alg_collapse_world`）；
    * →：把 `AlgebrizingPos` 取反后 `push Not`，得到的正是一个
      「某代数 oracle（**且 `0 < nbits`**）处 `P^Ã = NP^Ã`」的见证。

    ⚠️ D11（S2-N118）：**这里的左侧必须是 `AlgebrizingPos` 而不是软版 `Algebrizing`**。
    软版 `Algebrizing` 对 `nbits` 无约束，取反只能得到「某个 `nbits`（可能为 0）的
    oracle 处坍缩」——那种退化见证**推不出** `0 < nbits`，所以带正位宽见证的 `↔`
    在软版下是**假的**（且本仓库无任何定理能补出正性：`nbits = 0` 的 oracle 在空串上
    可以答 `true`，而任何正位宽的 oracle 在空串上恒答 `false`，故它根本不在正位宽像里）。
    原来那条软版 `↔` 之所以成立，全靠 `AlgCollapseWitness` 当时容许退化见证。 -/
theorem alg_barrier_needs_alg_world :
    ¬ AlgebrizingPos sepStatement ↔
      ∃ A : List Bool → Bool, AlgCollapseWitness A ∧ OracleP A = OracleNP A := by
  constructor
  · intro h
    rw [AlgebrizingPos] at h
    push Not at h
    obtain ⟨A, p, nbits, m, inst, f, hnb, _hA, hc⟩ := h
    exact ⟨algOracleBit p nbits m f, ⟨p, nbits, m, inst, f, hnb, rfl⟩, not_not.mp hc⟩
  · rintro ⟨A, hA, hc⟩ hAlgPos
    obtain ⟨p, nbits, m, inst, f, hnb, rfl⟩ := hA
    obtain ⟨B, hB⟩ := bgs_separation
    exact (hAlgPos B p nbits m f hnb hB) hc

/-- **连接④（BGS 两半并排）**：在「那一格」补上的条件下，两件事**同时**成立——
    存在一个坍缩世界、也存在一个分离世界。这就是相对化屏障的全部内容：
    oracle 世界对 `P vs NP` 的答案**不唯一**，所以相对化技术区分不了它。 -/
theorem two_oracles_coexist (h : SliceGapFor codeOracle2) :
    (∃ A : List Bool → Bool, OracleP A = OracleNP A) ∧
      (∃ B : List Bool → Bool, OracleP B ≠ OracleNP B) :=
  ⟨exists_collapse_of_sliceGap h, bgs_separation⟩

/-! ## §6 公理自检（本文件新增的四条，逐条 `#print axioms`） -/

#print axioms relativization_gives_alg_collapse_free
#print axioms natural_barrier_excludes_poly_test
#print axioms alg_barrier_needs_alg_world
#print axioms two_oracles_coexist

/-! ## §7 总账表（注释版；数字全部来自上面的 `#check` 与各源文件）

```
屏障       | 头条（真实名字）                                          | 前提                 | 无条件？
-----------|-----------------------------------------------------------|----------------------|----------
相对化     | bgs_separation                                            | 无                   | 是（≠ 方向）
相对化     | exists_collapse_of_sliceGap                               | SliceGapFor codeOracle2 | 否（缺 Savitch）
相对化     | pspace_subset_OracleP_unconditional_final                 | 无                   | 是
自然证明   | Natural.natural_barrier_dag_closed                        | 六件（含 Constructive/h0） | 否
自然证明   | NaturalMinimal.natural_barrier_dag_minimal                | 一层数据 + 一层安全  | 否
代数化     | algebrization_barrier_of_one_alg_world                    | 一个代数世界坍缩     | 否（条件式）
代数化     | alg_barrier_needs_alg_world（本文件）                      | 无                   | **是（↔；左端 AlgebrizingPos）**
```

一句话：**三道屏障里，只有相对化的「分离」方向与这里的代数化等价式是无条件的；
其余头条全部是「假设 ⇒ 矛盾」的条件式。**（D11 后等价式的左端从软版 `Algebrizing`
换成 `AlgebrizingPos`——软版取反补不出正位宽，见连接③注释。） -/

end PvsNP
