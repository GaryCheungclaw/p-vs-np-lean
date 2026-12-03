import PvsNP.CodeOracleStrict
import PvsNP.CollapseExactD0Final

/-!
# 主定理的严格口径包装（无损）

本文件只做陈述层包装，不新增证明思路，不新增公理。

对外可说的两档（见 `SEMANTIC_BRIDGE.md` §2）：

* ① `PSPACE ⊆ OracleP codeOracle2`（弱口径，字面，已证）；
* ② `DSPACEStrict ⊆ OracleP codeOracle2`（严格单带子类，已证）。

②有两条证明路线：`CodeOracleStrict` 的直接构造，以及
`DSPACEStrict ⊆ PSPACE` 加 ① 的组合。这里把两条都写成定理，
方便引用时按需选口径。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

/-! ## §1 严格子类塌缩：直接构造版 -/

/-- ②的直证版：`DSPACEStrict ⊆ P^codeOracle2`。
直接引用 `CodeOracleStrict` 的打印机判定机构造。 -/
theorem headline_strict : DSPACEStrict ⊆ OracleP codeOracle2 :=
  DSPACEStrict_subset_OracleP_codeOracle2

/-! ## §2 严格子类塌缩：经 `PSPACE` 的组合版 -/

/-- ②的组合版：先 `DSPACEStrict ⊆ PSPACE`，再用主定理 ①。
两条包含都是已证定理，这里只是把它们接起来。 -/
theorem headline_strict_via_pspace : DSPACEStrict ⊆ OracleP codeOracle2 :=
  fun _L hL => pspace_subset_OracleP_unconditional_final (DSPACEStrict_subset_PSPACE hL)

/-! ## §3 见证形式的入口 -/

/-- 给定一台单带严格见证机，它判定的语言落在 `P^codeOracle2`。
这是 ② 的逐见证展开，方便从 `InSpaceStrictly` 直接接线。 -/
theorem headline_strict_witness (s : SpaceDecider) (L : Language)
    (h : InSpaceStrictly s.M L (fun n => n ^ s.d + s.d)) :
    L ∈ OracleP codeOracle2 :=
  DSPACEStrict_subset_OracleP_codeOracle2 ⟨s, h⟩

end PvsNP

#print axioms PvsNP.headline_strict
#print axioms PvsNP.headline_strict_via_pspace
#print axioms PvsNP.headline_strict_witness
