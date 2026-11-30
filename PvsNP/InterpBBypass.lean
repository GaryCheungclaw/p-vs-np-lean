/-
# L102 · 「绕开通用模拟机、用 `SpaceSim.lean` 的 `upspaceOracle_tag_iff` 直接拿
`SpaceInterpB`」这条路 —— 判定与机检证据

结论（详见 `NOTES_L102_BYPASS.md`）：**这条路只是换名，不能给出 `SpaceInterpB`。**
本文件不改任何已存在 `.lean`，只提供两条机检证据把「为什么不能」钉死：

1. `spaceLang_mem_PSPACE`：`upspaceOracle_tag_iff` 那一路的数学内容，剥掉 oracle 包装后
   就是「`spaceLang i ∈ PSPACE`」——**定义级事实，一行**。它不产生任何新的包含关系。
2. `oracleLang_mem_PSPACE_of_spaceInterpB`：`SpaceInterpB A` **蕴含** `A ∈ PSPACE`
   （语义条件，关于 `A` 本身），配 `not_spaceInterpB_of_oracleLang_not_mem`：
   `A ∉ PSPACE ⇒ ¬ SpaceInterpB A`。

⇒ 一条对**固定** oracle 无条件成立的恒等式（`upspaceOracle_tag_iff`），不可能蕴含
一条对 `A` 有实质要求、且对某些 `A` 为假的命题。中间缺的那步正是
「通用空间有界模拟机 + 嵌套 oracle 应答」，与 L98 的判定同一个缺口。

零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

import PvsNP.SpaceSim
import PvsNP.PSPACEWithB

namespace PvsNP

/-! ## §1 诊断：`upspaceOracle_tag_iff` 的数学内容 = 定义级重述 -/

-- 证据 1（见下方 `example`）：`spaceLang i ∈ PSPACE` 一行得证。

/-- **`spaceLang i ∈ PSPACE`**（⚠️ 这不是定理，是定义的 unfold；一行）。

`PSPACE = {L | ∃ s : SpaceDecider, ∀ x, x ∈ L ↔ acceptsInSpace s.M x (|x|^s.d + s.d) = true}`，
而 `spaceLang i` 逐字就是取 `s = enumSpaceDecider i` 的那一项 —— 见证现成，`Iff.rfl` 收尾。
`SpaceSim.spaceLang_iff_oracle`（`upspaceOracle_tag_iff` 的推论）只是换了个说法：
`x ∈ spaceLang i ↔ upspaceOracle (tagEncode i x) = true`，内核不变。

同名定理**早已在库里**（`PvsNP/SpaceBound3.lean:188`，主体逐字 `⟨enumSpaceDecider i, fun _ => Iff.rfl⟩`），
这里用无名 `example` 复现（避免撞名、也不必拖入 `SpaceBound3` 的重依赖）。 -/
example (i : ℕ) : spaceLang i ∈ PSPACE :=
  ⟨enumSpaceDecider i, fun _ => Iff.rfl⟩

/-! ## §2 诊断：`SpaceInterpB A` 是**关于 `A` 的语义条件**，不是恒等式 -/

/-- `A` 作为语言在 `PSPACEWithRunB A` 里（无条件：问一次 `A` 即可，空间 `|x|+1`）。 -/
theorem oracleLang_mem_pspaceWithRunB (A : List Bool → Bool) :
    oracleLang A ∈ PSPACEWithRunB A := by
  have h := oracleP_subset_pspaceWithRunB A (queryLang_mem_OracleP A)
  simpa [queryLang, oracleLang] using h

/-- **`SpaceInterpB A` ⇒ `A ∈ PSPACE`**（必要条件，无条件成立）。

这就是「`SpaceInterpB` 不是恒等式」的机检依据：它要求 oracle 语言本身落在 PSPACE 里。
而 `upspaceOracle_tag_iff` 对**任意**固定 oracle 都无条件成立 —— 二者不同层。 -/
theorem oracleLang_mem_PSPACE_of_spaceInterpB {A : List Bool → Bool}
    (hI : SpaceInterpB A) : oracleLang A ∈ PSPACE :=
  (spaceInterpB_iff_subset.mp hI) (oracleLang_mem_pspaceWithRunB A)

/-- **反面**：`A ∉ PSPACE ⇒ ¬ SpaceInterpB A`（所以 `SpaceInterpB` 的前提不能去掉；
也就排除了「用一条恒等式推出它」的可能）。 -/
theorem not_spaceInterpB_of_oracleLang_not_mem {A : List Bool → Bool}
    (hA : oracleLang A ∉ PSPACE) : ¬ SpaceInterpB A :=
  fun hI => hA (oracleLang_mem_PSPACE_of_spaceInterpB hI)

end PvsNP

#print axioms PvsNP.oracleLang_mem_pspaceWithRunB
#print axioms PvsNP.oracleLang_mem_PSPACE_of_spaceInterpB
#print axioms PvsNP.not_spaceInterpB_of_oracleLang_not_mem
