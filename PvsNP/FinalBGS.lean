/-
# L23 · 新口径终稿装配：BGS 崩解的「前提 → 结论」一页纸

本文件**不造机器、不证新数学**。它只做三件事：

1. 把 L20（`PSPACEWithB`，空间含查询串）、L15b（`d = 1` 切片无条件）、
   L16（`NP^A ⊆ PSPACE^A`）、L11（`PSPACE^A ⊆ PSPACE`）里**已经机检**的定理
   摆成一条链；
2. 把链上**还没证**的东西收进一个显式的 `BGSPremises` 结构，逐条注明「已证 / 未证」；
3. 给出 `BGSPremises → ∃ A, OracleP A = OracleNP A` 与 `d = 1` 的具体实例。

⚠️ 本文件**没有**声称 `P = NP` 或 `P^A = NP^A` 无条件成立。终稿的诚实位置见
`NOTES_L23_FINALBGS.md`：**「在哪些机器义务成立时，BGS 式的崩解会发生」**。

## 链条（全部是仓库既有定理的名字）

```
OracleP A ⊆ PSPACEWithB A            -- L20 §5  oracleP_subset_pspaceWithB（无条件）
PSPACEWith A ⊆ PSPACEWithB A         -- 【前提 hB】旧口径 ⊆ 新口径（监视机，未证）
PSPACEWithB A ⊆ PSPACEWithRunB A     -- L20 §4  globB_subset_runB（无条件）
PSPACEWithRunB A ⊆ PSPACE            -- 【前提 hInterpB】SpaceInterpB（机器义务，未证）
PSPACE ⊆ OracleP A                   -- 【前提 hPS】d=1 切片供给（L15b）
OracleNP A ⊆ PSPACEWith A            -- 【前提 hNP】L16 npOracle_subset_pspaceOracle
-------------------------------------
⇒ OracleP A = OracleNP A             -- OracleP ⊆ OracleNP 是定义（L7 Verifier）
```

`hPS` 是唯一**已经有条件机检版本**的一条：`pspace_subset_oracleP_codeOracle2_d1`
只要 `∀ s, s.d = 1`。所以 `collapse_d1` 里它不再是假设。
-/
import PvsNP.PSPACEWithB
import PvsNP.ExactBlockD1

namespace PvsNP

/-! ## §1 无条件件（已机检，这里只重述以便一页读全） -/

/-- `P^A ⊆ PSPACE^A_B`：L20 §5，**无条件**（新口径买来的核心一条）。 -/
theorem free_oracleP_subset_pspaceWithB (A : List Bool → Bool) :
    OracleP A ⊆ PSPACEWithB A :=
  oracleP_subset_pspaceWithB A

/-- `PSPACE ⊆ PSPACE^A_B`（逐运行读法）：L20 §4，**无条件**。 -/
theorem free_pspace_subset_pspaceWithRunB (A : List Bool → Bool) :
    PSPACE ⊆ PSPACEWithRunB A :=
  pspace_subset_pspaceWithRunB A

/-- 「标准读法」⊆「逐运行读法」：L20 §4，**无条件**。 -/
theorem free_globB_subset_runB (A : List Bool → Bool) :
    PSPACEWithB A ⊆ PSPACEWithRunB A :=
  globB_subset_runB A

/-- `d = 1` 切片：L15b 主定理，**无条件**（唯一约束 `∀ s, s.d = 1`）。 -/
theorem free_pspace_subset_oracleP_d1 (h : ∀ s : SpaceDecider, s.d = 1) :
    PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_oracleP_codeOracle2_d1 h

/-- **新口径买来的东西**：`L ∈ PSPACE^A_B` ⇒ 见证机**全程**查询长 ≤ `|x|^d + d`。
L20 §6，**无条件**。旧口径下这句话要靠前提 `hQ`，而 `hQ` 是假的
（`not_queryBoundedRun_spamOTM`）。 -/
theorem free_queryBounded_of_pspaceB {A : List Bool → Bool} {L : Language}
    (hL : L ∈ PSPACEWithB A) :
    ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ),
      (∀ x : List Bool, x ∈ L ↔
        (M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg.state = M.accept) ∧
      ∀ (x : List Bool) (t : ℕ), t ≤ configCount k m (x.length ^ d + d) →
        (M.orun A t (M.oinit x)).cfg.state = M.ask →
        (M.orun A t (M.oinit x)).buf.length ≤ x.length ^ d + d :=
  queryBounded_of_pspaceB hL

/-! ## §2 前提包

四条字段。每条都写成**独立命题**，不是结论的改写（见 §5 的诚实性检查）。
`A` 是见证 oracle；结构本身不假定任何关于 `A` 的结论。 -/

/-- **当前真实需要的前提**。字段顺序 = 链条自下而上的顺序。 -/
structure BGSPremises where
  /-- 见证 oracle。 -/
  A : List Bool → Bool
  /-- **已证（有条件版本）**：`PSPACE ⊆ P^A`。
  在 `A = codeOracle2` 时由 `pspace_subset_oracleP_codeOracle2_d1`
  在 `∀ s, s.d = 1` 下给出；对一般 `A` 未证。 -/
  hPS : PSPACE ⊆ OracleP A
  /-- **未证（机器义务）**：新口径 `PSPACE^A_B` 的机器都能被普通 `SpaceDecider` 模拟。
  供给路线：`A ∈ PSPACE` + `InlineSimSpecB` ⇒ `SpaceInterpB A`
  （`PSPACEWithB.spaceInterpB_of_memPSPACE`）。`InlineSimSpecB` 本体仓库还没有。 -/
  hInterpB : SpaceInterpB A
  /-- **未证（模型/机器义务）**：旧口径落在新口径里。
  即「每台 `OAcceptsInSpace` 机都能改造成 `OAcceptsInSpaceB` 机」——
  NOTES_L20 §3 说的**监视机**（把 `buf` 记账并压回空间界）。仓库不造。 -/
  hB : PSPACEWith A ⊆ PSPACEWithB A
  /-- **未证（机器义务，单条）**：`NP^A ⊆ PSPACE^A`。
  供给路线：`NPSliceSearchWith A`（L16 §6）⇒ `OracleNP A ⊆ PSPACEWith A`
  （`npOracle_subset_pspaceOracle`）。`NPSliceSearchWith` 是 DFS 搜索机的构造义务。 -/
  hNP : OracleNP A ⊆ PSPACEWith A

/-! ## §2b 两条前提的「供给路线」（也已机检，含未证义务）

这两条把「机器义务」与「空间类包含」接上，说明前提不是凭空写的：
每条前提都点名了一台**要造的机器**。 -/

/-- `hInterpB` 的供给：`A ∈ PSPACE` + `InlineSimSpecB` ⇒ `SpaceInterpB A`。
（`InlineSimSpecB` 是 L20 去掉 `hQ` 后的机器义务，本仓库未造。） -/
theorem supply_interpB {A : List Bool → Bool} (hA : oracleLang A ∈ PSPACE)
    (hSim : InlineSimSpecB) : SpaceInterpB A :=
  spaceInterpB_of_memPSPACE hA hSim

/-- `hNP` 的供给：`NPSliceSearchWith A` ⇒ `OracleNP A ⊆ PSPACEWith A`。
（切片搜索机 —— L16 §6 的唯一真缺口。） -/
theorem supply_np {A : List Bool → Bool} (h : NPSliceSearchWith A) :
    OracleNP A ⊆ PSPACEWith A :=
  npOracle_subset_pspaceOracle h

/-! ## §2c 前提不可去的机检证据（引子，不在本文件重证）

* `hPS` 不可去：去掉后没有任何一条给出 `PSPACE` 与 `OracleP A` 的关系。
* `hInterpB` 不可去：`not_spaceInterp_of_oracleLang_not_mem`（`SpaceInterp.lean`）
  证明 `A ∉ PSPACE` 时 `SpaceInterp A` 必假 —— 所以这不是「免费」的。
* `hB` 不可去：`space_does_not_imply_spaceB`（本仓库 L20 §2）给出退化的
  `spamAcceptOTM` 反例，说明旧口径的「空间」确实可以不算缓冲。
* `hNP` 不可去：`NP^A` 定义里的切片项不自动落在 `PSPACE^A`，要靠 `NPSliceSearchWith`。
-/

/-! ## §3 `PSPACEWith A ⊆ OracleP A`（由前提组装，不含循环） -/

/-- **`hB` + `hInterpB` + `hPS` ⇒ `PSPACEWith A ⊆ P^A`**。
纯 `Subset.trans` 组合，中间站是 `PSPACEWithRunB`。 -/
theorem pspaceWith_subset_oracleP_of_premises (P : BGSPremises) :
    PSPACEWith P.A ⊆ OracleP P.A :=
  Set.Subset.trans
    (Set.Subset.trans P.hB (free_globB_subset_runB P.A))
    (Set.Subset.trans (pspaceWithRunB_subset_pspace_of_interpB P.hInterpB) P.hPS)

/-- **主装配**：`BGSPremises ⇒ ∃ A, P^A = NP^A`。

结论由 `p_eq_np_of_pspace_subset_p` 给出：`P^A ⊆ NP^A` 是定义，
反向 = `NP^A ⊆ PSPACE^A`（`hNP`）∘ `PSPACE^A ⊆ P^A`（§3）。 -/
theorem collapse_of_premises (P : BGSPremises) :
    ∃ A, OracleP A = OracleNP A :=
  ⟨P.A, p_eq_np_of_pspace_subset_p P.hPS (pspaceWith_subset_oracleP_of_premises P) P.hNP⟩

/-- **同一结论的展开版**（方便引用具体的 `A`，不引入新假设）。 -/
theorem collapse_of_premises' (P : BGSPremises) :
    OracleP P.A = OracleNP P.A :=
  p_eq_np_of_pspace_subset_p P.hPS (pspaceWith_subset_oracleP_of_premises P) P.hNP

/-! ## §4 `d = 1` 具体实例：`hPS` 那一条被机检定理消掉

`collapse_d1` 的前提 = 口径约束 `∀ s, s.d = 1` + **剩下三条**（`hInterpB`、`hB`、`hNP`）。
与 `BGSPremises` 相比少的正是 `hPS`：它由 `pspace_subset_oracleP_codeOracle2_d1 hd` 供给。 -/

/-- **`d = 1` 版崩解**：`codeOracle2` 作见证。 -/
theorem collapse_d1 (hd : ∀ s : SpaceDecider, s.d = 1)
    (hInterpB : SpaceInterpB codeOracle2)
    (hB : PSPACEWith codeOracle2 ⊆ PSPACEWithB codeOracle2)
    (hNP : OracleNP codeOracle2 ⊆ PSPACEWith codeOracle2) :
    OracleP codeOracle2 = OracleNP codeOracle2 :=
  p_eq_np_of_pspace_subset_p (free_pspace_subset_oracleP_d1 hd)
    (Set.Subset.trans
      (Set.Subset.trans hB (free_globB_subset_runB codeOracle2))
      (Set.Subset.trans (pspaceWithRunB_subset_pspace_of_interpB hInterpB)
        (free_pspace_subset_oracleP_d1 hd)))
    hNP

/-- §4 的 `BGSPremises` 包装：把 `hd` 代入 `hPS`。 -/
noncomputable def premises_of_d1 (hd : ∀ s : SpaceDecider, s.d = 1)
    (hInterpB : SpaceInterpB codeOracle2)
    (hB : PSPACEWith codeOracle2 ⊆ PSPACEWithB codeOracle2)
    (hNP : OracleNP codeOracle2 ⊆ PSPACEWith codeOracle2) : BGSPremises where
  A := codeOracle2
  hPS := free_pspace_subset_oracleP_d1 hd
  hInterpB := hInterpB
  hB := hB
  hNP := hNP

/-- `premises_of_d1` 与 `collapse_d1` 一致（防呆：两条路必须同一结论）。 -/
example (hd : ∀ s : SpaceDecider, s.d = 1)
    (hInterpB : SpaceInterpB codeOracle2)
    (hB : PSPACEWith codeOracle2 ⊆ PSPACEWithB codeOracle2)
    (hNP : OracleNP codeOracle2 ⊆ PSPACEWith codeOracle2) :
    OracleP codeOracle2 = OracleNP codeOracle2 :=
  collapse_of_premises' (premises_of_d1 hd hInterpB hB hNP)

/-! ## §5 诚实性检查（逐条）

1. `hPS : PSPACE ⊆ OracleP A` —— 不是结论。结论是 `OracleP A = OracleNP A`；
   本条只给 `⊆` 的一半，且**不**提及 `OracleNP`。
2. `hInterpB : SpaceInterpB A` —— 说的是 `PSPACE^A_B ⊆ PSPACE`（机器可模拟），
   量化对象是**单台机器**的模拟，没有出现 `OracleNP`，也没有「相等」字样。
3. `hB : PSPACEWith A ⊆ PSPACEWithB A` —— 两个空间类之间的包含，与 `NP` 无关。
4. `hNP : OracleNP A ⊆ PSPACEWith A` —— 含 `OracleNP`，但方向是 `NP^A → PSPACE^A`，
   是 L16 的**真内容**（路径 DFS），不是 `NP^A ⊆ P^A` 的改写：
   `PSPACEWith` 与 `OracleP` 是不同定义，二者之间的桥正是待证的机器义务。

⇒ **没有一条前提是「`P^A = NP^A`」的换皮**。四条合起来才推出结论，这是装配的本分。
唯一需要读者警惕的是 `hB` 与 `hInterpB` 在直觉上「像」`PSPACE^A ⊆ PSPACE`，
但它们都只在**空间类**层面陈述，`OracleP` 只在 `hPS` 里出现一次。

§5 的结论写进 `NOTES_L23_FINALBGS.md`，并标了「哪几条是机器义务」。
-/

end PvsNP

#print axioms PvsNP.free_oracleP_subset_pspaceWithB
#print axioms PvsNP.free_pspace_subset_pspaceWithRunB
#print axioms PvsNP.free_globB_subset_runB
#print axioms PvsNP.free_pspace_subset_oracleP_d1
#print axioms PvsNP.pspaceWith_subset_oracleP_of_premises
#print axioms PvsNP.collapse_of_premises
#print axioms PvsNP.collapse_of_premises'
#print axioms PvsNP.collapse_d1
#print axioms PvsNP.premises_of_d1
#print axioms PvsNP.free_queryBounded_of_pspaceB
#print axioms PvsNP.supply_interpB
#print axioms PvsNP.supply_np
