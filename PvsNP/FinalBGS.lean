/-
# L25 · 终稿装配：BGS 崩解的「前提 → 结论」一页纸（第 3 条前提改成机器级）

本文件**不造机器、不证新数学**。它把仓库里已经机检的定理摆成一条链，
并把链上还没证的东西收进 `BGSPremises`，逐条注明「已证 / 未证」。

## 与 L23 版的唯一实质差别（L24 的结论逼出来的）

L24（`PvsNP/BufMon.lean`）证明：**类级**的

```
PSPACEWith A ⊆ PSPACEWithB A        -- L23 的 hB（旧口径 ⊆ 新口径）
```

按本仓库这套模型**很可能为假**：旧口径的机器在空间 `n+1` 里能把查询缓冲写到
长 `2^n`（`not_bufBudgetRun_spamOTM` 的见证 `spamOTM`），而新口径要求
`space + buf ≤ |x|^d + d`（多项式）—— 连**命名**那种查询都做不到。
监视机的闸门还会**改变语言**（`mon_rejects_accepted_witness`）。

所以本文件把 `hB` 换成**机器级**的 `hBufBdd`：不是「所有旧口径机都能改造」，
而是「**L16 那台切片搜索机**恰好全程 `space + buf ≤ |x|^d + d`」——
逐字就是 `BufBudgetRun M A d`（`BufMon.mem_spaceWithB_of_bufBudget` 的前提）。
为此 L16 的机器义务从「∃ 机器」改成「**指名**机器」（`sel` 是数据，不是前提）。

## 链条（全部是仓库既有定理 + 两条前提）

```
OracleP A ⊆ PSPACEWithB A            -- L20 §5  free_oracleP_subset_pspaceWithB（无条件）
OracleNP A ⊆ PSPACEWithB A           -- 【前提 hNP + hBufBdd】经 mem_spaceWithB_of_bufBudget
PSPACEWithB A ⊆ PSPACEWithRunB A     -- L20 §4  globB_subset_runB（无条件）
PSPACEWithRunB A ⊆ PSPACE            -- 【前提 hInterpB】SpaceInterpB（机器义务，未证）
PSPACE ⊆ OracleP A                   -- 【前提 hPS】d=1 切片供给（L15b）
-------------------------------------
⇒ OracleP A = OracleNP A             -- OracleP ⊆ OracleNP 是定义（L7 Verifier）
```

⚠️ **类级的 `PSPACEWith A ⊆ OracleP A` 不再出现在装配里**：它正好需要被删掉的
`hB`，而那一条很可能为假。现在只有 **`NP^A` 那一侧**（`OracleNP A`）被推过
`PSPACEWithB` —— 这正是 BGS 崩解真正要用的那一侧。**这是本文件比 L23 弱的地方，
也是它诚实的理由**（见 §5）。

`hPS` 是唯一**已经有条件机检版本**的一条：`pspace_subset_oracleP_codeOracle2_d1`
只要 `∀ s, s.d = 1`。所以 `collapse_d1` 里它不再是假设。
-/
import PvsNP.PSPACEWithB
import PvsNP.ExactBlockD1
import PvsNP.BufMon

namespace PvsNP

open Polynomial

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

/-! ## §1b L16 的切片搜索机：从「∃ 机器」改成「指名机器」

`hB` 的替代品必须能**指名一台机器**说 `BufBudgetRun`。所以 L16 的机器义务在
前提里以**数据**（`sel`）给出，接受条件（`hNP`）与预算（`hBufBdd`）各说一半：

* `hNP`：`sel W q` 认出的正是切片语言 —— 与 `NPSliceSearchWith` 的接受条件逐字一致；
* `hBufBdd`：同一台机全程 `space + buf ≤ |x|^d + d` —— 逐字 `BufBudgetRun`。

两者**互不蕴含**（前者是语言正确性，后者是空间记账），所以前提仍是 4 条。 -/

/-- 一台切片搜索机的**机器数据**（`k`、`m`、`M`、`d`，与 `NPSliceSearchWith`
的 ∃ 内容一一对应）。作为数据给出，好让预算前提指名同一台机。 -/
structure SliceMachine where
  /-- 输入字母表大小。 -/
  k : ℕ
  /-- 工作字母表大小。 -/
  m : ℕ
  /-- 机器本体。 -/
  M : OTM (Fin k) (Fin m)
  /-- 空间/步数刻度指数。 -/
  d : ℕ

/-- 切片语言 `{x | ∃ y, |y| = q(|x|) ∧ y ∈ W}`（即 `OracleNPSlice` 的定义体）。 -/
def sliceOf (W : Language) (q : ℕ[X]) : Language :=
  {x | ∃ y : List Bool, y.length = q.eval x.length ∧ y ∈ W}

/-- `sliceOf` 的定义体摊平（`Iff.rfl`：按定义相等）。 -/
theorem mem_sliceOf {W : Language} {q : ℕ[X]} {x : List Bool} :
    x ∈ sliceOf W q ↔ ∃ y : List Bool, y.length = q.eval x.length ∧ y ∈ W :=
  Iff.rfl

/-- 切片搜索机在输入长度 `n` 上的空间预算 `n^d + d`。 -/
def SliceMachine.S (sm : SliceMachine) (n : ℕ) : ℕ := n ^ sm.d + sm.d

/-- 切片搜索机在输入长度 `n` 上的步数预算。 -/
def SliceMachine.T (sm : SliceMachine) (n : ℕ) : ℕ := configCount sm.k sm.m (sm.S n)

/-- `S`/`T` 记号摊平回 `x.length ^ d + d` / `configCount k m (…)` 的定义体
（给 `mem_spaceWithB_of_bufBudget` 与 `NPSliceSearchWith` 对表用）。 -/
theorem SliceMachine.accepts_unfold (sm : SliceMachine) (A : List Bool → Bool) (L : Language) :
    (∀ x : List Bool, x ∈ L ↔ OAcceptsInSpace sm.M A x (sm.S x.length) (sm.T x.length))
      ↔ (∀ x : List Bool, x ∈ L ↔ OAcceptsInSpace sm.M A x (x.length ^ sm.d + sm.d)
            (configCount sm.k sm.m (x.length ^ sm.d + sm.d))) :=
  Iff.rfl

/-- **L16 内容（机器级、指名）**：机族 `sel` 在 oracle `A` 下认出每个切片语言。
与 `NPSliceSearchWith` 的接受条件逐字一致，只是机器由 `sel` 点名而不是 ∃。 -/
def SliceFamilyCorrect (A : List Bool → Bool)
    (sel : (W : Language) → ℕ[X] → SliceMachine) : Prop :=
  ∀ (W : Language) (q : ℕ[X]), W ∈ OracleP A → ∀ x : List Bool,
    x ∈ sliceOf W q ↔ OAcceptsInSpace (sel W q).M A x ((sel W q).S x.length) ((sel W q).T x.length)

/-- **机器级预算（`BufMon` §3.1 的前提）**：同一机族在**同一些切片上**全程
`space + buf ≤ |x|^d + d`。逐字就是 `BufBudgetRun (sel W q).M A (sel W q).d`
（域与 `NPSliceSearchWith` 一致：只对 `W ∈ OracleP A` 的切片要求）。 -/
def SliceFamilyBudget (A : List Bool → Bool)
    (sel : (W : Language) → ℕ[X] → SliceMachine) : Prop :=
  ∀ (W : Language) (q : ℕ[X]), W ∈ OracleP A → BufBudgetRun (sel W q).M A (sel W q).d

/-- `SliceFamilyCorrect` ⇒ L16 的原义务 `NPSliceSearchWith`（机器指名只是把 ∃ 选出来）。
所以新前提**不弱于** L16：老的 `hNP` 可以从这里重新拿到（反向由选择公理平凡）。 -/
theorem npsliceSearchWith_of_sliceFamily {A : List Bool → Bool}
    {sel : (W : Language) → ℕ[X] → SliceMachine}
    (h : SliceFamilyCorrect A sel) : NPSliceSearchWith A := by
  intro W q hW
  refine ⟨(sel W q).k, (sel W q).m, (sel W q).M, (sel W q).d, fun x => ?_⟩
  exact (SliceMachine.accepts_unfold (sel W q) A (sliceOf W q)).mp (h W q hW) x

/-! ## §2 前提包

四条字段（`hPS`、`hInterpB`、`hNP`、`hBufBdd`）。每条都写成**独立命题**，
不是结论的改写（见 §5 的诚实性检查）。`sel` 是**数据**（L16 的机器族），不是前提。 -/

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
  /-- **L16 的切片搜索机族**（数据，不是前提）：对每个切片 `(W,q)` 一台具体的机器。 -/
  sel : (W : Language) → ℕ[X] → SliceMachine
  /-- **未证（机器义务，单条）**：`sel` 认出每个切片语言（= L16 的接受内容）。
  供给路线：`NPSliceSearchWith A`（证书枚举 + 内联验证器）实际造出该机族。 -/
  hNP : SliceFamilyCorrect A sel
  /-- **未证（机器级预算，取代 L23 的类级 `hB`）**：`sel` 这台机全程
  `space + buf ≤ |x|^d + d`（`BufBudgetRun`）。**这条就是 `hB` 的可证形式**
  （`BufMon` §3.1）；类级版本按本模型很可能为假（`not_bufBudgetRun_spamOTM`）。 -/
  hBufBdd : SliceFamilyBudget A sel

/-! ## §2b 两条前提的「供给路线」（也已机检，含未证义务）

这两条把「机器义务」与「空间类包含」接上，说明前提不是凭空写的：
每条前提都点名了一台**要造的机器**。 -/

/-- `hInterpB` 的供给：`A ∈ PSPACE` + `InlineSimSpecB` ⇒ `SpaceInterpB A`。
（`InlineSimSpecB` 是 L20 去掉 `hQ` 后的机器义务，本仓库未造。） -/
theorem supply_interpB {A : List Bool → Bool} (hA : oracleLang A ∈ PSPACE)
    (hSim : InlineSimSpecB) : SpaceInterpB A :=
  spaceInterpB_of_memPSPACE hA hSim

/-- `hNP` 的供给（L16 原口径）：`NPSliceSearchWith A` ⇒ `OracleNP A ⊆ PSPACEWith A`。 -/
theorem supply_np {A : List Bool → Bool} (h : NPSliceSearchWith A) :
    OracleNP A ⊆ PSPACEWith A :=
  npOracle_subset_pspaceOracle h

/-! ## §2c 为什么第 3 条只能是机器级（L24 的机检证据，不在本文件重证）

* **类级版本很可能为假**：`spamOTM` 空间恒 `|x|+1`、缓冲每步 +1，
  `not_bufBudgetRun_spamOTM` 证明 `BufBudgetRun spamOTM A d` 对**任何** `d` 都假
  —— 即「旧口径空间界」完全不管缓冲。
* **闸门会改变语言**：`mon_rejects_accepted_witness` 给出具体机器 + 具体输入，
  监视机在预算 `0` 下拒绝而被监视机接受。所以「监视机 + 任意预算」≠ 原语言。
* ⇒ 能要的只有「**这台**见证机恰好带预算」（§3.1 的单机级形式）。
* `hInterpB` 不可去：`not_spaceInterp_of_oracleLang_not_mem`（`SpaceInterp.lean`）
  证明 `A ∉ PSPACE` 时 `SpaceInterp A` 必假。
* `hPS` 不可去：去掉后没有任何一条给出 `PSPACE` 与 `OracleP A` 的关系。
-/

/-! ## §3 `NP^A ⊆ PSPACE^A_B ⊆ P^A`（由前提组装，不含循环） -/

/-- **`hNP` + `hBufBdd` ⇒ `OracleNP A ⊆ PSPACE^A_B`**：逐切片用
`mem_spaceWithB_of_bufBudget`（同一台机，`BufBudgetRun` 把 `space ≤ S` 补齐）。 -/
theorem npOracle_subset_pspaceWithB_of_premises (P : BGSPremises) :
    OracleNP P.A ⊆ PSPACEWithB P.A := by
  rintro L (hL | hL)
  · exact free_oracleP_subset_pspaceWithB P.A hL
  · obtain ⟨W, hW, q, hLq⟩ := hL
    refine mem_spaceWithB_of_bufBudget (P.sel W q).M (P.sel W q).d (P.hBufBdd W q hW) ?_
    exact (SliceMachine.accepts_unfold (P.sel W q) P.A L).mp
      (fun x => (hLq x).trans (mem_sliceOf.symm.trans (P.hNP W q hW x)))

/-- L23 的 `hNP`（类级）在这里**是推论**，不是前提：`PSPACE^A_B ⊆ PSPACE^A` 无条件
（L20 `subsetB_subset`）。所以换成机器级没丢东西。 -/
theorem npOracle_subset_pspaceWith_of_premises (P : BGSPremises) :
    OracleNP P.A ⊆ PSPACEWith P.A :=
  Set.Subset.trans (npOracle_subset_pspaceWithB_of_premises P) (subsetB_subset P.A)

/-- **`hInterpB` + `hPS` ⇒ `PSPACE^A_B ⊆ P^A`**（中间站 `PSPACEWithRunB`）。
注意：**没有** `PSPACEWith A ⊆ P^A` 这个类级版本了（它要那条被删掉的 `hB`）。 -/
theorem pspaceWithB_subset_oracleP_of_premises (P : BGSPremises) :
    PSPACEWithB P.A ⊆ OracleP P.A :=
  Set.Subset.trans (free_globB_subset_runB P.A)
    (Set.Subset.trans (pspaceWithRunB_subset_pspace_of_interpB P.hInterpB) P.hPS)

/-! ## §3c 主装配 -/

/-- **主装配**：`BGSPremises ⇒ ∃ A, P^A = NP^A`。

`P^A ⊆ NP^A` 是定义（`OracleP_subset_OracleNP`），反向 =
`NP^A ⊆ PSPACE^A_B`（§3）∘ `PSPACE^A_B ⊆ P^A`（§3）。
（L23 用的 `p_eq_np_of_pspace_subset_p` 要类级 `PSPACEWith ⊆ P^A`，
这里不能用了 —— 直接 `antisymm`。） -/
theorem collapse_of_premises' (P : BGSPremises) :
    OracleP P.A = OracleNP P.A :=
  Set.Subset.antisymm (OracleP_subset_OracleNP P.A)
    (Set.Subset.trans (npOracle_subset_pspaceWithB_of_premises P)
      (pspaceWithB_subset_oracleP_of_premises P))

/-- 同上，`∃` 形式。 -/
theorem collapse_of_premises (P : BGSPremises) :
    ∃ A, OracleP A = OracleNP A :=
  ⟨P.A, collapse_of_premises' P⟩

/-! ## §4 `d = 1` 具体实例：`hPS` 那一条被机检定理消掉

`collapse_d1` 的前提 = 口径约束 `∀ s, s.d = 1` + **剩下三条**（`hInterpB`、`hNP`、`hBufBdd`）。
与 `BGSPremises` 相比少的正是 `hPS`：它由 `pspace_subset_oracleP_codeOracle2_d1 hd` 供给。 -/

/-- §4 的 `BGSPremises` 包装：把 `hd` 代入 `hPS`。 -/
noncomputable def premises_of_d1 (hd : ∀ s : SpaceDecider, s.d = 1)
    (hInterpB : SpaceInterpB codeOracle2)
    (sel : (W : Language) → ℕ[X] → SliceMachine)
    (hNP : SliceFamilyCorrect codeOracle2 sel)
    (hBufBdd : SliceFamilyBudget codeOracle2 sel) : BGSPremises where
  A := codeOracle2
  hPS := free_pspace_subset_oracleP_d1 hd
  hInterpB := hInterpB
  sel := sel
  hNP := hNP
  hBufBdd := hBufBdd

/-- **`d = 1` 版崩解**：`codeOracle2` 作见证，`hPS` 不再出现。 -/
theorem collapse_d1 (hd : ∀ s : SpaceDecider, s.d = 1)
    (hInterpB : SpaceInterpB codeOracle2)
    (sel : (W : Language) → ℕ[X] → SliceMachine)
    (hNP : SliceFamilyCorrect codeOracle2 sel)
    (hBufBdd : SliceFamilyBudget codeOracle2 sel) :
    OracleP codeOracle2 = OracleNP codeOracle2 :=
  collapse_of_premises' (premises_of_d1 hd hInterpB sel hNP hBufBdd)

/-! ## §5 诚实性检查（逐条）

结论：`OracleP A = OracleNP A`。四条前提逐条对照：

1. `hPS : PSPACE ⊆ OracleP A` —— 不是结论。只给 `⊆` 的一半，量化里**不出现
   `OracleNP`**，也不含「相等」。它是 BGS 论文的假设本身（`PSPACE ⊆ P^A`）。
2. `hInterpB : SpaceInterpB A` —— 说的是「每台 `OAcceptsInSpaceB` 机都能被
   `SpaceDecider` 模拟」。量化对象是**单台机器**，没出现 `OracleNP`，也没有「相等」。
3. `hNP : SliceFamilyCorrect A sel` —— 是 L16 的**真内容**（路径 DFS 认切片语言），
   机器由 `sel` 指名。它单独**不**给出 `NP^A ⊆ PSPACE^A`（那还要 `hBufBdd`）。
4. `hBufBdd : SliceFamilyBudget A sel` —— 只有 `BufBudgetRun (sel W q).M A (sel W q).d`：
   一台已指名的机、一个已指名的 `d`，全程 `space + buf ≤ |x|^d + d`。
   **不含**任何类、任何包含关系、任何 oracle 查询语言的语义。它是 L24 §3.1 的前提本身。

⇒ **没有一条前提是「`P^A = NP^A`」的换皮**。四条合起来才推出结论，这是装配的本分。
特别地：`hB`（类级 `PSPACEWith A ⊆ PSPACEWithB A`）**已经不在前提里**
—— 按 L24 它很可能为假（`not_bufBudgetRun_spamOTM`），改成机器级 `hBufBdd` 是本轮的实质改进；
代价是**类级 `PSPACEWith A ⊆ P^A` 不再可得**（§3 只给 `PSPACE^A_B ⊆ P^A`）。

§5 的结论写进 `NOTES_L25_FINALBGS_BUF.md`。
-/

end PvsNP

#print axioms PvsNP.free_oracleP_subset_pspaceWithB
#print axioms PvsNP.free_pspace_subset_pspaceWithRunB
#print axioms PvsNP.free_globB_subset_runB
#print axioms PvsNP.free_pspace_subset_oracleP_d1
#print axioms PvsNP.free_queryBounded_of_pspaceB
#print axioms PvsNP.mem_sliceOf
#print axioms PvsNP.SliceMachine.accepts_unfold
#print axioms PvsNP.npsliceSearchWith_of_sliceFamily
#print axioms PvsNP.supply_interpB
#print axioms PvsNP.supply_np
#print axioms PvsNP.npOracle_subset_pspaceWithB_of_premises
#print axioms PvsNP.npOracle_subset_pspaceWith_of_premises
#print axioms PvsNP.pspaceWithB_subset_oracleP_of_premises
#print axioms PvsNP.collapse_of_premises'
#print axioms PvsNP.collapse_of_premises
#print axioms PvsNP.collapse_d1
#print axioms PvsNP.premises_of_d1
