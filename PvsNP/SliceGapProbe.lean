/-
# S2-N106 · 把 `SliceGapFor codeOracle2` 拆成最小子义务（附循环判定）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 0. 一句话结论（先给答案）

1. `SliceGapFor codeOracle2` **不是**不透明的一格。它**逐字等价于**
   `∀ j q, oracleSliceLang codeOracle2 j q ∈ PSPACE`（§1，双向机检）。
   也就是说：它的全部内容 = 「那一族可数多个切片语言都在 PSPACE 里」，
   **完全不提** `OracleP` / `OracleNP` / 坍缩。
2. 从这个等价**无条件**能推出 `OracleNPSlice codeOracle2 ⊆ PSPACE`（§3）。
   再并上库里已有的 `PSPACE ⊆ OracleP codeOracle2`（无条件）就得到坍缩 —— 这就是
   库里那条 `oracleP_eq_oracleNP_codeOracle2_of_sliceGap`，本文件不改它。
3. **循环判定：不是等价，库内只证得到单向 `SliceGapFor ⇒ 坍缩`。**
   反向 `坍缩 ⇒ SliceGapFor` 在本库里**证不出来**，而且它的代价是**两条纯机器义务**：
   `SpaceInterp codeOracle2`（通用空间模拟机）与 `RelativeDecidersInP codeOracle2`
   （把每台相对机时钟化成一族多项式时间判定器）。§5 把「补上这两条之后
   `SliceGapFor ↔ 坍缩`」写成了机检定理。这两条都**与 BGS 无关**（不是复杂度猜想，
   是「有一台机器」），所以补上也不构成逻辑循环。
4. 真正缺的东西（§7 表）：`SliceGapFor` 的每格 = `NP^{PSPACE} ⊆ PSPACE`，
   语义上靠 **Savitch**（`NPSPACE = PSPACE`）；那是本仓库**没有**的定理。
   它**不等价于 BGS**：BGS 是「存在坍缩 oracle」，这里是「PSPACE 对 NP 切片封闭」。

## 1. 逐字定义（`TqbfRoute.lean:130`）

```
def SliceGapFor (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
    ∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
      x ∈ oracleSliceLang A j q
```

`§0` 末尾的 `sliceGapFor_verbatim` 用 `rfl` 把它重新钉一遍（防止抄错形状）。

## 2. 它在链路上被消费的每一处（定理名 + 行号）

定义本体：`TqbfRoute.lean:130`。

| 消费者 | 文件:行 | 消费形状 |
|---|---|---|
| `bgs_collapse_of_pspace_and_slice` | `TqbfRoute.lean:149` | 任意 `A`：`SliceGapFor A` + `PSPACE ⊆ P^A` ⇒ `∃A', P^{A'} = NP^{A'}` |
| `TqbfObligations`（def） | `TqbfRoute.lean:181` | 打包成一条 `Prop` |
| `oracleNPSlice_subset_oracleP_of_sliceGap` | `RelativizationBarrier.lean:141` | + `PSPACE ⊆ P^A` ⇒ `OracleNPSlice A ⊆ P^A` |
| `oracleNP_eq_oracleP_of_sliceGap` | `RelativizationBarrier.lean:164` | 同上 ⇒ `OracleNP A = OracleP A` |
| `oracleP_eq_oracleNP_codeOracle2_of_sliceGap` | `RelativizationBarrier.lean:177` | `A = codeOracle2`（`hPS` 无条件） |
| `exists_collapse_of_sliceGap` | `RelativizationBarrier.lean:182` | ⇒ `∃A, P^A = NP^A` |
| `not_sliceGapFor_codeOracle2_of_no_collapse` | `RelativizationBarrier.lean:189` | 逆否：`∀A, P^A ≠ NP^A ⇒ ¬SliceGapFor` |
| `CodeOracleObligations`（def） | `CodeOracleRoute.lean:124` | `PSPACE ⊆ P^{codeOracle2} ∧ SliceGapFor codeOracle2` |
| `codeOracle_route_of_slice` | `CodeOracleRoute.lean:134` | 只吃切片那一格 ⇒ 坍缩 |
| `codeOracle_collapse_of_strict` | `PspaceOracle.lean:235` | 严格口径版 |
| `collapse_codeOracle2_of_slice` | `CollapseCodeOracle.lean:60` | 吃 `ExactGapSmallD/BigD` 与切片格 ⇒ 坍缩 |
| `codeOracle_collapse_of_...` | `CollapseReductionPlan.lean:106` | 归约计划 |
| `sliceGapFor_codeOracle2_of_inlineCertSearch` | `SliceGapCert.lean:288` | 每 `(j,q)` 一台规格机 ⇒ 全档 |
| `sliceGapFor_of_components` | `CertSearchAssemble.lean:371` | 组件包 ⇒ 全档 |
| `SliceGapStrictFor → SliceGapFor` | `SliceStrict.lean:36` | 加停机口径 ⇒ 弱口径 |
| `slice_lang_pspace_of_decider` | `SliceSemBridge.lean:150` | 逐格 ⇒ 切片 ∈ PSPACE |

小结：**所有**消费者都只用「`SliceGapFor A` ⇒ 某样东西」这个方向；
**没有一处**用它的反方向。这一点是 §5–§6 判循环的依据。

-/

import PvsNP.SliceSemBridge
import PvsNP.RelativizationBarrier
import PvsNP.SpaceInterp

namespace PvsNP

open Polynomial

/-! ## §0 定义形状再钉一次（`rfl`） -/

/-- `SliceGapFor A` 的逐字展开。`rfl` 打穿，说明本文件讨论的正是库里那个定义。 -/
theorem sliceGapFor_verbatim (A : List Bool → Bool) :
    SliceGapFor A
      = (∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
          ∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
            x ∈ oracleSliceLang A j q) := rfl

/- 消费点确实都在（机检名字，行号见文件头 §2）。 -/
#check @bgs_collapse_of_pspace_and_slice
#check @oracleNPSlice_subset_oracleP_of_sliceGap
#check @oracleNP_eq_oracleP_of_sliceGap
#check @oracleP_eq_oracleNP_codeOracle2_of_sliceGap
#check @exists_collapse_of_sliceGap
#check @not_sliceGapFor_codeOracle2_of_no_collapse
#check @codeOracle_route_of_slice
#check @slice_lang_pspace_of_decider

/-! ## §1 Sub1：定义式等价

`PSPACE` 的定义（`SpaceSim.lean:130`）是
`∃ s : SpaceDecider, ∀ x, x ∈ L ↔ acceptsInSpace s.M x (|x|^s.d + s.d) = true`。
`SliceGapFor` 的每一格是同一个东西，只是 `↔` 写反了。所以逐格翻面即可，
**没有任何新内容**。这一条把 `SliceGapFor` 从「关于 `A` 的一句抽象话」
变成「一族语言都属于 PSPACE」。 -/

/-- **Sub1（双向，无条件）**：`SliceGapFor A` ⟺ 每个切片语言都在 `PSPACE` 里。 -/
theorem sliceGapFor_iff_forall_slice_mem_pspace (A : List Bool → Bool) :
    SliceGapFor A ↔ ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang A j q ∈ PSPACE := by
  constructor
  · intro h j q
    exact slice_lang_pspace_of_decider A h j q
  · intro h j q
    exact (slice_lang_pspace_bound A j q).1 (h j q)

/-- **Sub1 的正向单列**（消费处只要这一半时用它）。 -/
theorem forall_slice_mem_pspace_of_sliceGap {A : List Bool → Bool}
    (h : SliceGapFor A) (j : ℕ) (q : ℕ[X]) : oracleSliceLang A j q ∈ PSPACE :=
  (sliceGapFor_iff_forall_slice_mem_pspace A).1 h j q

/-- **Sub1 的反向单列**（给 §5 的反向装配用）。 -/
theorem sliceGapFor_of_forall_slice_mem_pspace {A : List Bool → Bool}
    (h : ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang A j q ∈ PSPACE) : SliceGapFor A :=
  (sliceGapFor_iff_forall_slice_mem_pspace A).2 h

/-! ## §2 结构性推论：`SliceGapFor` 只依赖相对语言

切片语言只经 `oracleRelativeLang A j` 依赖 `A`（`SliceSemBridge` 已证
`mem_oracleSliceLang_iff_exists_relative`）。所以只要两个 oracle 的相对语言相同，
`SliceGapFor` 真假相同。这条说明：`SliceGapFor` 的**全部参数内容**
就是「每个相对语言所生成的 NP 切片落在 PSPACE」。 -/

/-- **`SliceGapFor` 沿相对语言不变**。 -/
theorem sliceGapFor_iff_of_relativeLang_eq {A B : List Bool → Bool}
    (h : ∀ j : ℕ, oracleRelativeLang A j = oracleRelativeLang B j) :
    SliceGapFor A ↔ SliceGapFor B := by
  rw [sliceGapFor_iff_forall_slice_mem_pspace A,
    sliceGapFor_iff_forall_slice_mem_pspace B]
  constructor
  · intro hh j q
    rw [← slice_lang_eq_of_relative_eq A B j (fun y => by rw [h j]) q]
    exact hh j q
  · intro hh j q
    rw [slice_lang_eq_of_relative_eq A B j (fun y => by rw [h j]) q]
    exact hh j q

/-! ## §3 Sub3：`SliceGapFor ⇒ 所有 NP 切片 ∈ PSPACE`（单向，只吃 `SliceGapFor A`）

这是 §1 的一个**推论**，也是 §5 反向装配的关键砖。证明与
`oracleNPSlice_subset_oracleP_of_sliceGap` 逐字相同，只是终点从 `P^A` 换成
`PSPACE`（于是不再需要 `PSPACE ⊆ P^A` 那条前提）。 -/

/-- **Sub3**：`SliceGapFor A` ⇒ 每个 `OracleNPSlice A` 里的语言都在 `PSPACE`。 -/
theorem oracleNPSlice_subset_pspace_of_sliceGap {A : List Bool → Bool}
    (h : SliceGapFor A) : OracleNPSlice A ⊆ PSPACE := by
  classical
  rintro L ⟨W, hW, q, hq⟩
  obtain ⟨j, hdec⟩ := OracleP.exists_enum hW
  have hL : L = oracleSliceLang A j q := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hyW⟩ := (hq x).1 hx
      have hacc := (hdec y).2.2 hyW
      simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval]
      exact decide_eq_true ⟨y, hy, hacc⟩
    · intro hev
      simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval] at hev
      obtain ⟨y, hy, hacc⟩ := of_decide_eq_true hev
      have hyW : y ∈ W := (hdec y).2.1 hacc
      exact (hq x).2 ⟨y, hy, hyW⟩
  rw [hL]
  exact forall_slice_mem_pspace_of_sliceGap h j q

/-- 与库里那条 `OracleNPSlice ⊆ P^A` 的关系：`hPS` 只用来把 `PSPACE` 送进 `P^A`。
（机检：Sub3 + `hPS` 重证 `RelativizationBarrier` 的那条，确认没有多要东西。） -/
theorem oracleNPSlice_subset_oracleP_of_sliceGap' {A : List Bool → Bool}
    (h : SliceGapFor A) (hPS : PSPACE ⊆ OracleP A) : OracleNPSlice A ⊆ OracleP A :=
  fun _ hL => hPS (oracleNPSlice_subset_pspace_of_sliceGap h hL)

/-! ## §4 反向缺的第一块砖：`RelativeDecidersInP`

§3 是单向。反向要证「每个切片 ∈ `OracleNPSlice A`」，于是需要
**相对语言本身在 `P^A` 里** —— 即每台 `enumDecider j` 都得被时钟化成
一台多项式时间判定器。这不是 `SliceGapFor` 能给的，也不是库里任何定理能给的
（见 §7 的判定表）。本文件把它写成**具名前提**，并机检它够用。 -/

/-- **相对判定器前提**：每个相对语言都属于 `P^A`。 -/
def RelativeDecidersInP (A : List Bool → Bool) : Prop :=
  ∀ j : ℕ, oracleRelativeLang A j ∈ OracleP A

/-- 展开成 `ODecidesInTime` 形状（`rfl`：这正是 `OracleP` 的定义）。 -/
theorem relativeDecidersInP_iff (A : List Bool → Bool) :
    RelativeDecidersInP A ↔ ∀ j : ℕ,
      ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (p : ℕ[X]),
        ODecidesInTime M A (oracleRelativeLang A j) (fun n => p.eval n) :=
  Iff.rfl

/-- **Sub4**：相对语言在 `P^A` ⇒ 每个切片都在 `OracleNPSlice A` 里
（直接按 `OracleNPSlice` 的定义，用 `W := oracleRelativeLang A j` 见证）。 -/
theorem sliceLang_mem_oracleNPSlice_of_relativeDeciders {A : List Bool → Bool}
    (h : RelativeDecidersInP A) (j : ℕ) (q : ℕ[X]) :
    oracleSliceLang A j q ∈ OracleNPSlice A :=
  ⟨oracleRelativeLang A j, h j, q,
    fun x => mem_oracleSliceLang_iff_exists_relative A j q x⟩

/-- **Sub5（反向装配）**：`RelativeDecidersInP A` + `OracleNPSlice A ⊆ PSPACE`
⇒ `SliceGapFor A`。 -/
theorem sliceGapFor_of_relativeDeciders_and_subset {A : List Bool → Bool}
    (h : RelativeDecidersInP A) (hsub : OracleNPSlice A ⊆ PSPACE) : SliceGapFor A := by
  rw [sliceGapFor_iff_forall_slice_mem_pspace A]
  intro j q
  exact hsub (sliceLang_mem_oracleNPSlice_of_relativeDeciders h j q)

/-- **Sub2（条件等价）**：`RelativeDecidersInP A` 下，
`SliceGapFor A` ⟺ `OracleNPSlice A ⊆ PSPACE`。**双向机检**。 -/
theorem sliceGapFor_iff_oracleNPSlice_subset_pspace_of_relativeDeciders
    {A : List Bool → Bool} (h : RelativeDecidersInP A) :
    SliceGapFor A ↔ OracleNPSlice A ⊆ PSPACE :=
  ⟨fun hs => oracleNPSlice_subset_pspace_of_sliceGap hs,
    fun hsub => sliceGapFor_of_relativeDeciders_and_subset h hsub⟩

/-! ## §5 循环判定：反向缺的第二块砖是 `SpaceInterp`

反向到坍缩要 `OracleNPSlice A ⊆ PSPACE`（§4）再换成 `⊆ P^A`，而
`P^A` 换成 `PSPACE` 的方向正是库里那个**具名机器缺口** `SpaceInterp A`
（`OracleInPSPACE.lean:423`，等价于 `PSPACE^A ⊆ PSPACE`，
`SpaceInterp.lean:267`）。本文件只用它的**充分性**：`SpaceInterp A` 加上
库里无条件的 `OracleP A ⊆ PSPACEWith A` 就给出 `OracleP A ⊆ PSPACE`。

于是补上这两块砖之后，`SliceGapFor` 与坍缩**确实等价** —— 但请注意
这两块砖都是「有机器」，不是任何复杂度猜想。 -/

/-- `SpaceInterp A` ⇒ `OracleP A ⊆ PSPACE`（两段已有定理的组装）。 -/
theorem oracleP_subset_pspace_of_spaceInterp {A : List Bool → Bool}
    (h : SpaceInterp A) : OracleP A ⊆ PSPACE :=
  fun _L hL => (spaceInterp_iff_subset (A := A)).1 h (oracleP_subset_pspaceWith A hL)

/-- **条件循环定理（一般 `A`）**：`SpaceInterp A` + `RelativeDecidersInP A`
+ `PSPACE ⊆ P^A` ⇒ `SliceGapFor A ↔ P^A = NP^A`。 -/
theorem sliceGapFor_iff_collapse_of_spaceInterp {A : List Bool → Bool}
    (hSI : SpaceInterp A) (hrel : RelativeDecidersInP A) (hPS : PSPACE ⊆ OracleP A) :
    SliceGapFor A ↔ OracleP A = OracleNP A := by
  constructor
  · intro h
    exact (oracleNP_eq_oracleP_of_sliceGap h hPS).symm
  · intro hEq
    refine sliceGapFor_of_relativeDeciders_and_subset hrel ?_
    intro L hL
    exact oracleP_subset_pspace_of_spaceInterp hSI (hEq ▸ Or.inr hL)

/-- **条件循环定理（`codeOracle2`）**：`hPS` 那一头在库里无条件
（`pspace_subset_OracleP_unconditional_final`），所以等价只缺两块机器砖。 -/
theorem sliceGapFor_iff_collapse_codeOracle2_of_spaceInterp
    (hSI : SpaceInterp codeOracle2) (hrel : RelativeDecidersInP codeOracle2) :
    SliceGapFor codeOracle2 ↔ OracleP codeOracle2 = OracleNP codeOracle2 :=
  sliceGapFor_iff_collapse_of_spaceInterp hSI hrel
    pspace_subset_OracleP_unconditional_final

/-! ## §6 只吃 `SliceGapFor` 的单向链（这就是库里已有的路，重新打包成一条） -/

/-- **单向链（全部只吃 `SliceGapFor`，不另加前提）**：
逐格 `∈ PSPACE` ⇒ NP 切片 `⊆ PSPACE` ⇒ `P = NP`（在 `codeOracle2`）⇒ `∃` 坍缩。
注意这条链里**没有**出现任何反向推理。 -/
theorem forward_chain_of_sliceGap (h : SliceGapFor codeOracle2) :
    (∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang codeOracle2 j q ∈ PSPACE) ∧
    OracleNPSlice codeOracle2 ⊆ PSPACE ∧
    OracleP codeOracle2 = OracleNP codeOracle2 ∧
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  ⟨fun j q => forall_slice_mem_pspace_of_sliceGap h j q,
    oracleNPSlice_subset_pspace_of_sliceGap h,
    oracleP_eq_oracleNP_codeOracle2_of_sliceGap h,
    exists_collapse_of_sliceGap h⟩

/-- 逆否（库里那条的重述，用于钉「单项」的方向）：
若处处不坍缩，则切片义务必假。本文件不新增内容，只机检索引没错位。 -/
theorem sliceGapFor_false_of_no_collapse
    (h : ∀ A : List Bool → Bool, OracleP A ≠ OracleNP A) : ¬ SliceGapFor codeOracle2 :=
  not_sliceGapFor_codeOracle2_of_no_collapse h

/-!
## §7 判定表：每条子义务能不能由已有定理推出

| 子义务 | 能否推出 | 依据 / 缺什么 |
|---|---|---|
| **Sub1** `SliceGapFor A ↔ ∀ j q, 切片 ∈ PSPACE` | ✅ 无条件（本文件双向证） | 纯定义翻面（`SpaceSim.lean:130` + `TqbfRoute.lean:130`） |
| **Sub1a** 正向逐格 | ✅ 无条件 | `SliceSemBridge.slice_lang_pspace_of_decider` |
| **Sub1b** 反向逐格 | ✅ 无条件 | `SliceSemBridge.slice_lang_pspace_bound` |
| **Sub3** `SliceGapFor A → OracleNPSlice A ⊆ PSPACE` | ✅ 只吃 `SliceGapFor A`（本文件证） | `OracleP.exists_enum` + Sub1 |
| **Sub4** `RelativeDecidersInP A → 切片 ∈ OracleNPSlice A` | ✅（吃具名前提） | `mem_oracleSliceLang_iff_exists_relative` |
| **Sub5** 反向装配 | ✅（吃两条具名前提） | Sub4 + 子集传递 |
| **Sub2** 条件等价 | ✅ `RelativeDecidersInP A` 下双向 | §4 |
| **前提 P₁** `RelativeDecidersInP codeOracle2` | ❌ **推不出** | 缺「时钟化通用 OTM 模拟机」：对每个 `j` 一台 `OTM` 在 `|y|` 的多项式步内跑完 `enumDecider j`（步数 = 它自己的 `p_j`）并停机。库里 `ODecidesInTime` 的所有实例都是**具体机器**；没有任何通用模拟机定理（`UnivSimTM` / `InterpStep` 家族停在「空间模拟」，不是「多项式时间 OTM 模拟 + 时钟停机」）。语义为真（固定 `j` 常数倍开销），**与 BGS 无关** |
| **前提 P₂** `SpaceInterp codeOracle2` | ❌ **推不出** | 就是 `OracleInPSPACE.lean:423` 那个具名机器缺口（等价于 `PSPACE^{codeOracle2} ⊆ PSPACE`）。要一台**有限状态**通用空间模拟机；`SpaceInterp.lean:28` 明写「`A ∈ PSPACE ⇒ SpaceInterp A` 没证，且按现有定义很可能为假」。语义为真，**与 BGS 无关** |
| **核心格** 每个 `(j,q)` 一台 `SpaceDecider` 判 `NP^{PSPACE}` 切片 | ❌ **推不出** | 语义上这是 `NP^{PSPACE} ⊆ PSPACE`，即 **Savitch**（`NPSPACE = PSPACE`）的可用形式；仓库无 Savitch。已有部分结果：`q = C c` 常数切片无条件可判（`SliceGapCert.sliceGapAt_const`），一般 `q` 需「确定性空间枚举 `2^{q(|x|)}` 个证书」—— 那正是 Savitch 的递归可达性论证 |

**一句话**：`SliceGapFor codeOracle2` 的**全部真实内容** = 「`NP^{PSPACE} ⊆ PSPACE`
（Savitch 层）」，而不是 BGS。它与坍缩之间是**单向**关系；反向要补的两条前提
（P₁、P₂）都是「机器存在性」、都语义为真、都与 BGS 无关。

## §8 自检
-/

#print axioms PvsNP.sliceGapFor_verbatim
#print axioms PvsNP.sliceGapFor_iff_forall_slice_mem_pspace
#print axioms PvsNP.forall_slice_mem_pspace_of_sliceGap
#print axioms PvsNP.sliceGapFor_of_forall_slice_mem_pspace
#print axioms PvsNP.sliceGapFor_iff_of_relativeLang_eq
#print axioms PvsNP.oracleNPSlice_subset_pspace_of_sliceGap
#print axioms PvsNP.oracleNPSlice_subset_oracleP_of_sliceGap'
#print axioms PvsNP.relativeDecidersInP_iff
#print axioms PvsNP.sliceLang_mem_oracleNPSlice_of_relativeDeciders
#print axioms PvsNP.sliceGapFor_of_relativeDeciders_and_subset
#print axioms PvsNP.sliceGapFor_iff_oracleNPSlice_subset_pspace_of_relativeDeciders
#print axioms PvsNP.oracleP_subset_pspace_of_spaceInterp
#print axioms PvsNP.sliceGapFor_iff_collapse_of_spaceInterp
#print axioms PvsNP.sliceGapFor_iff_collapse_codeOracle2_of_spaceInterp
#print axioms PvsNP.forward_chain_of_sliceGap
#print axioms PvsNP.sliceGapFor_false_of_no_collapse

end PvsNP
