# L270 · 塌缩定理「新文件版」：两条腿组装 + 给 `Collapse.lean` 的精确 diff

> 2026-11-30 · 新文件 `PvsNP/CollapseCodeOracle.lean`（gate **EXIT=0**，零 error、零 sorry，
> 公理全部 ⊆ `{propext, Classical.choice, Quot.sound}`）。**未改 `Collapse.lean`**（一行没动）。
> 只读：`NOTES_L264_PRINTEREXACT.md`（腿一接口）、`TqbfRoute`（切片接口）、
> `FinalBGS`（BGSPremises 链）、`CollapseCodeQuerySim`（L258 机器接口）、`Collapse.lean`。

## 0 一句话结论

**腿一是真定理（带两条命名工程义务）；腿二在仓库里只有「条件版」两种口径，都不无条件。**
所以「把 `Collapse.lean` 那个洞补成无条件定理」**现在做不到**，能做的是：
把 `bgs_collapse` 的陈述**从无条件降成带 3 条显式前提的条件版**，证明只需 **8 行**
（`collapse_codeOracle2_of_slice hA hB hSlice`）。diff 在 §4，等 Gary 拍板要不要降陈述。

## 1 接口对齐判定（腿二在 `codeOracle2` 下缺什么，逐条）

| 腿二口径 | 需要的定理 | 仓库现状 | 缺什么（本轮处理） |
|---|---|---|---|
| A 切片 | `SliceGapFor codeOracle2`（= `∀ j q, ∃ s, ∀x, acceptsInSpace s.M x (|x|^s.d+s.d) ↔ x ∈ oracleSliceLang codeOracle2 j q`） | `TqbfRoute.SliceGapFor` 定义有、`slice_lang_pspace_bound` 等价性有 | **本体没有**：切片语言 ∈ PSPACE 需要一台 `SpaceDecider` 枚举 `2^{q(|x|)}` 证书 ⇒ Savitch（仓库无）。写成**显式前提 `hSlice`** |
| B 机器 | `CodeQuerySim`（`∃ k m U d, ∀ s z S, …`，L258 `codeQuerySim_of_inline : InlineSimSpec ⇒ CodeQuerySim`） | `OracleInPSPACE.codeOracle2_in_PSPACE : CodeQuerySim → codeOracle2Lang ∈ PSPACE` ✅ | `InlineSimSpec` 的**实例**（真 `Fin k` 通用机）没建 ⇒ `CodeQuerySim` 未证。写成**显式前提 `hQ`** |
| B 续 | `InlineSimSpecB`（L20 去 `hQ` 版） | `PSPACEWithB` 里已定义；`spaceInterpB_of_memPSPACE` ✅ | 实例同样没建。写成**显式前提 `hSimB`** |
| B 收尾 | L16 机族 `sel` + `SliceFamilyCorrect` + `SliceFamilyBudget` | `FinalBGS` 全有 | `sel` 是**数据**（要与 `hNP`/`hBufBdd` 一起给），不是可证命题 |

腿一（`PSPACE ⊆ P^{codeOracle2}`）：`pspace_subset_OracleP_unconditional hA hB`，
`hA : ExactGapSmallD`（`d∈{0,2}`，未造机）、`hB : ExactGapBigD`（`3≤d`，只差 `|x|≤1` 派发）。
⇒ 腿一**也是条件版**（L268 在补 `d=2`）。

**结论**：整条塌缩定理在仓库现状下**最多是 5 条前提的条件版**：
`ExactGapSmallD`、`ExactGapBigD`、外加腿二任一口径（`hSlice` 或 `hQ ∧ hSimB ∧ sel ∧ hNP ∧ hBufBdd`）。
没有一条能当无条件定理写 —— 写了就是假定理。

## 2 本轮交付（`PvsNP/CollapseCodeOracle.lean`，全真、零 sorry）

| 定理 | 陈述 | 公理 |
|---|---|---|
| `codeOracle2_pspace_subset_oracleP` | `ExactGapSmallD → ExactGapBigD → PSPACE ⊆ OracleP codeOracle2` | 干净 |
| `SliceGap_codeOracle2`（def） | `:= SliceGapFor codeOracle2`（前提名） | — |
| **`collapse_codeOracle2_of_slice`** | `hA → hB → SliceGapFor codeOracle2 → ∃ A, OracleP A = OracleNP A`（**逐字同 `bgs_collapse`**） | 干净 |
| `codeOracle2Lang_eq_oracleLang` | `codeOracle2Lang = oracleLang codeOracle2`（`rfl`） | 干净 |
| **`interpB_codeOracle2_of_codeQuerySim`** | `CodeQuerySim → InlineSimSpecB → SpaceInterpB codeOracle2` | 干净 |
| **`collapse_codeOracle2_inline`** | `hA → hB → CodeQuerySim → InlineSimSpecB → sel → hNP → hBufBdd → OracleP codeOracle2 = OracleNP codeOracle2` | 干净 |
| **`collapse_codeOracle2`** | 上行 `∃ A, OracleP A = OracleNP A`（**逐字同 `bgs_collapse`**） | 干净 |

⚠️ **一个名字相撞的坑（本轮踩到，记下来）**：`SpaceInterp.lean` 有一个**无参**的
`PvsNP.InlineSimSpec`（老版，带 `hQ` 副作用），`CollapseCodeQuerySim.lean` 有一个**带参**的
`PvsNP.InlineSimSpec (k m U d)`（L258 版）。**两个文件不能同时 import**（`environment already
contains 'PvsNP.InlineSimSpec'`）。故本文件 import `FinalBGS`（→ `SpaceInterp` 老 `InlineSimSpec`），
腿二机器口径用 **`CodeQuerySim`** 作前提；L258 的桥是现成的
`CollapseCodeQuerySim.codeQuerySim_of_inline : InlineSimSpec k m U d → CodeQuerySim`，
要用它请在单独文件里接（两个 `InlineSimSpec` 不能同场）。

## 3 为什么 `∃` 形只给 `collapse_codeOracle2_of_slice` + `collapse_codeOracle2`（机器路线）

`bgs_collapse_of_pspace_and_slice` 的见证在 `∃` 里，`obtain` 之后**不可归约**到 `codeOracle2`，
所以「切片路线的指名强形式 `OracleP codeOracle2 = OracleNP codeOracle2`」在不多写 20 行
（把该定理的证明就地重放）的前提下拿不到 —— 本文件**不写**它，只给 `∃` 形；
指名强形式由**机器路线**（`collapse_codeOracle2_inline` / `collapse_codeOracle2`）给到。

## 4 给 `Collapse.lean` 的精确 diff（**未执行**，等 Gary 拍板）

### 4.1 判断：这不是「补个证明」，是「降陈述」

`Collapse.lean` 的那句是 `theorem bgs_collapse : ∃ A, OracleP A = OracleNP A`（**无条件**）；
它的洞是 `exists_slice_space_decider … := by sorry`（第 106–108 行），
即 `SliceGapFor upspaceOracle` —— 与腿二同型、同缺口（Savitch / 通用模拟机）。
仓库现状下**没有**无条件证明 ⇒ 只能把 `bgs_collapse` 降成条件版（3 条前提），
**或者**等腿二真机（Savitch 或 `InlineSimSpec` 实例）落地再补。二者 Gary 选。

### 4.2 改前（现状，逐字）

```lean
-- 第 5 行后（现有 import 段末尾）
import PvsNP.TagDecide
```

```lean
-- 第 106–108 行
theorem exists_slice_space_decider (j : ℕ) (q : ℕ[X]) :
    ∃ s : SpaceDecider,
      ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q := by
  sorry
```

```lean
-- 第 120 行
theorem bgs_collapse : ∃ A, OracleP A = OracleNP A := by
  classical
  refine ⟨collapseA, ?_⟩
  …（第 120–145 行原证明体，依赖上面的 sorry 定理）
```

### 4.3 改后（逐字）

```lean
-- ① import 段末尾加一行
import PvsNP.TagDecide
import PvsNP.CollapseCodeOracle
```

```lean
-- ② 删掉第 106–108 行的 `exists_slice_space_decider`（连同 §Gap 注释整块 84–108 行），
--    以及只服务于它的 `sliceLang_mem_OracleP_upspace`（111–114）、
--    `slice_mem_OracleP_collapseA`（116–118）—— 三块都直接挂在那条 sorry 上。
--    （若想留 API，可保留名字但把证明换成 `SliceGapFor upspaceOracle j q` 的显式前提，
--     见 4.4 备选。）
```

```lean
-- ③ 第 120 行的 `bgs_collapse` 整段（120–145）替换为：
/-- **BGS 坍缩（条件版）**：腿一两条工程义务 + 腿二（切片口径）⇒ `∃ A, P^A = NP^A`。
无条件的旧陈述依赖 `exists_slice_space_decider`（Savitch / 通用模拟机，仓库未建），
故现实陈述带三条显式前提。证明逐字来自 `PvsNP/CollapseCodeOracle.lean`。 -/
theorem bgs_collapse (hA : ExactGapSmallD) (hB : ExactGapBigD)
    (hSlice : SliceGapFor codeOracle2) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  collapse_codeOracle2_of_slice hA hB hSlice
```

**新定理名**：不新增（直接引用 `PvsNP.collapse_codeOracle2_of_slice`）。
**要加的 import**：`import PvsNP.CollapseCodeOracle`（一行；它转带 `TqbfRoute`/`FinalBGS`/
`CollapsePrinterExact`）。

### 4.4 备选（保留原 API 形状，只换前提）

若下游有代码在 `Collapse.exists_slice_space_decider` / `collapseA = upspaceOracle` 上，
则改成「前提注入」而**不动 `collapseA`**：

```lean
-- 改前
theorem exists_slice_space_decider (j : ℕ) (q : ℕ[X]) : ∃ s : SpaceDecider, … := by sorry
-- 改后
theorem exists_slice_space_decider (hSlice : SliceGapFor upspaceOracle)
    (j : ℕ) (q : ℕ[X]) : ∃ s : SpaceDecider,
      ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q :=
  hSlice j q
```
（`oracleSliceLang_upspace` 是 `rfl`，直接 `simpa [oracleSliceLang_upspace] using hSlice j q`
即可 —— **本轮已在临时文件里机检通过（EXIT=0，零 error）**，临时文件已删。）
这样 `bgs_collapse` 只需多接一个 `hSlice` 参数，原证明体**一字不改**。

## 5 下一步（按性价比）

1. **腿二口径 A 才是 `/Collapse.lean` 的正门**：`SliceGapFor upspaceOracle`（= 4.4 的 `hSlice`）。
   它与 `SliceGapFor codeOracle2` **同缺口**（都要 Savitch 或真枚举机）⇒ 做一台就两处通用。
2. 腿一还差 `d=2`（L268 在推）⇒ 拿到后 `hA` 只剩 `d=0`。
3. 腿二口径 B 只需 `InlineSimSpec`（L258）**实例**；一旦有，`codeQuerySim_of_inline` +
   `interpB_codeOracle2_of_codeQuerySim` + `collapse_codeOracle2_inline` 全自动接通。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有 `.lean`。
