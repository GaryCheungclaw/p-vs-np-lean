# L254 · A 路线第一步：固定判定器 oracle（`PvsNP/CollapseFixOracle.lean`）

> 2026-11-30 · 新文件 `PvsNP/CollapseFixOracle.lean`，**未改任何已存在 `.lean`**，未 `lake build`。
> 单文件 gate：`lake env lean PvsNP/CollapseFixOracle.lean` → **EXIT 0**，零 `sorry`/`admit`，
> 公理 ⊆ `{propext, Classical.choice, Quot.sound}`。commit `6ec13de`（前半）+ 本条（后半）。

## 0 一句话

把 `upspaceOracle` 的**宇宙量词** `∃ i` 砍成「**只认一台固定 `i₀`**」后，oracle 查询就有了
**单一固定次数** `d_{i₀}`（对照 L239 的 `no_uniform_degree_bound`：宇宙量词版**没有**统一次数）。
本卡证成：`fixedOracle i₀` 的单次查询在 `|x|^{d_{i₀}}` 内可自答、`i₀`-tag 语言 ∈ `PSPACE`、
与 `upspaceOracle` 不等价。`NP^A ⊆ PSPACE` 只剩「造一台内联模拟机」（本卡未造，显式假设）。

## 1 定义

```lean
noncomputable def fixedOracle (i₀ : ℕ) : List Bool → Bool := fun w =>
  @decide (∃ x, w = tagEncode i₀ x ∧
      acceptsInSpace (enumSpaceDecider i₀).M x
        (x.length ^ (enumSpaceDecider i₀).d + (enumSpaceDecider i₀).d) = true) _
```

与 `upspaceOracle` 类型一致（`List Bool → Bool`），差别：`∃ i, ∃ x` → 固定 `i₀`、只 `∃ x`。

## 2 本卡已证（全部 axiom-clean）

| 引理 | 内容 | 意义 |
|---|---|---|
| `fixedOracle_tag_self` | 在 `tagEncode i₀ x` 上答案 = 跑 `enumSpaceDecider i₀` 的接受结果 | 与 `upspaceOracle_tag_iff` 同形 |
| `fixedOracle_tag_other` | `i ≠ i₀ ⇒ fixedOracle i₀ (tagEncode i x) = false` | **分歧点** |
| `fixedOracle_decidable_in_space` | 单次查询 = `acceptsInSpace …M x (|x|^{d}+d)` | 固定次数自答 |
| `fixedOracle_uniform_degree` | `∃ d, ∀ x, 查询 ⇔ acceptsInSpace …M x (|x|^d+d)`，取 `d = d_{i₀}` | **正对照** `no_uniform_degree_bound` |
| `fixedOracle_tag_eq_spaceLang` | `{x | fixedOracle i₀ (tagEncode i₀ x)} = spaceLang i₀` | 语言归约 |
| `fixedOracle_lang_mem_PSPACE` | 上述语言 ∈ `PSPACE`（单一次数 `d_{i₀}`） | oracle 本体在 PSPACE |
| `acceptAllTM_accepts_nil` | 一台 `start=accept` 空机在 `S≥1` 下接受 `[]` | 造见证机 |
| `fixedOracle_upspace_disagree_of_accepted` | 任一「被接受的 off-`i₀` tag」上二者答案相反 | 分歧机制（显式条件版） |
| `fixedOracle_not_universal` | `fixedOracle i₀ ≠ upspaceOracle`（∀ i₀） | 二者不等价（无条件） |
| `np_fixedOracle_subset_pspace` | `OracleP A ⊆ PSPACE` + `OracleNPSlice A ⊆ PSPACE` ⇒ `OracleNP A ⊆ PSPACE`，`A = fixedOracle i₀` | **组装骨架**（把缺口显式化） |

`fixedOracle_not_universal` 的构造：`enumSpaceDecider` 满射 ⇒ 两台「接受一切、仅 `d` 不同」
的判定器 `accAll1/accAll2`（`d=1,2`）给出两个**不同**下标 `i₁ ≠ i₂` ⇒ 至少一个 `≠ i₀`；
在该下标上对 `[]` 二者答案 `false` vs `true`。

## 3 `np_fixedOracle_subset_pspace` 还差什么（**下一张卡**）

`np_fixedOracle_subset_pspace` 目前把两项写成**显式假设**：

* `hP : OracleP (fixedOracle i₀) ⊆ PSPACE`
* `hS : OracleNPSlice (fixedOracle i₀) ⊆ PSPACE`

二者缺的是**同一台机**：一台**纯 `TM`（无 oracle 口）**的内联模拟器。空间账（已算清）：

* 外层模拟 OTM / 验证器：多项式时间 `p(|x|)`（空间 ≤ 时间）。
* 每次 oracle 询问 `w`（`|w| ≤ poly(|x|)`）按 `fixedOracle_decidable_in_space` 内联跑
  `(enumSpaceDecider i₀).M`，占空间 `|w|^{d_{i₀}} + d_{i₀} ≤ poly(|x|)^{d_{i₀}} = |x|^{a + c·d_{i₀}}`。
* 合起来仍是**单一多项式次数** `a + c·d_{i₀}`（`a` 来自外层时间度、`c` 来自 `|w| ≤ |x|^c`）。
  **这正是「`max(poly, d_{i₀})`」**——宇宙量词版做不到，因为它要 `sup_i d_i = ∞`。

**缺的那台机 = `OracleInline.lean` 里 `SpaceDeciderWith` → `SpaceDecider` 的转换 + 显式空间账。**
不是新数学，是把 `OTM` 的 `orun` 折叠成 `TM` 并证「每步带长 ≤ `configCount k m S`」。

## 4 `PSPACE ⊆ P^{fixedOracle i₀}` 还差什么（**另一张卡，本卡不碰**）

⚠️ **必须点名一条诚实的限制**：对**任意** `i₀`，`PSPACE ⊆ P^{fixedOracle i₀}` **一般不成立**。
`fixedOracle i₀` 只认 `enumSpaceDecider i₀` 这**一台**判定器，它判的语言 ∈ `PSPACE`，
但**不是** `PSPACE`-完全的；`PSPACE` 里次数 `> d_{i₀}` 的语言无法归约到它。
经典 BGS 的 `A` 是 **`PSPACE`-完全语言（如 TQBF）**，正是靠「完全性」才有 `PSPACE ⊆ P^A`。

所以闭合 `P^A = NP^A` 需要的**不是**本卡这台的任意 `i₀`，而是：

1. **一台 `PSPACE`-完全判定器 `A*`**（TQBF 的 `SpaceDecider`），记其下标 `i*`；
   `fixedOracle i*` 的**查询侧**（`NP^{A*} ⊆ PSPACE`）本卡机制直接套（把 `i₀ := i*`）。
2. **多项式多一归约 `≤ₚ`**：`∀ L ∈ PSPACE, L ≤ₚ A*`（`Relativization.lean` 目前**没有** `≤ₚ`、
   归约机、完全性定义——这是**真工作量**，要造归约 `TM`）。
3. 归约机是多项式时间（空间自动多项式）⇒ `L ∈ P^{A*}`，得 `PSPACE ⊆ P^{A*}`。

一句话给下一棒：
> **先造 `A*`（TQBF `SpaceDecider`）+ `≤ₚ` 归约机**；`NP^{A*} ⊆ PSPACE` 用本卡 + 内联模拟机（§3）；
> 两头一接即 `P^{A*} = NP^{A*}`。**`sliceLang`/`upspaceOracle` 那条路到此正式废弃**（`upspaceOracle`
> 的宇宙量词与「oracle ∈ PSPACE」自相矛盾，L239 已判）。

## 5 红线自检

- 零 `sorry`/`admit`：✅
- 公理：✅ 全部 ⊆ `{propext, Classical.choice, Quot.sound}`（见文件末 `#print axioms`）
- 未改已存在 `.lean`：✅（只新增 `PvsNP/CollapseFixOracle.lean` + 本 NOTES）
- 未 `lake build`：✅（单文件 `lake env lean`）
- 没写假定理：✅ —— `np_fixedOracle_subset_pspace` 把两项缺口写成**显式假设**；
  §4 明确写出「任意 `i₀` 下 `PSPACE ⊆ P^{fixedOracle i₀}` 一般**假**」，未声称它成立。
