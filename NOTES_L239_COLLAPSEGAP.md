# L239 · `exists_slice_space_decider`（`PvsNP/Collapse.lean:109`）判定卡

> 2026-11-30 · 只读 + 新文件（`PvsNP/SliceSpaceDeciderScratch.lean`），**未改 `Collapse.lean` / `Main.lean`**，未 `lake build`。
> 新文件 5 条真引理全绿，公理 ⊆ `{propext, Classical.choice, Quot.sound}`，零 `sorry`/`admit`。

## 0 一句话结论

**不是「差最后一段接线」，是「见证选错了对象」——那条 `sorry` 按现在的陈述大概率是错的（至少在 `space = |x|^s.d` 单一多项式次数这个口径下证不出来）。**
缺的不是一台机器，而是「`upspaceOracle` 这个**宇宙级** oracle 本身不在 `PSPACE`」，所以 `NP^{upspaceOracle} ⊆ PSPACE` 这个前提根本不成立。
塌缩定理要成立，得换 oracle 设计（见 §4），不是补一台机。

## 1 那条 `sorry` 到底要什么

`Collapse.lean:109`（逐字）：

```
theorem exists_slice_space_decider (j : ℕ) (q : ℕ[X]) :
    ∃ s : SpaceDecider,
      ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q
```

拆开就是三件事：
- `SpaceDecider.M : TM (Fin k) (Fin m)` —— **纯 `TM`，没有 oracle 口**（`SpaceSim.lean:77`）；
- 空间口径 `|x|^{s.d} + s.d` —— **单一固定次数 `s.d`，对所有输入一致**；
- 要判的语言 `sliceLang j q` 的定义里**带 `upspaceOracle`**（`Collapse.lean:43`）：
  `x ∈ sliceLang j q ⟺ ∃ y, |y| = q.eval|x| ∧ (enumDecider j).M 用 oracle `upspaceOracle` 接受 y`。

也就是说：要一台**纯 TM**，把所有「问 `upspaceOracle`」的地方**内联成实算**，而且整体只能占 `|x|^{固定次数}` 的空间。

## 2 为什么这是真缺口（不是接线）

`upspaceOracle` 的定义（`SpaceSim.lean:182`）：

```
upspaceOracle w = true  ⟺  ∃ i x, w = tagEncode i x ∧
                    acceptsInSpace (enumSpaceDecider i).M x (|x|^{d_i} + d_i) = true
```

`d_i := (enumSpaceDecider i).d`。关键点（本卡已证成真引理）：

- **`exists_spaceDecider_degree_gt`**：`∀ K, ∃ i, K < (enumSpaceDecider i).d`。
  （因为 `enumSpaceDecider` 满射到**全体** `SpaceDecider`，里面就有 `d = K+1` 的那台。）
- **`no_uniform_degree_bound`**：`¬ ∃ d, ∀ i, (enumSpaceDecider i).d ≤ d`。

于是回答一个查询 `w = tagEncode i x` 需要空间 `|x|^{d_i}`，而 `d_i` 随 `i` **无上界**；
被问到的 `i` 最大可到 `|w| ≤ queryBudget = poly(|x|)`。
外层那台 `SpaceDecider` 只有**一个**次数 `s.d`，给的空间是 `|x|^{s.d}`。
对 `d_i > s.d` 且 `|x| ≥ 2` 的查询，`|x|^{d_i} > |x|^{s.d}` —— **内联跑不动**。
`runInSpace` 空间不够就返回 `none`，`acceptsInSpace` 于是回 `false` ⇒ **答案错**。

所以那台机器**不可能对所有 `x` 都判对**（任取 `d_i` 大的 `i`、把 `j,q` 挑到会问到它即可）。
⇒ `exists_slice_space_decider` 作为「∀ j q 都存在」的陈述，**语义上是假的**。

### 更狠的一点：这个 oracle 方向本身自相矛盾

- 已有的 `PSPACE_subset_OracleP_tqbf`（`TagDecide.lean:338`，`PSPACE ⊆ OracleP upspaceOracle`）
  要成立，**恰恰靠** `upspaceOracle` 里那个「`∃ i` 宇宙量词」—— 一条查询就能判**任意** `spaceLang i`。
- 但塌缩另一头要 `NP^{upspaceOracle} ⊆ PSPACE`，即 oracle 得**本身在 `PSPACE`**（单一固定次数）。
- 宇宙量词 ⇒ 次数无上界 ⇒ **不在 `PSPACE`**。

**两头要的是同一个 `A` 的相反性质。** 这不是「再补一台机」能弥合的，是 oracle 选型问题。
经典 BGS 里 `A` 是 **PSPACE-完全语言**（固定判定器、固定次数）+ 有多项式归约；
本仓库没有归约理论，`upspaceOracle` 又为了省事把「硬度」做成了宇宙量词 —— 于是宇宙量词把 `PSPACE` 成员资格弄没了。

## 3 本卡顺手证掉的真引理（`SliceSpaceDeciderScratch.lean`）

| 引理 | 内容 | 用途 |
|---|---|---|
| `exists_spaceDecider_degree_gt` | `∀ K, ∃ i, K < d_i` | 次数无上界，机制 |
| `no_uniform_degree_bound` | 无单一次数压全体 | 缺口核心 |
| `SliceSpaceWitness` | 把那条 `sorry` 的目标写成独立 `Prop` | 缺口显式化 |
| `sliceSpaceWitness_iff_mem_PSPACE` | 每条目标 ⇔ `sliceLang j q ∈ PSPACE` | 换算 |
| `sliceGap_iff_pspace` | `sorry` 的假设 ⇔ `∀ j q, sliceLang j q ∈ PSPACE` | **缺口就是 NP^A ⊆ PSPACE** |
| `spaceLang_mem_PSPACE` | 每条 `spaceLang i` 各自在 `PSPACE` | 正向对照：单条没问题，是「统一次数」坏 |

`sliceGap_iff_pspace` 是把那条 `sorry` 的**精确等价**钉死：它要的不是某台机，而是
「`upspaceOracle` 下所有切片语言都在 `PSPACE`」—— 而这被 §2 的无上界事实卡死。

## 4 真要闭合，得改哪儿（不是补机器）

两条路，都要动 `Collapse.lean` 的 oracle 选型（本卡无权改，列给下一棒）：

**(A) 换固定判定器的 oracle（推荐，最接近经典 BGS）**
- 让 oracle 只认**一台固定** `SpaceDecider i₀`（或一个有固定次数的 PSPACE-完全判定器），
  例如把 `upspaceOracle` 的 `∃ i` 换成「解码出唯一 `i` 且 `i ≤ 某个从输入长度算出的界`」。
- 则 oracle 在 `PSPACE`（固定次数）⇒ `NP^A ⊆ PSPACE` 可证（内联跑 `i₀`，空间 `|w|^{d_{i₀}}`，`|w| ≤ poly`）。
- 但 `PSPACE ⊆ P^A` 就**需要多项式归约**（`PSPACE ⊆ P^{A}` 靠 A 是 PSPACE-完全）。
  本仓库目前**没有归约理论** ⇒ 要新建（`≤ₚ`、完全性、归约机）。这是真工作量。

**(B) 两边都限次数（把 `PSPACE` 定义也改成「次数 ≤ K」的有界版）**
- 那 `PSPACE_K ⊆ P^{A_K}`、`NP^{A_K} ⊆ PSPACE_K` 都能走内联；
- 但这就是**有界 PSPACE**，不再是标准 BGS 的 `OracleP A = OracleNP A`，塌缩定理会被削弱成有界版。
  要不要接受这个削弱，得 Gary 拍板（涉及「这条链最终证的是什么」）。

**绝不能做的**：给那条 `sorry` 硬塞一个 `SpaceDecider` —— 那会证出一条假定理。

## 5 估卡

- **判定本身**：本卡完成（0 卡，1 小时）。
- **走 (A)**：`≤ₚ` 定义 + 归约机（1 卡）· `PSPACE ⊆ P^{A}` 归约闭合（2 卡）· `NP^A ⊆ PSPACE` 内联机（2 卡，需一台真机 + 空间账）· 接线收尾（1 卡）。**≈ 6 卡**，且第 2 项最贵（要造真正的归约 `TM`）。
- **走 (B)**：有界 `PSPACE` 定义改口径（1 卡）· 两侧内联（各 1–2 卡）· 塌缩改述（1 卡）。**≈ 4 卡**，但**结论变弱**。

## 6 红线自检

- 零 `sorry` / `admit`：✅（新文件 5 条全绿）
- 公理：✅ 全在 `{propext, Classical.choice, Quot.sound}`
- 未改 `Collapse.lean` / `Main.lean`：✅
- 未 `lake build`：✅（单文件 `lake env lean`）
- 没写假定理：✅ 只证了「次数无上界」这类**真**的负向事实 + 等价换算，没声称 `exists_slice_space_decider` 成立。
