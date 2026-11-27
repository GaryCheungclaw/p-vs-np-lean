# NOTES · 语义层地基之三：严格口径的切片义务与坍缩装配

起点 `14c031d` · 新增 `PvsNP/SliceStrict.lean`（`PvsNP.lean` 加 import、`Audit.lean` 加 3 条）
· 零 sorry / 零 admit · 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

---

## 0. 一句话

`SliceGapStrictFor`（见证机必须在预算内**真停机**）进主仓了，装配定理
`bgs_collapse_of_dspace_and_slice` 与弱口径那版**逐字同构**，只把 `PSPACE ⊆ P^A`
换成 `DSPACEStrict ⊆ P^A`。于是坍缩路线的两条剩余义务彻底定名：

1. `DSPACEStrict ⊆ OracleP codeOracle2`（G6，打印机器线）
2. `SliceGapStrictFor codeOracle2`（G5 应答机 + G7 语义）

## 1. 内容

| 名字 | 内容 |
|---|---|
| `SliceGapStrictFor A` | `∀ j q, ∃ s, (∀ x, HaltsInSpace s.M x (|x|^s.d + s.d)) ∧ (接受 ⟺ x ∈ 切片)` |
| `sliceGapStrictFor_imp` | 严格 ⇒ `SliceGapFor`（多出来的只是一条 `HaltsInSpace`） |
| **`bgs_collapse_of_dspace_and_slice`** | `DSPACEStrict ⊆ P^A` + `SliceGapStrictFor A` ⇒ `∃ A', P^{A'} = NP^{A'}` |
| `CodeOracleObligationsStrict` | 上面两条对 `codeOracle2` 的合取 |
| `codeOracle_route_of_obligations_strict` | 两条义务 ⇒ BGS 坍缩 |

证明是从 `TqbfRoute` 那版搬的，一行逻辑都没改；能搬的理由是 `DSPACEStrict` 的定义
本来就等于「`PSPACE` 的见证机 + `HaltsInSpace`」。

## 2. 与既有工作的关系

* 弱口径的 104 条 `acceptsInSpace`、25 条 `PSPACE` 定理**一条不动**，仍然成立（说的是弱口径那个类）。
* `ClockStrict.tableTM_strict_decides` 正好是「解释器那一半」的接口：以后填 G5 时，
  严格性由它免费迁移，不需要重新做空间账。

## 3. 下一步（按性价比）

1. **G6 那一半**：`DSPACEStrict ⊆ OracleP codeOracle2` —— 打印机器 `codePrinterOTM` 已在
   `CodePrinter.lean`，接 `CodeOracleRoute` 的编码层即可，属机械活。
2. **G5 本体**：oracle 应答机（解释器 + 空间复用），这是唯一的大头，1500-2500 行。
3. G7 语义双向：等 G5 定型后收口。

## 4. 验收

* `lake build PvsNP`：3347 jobs 全绿。
* `Audit.lean`：+3 条，公理全在白名单。
* `bash tools/gate.sh`：三项全过（511 定理 / 216 文件）。
