# NOTES · L4 总装收口（`PvsNP/SliceOAssemble.lean`）

日期：2026-11-29 · gate：`lake env lean PvsNP/SliceOAssemble.lean` → **EXIT=0**
公理：`propext / Classical.choice / Quot.sound`（零 sorry / 零 admit）

## 出口规格（这就是 L2b 要交的东西）

```lean
theorem codeOracle_collapse_of_sliceOP (h : SliceGapStrictForOP codeOracle2) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A
```

**一个前提，别的都不要**。L2b 只要交出

```lean
SliceGapStrictForOP codeOracle2
```

整条链立刻拼死（`P^A = NP^A`）。

## `SliceGapStrictForOP A` 的确切含义（L2b 的交付清单）

对每个 `(j q : ℕ × ℕ[X])`，给出一台 `OTM (Fin k) (Fin m)` 和两个常数 `d e`，使得对每个输入 `x`：

1. **空间**：`∀ t ≤ |x|^e + e`，每步带长 `≤ |x|^d + d`（`cfg.space`，含 `t = 0`）；
2. **停机**：`|x|^e + e` 步时 `M.toTM.halted`（接受/拒绝两侧都必须停）；
3. **判定**：该时刻 `cfg.state = M.accept ↔ x ∈ oracleSliceLang A j q`。

注意：**没有** `configCount k m (|x|^d+d)` 那条假前提（`OSliceGlue.not_oconfigCount_poly`
证明它对 `1≤k,m,d` 不可满足）。时间预算是**多项式** `|x|^e+e`，所以 `ODecidesInTime`
直接成立，多项式取 `X^e + C e`。

## 三条定理

| 定理 | 内容 | 前提数 |
|---|---|---|
| `sliceOP_imp_mem` | `SliceGapStrictForOP A → ∀ j q, oracleSliceLang A j q ∈ OracleP A` | 0（无条件） |
| `bgs_collapse_of_sliceP` | 「切片全在 `P^A`」→ `∃ A', P^A' = NP^A'` | 1（`hSliceP`） |
| `codeOracle_collapse_of_sliceOP` | 出口：`SliceGapStrictForOP codeOracle2` → 坍缩 | 1 |

## 为什么自己写 `bgs_collapse_of_sliceP`（而不是复用 `bgs_collapse_of_pspace_and_sliceO`）

`OSliceGlue.bgs_collapse_of_pspace_and_sliceO` 的参数 `_hPS : PSPACE ⊆ P^A` 在证明里
**完全没用到**（下划线），但 Lean 仍要求喂一个该类型的项。而
`PSPACE ⊆ OracleP codeOracle2` 是链上**另一条未证义务**：
目前只有 `CodeOracleStrict.DSPACEStrict_subset_OracleP_codeOracle2`，
且 `ClockStrict.DSPACEStrict_subset_PSPACE` 方向是 `DSPACEStrict ⊆ PSPACE`，
反方向没有 ⇒ 接不出 `PSPACE ⊆ P^codeOracle2`。

所以把那段 20 行证明逐字搬成无 `hPS` 版（零新机器、零新数学），出口才真做到「只吃一个前提」。

## 命名冲突说明

`PvsNP/AnsMachine.lean` **不存在**，全仓库 grep 无 `SliceGapStrictForOP`（2026-11-29）。
若别的线以后在 `AnsMachine.lean` 定义同名，**以那边为准**，本文件改名为
`SliceGapStrictForOP'`（已在文件 docstring 里写明）。

## 剩余（全部）

1. **L2b**：交出 `SliceGapStrictForOP codeOracle2` 的具体机器
   （每个切片的 oracle 判定器，多项式时间、到点停机）。
   —— 这是**唯一**剩下的东西。
2. （可选，不进主链）`PSPACE ⊆ OracleP codeOracle2`：要它就走 `CodeOracleRoute` 那条旧口径；
   严格口径不需要。
