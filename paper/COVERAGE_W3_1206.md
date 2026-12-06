# 分块穷举的「划分完备」核查（2026-12-06 深夜）

## 一句话结论
**没有漏组。** `Width3Capacity7Exact.lean` 里「28 组走细化、其余走粗界」这个分叉是**完备**的，已机检成定理 `partition_complete`。

## 缺口在哪儿（为什么值得查）
2026-12-06 21:20 那一版细化界把同块项写成 `2*f4tab p - 2e`，`p=1` 时减成负数，于是「最大 306」是假的（真值 310）。那次的教训是：**分支划分若有一条缝，整个上界就漏**。所以专门查一次「任何 Σ=25 的块大小四元组是否必落某一支」。

## 机检定理（`PvsNP/Width3Capacity7Coverage.lean`，`lake build` 绿）
- `partition_complete`：`p0..p3 ≤ 16`、`Σ = 25` ⇒ 要么 `arithF p0..p3 ≤ 306`（粗界支），要么 `308 ≤ arithF` 且四块大小全在 `{1,2,4,5,7,8}`（细化支，即 `boundF_le_306` 的定义域）
- `refine_branch_of_not_coarse`：`¬ arithF ≤ 306` ⇒ 必是细化支

## 数量对照（Python 独立数了一遍，与 Lean 分支条件一致）
| 分支 | 条件 | 组数 |
|---|---|---|
| 粗界已闭合 | `arithF ≤ 306` | **2588** |
| 细化 | `arithF ≥ 308` 且四块 ∈ `{1,2,4,5,7,8}` | **28** |
| 合计 | | **2616** |
| **没落任何支** | — | **0** |
| **同时落两支** | 不可能（306 < 308） | **0** |

细化那 28 组里：`arithF = 310` 的 20 组、`= 308` 的 8 组。

## 复现
```
export PATH="$HOME/.elan/bin:$PATH"
lake build PvsNP.Width3Capacity7Coverage          # 绿
bash verify_core_width3.sh                        # 7 条全链
```

## 附注
- 这条完备性与 `paper/INDEP_306_CHECK.md` 的独立复核是**互补**的：那边完全不看 Lean 的表、自己从 65536 子集重建 `I(p)`/`C(p,q)`；这边只看 Lean 内部划分有没有缝。
- 源文件：`PvsNP/Width3Capacity7Coverage.lean`（39 行，依赖 `arith_dichotomy` / `size_mem`，零 sorry）
