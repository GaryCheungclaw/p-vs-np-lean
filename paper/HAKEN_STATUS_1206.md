# Haken 线现状 2026-12-06 10:30

## 一句话

结构限制、残余宽度、宽度转移三块机器都机检通过了，但**合起来给不出 Haken 的 2^Ω(n) 规模下界**。
失败原因不是常数没调好，是四条路各自撞到同一类分界，且都已写成机检定理。

## 今天机检通过的东西

| 文件 | 内容 | 状态 |
|---|---|---|
| `HakenStructRestrict.lean` | 选 k+1 只鸽子、k 个洞；`php k` 逐字嵌入残余；无空句 | 338 行 EXIT=0 |
| `HakenStructWidth.lean` | 「全负或宽 ≥ k」的 CNF 其反驳宽 ≥ k；结构残余满足条件 | 263 行 EXIT=0 |
| `HakenStructCount.lean` | 族大小 `C(n+1,k+1)·C(n,k)`；单句坏集 `≤ C(n,k)·C(n-1,k-1)` | 333 行 EXIT=0 |
| `HakenWidthTransfer.lean` | 赋值 q ≤ 2pw 且限制后宽 < r ⇒ 原宽 < 2r（p=1/4） | 466 行 EXIT=0 |
| `HakenNoGo.lean` | 三条不可能性合成一条墙定理 | 177 行 EXIT=0 |
| `HakenBiasedWeight*.lean` | 任意三元权重总公式 `(a+b+c)^v` 与三个子集公式 | 300+300 行 |
| `HakenBiasedSanity.lean` | m=4n+1 下四事件权重读数 | 374 行 EXIT=0 |
| `HakenConditionalSize.lean` | **空真判定**：`hnotbad` 与 `hvars` 不可同时满足；条件式 size 界全部空真 | 350 行 EXIT=0 |

## 四条死路，各带数字

1. **单发窄化**（`HakenOneShotJoint`）：压窄所有子句与「每鸽赋值 ≤ n/2」互斥；n≥8 阈值 < 1。
2. **均匀三值计数**（`HakenBipolarCount`）：好限制占 `(C(n,k)/3^n)^(n+1)`，双指数小。
3. **偏置乘积测度**（`HakenBiasedSanity`）：m=4n+1 时宽事件 99.997%、每鸽上限约 100%、某句全未定 62.5%，只有 noDrop 稀有（0.85%）。要压窄必须加大赋值，上限立刻破。
4. **结构族 union bound**（`HakenStructCount`）：阈值 `(n+1)n/(3(k+1)k)`，n=8 只有 1.2，只能排除 0/1 步反驳。

**共同根因**：宽度数的是存活字面量，赋值一个就删一个，1:1。
想把宽 w 压到 r 需要 `#未定 < r`，而宽度转移要 `#未定 ≥ w/2`，两者要求 `r > w/2`。
取 r 略大于 w/2，结论 `w < 2r` 只比 w 大一点，与已有下界 `n ≤ w` 撞不出矛盾。
换句话说：这条桥在 php_n 上最多只能省一个常数因子 2，而宽度的缺口正好也是 2。没有余量。

## 诚实结论

Haken 的 `2^Ω(n)` 不能由「挑限制 + union bound + 宽度转移」这四块直接拼出来。
真正的 Haken 证明里还有一层我没搭上的东西（对证明做自缩减、按鸽子数递归、或按子句大小分层计数），
在补上那层之前，这条线不该再派砖。

**2026-12-06 12:10 追加（最重要的一条）**：`HakenConditionalSize` 机检证明，此前所有条件式 size 下界的前提**互相矛盾**：全赋值限制必是「非坏限制」，`hnotbad` 恒假。所以那批定理是**空真**，不是「条件式但可满足」。论文里不能把它们当 size 下界引用。修复必须重定义「好限制」（μ 恰降 1 且残余含 php k 结构）并重做坏集计数，等于重写整条链。

**2026-12-06 12:50 最终收口（三障碍定稿）**：三条障碍已各成机检定理，汇总在 `paper/BARRIER_php_restriction.md`：
① `HakenNoGo.no_narrow_below_k`（单发窄化互斥）；
② `HakenGoodCount.bad2_all`（残余嵌入 php k ⇒ 鸽子句宽恒 k，|bad2| = #good，阈值 ≤ 1/3）；
③ `HakenWidthTransfer.width_lt_two_mul`（2q ≤ w 且 w−q < r ⇒ w < 2r；鸽子句要 p ≥ (n−k)/(2n)，k ≥ n/2 时转移只给 w < n(k+1)/k ≥ n）。
**两侧正好差 2 倍，没有余量。** 这三条只否定「单步限制 + union bound + 宽度转移」这一族机检策略，不否定 Haken 定理本身。出路只有四条：非均匀测度、自缩减、按鸽子数递归、按子句大小分层。

## 可对外说的

- 已机检：PARITY 的 DNF 项数下界 `2^(n-1)` 且紧（`ParityDnfTight`）；CNF 对偶下界（见 `ParityCnfLower`）；AC⁰ 无 PARITY；结构限制下 php_k 嵌入与宽度下界。
- 不可说：证明了 PHP Resolution 的指数下界。差的就是上面那层。
- `HakenTailBound` 的数值结论依赖 `native_decide`（135 条私有公理），论文引用时必须注明。

## 2026-12-06 21:30 两条接口判决

- `ResolutionWidth.RestrictionLemma`（普通口径、存在性、规模不增）**是假命题**，已机检证伪（`not_RestrictionLemma`，`PvsNP/ResolutionRestrictionLemma.lean`）：`φ=(x₀)∧(¬x₀)`、`ρ={x₀↦真}` 后 `φ|ρ=[[]]`，而 `[[]]` 没有普通反驳，原证明规模 2。
- 可用版本：`RestrictionLemma_W`（W 口径，无条件）与 `RestrictionLemma_ordinary`（普通口径，前提为 ρ 不杀公理且不碰 pivot）。
- `RestrictionPreservesUnsat` **已证**，并加强成 `Satisfiable (φ|ρ) ↔ ∃σ, Agrees ρ σ ∧ σ ⊨ φ`。
- `ResolutionWidth.HakenSurvivalEstimate`（接口 3）**也是假命题**：假设写成 `clauseWidth c ≤ w`，但存活数随真实宽度**增大而减小**，方向反了。反例 v=3,w=2,c 宽 1：存活 18 > 界 12（`hakenSurvivalEstimate_false`，`PvsNP/HakenSurvivalProof.lean`）。正确方向应是 `w ≤ clauseWidth c`，修正版 `HakenSurvivalEstimateCorrected` 已无条件证明（精确值 `2^w·3^(v-w)`）。
- 引用警告：`HakenMeasure` / `ResolutionSizeWidth` 把它当假设的地方需要重审是否空真，见 `paper/AUDIT_SURVIVAL_IMPACT.md`。

## 2026-12-06 22:40 全链与跨层

**全链 `fullChain`（`PvsNP/HakenLayerBridge.lean` §6）。**`fullChain n t = ρS (n - t)`，与
`HakenResidualInv.rhoChain` 定义同一（`fullChain_eq_rhoChain`，`rfl`）。四条读数定理：
`fullChain_mu` 给 `μ (fullChain n t) = n+1-t`（`t ≤ n`）；`fullChain_step` 给
`μ (fullChain n t) = μ (fullChain n (t+1)) + 1`（`t < n`），即每步恰降 1；
`fullChain_embeds` 给第 `t = n-k` 层逐字嵌 `php k`；`fullChain_end` 给 `t = n` 时
`μ = 1` 且残余逐字嵌 `php 0 = [[]]`（含空句）。**全链通到 0。**

**跨层一步 `layerDown k h0`（同文件 §1 到 §4）。**三件全中：
`layerDown_drop`：`μ (ρS k) = μ (layerDown k h0) + 1`（恰降 1；条件 `1 ≤ k ≤ n`、`h0 < k`）；
`layerDown_mu`：`μ (layerDown k h0) = k`；
`layerDown_embeds`：`EmbedsPhp n (k-1) (layerDown k h0)`，残余逐字含下一层。
外加 `layerDown_sizeNonIncreasing`：限制不增证明规模（无条件），展开版 `layerDown_restrict_size`。
`layerDown_is_level` 把四件打包成一条：`layerDown k h0` 与链上第 `k-1` 层同 `μ`、同嵌入目标。
形状：行 `q ≤ k-1` 的边界洞 `k-1` 由 `none` 填 `false`（`layerDown_boundary`），
第 `k` 只鸽钉到 `h0` 上 `true`（`layerDown_pin`）。`false` 不改 `pinned`（只认 `some true`），
所以 `μ` 恰降 1 的唯一来源就是那次钉真。

**层内族过不了层（否定性定理）。**`unitRho_not_embeds_pred`（同文件 §5）：`2 ≤ k`、`k < p`、
`k ≤ n` 时 `¬ EmbedsPhp n (k-1) (unitRho k p h0)`。理由：留鸽 `q ≤ k-1` 的边界洞 `k-1`
在 `unitRho` 下仍是 `none`（`unitRho_free`，因 `k-1 < k`），故其鸽子句宽度是 `k` 而不是 `k-1`，
`php (k-1)` 嵌不进去。显式反例 `n = 8`：`¬ EmbedsPhp 8 3 (unitRho 4 5 0)`，
而同一层的 `layerDown 4 0` 嵌得进（同文件 §5、§7 两条 `#eval`：`false` 与 `true`）。
这是「用层内单步族跨层」的失败点，跨层必须换形状。

**`n = 8` 逐层读数（本机 `lake env lean PvsNP/HakenLayerBridge.lean` 实跑 `#eval`，EXIT=0）。**
每层 `(k, μ, 残余子句数, 残余最大宽度, |php k|)`：

| k | μ | 残余子句数 | 残余最大宽度 | `|php k|` |
|---|---|---|---|---|
| 8 | 9 | 297 | 8 | 297 |
| 7 | 8 | 204 | 7 | 204 |
| 6 | 7 | 133 | 6 | 133 |
| 5 | 6 | 81 | 5 | 81 |
| 4 | 5 | 45 | 4 | 45 |
| 3 | 4 | 22 | 3 | 22 |
| 2 | 3 | 9 | 2 | 9 |
| 1 | 2 | 3 | 2 | 3 |
| 0 | 1 | 1 | 0 | 1 |

读数与 `restrictCNF (ρS k) (php 8) = php k` 逐字吻合：每行子句数都等于 `|php k|`
（`|php 8| = 297` 起，末层 `[[]]` 是 1 条），`k ≥ 2` 时残余最大宽度都是 `k`。
`k = 1` 是例外：最大宽度 2 而不是 1，因为 `php 1` 的洞句宽 2，这正是 `php 1` 的真障碍
（见 `HakenUnitStepFam` 文件头对 `W = k+1` 整族宽的说明）。`k = 0` 是 `[[]]`，宽 0。
`μ` 从 9 降到 1，共 8 步、每步 1。注意 `μ = k+1` 对应 `php k`（`μ = k` 嵌不进，
见 `HakenResidualInv.mu_eq_not_embeds`），表里第 1 列与第 2 列正好错 1。

跨层 `layerDown k 0`（`k = 8` 到 `1`）的读数：`(8,8,true),(7,7,true),(6,6,true),(5,5,true),
(4,4,true),(3,3,true),(2,2,true),(1,1,true)`，每层 `μ = k` 且残余嵌 `php (k-1)` 全部为 `true`。

**边界（不许外推）。**这条链只给「限制 + 逐字嵌入 + μ 恰降 1 + 规模不增」，
不含任何宽度下界或规模下界。`PHP.HakenLowerBound` 与 `ResolutionWidth.HakenLowerBound`
仍是未证的 `def`。链通不等于 size 下界通，理由与三条计数死路、BW 逆方向缺口见
`paper/NEGATIVE_haken_1206.md` 的 §二、§三、§五。
