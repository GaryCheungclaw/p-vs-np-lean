# L45 · 前缀段逐时刻空间界（`hpre` 填上了）

上游：`NOTES_L44_BUDGET2.md`（`sliceMachineOracle_bufBudget''`，前提只剩 `hpre` + `hhalts`）、
`PvsNP/SliceFamilyOracle.lean`（`chainOTMRaw` / `prefixTime` / 前缀三段交接）。

复跑：`export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/SliceFamilyPrefixSpace.lean`
→ **EXIT=0**；`#print axioms` 全部 `[propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**。

## 0. 一句话

**第 1、2 条都成了**（第 3 条也成了）：
`hpre` 在 `Spre = |x| + 1 + prefixTime l m x` 上（及任何更大的 `Spre`）**无条件成立**；
`Spre` 是 `|x|` 的**一次式**：`Spre ≤ 3|x| + 3|tab| + 7m + 14`（`|tab| = |l.flatMap unary|`）。
`hD` 里那个 `max` 也随之线性：`≤ 6|x| + 6|tab| + 14m + 27 + b`。

**注意（重要，给下一棒）**：`sliceMachineOracle_bufBudget''` 的 `hpre` 是
`∀ x T, ... ≤ Spre` —— `Spre` 是**一个**常数。而前缀空间至少 `|x|`（打印机要写 `|encWord|` 格），
所以那个形状的 `hpre` **对全体 `x` 不可满足**（取长输入即破）。正确用法有两种：

* 把签名里的 `Spre` 改成 `Spre : List Bool → ℕ`（本文件的 `hpre_prefix_space_all` 直接填）；
* 或者 `hpre`/`hD` 都是**逐输入固定**后在外面按 `x` 实例化（`SprePrefix l m x`）。

这件事和 L44 §2 发现的 `hloopS` 真空性同源：**凡是「对所有输入用一个常数封顶」的前提都不成立**。

## 1. 证法（为什么这么短）

单带 OTM 的 `space` 沿时间**单调不降**（`EnumLoopOracle.ospc_le_ostep_ospc`；
`ask` 那步 `OTM.answer` 只改状态、清缓冲，`cfg.left/head/right` 原样）。于是：

1. `ospc_orun_le_add`：`space(orun A t c) ≤ space(c) + t`
   （归纳：`ospc_ostep_le_succ`「单步最多涨一格」）。
2. `chainOTMRaw_oinit_space`：`space(oinit x) = space(encInputTMF.init x) ≤ |x| + 1`
   （`oseq_oinit_embL` + `init_space_le_sb`；`embL` 不碰带子）。
3. 合起来 `space(前缀 T 步) ≤ |x| + 1 + T ≤ |x| + 1 + prefixTime`。

**内容全在「`prefixTime` 是多项式」**：前缀是三段短跑
（打印机 `firstTime ≤ 2|W| + 2|x| + 5`、剥段 `(m+1)+|tab|`、补白 `2m+2`），
不是枚举段那样的指数时间。逐相摊开算（垫子账 `padded_space_run` 那套）也能得
`O(|x| + |tab| + m)`，只差常数因子 2–3，本文件选了不需要 `hm`/`hl`、也不需要 `B` 出口性质的这条路。

## 2. 交付清单

| # | 名字 | 内容 |
|---|---|---|
| 1 | `ospc_orun_le_add` | 通用：`OTM` 跑 `t` 步空间 `≤ 起点 + t` |
| 2 | `chainOTMRaw_oinit_space` | 前缀起点空间 `≤ |x| + 1` |
| 3 | `SprePrefix l m x` | **`Spre` 式子**：`|x| + 1 + prefixTime l m x` |
| 4 | `chainOTMRaw_prefix_space` | **第 1 条** ✅ `∀ T ≤ prefixTime`，`space ≤ SprePrefix` |
| 5 | `hpre_prefix_space` | **第 2 条** ✅ `hpre` 逐字形状（任意 `Spre ≥ SprePrefix`，`x` 固定） |
| 6 | `hpre_prefix_space_all` | 逐输入版（`Spre : List Bool → ℕ` 的填充） |
| 7 | `firstTime_le` / `prefixTime_le` / `SprePrefix_le_linear` / `_linear'` | 一次式的中间账 |
| 8 | `SprePrefix_le` | **干净式子**：`≤ 3|x| + 3|tab| + 7m + 14` |
| 9 | `SprePrefix_budget` | `hD` 的 `max` `≤ 6|x| + 6|tab| + 14m + 27 + b` |

第 5 条的逐字陈述（= `SliceFamilyBudget2.lean:402-476` 里 `hpre` 的形，`x` 固定）：

```
∀ T : ℕ, T ≤ prefixTime l m x →
  ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre
```
取 `Spre := SprePrefix l m x`（或任何更大的数）。

## 3. `Spre` 的算术（`SprePrefix_le` 的来历）

```
prefixTime = firstTime W x + 1 + ((m+1) + |tab|) + 1 + (2m+2+1)
firstTime  ≤ 2|W| + 2|x| + 5      (W = encWord m tab, |W| = 2m + 1 + |tab|)
⟹ prefixTime ≤ 2|W| + 2|x| + 3m + |tab| + 11
⟹ Spre = |x| + 1 + prefixTime ≤ 2|W| + 3|x| + 3m + |tab| + 12
                              = 3|x| + 3|tab| + 7m + 14
```
（`|tab| = l.sum + l.length`，由 `EnumLoop.encNats_length`；题面要的「只用 `|x|`、`m`、`|tab|`」。）

## 4. `D` 要不要抬档？

**不用抬档（多项式次数不变）**：`Spre`、`prefixTime` 都是 `|x|` 的一次式，所以
`Spre + prefixTime`、`max Spre (m+2+Spre) + b` 都 `≤ 6|x| + C(m, tab, b)`。
`hD : … ≤ |x|^D + D` 里 `D` 只需**覆盖常数项** `C`（和以前一样由 `D` 的常数部分吸收），
次数上 `D ≥ 2` 就够；若沿用现有 `D`（原 L41/L44 已要求 `D` 吸收机器常数），
**没有任何新开销**。粗界相对细界的唯一差别是系数 3 vs 2 —— 与 `D` 无关。

## 5. 下一棒（若要收口）

1. `SliceFamilyBudget2.lean` 里把 `Spre : ℕ` 换成 `Spre : List Bool → ℕ`（或把 `hpre`/`hD` 移到逐输入层），
   然后 `hpre := hpre_prefix_space_all B l m A`（本文件）。
2. 剩下的真·机器事实只有 `hhalts`（枚举段跑完）；`hloopB`/`hloopS`/`hpre` 均已落地。
3. 本文件的证明与 `hm`/`hl`、`B` 的出口形状**全无关**，可直接在任何 `B : OTM Qb (Option Bool)` 上用。
