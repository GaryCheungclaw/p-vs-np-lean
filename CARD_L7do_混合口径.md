# CARD L7do · 换 advantage 口径：直接用混合分布，绕开乘积形式

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `0b3cc11`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/AdvantageMix.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`0b3cc11`，191 行，负结果已钉死）
- 🔴 **λ 必须 > `1 - ε`**（`gap_iff_lambda`），不是固定正比例；`λ = 1/2` 需要 `ε > 1/2`，与 `ε ≤ 1/4` 矛盾（`half_lambda_not_enough`）
- 🔴 **我上一张卡的乘积形式是错的**：`advKey` 是**概率之差** `|PrKeyIn - PrFunSet|`，所以下界是 `δ - (1-λ)`，不是 `λδ`
- 结论：本模型的 `IsPRF`（key 平均）+ usefulness（点）**撑不起** RR 式的合流

## 本卡思路：不修 λ，改 advantage 的定义方式
现在 `advKey` 是「两个概率相减」，天然需要乘积/独立性。**改成单一混合分布的偏差**：
`adv D = |Pr_{x ← U}(D x = 1) - Pr_{x ← Mix}(D x = 1)|`，其中 `Mix` 把「均匀函数」与「`C m` 上的函数」按权重混起来。这样 `PrFunSet` 与 `PrKeyIn` 的关系**直接进定义**，不需要独立性假设。

## 任务（150–220 行）
1. **`MixDist`**：定义混合分布（权重 `λ` 在 `C m` 外、`1-λ` 在内），证明它是个概率分布（总和为 1）
2. **`advMix`**：混合分布上的偏差，定义成**单一减法**
3. **`mix_beats_prf`**：`IsPRF`（用 `advMix` 口径）+ `UsefulDense` + `λ > 0` ⇒ `False` 或给出精确阈值
4. **给阈值公式**，照 `gap_iff_lambda` 的样式显式算

### 硬要求
- **第 2 条是核心**：必须真的只有一次减法，不许内部又写成两个概率相乘
- 第 3 条成不成都要给阈值
- 若换口径后 `IsPRF` 变成恒假（平凡），**这是关键结论，照实写并把原因算出来**

## 判据
单文件 `lake env lean` + `lake build PvsNP.AdvantageMix` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
第 3 条成没成（首句）、新阈值、`IsPRF` 会不会变平凡、commit、行数、EXIT、公理表。
