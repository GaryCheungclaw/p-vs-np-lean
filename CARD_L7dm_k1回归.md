# CARD L7dm · 回归验证：`k = 1` 时新定理必须与旧 `stepV2_run2` 逐字对上

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `ec76cfa`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/GeneralRegression.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 为什么做这个
今天把 k 从 1 泛化到任意 `k`，一共九条桥 + 一条总账。**泛化最大的风险是：新定理在 k=1 上跟老定理不是同一件事。**
`12k+36` 在 k=1 是 48，数字对上了，但**数字对上不等于构型对上**。

## 任务（120–200 行）
1. **`fully_closed_one_eq_old`**：把 `stepV2_run_general_fully_closed 1 (by decide) v s' hv hs` 的结果，与旧的 `stepV2_run2`（`StepFinal2.lean`）的结果**逐字相等**地证出来
   - 若两者构型有差（哪怕只差一个相位名），**逐条列出差在哪**
2. **`steps_one_is_48`**：`12 * 1 + 36 = 48`（这条太浅，但要进文件当护栏）
3. 抽查两条中间量：`legH_general 1` 的 `m` 是否 `= 7`（`2·1+5`）、`leg_writeS_general 1` 的 `m` 是否 `= 6`（`2·1+4`）
4. 若旧 `stepV2_run2` 的入口/出口形态与新定理不同（不同入口点），**说明这是不是同一个定理**，别假装相等

### 硬要求
- **第 1 条是唯一验收**：逐字相等
- 不等就列差，别改陈述凑相等
- 若发现新定理在 k=1 上确实等价但需要 `simp` 桥，把桥写出来

## 判据
单文件 `lake env lean` + `lake build PvsNP.GeneralRegression` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
k=1 逐字相等成了没（首句）、差在哪（若有）、两条中间量抽查、commit、行数、EXIT、公理表。
