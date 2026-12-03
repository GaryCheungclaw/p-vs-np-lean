# CARD L6q · 续证 `matchKeyTM`（按上轮建议改走 `get?`）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜**不改 `PvsNP/MatchKeyTM.lean`**（它是别人已提交的成果）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit；**15 分钟硬时限，到点必停**
- 新文件 `PvsNP/MatchKeyFull.lean`

## 1. 上轮卡在哪（原文）
`run_scan` 已通（|W| 步匹配），但一般 k 的 `matchKey_accept`、`matchKey_tape_eq`、`matchKey_reject_q/a` 没证出来。
症状：`rw`/`simpa` 报 `motive is not type correct` 或 pattern not found；
根因：位表 = `(stateBlock k a ++ stateBlock k q).reverse`，取第 i 位要 `getElem` 的 `Fin` 证明项对齐，
而且 `run` 步数里 `k+k → W.length` 的重写会把 `QMK` 类型里的 `k+k` 一起改（`instDecidableEqFin` motive 崩）。

**上轮自己提的方案**：把 `run_scan` 的位假设改成 `W.get? i = some (expBit …)`，`getElem` 全换 `get?`，预计一次打通。
本卡就按这个做。

## 2. 任务（200–320 行）

复用 `MatchKeyTM` 的机器定义（`import PvsNP.MatchKeyTM`，只读不改），在新文件里重证：
1. `matchKey_accept`：一般 k，2k 步 accept
2. `matchKey_tape_eq`：左右带逐字不变
3. `matchKey_reject_q` / `matchKey_reject_a`：精确步数与读头位置
4. 保留一条 `#check` 显示状态类型仍是 `Fin _`

### 2.1 技巧（照它建议）
- 位比较一律用 `List.get?`，避免 `Fin` 证明项
- 步数引理以 `W.length` 陈述，不写 `k+k`；`Fin` 里的 `k+k` 用 `show`/`change` 局部展开，别全局 `rw`
- 若 15 分钟只够前两条，就交前两条，报告写清

### 2.2 禁止
不引新 axiom；不用 `native_decide`；不改 `MatchKeyTM.lean`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.MatchKeyFull` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
哪几条证完了、`get?` 路线是否真的一次打通、commit、行数、EXIT、公理表、剩余缺口。
