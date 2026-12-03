# CARD L8g · 递归第二层：`descend` 起压子帧 → base → back → merge 一整轮

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改已有文件**｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchDepth2.lean`｜30 分钟｜**10 分钟没进展先提交**

## 现状
- `pushRd` 压完能接 `test`（`c0e10eb`，Fin 100）
- 尾段 `back→bkShift→bkJoin→mergeAll→postMerge→depthDec→back` 连跑 6 步、两轮 12 步（`ab3c89b`）
- 🔴 **`test → descend → 压子帧 → base` 这一段从没连起来跑过**

## 任务（200–300 行）
1. **`descend_run`（唯一验收）**：从 `test` 入口起，一条连续 `run` 走 `test → descend → 压子帧 → popRd → base`，带面逐字
2. **`descend_face`**：终点带面 = `back` 入口要求
3. **步数闭式**，自己核
4. **`descend_not_halted`**：给一个 `≠` 证据
5. 若 `test` 的两个分支（全称/存在）要分开处理，**两条都给**

## 硬要求
- 一条 run，不许 `run_add` 拼
- 断在哪就指出来
- 状态数字面，不随 n 变

## 判据
`lake env lean` + `lake build PvsNP.SavitchDepth2` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
连续跑通没、总步数、两分支都通了没、断点、commit、行数、EXIT、公理表。
