# CARD L7cx · 补 `c3g_eq…c9g_eq`：让总账真正闭合（差全在机械搬运）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限，能补几条补几条｜新文件 `PvsNP/StepV2RunGeneralBridge.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`9b89e61`，226 行，总账已出）
- ✅ 七段对上：`(7,1,10,4,2,3,6)` = readH·rew2·readS·rew3·writeH·rew4·writeS
- ✅ **九段总账 `12k+36`，k=1 退化 48**，与 `stepV2_run2` 一致
- ⬜ **缺口（原文）**：`c3g…c9g` 接到 frozen 模板定义域还差各腿终局 zipper 形态的 k 通用版（`c3g_eq…c9g_eq`）
- ⬜ 提示：k=1 版在 `StepFinal2.c3_eq…c9_eq`，可机械搬运；**只差 `junk k []` / `seen k …` / `wsLeft k …` 几个长度小引理**

## 任务（200–300 行）
1. **先证三个长度小引理**：`junk_length` / `seen_length` / `wsLeft_length`（通用 k）
2. 再逐个搬 `c3g_eq` … `c9g_eq`（**按顺序，搬一条 commit 一条**，或每三条一 commit）
3. 最后 `stepV2_run_general_closed2`：不再带 `c*_eq` 前提的完整版

### 硬要求
- **长度引理先行**，它们是搬运的地基
- 搬运时逐字对照 k=1 版，别自己重推
- 15 分钟内补不完就补前三条，**写明补到哪**

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2RunGeneralBridge` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
补到第几条（首句）、三个长度引理成没成、还剩几条、commit、行数、EXIT、公理表。
