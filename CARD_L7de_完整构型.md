# CARD L7de · 完整构型回灌：带面 + 读头 + 状态三件一起回写

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/TStepFullCfg.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 已钉死的事实（`7a46a83`，305 行）
- 🔴 **`exitTape_zero_eq_two`：`exitTape 0 v s' = exitTape 2 v s'` 对所有 `v,s'` 逐字成立**
- 🔴 推论 `entryFromTape_cannot_separate`：任何只读带面的函数都分不开 d=0 / d=2
- 🔴 `step2Feed_two_dir_loss`：d=2 回灌后方向被误读成 0
- ✅ d=1：`entryFromTape` 给出 `v+2`，与 `step2Real` 逐字同结果
- 结论：**带面不是完整状态**。光带子不够，这在真机上也是常识（配置 = 带子 + 读头 + 状态）

## 任务（180–280 行）
1. **`FullCfg`**：`tape : List G` + `headPos : ℕ` + `st : St`（或现有等价类型），三件齐
2. **`exitFullCfg`**：三条腿各自的出口完整构型（逐字取，不许重建）
3. **`entryFromFull : FullCfg → EntryCfg`**：从完整构型还原入口
4. **证两条**：
   - `fullCfg_separates`：**d=0 与 d=2 的出口完整构型不相等**（这是本卡存在的理由）
   - `fullCfg_roundtrip`：`entryFromFull (exitFullCfg d v s')` 能还原出下一步入口，d=1 时 `v` 仍 `+2`
5. 若 d=0 与 d=2 连完整构型都相等，**那就是真结论**，写明并给出为什么

### 硬要求
- **第 4 条第一条必须证出来**，证不出就等于没修
- 状态 `St` 不许用「标签」糊，必须是三条腿的真实相位值
- 不碰 `TStepFeedback.lean`（只 import）

## 判据
单文件 `lake env lean` + `lake build PvsNP.TStepFullCfg` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`fullCfg_separates` 成没成（首句）、三条腿完整构型差异在哪、d=1 的 `+2` 还在不在、commit、行数、EXIT、公理表。
