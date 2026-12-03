# CARD L7bl · 左向完整一步（48 + 9 翻带 + 14 = 71 步）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls PvsNP/<名字>.lean`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/StepV2ComposeL.lean`

## 零件全齐（`569517e`）
- 48 步出口：`StepV2Compose.exit48_home` / `exit48_shape`
- 翻带 9 步：`TapeMirror.mirror_bridge` + `mirror_bridge_exit48` + `bridge_then_left_run`
- 左向 14 步：`StepV2ShiftL.stepV2ShiftL_run`
- 口径：`bridge_then_left_run` 已把 48+9+14 拼法写好

## 任务（100–180 行）
把 48+9+14 变成**一条 71 步的 run 定理**：
1. `stepV2_shift_left_run`：从老入口一次跑 71 步，头左移一格
2. 用 `TM.run_add` 拼接（右向那条 `stepV2_shift_right_run` 就是这么做的，照抄）
3. `decide` 小测一条

### 硬要求
- 步数必须是 **71**，若实际不是，写实际值 + 原因
- 出口形态写清（左移后的带面）

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2ComposeL` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
71 步成没成（首句）、实际步数、出口带面、commit、行数、EXIT、公理表。
