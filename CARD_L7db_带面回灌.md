# CARD L7db · 带面回灌：入口从出口带面构造，不从 `(v,s')` 重建

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/TStepFeedback.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 已确诊（`153bfaa`，347 行）
- d=0：`exitTape_zero_eq_entry`，出口带面**逐字等于**入口带面 ⇒ 无进度
- d=2：`exitTape_two_eq_entry`，同上（中间态 `flipHomeL` 动过又复原）
- d=1：`hdIdx_one_progress`，hd 索引 1→3，Δ=+2
- 病根：**入口按 `(v,s')` 重建，出口带面从不回灌** ⇒ d=0/d=2 无反馈通道，`_hdIdx_stuck`
- 排除项：带面长度恒 8，不能当判据

## 任务（200–320 行）
1. **`entryFromTape`**：从出口带面**直接构造**下一轮入口（读出 `start`、各段 `cellm`、`hd` 位置），不走 `(v,s')` 参数
2. `step2Feed`：一腿跑完，用 `entryFromTape` 建下一轮入口
3. **证 d=0 / d=2 现在也动了**：至少一条 `≠` 或一个变化量（这是本卡存在的理由）
4. 若 d=0 出口带面真的等于入口带面（`153bfaa` 已证），那**它确实不该动**，此时改为证：**`entryFromTape` 能正确还原入口形态**（往返 `rfl` 或 `=`），并说明为什么这条腿天然一步到底

### 硬要求
- **第 3 或第 4 条必须成立其一**，别两头空
- `entryFromTape` 要真的读带面内容，不许内部又转成 `(v,s')` 再重建（那就白做）
- 若发现 `entryFromTape` 在 d=0/d=2 上与原入口完全等价，**这就是定理级的结论**，照实写

## 判据
单文件 `lake env lean` + `lake build PvsNP.TStepFeedback` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
第 3 还是第 4 条成立（首句）、`entryFromTape` 怎么读带面、结论、commit、行数、EXIT、公理表。
