# CARD L7du · Savitch 第二刀：把 `depthLoop`/`liftLvl` 编译成单带 `TM` 的显式栈

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `24deea8`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜15 分钟硬限｜新文件 `PvsNP/SavitchStackTM.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`24deea8`，375 行）
- ✅ `Counter`：一元单带，`inc`/`dec`/`zero` 全是单格动作
- ✅ `Counter_run` 精确：`run_inc_val`、`run_dec_val`、`run_dec_self`（`val` 步后带面为空）
- ✅ **逐点一致两轴都成**：`scanDown_eq_any`（候选轴）、`depthLoop_eq_iterate` + `depthLoop_at_log_depth`（层数轴）
- ⬜ **下一步①**：把 `depthLoop`/`liftLvl` 编译成单带 `TM` 的**显式栈**（压帧、下潜、回填 + 写相位），参考 `SavitchLift.lean:267`
- ⬜ 下一步②：`Cfg.space → doublingSpace` 的位到带格桥（`OpenGaps.lean:69`）

## 任务（200–300 行）
1. **栈编码**：在带上定义帧布局（每帧存当前区间 `[l,r]` + 计数器），给出 `pushFrame` / `popFrame` 的**带面级**效果（左带 + 右带各一段）
2. **`push_run` / `pop_run`**：各花多少步、带面变成什么（逐字）
3. **`downRun`**：从根帧下潜到深度 `log₂n`，步数与带面显式
4. 第 4 件（写相位）若额度不够，做完 1–3 就交

### 硬要求
- **帧布局要写死**：每帧几格、分别存什么，用 `List` 拼接式显式写，不许「大概这样」
- 步数必须给闭式，不许「有限步」
- 做不完交 1–2

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchStackTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
栈编码成了没（首句）、帧几格、`push`/`pop` 各多少步、下潜做到没、commit、行数、EXIT、公理表。
