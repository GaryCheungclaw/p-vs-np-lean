# CARD L7cn · T 步解释器骨架（用 `ExitView` 接第二轮）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/TStep.lean`
- 🔴 **改 `.lean` 用整文件 `write`，不用 `edit`**（`edit` 会把 `ℕ` 变成 `N`，见 `NOTES_操作注意.md`）

## 现状
- ✅ `stepDirDecide`：49 / 58 / 75，三方向全真停机（`c13e112`）
- ✅ `ExitView`：`{ tape, haltLabel, headPos }`，三腿全映射，`view0_eq_view2`、`view1_eq_view0_shifted`、`stepDirView`（`1ce23bd`）
- ✅ 分层契约 `Seg` + `chain`（`977048a`）、`CONTRACT_LAYERED_SIM.md`

## 任务（150–250 行）
**只做骨架，不证完整 T 步**：
1. `TStep`：一轮 = `stepDirDecide` + `toView`，给出「一轮后停在 `ExitView`」的陈述（可作 `def` + `Prop`，不必证完）
2. `TStepRun`：`n` 轮的递归定义（若递归难度大，用 `List` 折叠）
3. **只证一条**：`tstep_one` —— 一轮的 `ExitView` 值等于 `stepDirView` 对应分支（`rfl` 或一步 `rw` 即可）
4. 文件头用中文写清：**下一轮要接什么**（`ExitView` 回不到 `stepDir` 入口，缺口在哪）

### 硬要求
- **别试图证完整 T 步**，本卡只要骨架 + 一条闭环
- 若发现 `ExitView` 回不到入口（大概率），**把这写成定理或明写缺口**，这是本轮最有价值的产出
- 不许为「证完」把前提做成不可满足

## 判据
单文件 `lake env lean` + `lake build PvsNP.TStep` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
骨架成没成（首句）、`tstep_one` 成没成、**`ExitView` 能不能回入口**（关键）、commit、行数、EXIT、公理表。
