# CARD L7ea · 造真机器：`Fin 32` 状态的 `TM` 实例，δ 表逐项写死

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `346dd87`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchRealTM.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`346dd87`，312 行，病根已除）
- ✅ 无队列写相：`copyStep`（`pushRd` 读进 `carry` → `pushWr` 写出），`2·frameWidth n` 步
- ✅ **相位 8 个**，`phaseCountFor n = 8` 且 `phaseCountFor_indep` 不随 n 变
- ✅ **状态数 8×4 = 32**，`new_state_count_small : 32 < 4^frameWidth n`（旧 pend 无界）
- ✅ `frame_on_tape_ok`：写相第 k 格时 `Cfg.space = (d+1)(frameBits n+1)+1`，与 `downRun_space_closed` 相等
- ✅ `popNoPend_run` / `pop_push_noPend` / `backStep`（只带 1 比特）
- 🔴 **还是「单步函数」层，没有 `TM (Fin 32) (某个字母表) ` 实例**（`cefd8e2` 说仓库里一台都没有）

## 任务（200–280 行）
1. **造实例**：`TM (Fin 32) (Fin (字母表大小))`，δ 表**逐项写死**（8 相位 × 4 进位 = 32 个状态，每个状态给出：读什么 → 写什么 → 往哪走 → 下一个状态）
2. **`step_eq`**：这台真机器的每一步 = `346dd87` 里的 `copyStep` / `popStep` / `backStep`（逐字相等，不许「等价」）
3. **`run_eq`**：跑 `frameWidth n` 个周期 = `pushNoPend_run` 的结论
4. 若 32 个状态写不完（额度不够），**写完 `pushRd`/`pushWr` 两类就交**，其余标 TODO

### 硬要求
- **第 2 条是验收**：真机器的单步 = 设计里的单步，逐字
- δ 表必须是**内容无关**的（无 `na/nq'/na'` 参数入口），这是 `L7dz` 那条的同一标准
- 状态数必须是字面 `32`，不许 `Fin (phaseCountFor n × 4)` 这种带 n 的写法

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchRealTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
实例造出来没（首句）、状态数写法、`step_eq` 成没成、写了几项 δ、commit、行数、EXIT、公理表。
