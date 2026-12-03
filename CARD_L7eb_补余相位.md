# CARD L7eb · 补 `popE` / `back` 的真机器相位（一步擦不掉的解法）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `7bbc9a3`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchRealTMPop.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`7bbc9a3`，429 行）
- ✅ **仓库第一台真 `TM` 实例**：`realTM : TM (Fin 32) (Fin 5)`，状态 `Fin 32` 字面，`st_inj` 证两两不同
- ✅ `step_eq`：`realTM.step (enc s) = enc (copyStep s)`，四字段逐字，覆盖 `pushRd`（含空段转 halt）/ `pushWr`
- ✅ `step_eq_idle`：其余六相位恒等
- ✅ `run_eq`：`2*frameWidth n` 步 = `pushNoPend`
- 🔴 **未完成**：`popE` / `back` 在单带上**一步擦不掉**（左移会把头格塞进右带）

## 任务（180–260 行）
1. **解法**：一步擦不掉的常规做法是**分两相**：`popRd`（读格 + 写 blank，stay）→ `popMv`（right），或加一个空白擦除相位。选一种，把状态数变化算清楚
2. **`realTM2`**：状态数可能从 32 变成新的字面数（自己算，不许带 n）
3. **`step_eq_pop`**：`realTM2.step (enc s) = enc (popStep s)` 逐字
4. **`step_eq_back`**：`back` 相位同样处理（它只带 1 比特，`346dd87` 已说）

### 硬要求
- **第 3 条是验收**：逐字，不是「等价」
- 状态数必须字面写死，且证不随 n 变
- δ 表内容无关（无 `na/nq'/na'` 参数入口）
- 一步擦不掉**不要硬凑**，分相是正解，把「为什么必须分相」写进注释

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchRealTMPop` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`popE` 成了没（首句）、新状态数、为什么分几相、`back` 成没、commit、行数、EXIT、公理表。
