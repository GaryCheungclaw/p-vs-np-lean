# CARD L7dy · 拆掉 `pend`：写相改成「帧留带上、逐格拷贝」

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `cefd8e2`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchNoPend.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`cefd8e2`，240 行，已把病根钉死）
- 🔴 **`pend` 不能进有限状态**：需 `2·frameWidth n = 6·log₂n+14` 比特，**无界**（`pend_bits_unbounded`）；当缓冲则 ≥ `4^(frameWidth n)`，也无界（`pend_states_unbounded`）
- 🔴 **结论写死**：写相必须改成「**帧留在带上、逐格拷贝**」，这是建模障碍，不是编码参数
- `SliceGapFor` 要 3 项：`SpaceDecider`（δ 表 + 固定指数）、双向正确性、空间界；**停机不是独立项**
- 现在：函数层覆盖 2 项半，**δ 表一项都没有**（仓库无 `TM (Fin k) (Fin m)` 实例）
- δ 表还差 **7 个相位**：`init / test / pushW / descend / popE / back / halt`

## 任务（200–280 行）
1. **无队列的写相**：`pushW` 不再靠 `pend`，改成在带上**就地展开**帧（`frame` 的每个符号从它被算出来的位置拷到目标位置，逐格一次），给 `pushNoPend_run`
2. **状态数有限性**：证明新设计的相位集合是**固定有限集**（给具体个数），并证「不需要随 `n` 增长的状态」（这才是 `pend` 问题的正解）
3. **`frame_on_tape_ok`**：帧在上带时，`Cfg.space` 的计数与 `24cfdbd` 的账**一致**（不许因为「留在带上」就把空间账做崩）
4. `popE` / `back` 若额度不够，做完 1–3 就交

### 硬要求
- **第 2 条是验收**：相位集合是固定有限集，给具体个数，且**不随 `n` 变**
- 第 3 条必须真核，空间账不能退化
- 做不完交 1、2

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchNoPend` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
无队列写相成了没（首句）、相位几个、空间账一致没、`popE/back` 做了没、commit、行数、EXIT、公理表。
