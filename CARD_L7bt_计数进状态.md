# CARD L7bt · 把轮次计数并进状态（让 `round_step` 不再是恒等）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/ScanLoopCounted.lean`

## 上一线的诚实结论（`bc53770`，必须吃透）
> `round_step` 成了（但要说清：它是真命题、也是退化情形）。`IsRoundExit` 不含计数，含 `haltS`，
> 而 `haltS` 是 `rewindNormTM.step` 的不动点，所以「再跑一轮」是**恒等映射**。
> 遗留：要让判据自带计数，得把计数器并进 `NSt`（Fin 3 → 带计数状态）并重证 `roundFull_miss_*`

## 为什么必须修
「真但退化」的定理在文档里看着像进度，实际什么都没说。
**m 轮归纳必须让每轮真的改变状态**，否则 `scanLoopDone` 只是 `m*(N+1)` 的一次性结论，接不上任何后续。

## 任务（200–300 行）
1. **扩展归一机状态**：`NSt` 从 `Fin 3` 改成 `Fin 3 × Fin (m+1)`（或带计数），`haltS` 拆成「停且带计数」
2. `roundFull_miss_*` 的出口带上计数（**别重证整段**，用上一线的定理 + 计数注入引理）
3. `round_step_counted`：`(c, i) → (c, i+1)`，**证它非恒等**（给一条 `≠` 或反例）
4. `scanLoopDone_counted`：m 轮后计数归 m 且 reject

### 硬要求
- **第 3 条必须证明不是恒等**（这是本卡存在的理由）
- 计数上限 `Fin (m+1)`，别用无界 `ℕ`（状态必须有限）
- 做不完交第 1、2 条 + 缺口

## 判据
单文件 `lake env lean` + `lake build PvsNP.ScanLoopCounted` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
计数进状态了没（首句）、非恒等证了没、`Fin` 上界取的什么、commit、行数、EXIT、公理表。
