# CARD L7ct · 先查 `step2` 是不是又退化了（迭代不变 ⇒ 假进度）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/TStepLoopAudit.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 危险信号（`c079543` 的报告原文）
> `TStepLoop_viewFull`（**迭代 n 次 = 恒等**）
> `TStepLoop_view_zero`（**n 轮后视图仍 `toView0`**）

这两条读起来像「跑 n 轮什么都没变」。**今天已经出过一次这种病**：`ScanLoopDone.round_step` 是恒等映射，`IsRoundExit` 含 `haltS` 不动点，看着像进度实际什么都没说（后来靠 `L7bt` 计数进状态才修好）。

## 任务（100–180 行，先诊断）
1. **判**：`step2` 是不是**幂等**？即 `step2 (step2 w) = step2 w` 成立吗？成立就证出来（`step2_idem`）
2. **找病根**：`ExitViewFull.entryShape` 存的是**入口**参数 `(v,s')`，还是**出口**参数？若存入口，那 `recover` 拿回的还是老参数 ⇒ `step2` 原地打转
3. **给修法**（不必实现）：视图该携带什么才能让下一轮真的变（大概率是「出口的 `v,s'`」，即机器一步后的新值）
4. 结论写进文件头（中文，5 行内），**明确写「退化 / 不退化」**

### 硬要求
- **第 1 条是判据，先答**
- 若确实退化，别掩饰，也别硬改定义把定理凑成非退化
- 若发现不退化（我读错了），说明 `TStepLoop_viewFull` 到底在说什么

## 判据
单文件 `lake env lean` + `lake build PvsNP.TStepLoopAudit` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
退化没退化（首句 + 证据定理）、病根一句、修法一句、commit、行数、EXIT、公理表。
