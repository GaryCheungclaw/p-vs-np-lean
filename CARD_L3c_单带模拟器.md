# CARD L3c · 单带模拟器的第一段：`runInSpace` 不变式

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：先 `git log --oneline -3` 核准（应在 L3 的 `e8eb6c8`/`aa8d9cc` 之后）
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`
- 🔴 不许跑全库 `lake build`；🔴 不许通读仓库；🔴 不改已存在文件
- 新文件：`PvsNP/SpaceBoundedTM.lean`

## 1. 前情（已机检）

- `PvsNP/SavitchLift.lean`：`reachDecide`、`ReachabilityDecider`、`acceptScan_iff_naccepts`、
  空间界 `≤ 5(log₂n+2)²`；缺口登记 `SavitchLiftMachineOpen adj encode`，定义在文件末尾，先读它。
- 缺口要的东西：「递归 `check(k,u,v)` → **单带 TM**（输入图编码 + 显式栈 + 逐帧 `runInSpace` 不变式）」。

## 2. 任务（**只做第一段**，350–550 行）

### 2.1 空间有界模拟的核心定义
```lean
structure SpaceBounded (M : TM Q Γ) (s : ℕ → ℕ) where
  steps_le : ∀ x, M.steps x ≤ …      -- 按库里现有 TM 接口的真实字段名写
  cells_le : ∀ x, M.cellsUsed x ≤ s x
```
先 grep `PvsNP/` 里有没有 `cellsUsed` / `spaceUsed` 之类的现成定义（`AskSubSpec`、`SpaceAccount` 附近可能有）。**有就复用，没有才新建**，新建时写在你自己文件里。

### 2.2 帧推进引理（本段核心）
把「显式栈模拟」抽象成一条**机器无关**的引理：
一个 `step` 函数作用在「配置 + 栈」上，只要每步只动栈顶常数格、且栈高 ≤ k，
则 k 步内访问过的格子数 ≤ 常数 + k。

要求三条机检：
- `frames_cells_le`：访问格子上界（常数明确）
- `frames_stack_mono`：栈高的单调/界
- `runInSpace_spec`：把上面两条包成 `SpaceBounded` 的那个字段形状

### 2.3 不要做的事
- 🔴 不要试图在这一段就把 `SavitchLiftMachineOpen` 填上（那是下一段甚至下下段）
- 🔴 不要造一台具体多带/单带转换机（几千行，另算）
- 🔴 不许用 `axiom` 或恒真模拟凑

## 3. 判据
- 单文件 EXIT=0，零 error / 零 warning
- 零 sorry / admit / 新 axiom / native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每 12 分钟 commit；`git add` 只加自己的新文件
- 2.1 先落地并单文件机检，再做 2.2

## 5. 报告（≤ 25 行）
commit、行数、定理名、常数、EXIT、公理表、2.2 还差什么。
