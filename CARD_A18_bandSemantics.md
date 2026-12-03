# CARD A18 · 去掉窗口限制：用绝对坐标证整带语义

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SpaceTimeBand.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SpaceTimeBand.lean`｜**25 分钟**

## 背景（A17 交的边界）
- A17 证了 `windowOf_step` / `cell_step_eq_TM` / `band_step_eq`，**但定义域是「左右带各 ≤1 格」**。
- 两处边界它给了反例：(a) 停机时 `TM.step` 冻结、`wstep` 照 δ 动；(b) 左带 >1 格时窗口看不到 `l[1]`。
- 本卡要做的就是把 (b) 干掉：**不用窗口，用 A15 的绝对坐标 `cellAt`** 直接覆盖整条带。

## 只读这几个
- `PvsNP/SpaceTimeSemantics.lean`（A17：`windowOf_step` / 两个反例 / `enc_eq_iff`）
- `PvsNP/SpaceTime.lean`（`cellAt` / `headAt` / `cellAbs_step` 8 种情况）
- `PvsNP/DagSemantics.lean`（`enc` / `enc_injective`）

## 任务（110–160 行）

1. **整带读回（验收 1）**：定义 `fromCells (t) : Cfg`，用 `cellAt t p` 对**所有整数 `p`** 取值拼回路左带 / 头格 / 右带（头位置由 `headAt t` 给）。
2. **一条定理盖住任意带长（验收 2，核心）**：
   ```lean
   theorem band_step_any (c) (h : ¬ halted c) : fromCells 1 = TM.step c
   ```
   或退化版 `enc (fromCells 1) = enc (TM.step c)` 再用单射落地。
   **不许出现「带长 ≤ 1」这类前提**；唯一允许的前提是 `¬ halted c`。
3. **停机那条也说清（验收 3）**：给 `halted_stuck : halted c → fromCells 1 = c`（时空图在停机后不动的版本），
   或如实报「时空图没建停机语义，需另加一个「冻结」谓词」+ 具体差在哪。
4. **数字**：`#eval`：一条带长 3 的配置走一步前后；证 `(9:ℕ) ≠ 19`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**；**不许把 `¬ halted` 之外的带长前提偷偷加回去**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 推不动就报「卡在哪种带形、差哪个位置」，不许用窗口版的结论冒充

## 判据
两条命令 EXIT=0；`band_step_any`（或 `enc` 版）；`9 ≠ 19`

## 报告（≤ 9 行）
无窗口版成没成（首句）｜唯一前提是什么｜停机那条怎么处理｜数字｜
commit｜行数｜EXIT｜公理表
