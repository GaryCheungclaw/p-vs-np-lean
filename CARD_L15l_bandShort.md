# CARD L15l · 5 格玩具模型上「带短一步」的断点

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBandShort.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBandShort.lean`｜**20 分钟**

## 背景（L15k 的精确断点）
- `R24p` 在**前缀模型**（真机 11 格带面）上 `0..34` 全过，断点消失。
- 但在 **L15j 的 5 格玩具模型**上，保持到第 12 个点就断：**头位置 9 ≠ 10**，状态码 `2014 ≠ 2015`，原因是**带短一步、回扫多走一格**。
- 这就是「同一个关系在两个带长上表现不同」——必须解释清楚，否则跨带长的推广没人信。

## 只读这几个
- `PvsNP/SavitchSimR24Phase.lean`（`R24p` / `phase_chain` / 玩具模型断点位置）
- `PvsNP/SavitchSimR24.lean`（`R24` / 5 格模型定义）
- `PvsNP/SavitchWriteBack.lean`（回扫 11 步的写法）

## 任务（90–130 行）

1. **定位（验收 1）**：
   ```lean
   theorem toy_head_diverges : 第 12 个点 头位置 = 9 ∧ 模型要求 10
   ```
   把「哪一步、为什么多走一格」写成定理 + 注释（回扫要走到块起点左侧一格才停，带长不同时这格的相对位置就不同）。
2. **修正关系（验收 2，核心）**：
   ```lean
   def R24p' (ph) (cM cT) : Prop   -- 头位置改成「相对块起点的偏移」而不是绝对下标
   theorem R24p'_holds_toy : 5 格模型上 0..34 全过
   theorem R24p'_holds_prefix : 11 格模型上 0..34 全过
   ```
   **两条都要过**，这是这张卡的全部意义。
3. **等价性（验收 3）**：证 `R24p'` 在「带长相等」时与 `R24p` 等价（说明没有偷偷放松）。
4. **数字**：`#eval`：两种带长下的保持点数（应都 ≥ 35）；证 `(9:ℕ) ≠ 10`、`(34:ℕ) ≠ 7`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 不许为了过玩具模型就把头位置那一项从关系里删掉
- 🔴 两种带长只要有一种过不了，如实报「哪种、断在第几点、哪个字段」

## 判据
两条命令 EXIT=0；`toy_head_diverges` + `R24p'` 两种带长都 ≥ 35 点

## 报告（≤ 9 行）
两种带长都过了没有（首句）｜多走一格的原因｜`R24p'` 怎么改的｜等价性成没成｜数字｜
commit｜行数｜EXIT｜公理表
