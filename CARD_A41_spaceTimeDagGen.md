# CARD A41 · 通用构造装进整图（`fullDagGen`）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SpaceTimeDagGen.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SpaceTimeDagGen.lean`｜**25 分钟**

## 背景
- A40：任意 4 输入局部规则 `f` 可用 **106 门**的常数表实现（`anyRuleDag`），并给了每格 C=200 的宽松界。
- A30/A35/A36 的 `fullDag` 用的是 **A24 的 9 门**（只覆盖一个 δ），所以整图目前仍只对 `demo` 有意义。
- **这张卡是收口**：把 A40 的 106 门表按 A30 的层/格布局铺开，得到对**任意局部规则**成立的整图，并把规模、良构重新算一遍。

## 只读这几个
- `PvsNP/GeneralLocalRule.lean`（`anyRuleDag` / `sizeBound 4 = 106`）
- `PvsNP/SpaceTimeDagFull.lean`（层/格布局与下标公式）
- `PvsNP/DagWellFormed.lean`（`fullDag_wellformed` 的证法结构）

## 任务（110–160 行）

1. **整图定义（验收 1）**：
   ```lean
   def fullDagGen (f : Bool→Bool→Bool→Bool→Bool) (t : ℕ) : DagModel.Dag
   theorem fullDagGen_size : gates.length = 106 * t * (2*t+1)
   ```
   布局照 A30：第 ℓ 层第 `i` 格，格内 106 门顺序编号；上层同格输入指向 `(ℓ-1)·(2t+1)·106 + i·106 + j`。
2. **恒等特化（验收 2，核心）**：
   ```lean
   theorem fullDagGen_is_demo : fullDagGen demoRule t = 9 门布局的推广
   ```
   如果不完全相等，就证「规模都是多项式」＋报差在哪（9 门 vs 106 门是不同构造，允许不等，但必须说清）。
3. **良构（验收 3）**：
   ```lean
   theorem fullDagGen_wellformed (f t) : dagEdgesOK (fullDagGen f t)
   ```
   照 A36 的下标算术改写常数 `9(2t+1) → 106(2t+1)`。
4. **数字**：`#eval`：`t=1..3` 的门数 `212 / 1060 / 2544`（按 `106t(2t+1)` 算，自己核）；证 `(212:ℕ) ≠ 27`、`(106:ℕ) ≠ 9`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 门数必须**逐字**给公式值，不许写「约」
- 🔴 良构做不动就报「卡在块内 106 门的下标还是跨层」，不许只留 `t=1` 机检

## 判据
两条命令 EXIT=0；`fullDagGen_size` 逐字公式 + `fullDagGen_wellformed` 任意 `f, t`

## 报告（≤ 9 行）
整图建了没有（首句）｜门数公式与 `t=1..3` 实测｜良构成没成｜与 9 门版关系｜数字｜
commit｜行数｜EXIT｜公理表
