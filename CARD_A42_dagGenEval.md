# CARD A42 · 通用整图的语义（任意 `f` 的整行求值）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SpaceTimeDagGenEval.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SpaceTimeDagGenEval.lean`｜**30 分钟**

## 背景
- A41 建好了 `fullDagGen f t`（106 门/格）并证了规模与良构，但**没证它算得对**。
- A33 在 9 门版上做了 `layer_inv` / `row_general`，但那是 `demo` 写死的构造。
- 现在要把「整行求值 = 该行各格的值」这条语义搬到 106 门版上，**对任意 `f`**。这是通用 DAG 路线最后一块。

## 只读这几个
- `PvsNP/SpaceTimeDagGen.lean`（`fullDagGen` / 下标公式 / `fullDagGen_wellformed`）
- `PvsNP/GeneralLocalRule.lean`（`anyRuleDag_ok`：任意 4 输入求值 = `f`）
- `PvsNP/SpaceTimeLayerInv.lean`（A33 的 `block_eval` / `prefix_eval` 证法结构，**照它的骨架改常数**）

## 任务（120–170 行）

1. **单格（验收 1）**：
   ```lean
   theorem gen_block_eval (f) (ℓ) (i) : 第 ℓ 层第 i 格 106 门求值 = f (三输入)
   ```
   引 `anyRuleDag_ok`，别重证 Shannon。
2. **逐层（验收 2，核心）**：
   ```lean
   theorem gen_prefix_eval (f) (ℓ) : 前 ℓ 层拼起来求值 = 第 ℓ 层各格值
   ```
   对 `ℓ` 归纳，照 A33 的 `prefix_eval` 骨架，常数 `9(2t+1) → 106(2t+1)`。
3. **整行（验收 3）**：
   ```lean
   theorem gen_row_general (f) (t) : 整行求值 = 该行 2t+1 格的值向量
   ```
4. **数字**：`#eval`：`t=1,2` 整行向量，和一个直接算的参照向量逐项比较；证 `(106:ℕ) ≠ 9`、`(318:ℕ) ≠ 27`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 归纳做不动就报「卡在单格→逐层还是逐层→整行」，**不许只交 `t=1,2` 的点验**
- 🔴 必须**对任意 `f`**，不许偷偷固定成 `demoRule` 或某个具体 `f`

## 判据
两条命令 EXIT=0；`gen_row_general` 任意 `f, t`

## 报告（≤ 9 行）
任意 f 的整行证成没有（首句）｜单格引了哪条｜逐层归纳卡不卡｜数字｜
commit｜行数｜EXIT｜公理表
