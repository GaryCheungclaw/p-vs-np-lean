# CARD L12d · 根因裁定：编码必须容得下空白（`List (Option SG)` 车道）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBlankLane.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBlankLane.lean`｜**20 分钟**
- 背景：L11x 把 3 条 ❌ 归一到一个根因——`write;move` 把写回格留在头格之外，
  而 `enc13b` 的 `List SG` 容不下空白（`blank_not_symOf`）。修法 (a) `pushWr` 改 `stay` 会破坏循环，
  所以只剩 (b)：**编码带空白车道**。本卡把 (b) 落成可机检的最小定义 + 一条对齐验证。

## 只读这几个
- `PvsNP/SavitchAlignTable.lean`（L11x 的表 + `blank_not_symOf` + 补丁清单）
- `PvsNP/SavitchEnc13b.lean`（`enc13b` 的带映射）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15`）

## 任务（100–150 行）

1. **车道定义**：`abbrev Lane := List (Option SG)`，定义 `toLane : List SG → Lane`（`some` 包裹）与
   `ofLane : Lane → List SG`（`none → blankA` 的语义在**机器侧**，不进 SG）。
   关键：`blankLane` 出现在车道上时，转成机器带上的 `blankA`（4），而不是 `symOf` 的像。
2. **差异定理（验收 1）**：
   ```lean
   theorem lane_blank_distinct : (some SG.z1 : Option SG) ≠ none
   theorem lane_roundtrip (l : List SG) : ofLane (toLane l) = l
   ```
3. **对齐验证（验收 2）**：挑 L11x 表里 #6（`pushWr→pushRd` 差一格）做最小实例：
   在车道编码下写出「写一格 → 右移」后的精确带面，证它等于「车道里把该格标 `some c`、下一格 `none`」；
   即给 `pushWr_lane_align`（形态按 L11x 实测写）。
4. **代价数字（验收 3）**：车道编码要不要改机器？给出：
   - 状态数：**不变**（108），因为只改编码层
   - 要重证的定理条数：`grep -rc "enc13b" PvsNP/*.lean` 的总数 vs 需改的（给两数）
5. **数字（必须有 `≠`）**：`#eval`：`(none : Option SG) ≠ some SG.z1`；
   `4 ≠ 3`（blankA vs z1）；`#eval (toLane [SG.z1]).length` = 1。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchAlignTable` + `PvsNP.SavitchEnc13b` + `PvsNP.SavitchDriverBackFix`
- 不改任何已有文件；**本卡不改 enc13b，只给车道定义与最小验证**

## 判据
两条命令 EXIT=0；`lane_roundtrip` + `pushWr_lane_align`（或最小实例）；`4 ≠ 3`

## 报告（≤ 9 行）
车道定义成没成（首句）｜#6 对齐验证结果｜要不要动机器｜重证规模数字｜
commit｜行数｜EXIT｜公理表
