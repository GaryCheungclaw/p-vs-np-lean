# CARD L12o · 拉链下四点复验：`#5/#6/#7/#20` 全部严格绿？

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchZipTable.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchZipTable.lean`｜**22 分钟**
- 背景：车道版（L12f）翻绿 3 条，`#6` 差一格；拉链版（L12i）把 `#6` 收成严格等式。
  本卡在拉链下把四点**一起**验一遍，出定稿表：四条是否全部严格绿。

## 只读这几个
- `PvsNP/SavitchZipper.lean`（`Zip` / `toCfg` / `ofCfg` / `write` / `writeHeadRight` / `pushWr_zip`）
- `PvsNP/SavitchLaneAlign.lean`（L12f 的四条，形态参考）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15`）

## 任务（120–170 行）

逐条给「定理 + 判定」，全部用 `toCfg`/`ofCfg` 表述（不再用 `Lane`）：

1. `#5 pushRd(空白)→postPush`：头格 `none` 时一步到 postPush，带面逐字不动。
2. `#6 pushWr→pushRd`：借 L12i `pushWr_zip`，`#check` 引用即可，标 ✅。
3. `#7 postPush→popTst`：写回 `blankA` 后右带前置 `none`，与拉链落点严格相等。
4. `#20 readParent(空白头)→pushRd`：头格 `none`、进位 `bl` 时，落点严格相等。
5. **定稿表（验收 1）**：四条一行一条「✅/❌ + 定理名」；表尾写「四点全绿 / 还剩几点」。
6. **与旧表的差（验收 2）**：写清 `L12f` 与 `L11x` 的结论如何被这张表取代（一句话，注释即可）。

**数字（必须有 `≠`）**：`#eval`：`4 ≠ 3`、`none ≠ some SG.z1`；另证 `4 ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchZipper` + `PvsNP.SavitchLaneAlign` + `PvsNP.SavitchDriverBackFix`
- 不改任何已有文件；**有一条不绿就如实写，不许凑**

## 判据
两条命令 EXIT=0；四条判定齐；`4 ≠ 3`

## 报告（≤ 9 行）
几点全绿（首句）｜不绿的是哪条、差什么｜数字｜
commit｜行数｜EXIT｜公理表｜与 L12f 的差
