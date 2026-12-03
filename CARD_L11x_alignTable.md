# CARD L11x · 全表复验：`enc13b` 下 12 条边一次过（出最终对齐表）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchAlignTable.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchAlignTable.lean`｜**30 分钟**
- 背景：L11k/L11m/L11n/L11p/L11v 分散证了各段。本卡用 `enc13b` **把 12 条边统一复验一遍**，
  产出唯一权威表（供 `OPEN_GAPS.md` 引用）。重复的定理直接 `#check` 引用，不重证。

## 只读这几个
- `PvsNP/SavitchEnc13b.lean`（`enc13b` / `K13b` / 三步 ✅）
- `PvsNP/SavitchBaseAlign.lean`（base ✅）
- `PvsNP/SavitchClearStackAlign.lean`（5 条清栈 ✅ + popRd 进位差）
- `PvsNP/SavitchAscendAlign.lean`（上升段 4 ✅ + readParent 空白 ❌）
- `PvsNP/SavitchDepthAlign.lean`（深度四相）
- `PvsNP/SavitchPushLayoutGap.lean`（pushRd→popTst ❌ 差一格）
- `PvsNP/SavitchPopAlignFix.lean`（postPush 左移修法）

## 任务（150–220 行）

1. **12 条边清单**（每条一行，写清「边的名字 / 在哪证过 / ✅ 或 ❌ / 差项」）：
   init→test、test→descend、descend→pushRd、pushRd(符号)→pushWr、pushRd(空白)→postPush、
   postPush→popTst（修后）、popTst→popRd/base、popRd→popMv、popMv→back、back→bkShift、
   bkShift→bkJoin、bkJoin→merge*、merge*→postMerge→depthDec、depthDec→back、
   backOpen→peekGo、peekGo→readParent、readParent→pushRd、base→backOpen。
   （数一下实际多少条；少于 12 就按实际的写。）
2. **在 `enc13b` 下重验**：能直接引用的引用；enc13b 与 enc13 不同的相位（postInc/postMerge）必须**重证**；
   其余相位用 `enc13b_eq_enc13_elsewhere` 把旧定理搬过来（给一条「搬移引理」示范，其余同法）。
3. **最终表（验收 1）**：文件头一张 markdown 表，✅/❌ + 差项数字；表尾写「还剩几个 ❌、分别卡在哪」。
4. **补丁清单（验收 2）**：对每个 ❌ 写「enc 需要补什么」（如 popTst 右带前置 `blankA`、
   readParent 空白头写 `blankA` 而 enc 要 `symOf bl`）。
5. **数字（必须有 `≠`）**：`4 ≠ 3`（空白 vs 栈顶）、`56 ≠ 68`、`48 ≠ 52`；#eval 打三个。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面列的模块
- 不改任何已有文件；**不许把 ❌ 写成 ✅**

## 判据
两条命令 EXIT=0；表里每条都有依据（引用或重证）；`4 ≠ 3`

## 报告（≤ 9 行）
✅ 几条 / ❌ 几条（首句）｜❌ 清单｜补丁清单要点｜数字｜
commit｜行数｜EXIT｜公理表
