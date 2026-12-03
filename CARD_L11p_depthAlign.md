# CARD L11p · 对齐验证（四）：深度四相 `depthInc / depthDec / postInc / postMerge`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDepthAlign.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDepthAlign.lean`｜**20 分钟**
- 背景：对齐表还差 `depthInc/depthDec/postInc/postMerge` 四相（L11m 查了六条，
  L11k/L11n 查了 base 与上升段）。本卡补齐，全表就完整了。

## 只读这几个
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 的 `depthInc` / `depthDec` / `postInc` / `postMerge` 四支，
  `grep -n "\.depthInc =>\|\.depthDec =>\|\.postInc =>\|\.postMerge =>"`）
- `PvsNP/SavitchEnc13Shapes.lean`（对应形状；若 enc13 没有这四相的 arm，如实写「缺 arm」）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15`）

## 任务（90–150 行）

四相各做：
1. δ 单支精确形式（照源码，不照卡片猜）
2. `realTM15.step` 的单步定理（带面 + 状态字 + 方向）
3. 与 `enc13` 的形状定理比对：✅ 或 ❌（差项写清；若 `enc13` 根本没这四相 → 写「enc13 缺 4 arm」，这本身就是结论）
4. 四相之间的链路：`depthInc → ?`、`depthDec → ?`、`postInc → ?`、`postMerge → ?`，
   给 `#eval` 或定理，说明这四个相位在整圈里的位置（对照设计 `stepK`）

**数字（必须有 `≠`）**：`depthInc=56+c / depthDec=60+c / postInc=68+c / postMerge=72+c`；
`#eval` 全打；证 `56 ≠ 60`、`68 ≠ 72`；再给至少一条「与相邻相」的差（如 `60 ≠ 64`）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchEnc13Shapes` + `PvsNP.SavitchDriverBackFix` + `PvsNP.SavitchClearStackAlign`
- 不改任何已有文件；对不上如实报 ❌

## 判据
两条命令 EXIT=0；四相单步全证；`56 ≠ 60`

## 报告（≤ 10 行）
四相里几 ✅（首句）｜enc13 有没有这四 arm｜❌ 差项｜数字｜
commit｜行数｜EXIT｜公理表｜发现
