# CARD L11n · 对齐验证（三）：上升段 `backOpen → peekGo → readParent → pushRd`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchAscendAlign.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchAscendAlign.lean`｜**25 分钟**
- 背景：L11k 证 `base→backOpen` ✅；L11m 查中间六条。本卡查**上升段**：
  读完父帧后回到 `pushRd`——这是「下一轮下降」的入口，闭环缺的最后一段。

## 只读这几个
- `PvsNP/SavitchFinalLoop.lean`（`Ph10` 相位表 49–60 行；`delta10` 的
  `backOpen` 150 行、`peekGo` 154–156 行、`readParent` 126 行、`depthInc/depthDec/postInc/postMerge` 支）
- `PvsNP/SavitchEnc13Shapes.lean`（`enc13` 与对应形状）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15` / `delta15`）
- `PvsNP/SavitchBaseAlign.lean`（写法模板）

## 任务（130–200 行）

先 `grep -n "\.backOpen =>\|\.peekGo =>\|\.readParent =>" PvsNP/SavitchFinalLoop.lean` 确认各支实际内容，
**以源码为准**（卡片给的期望若与源码不符，按源码改并在报告里写）。

四条边逐条：
1. `backOpen → peekGo`：δ 原样写回 + `stay` → 带面不动、状态字 `(8→21)相`，给单步定理 + 与 `enc13` 形状比对
2. `peekGo` 两案：
   - 头符 = 记号（md）：`→ readParent`、`stay`、带面不动
   - 头符 = 空白：`→ peekGo`、`right`
   （若源码不同，按源码写；两案都要定理）
3. `readParent → pushRd`：写 `symOf g`、`stay`；与 `enc13(pushRd)` 比：**注意 `readParent` 的 enc 把读数放在哪**（左带 or 进位），据源码判定对齐
4. 汇总表：四条（含 peekGo 两案共 5 条）各 ✅/❌ + 差项

**数字（必须有 `≠`）**：`backOpen 32+c / peekGo 84+c / readParent 40+c / pushRd 8+c`；
`#eval` 全打；证 `32 ≠ 40`、`84 ≠ 8`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchEnc13Shapes` + `PvsNP.SavitchDriverBackFix` + `PvsNP.SavitchBaseAlign`
- 不改任何已有文件；对不上如实报 ❌

## 判据
两条命令 EXIT=0；四条（5 案）单步定理全证；`32 ≠ 40`

## 报告（≤ 10 行）
几条 ✅（首句）｜❌ 的差什么｜`readParent` 读数落点（左带/进位）｜数字｜
commit｜行数｜EXIT｜公理表｜与卡片期望不符处
