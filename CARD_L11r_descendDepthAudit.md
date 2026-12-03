# CARD L11r · 缺口审计（二）：`descend` 不读深度、`k=0 → base` 分支不存在

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDescendDepthAudit.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDescendDepthAudit.lean`｜**20 分钟**
- 背景：L11o 证明 `test` 永远 only-descend、且设计侧 `stepK` 的 test 就是恒等（深度语义不在设计里）。
  真 Savitch 该在「深度用完（k=0）」时分叉到基例。本卡查 `descend` 有没有这个分支。

## 只读这几个
- `PvsNP/SavitchTestDepthAudit.lean`（L11o 的结论定理，写法照抄）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15` / `delta15`）
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 的 `.descend` 支）
- `PvsNP/SavitchRealTQBF*.lean`（设计 `stepK` 的 descend 支；`grep -n "\.descend"`）

## 任务（90–140 行）

1. **机器事实**：
   ```lean
   theorem descend_only_pushRd (c : SG) (g : Alph) :
       delta15 (st13 (.p11 (.p10 .descend)) c) g = (st13 (.p11 (.p10 .pushRd)) c, g, .stay)
   theorem descend_never_base : ∀ (q : Fin 108) (g : Alph),
       phOf13 q = .p11 (.p10 .descend) → phOf13 (delta15 q g).1 ≠ .p11 (.p10 .base) := by decide
   ```
   （形态以源码为准；进位是否原样照源码写。）
2. **`k` 存在哪？**：查设计 `K`/`K13` 的字段与帧符号定义，写清「深度/层级 k」在机器里到底存不存在：
   - 若 `K13` 根本没有 k 字段 → 结论：**机器无深度寄存器，深度只能靠栈长或帧内标记；当前 δ 完全不读它**
   - 若存在（如 `SG` 的某构造子带 k）→ 指出它被哪个相读、`descend` 是否读
3. **对照 `evalDbl` 基例**：设计里基例判定是哪一步做的（`grep -n "evalDbl"` 找定义），
   写清「真正的基例入口在哪一相」；本卡只做定位，不修。
4. **数字**：`descend=16 / pushRd=8 / base=44`；`#eval` 打；证 `16 ≠ 8`、`16 ≠ 44`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchDriverBackFix` + `PvsNP.SavitchTestDepthAudit`
- 不改任何已有文件；我的怀疑错了就第一行纠正

## 判据
两条命令 EXIT=0；`descend_only_pushRd` + `descend_never_base` 证成；`16 ≠ 8`

## 报告（≤ 8 行）
结论（首句）：descend 读不读 k｜k 存在哪｜基例入口定位｜数字｜
commit｜行数｜EXIT｜公理表｜发现
