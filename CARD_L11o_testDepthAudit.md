# CARD L11o · 缺口审计：`test` 没有深度判据（永远 only-descend）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchTestDepthAudit.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchTestDepthAudit.lean`｜**20 分钟**
- 背景：真 Savitch 的 `test` 必须按深度分叉（深度到 0 → 基例/接受；否则下降）。
  我怀疑现机器 `test` 只有一条边 `→ descend`。本卡把这条钉成事实（或推翻我）。

## 只读这几个
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15` / `delta15`）
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 的 `test` 支，`grep -n "\.test =>"`）
- `PvsNP/SavitchRealTQBF*.lean`（设计侧 `stepK` 的 `test` 支，用于对照「设计本来要不要分叉」）
- `PvsNP/SavitchEnc13Shapes.lean`（`enc13` 的 test 形状）

## 任务（100–150 行）

1. **机器事实（验收 1）**：
   ```lean
   theorem test_only_descend (c : SG) (g : Alph) :
       phOf13 (delta15 (st13 (.p11 (.p10 .test)) c) g).1 = .p11 (.p10 .descend) := by decide
   theorem test_carry_kept (c : SG) (g : Alph) :
       delta15 (st13 (.p11 (.p10 .test)) c) g = (st13 (.p11 (.p10 .descend)) (sgOf g), g, .stay)
   ```
   （以源码为准；若实际写的是别的，按源码写。）
2. **全称版（验收 2）**：对任意到达过 test 的构型（用 `phOf13 q = .p11 (.p10 .test)` 表述），
   证下一相仍是 descend、且**永不**是 `base` / `halt` / `mergeAll`：
   ```lean
   theorem test_never_base : ∀ (q : Fin 108) (g : Alph),
       phOf13 q = .p11 (.p10 .test) → phOf13 (delta15 q g).1 ≠ .p11 (.p10 .base) := by decide
   ```
   （同时给 `≠ halt`、`≠ mergeAll` 两条，或合并成一条合取。）
3. **设计侧对照**：读设计 `stepK` 的 test 支，写清「设计是不是本来就不分叉」。
   - 若设计也不分叉 → 结论：**深度语义根本不在机器里**，需要单独补；写在文件头。
   - 若设计分叉 → 给出设计分支条件与机器缺失的对照。
4. **数字**：`test = 4+c / descend = 16+c / base = 44+c / halt = 108`；
   `#eval` 打；证 `4 ≠ 16`、`4 ≠ 44`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchDriverBackFix` + `PvsNP.SavitchEnc13Shapes`
- 不改任何已有文件；我的怀疑若错了，报告第一行直接纠正我

## 判据
两条命令 EXIT=0；`test_only_descend` + 三条「永不」证成；`4 ≠ 16`

## 报告（≤ 8 行）
结论（首句）：test 有没有深度判据｜设计侧分不分叉｜数字｜
commit｜行数｜EXIT｜公理表｜发现
