# CARD L11j · `realTM15` 里 `eval1/eval2` 是死代码（入口链永不再进）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchEvalDead.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchEvalDead.lean`｜**15 分钟**
- 背景：L11g 发现旧 `init` 对 |x|≤2 一律 reject（空白不是 andSG/orSG 单位元）；
  但 `realTM15` 的 init 已改成 1 步转 test，**eval1/eval2 应当变成死代码**。本卡把它钉死。

## 只读这几个
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15` / `delta15` / `phOf13` / `carryOf13`）
- `PvsNP/SavitchFinalLoop.lean`（`delta10` 里 eval1/eval2 只由 init 进，120–121 行）
- `PvsNP/SavitchInitAllLengths.lean`（L11g 的结论定理名，只 `#check` 引用）

## 任务（80–130 行）

1. **无一进 eval**（`decide` 全枚举）：
   ```lean
   theorem delta15_never_enters_eval :
       ∀ (q : Fin 108) (g : Alph),
         phOf13 (delta15 q g).1 ≠ .p11 (.p10 .eval1) ∧
         phOf13 (delta15 q g).1 ≠ .p11 (.p10 .eval2) := by decide
   ```
   （540 格；慢就 `native_decide` 并标注。）
2. **全称不变式（验收 1）**：
   ```lean
   theorem run15_never_eval (x : List Bool) :
       ∀ k : ℕ, phOf13 (realTM15.run k (realTM15.init x)).state ≠ .p11 (.p10 .eval1) ∧
                phOf13 (realTM15.run k (realTM15.init x)).state ≠ .p11 (.p10 .eval2)
   ```
   归纳：`k=0` 用 `phOf13_st`（init 相）；`k+1` 用不变式 + 停机时 `.stay` 不动 + `delta15_never_enters_eval`。
   （停机情形：`TM.step` 对 halted 是恒等，`phOf13` 必为 halt 相 —— 也包含在 `never_enters_eval` 里。）
3. **对照旧机（验收 2）**：`#check SavitchInitAllLengths.init_always_halts_by_three`，
   并写一条 `example`（或定理）说明旧 `realTM13` 的 init 会在 3 步内到 eval1/eval2：
   引用 L11g 定理即可（不重证），文件头写明「同一台 108 状态机器，换一条 init 边就把 eval1/eval2 变成不可达」。
4. **数字（必须有 `≠`）**：`eval1 状态字 = 88+c`、`eval2 = 92+c`；
   `init=0`；证 `88 ≠ 0`、`92 ≠ 88`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchDriverBackFix` + `PvsNP.SavitchInitAllLengths`
- 不改任何已有文件

## 判据
两条命令 EXIT=0；`run15_never_eval` 对任意 k 真证；`88 ≠ 0`

## 报告（≤ 8 行）
死代码结论成没成（首句）｜decide 还是 native_decide｜三数字｜
commit｜行数｜EXIT｜公理表｜发现
