# CARD L11y · 停机可达性：`halt` 相有没有入边（接受语义存不存在）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchHaltReach.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchHaltReach.lean`｜**15 分钟**
- 背景：机器要「判定」，必须有停机/接受面。L11b 曾说 halt 相存在（状态字 36）。
  本卡查：`realTM15` 里有没有任何边**进入** halt；没有的话，接受语义在 δ 层根本不存在。

## 只读这几个
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15` / `delta15` / `phOf13`）
- `PvsNP/SavitchFinalLoop.lean`（`Ph10.halt` 的 δ 支 / `indexOf` 表 65–75 行）
- `PvsNP/SavitchRealTM.lean`（`st13`/`carryOf13`）

## 任务（70–110 行）

1. **无入边（验收 1）**：
   ```lean
   theorem halt_no_entry :
       ∀ (q : Fin 108) (g : Alph),
         phOf13 q ≠ .p10 .halt → phOf13 (delta15 q g).1 ≠ .p10 .halt := by decide
   ```
   （如果实际有入边，如实报：列出哪些 q 会进 halt，给 `#eval` 例子。）
2. **停机后不动**：`phOf13 q = .p10 .halt → step 恒等`（用 `TM.step_of_halted` 或直接算）。
3. **从入口出发永不 halt（验收 2）**：
   ```lean
   theorem run15_never_halt (x : List Bool) (k : ℕ) :
       phOf13 (realTM15.run k (realTM15.init x)).state ≠ .p10 .halt
   ```
   归纳：init 相 ≠ halt，且 `halt_no_entry` 封住转移。
4. **数字**：`halt = 36`（L11o 实测）；`#eval` 打；
   `phOf13 (st13 .p11 (.p10 .halt) …)` 实际值；证 `36 ≠ 0`、`36 ≠ 4`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchDriverBackFix`
- 不改任何已有文件；`halt` 若有入边，结论反转并以实测为准

## 判据
两条命令 EXIT=0；`halt_no_entry`（或如实反例）+ `run15_never_halt`；`36 ≠ 0`

## 报告（≤ 8 行）
halt 有没有入边（首句）｜若没有→接受语义缺口的定位｜数字｜
commit｜行数｜EXIT｜公理表｜发现
