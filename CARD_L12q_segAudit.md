# CARD L12q · 段定理版本审计：哪些还挂在 `realTM15`、哪些已到 `realTM15p`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchSegAudit.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchSegAudit.lean`｜**18 分钟**
- 背景：基线定稿（L12n）指出「段定理仍是 `realTM15` 版」。本卡把差异查清：
  每条段定理挂在哪台机器上，`realTM15p` 上还成不成立。

## 只读这几个
- `PvsNP/SavitchClearStackRun.lean` / `SavitchLoopBodyRun.lean` / `SavitchAscendRun.lean`（三条段 run）
- `PvsNP/SavitchPopAlignFix.lean`（`realTM15` / `realTM15p` 的定义与差异）
- 用 `grep -c "realTM15" PvsNP/*.lean` 定位引用面（不要通读文件）

## 任务（100–150 行）

1. **引用面计数（验收 1）**：`#eval` 或定理形式给出三组数：
   - 三份段文件里 `realTM15p` 出现次数、`realTM15`（不含 p）出现次数
   （`grep -c` 的结果写进注释，Lean 侧用 `#eval` 打常量。）
2. **逐条判定（验收 2）**：对三条段定理，各给一行结论：
   - `clear_stack_run`：挂 15 还是 15p？在 15p 上是否仍成立（给 `#eval` 或定理）
   - `loop_body_run`：同上
   - `ascend_run`：同上
   判据：`realTM15p` 只改了 `back` 走 Ph13（`bkShift`），所以**不经过 back 的段应无差别**；
   经过 back 的段要给「差在哪/为何仍成立」。
3. **差异定位（验收 3）**：`realTM15` 与 `realTM15p` 的 δ 差异相位数（`grep -n "realTM15p"` 附近），
   给「差 1 条边」或「差 2 条边」的确定数字。
4. **数字（必须有 `≠`）**：证 `(108:ℕ) ≠ 100`（Ph13 起始 100 vs 状态数 108）；`3 ≠ 2`（三条 vs 两条需改）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个段文件 + `SavitchPopAlignFix`
- 不改任何已有文件；**结论以实测为准，不许按卡面猜**

## 判据
两条命令 EXIT=0；三组计数；三条段逐条判定；`108 ≠ 100`

## 报告（≤ 9 行）
几条还挂 15（首句）｜三条各自判定｜15 vs 15p 差几条边｜数字｜
commit｜行数｜EXIT｜公理表
