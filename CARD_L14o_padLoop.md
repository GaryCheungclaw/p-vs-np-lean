# CARD L14o · 带上计数块的写零段：写一格 → 加一 → 读回相等才走

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchPadLoop.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchPadLoop.lean`｜**25 分钟**
- 背景（L14i 的不可能性结论，本卡吃它）：
  - `padQ` 是**盲自环**，永不出口；`run t` 恰好写 `t` 格 —— **L13v/L13x 的 `12+W n` 是把答案当步数递进去的**（这一点必须认）
  - 出口只前插常量 2 格，而 `W 4 = 4`、`W 8 = 5` ⇒ 常量永远不够
  - 结论：`Cfg` 不用加字段，缺的是**带上计数块**（`incrW` + `readScratchW` 比一比）

## 只读这几个
- `PvsNP/SavitchPadCount.lean`（不可能性三条结论 + `pad19_const_short`）
- `PvsNP/SavitchIncrW.lean`（`incrW` / `incrTM` Fin 5 / 溢出保持原值）
- `PvsNP/SavitchScratchDone.lean`（`readScratchW`）

## 任务（120–170 行）

1. **计数块设计**：在带上开一小块计数区（`c` 字段够用？看源码），主循环三步：
   写一格 0 → `incrW` 加一 → 读回比较是否还差。**先在纯函数层把这三步拼起来**，证终止后 `w` 字段 = `W n`。
   ```lean
   def padLoop (l) (n) : List Alph        -- 纯函数版
   theorem padLoop_len (l) : (padLoop l n).length = l.length + W n
   theorem padLoop_read (l) : readScratchW (padLoop l n) (W n) = some 0
   ```
2. **机器段（验收 1、2）**：把这三步落到 δ 上（可借用 `incrTM` 的 5 态 + 一个写态 + 一个比读态），
   给 `∃ N, run` 的实例（`n = 4`，写满 4 格）。
   **跑不动就只交纯函数层**，并写清差哪几个态/哪条边。
3. **诚实口径（验收 3）**：文件头写清「本卡的步数是**机器自己数出来的**，不是把 `W n` 当答案递进去」——
   这是 L13v/L13x 那个漏洞的修法。
4. **数字**：`#eval`：`n=4` 时写零步数、右带长度、读回值；证 `(17:ℕ) ≠ 4`、`(4:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 不许再把「步数 = `W n`」当输入递进去；若必须，写清这是**假设**并标出来

## 判据
两条命令 EXIT=0；`padLoop_len` + `padLoop_read` 真证；`17 ≠ 4`

## 报告（≤ 9 行）
纯函数层成没成（首句）｜机器段做到哪｜步数是谁数的｜数字｜
commit｜行数｜EXIT｜公理表
