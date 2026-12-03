# CARD A28 · 数字总账：今天所有数字集中到一处

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/NumberLedger.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/NumberLedger.lean`｜**20 分钟**

## 背景（论文附录要用）
今天散落在十几张卡里的数字，写作时要一个一个回仓库翻。集中成一处，并且**每个数字都带上它的定理出处**（注释里写定理名），这样附录表格可以直接抄。

## 要收进来的数字（全部来自已 commit 的卡）
- 圈长：`lapCostW w k = 12 + 2·v₂(k/2+1)`；实测 14 点 `12 14 14 12 12 16 16 12 12 14 14 12 12 18`
- 端到端（旧机 `realTM22`）：`N_1..N_8 = 212 224 238 252 264 276 292 308`
- 写回：`wb_steps = 22`；一节 5、两圈 6
- 整本账：`prefixCost 5 30 = 404`，`404 + 13 = 417`
- 时空图：每格 9 门，`totalGatesClosed t m = 9tm`，字母表 4 种，每门 12 位
- 规模：`spaceTimeSize t = 9t(2t+1)`，`t=1..5 = 27 90 189 324 495`
- 求值：`n+1` 步（`c=1`）；`t=1` 用 `2·size` 上界 54、实际 28
- 截断：`2t+1` 格；`t=3 → 7`
- 闭环：`t=1..3` 三列 `(55,28,27) (181,91,90) (379,190,189)`
- A24：9 门、`9+3=12` 门（含输入）、求值 10 步

## 任务（100–140 行）

1. **数字结构（验收 1）**：
   ```lean
   structure Ledger where
     lapLengths : List Nat
     e2e : List Nat
     wbSteps : Nat
     prefix404 : Nat
     total417 : Nat
     gatesPerCell : Nat
     sizes : List Nat
     trunc3 : Nat
     loopTriples : List (Nat × Nat × Nat)
   def ledger : Ledger := …
   ```
2. **逐项核对（验收 2，核心）**：每一项都用 `decide` 与「从公式算出来的值」比对，写成 8–10 条小定理：
   ```lean
   theorem lapLengths_ok : ledger.lapLengths = (List.range 14).map (fun v => lapCostW 4 v) := by decide
   ```
   对不上的就报「哪一项、公式给多少、实测多少」。
3. **一致性（验收 3）**：`theorem ledger_consistent : ledger.total417 = ledger.prefix404 + 13`、`ledger.wbSteps = 22`。
4. **打印表（验收 4）**：`#eval` 一次打完整张表，字段名对齐，方便直接抄进附录。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 **每一项必须从公式算，不许把字面量写两遍当核对**（`12 = 12` 这种不算）
- 🔴 有一项对不上就如实报，不许把该项从表里删掉

## 判据
两条命令 EXIT=0；8–10 条核对全过（或精确偏差清单）

## 报告（≤ 9 行）
总账成没成（首句）｜几项核对、几项对上｜偏差项（若有）｜数字｜
commit｜行数｜EXIT｜公理表
