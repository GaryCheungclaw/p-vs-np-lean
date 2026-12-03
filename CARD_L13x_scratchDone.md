# CARD L13x · 不变量收官：`ScratchHoldsW` 在入口加铺零之后真成立

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchScratchDone.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchScratchDone.lean`｜**20 分钟**
- 背景：L13r 用反例否掉了旧不变量（`Cfg` 没有 scratch 字段，草稿 = 右带；入口没写 w 位）。
  L13v 已把三条臂（false / true / empty）加多符号全铺上 `W n` 个 0，共用 `padQ`，差异 2 格。
  本卡把 `ScratchHoldsW` 在**新机**上真正证成立，并接回 L13n 的读取引理。

## 只读这几个
- `PvsNP/SavitchPadAll.lean`（`realTM15w` / `padQ` / `pad_false|true|empty|multi` / 差异 2 格）
- `PvsNP/SavitchScratchW.lean`（`ScratchHoldsW` / `readScratchW_of_invariant`）
- `PvsNP/SavitchScratchInit.lean`（`ScratchHoldsW_iff` / 旧反例，**只看陈述**）

## 任务（90–140 行）

1. **成立（验收 1）**：对四种输入各证
   ```lean
   theorem holds_false (n) : ScratchHoldsW n ((run delta15w (12+W n) (init15 [false])).right) 0
   theorem holds_true  (n) : …  (init15 [true]) …
   theorem holds_empty (n) : …  (init15 []) …
   theorem holds_multi (n) : …  (init15 [false,true]) …
   ```
   若 L13v 已经证了 `take = scratchW … 0`，这里只需把那个结论**转成 `ScratchHoldsW`** 形式（`ScratchHoldsW_iff` 的右边）。
2. **读回（验收 2）**：`readScratchW … (W n) = some 0` 四例，直接用 `readScratchW_of_invariant`。
3. **对照旧反例（验收 3）**：写清「旧机 `realTM15t` 上仍不成立（L13r 已证反例），新机 `realTM15w` 上成立」，
   并给一条 `≠`：旧机读回 `none` vs 新机 `some 0`。
4. **数字**：`#eval`：四例入口步数 16/11/9/13（按实测）、读回值；证 `(16:ℕ) ≠ 12`、`0 ≠ 1`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件；`realTM15w` 原封不动
- 编译一过立刻 commit
- 若某种输入还是不成立，如实报哪一条、差多少

## 判据
两条命令 EXIT=0；四例至少三例真证 + 第四例如实说明；`16 ≠ 12`

## 报告（≤ 9 行）
不变量收官没成（首句）｜四例情况｜新旧机对照｜数字｜
commit｜行数｜EXIT｜公理表
