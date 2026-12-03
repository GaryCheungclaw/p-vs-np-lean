# CARD A40 · 一般 4 输入局部规则：每格门数的上界（常数，显式）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/GeneralLocalRule.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/GeneralLocalRule.lean`｜**22 分钟**

## 背景（A38/A39 的结论要接住）
- A38：9 门只覆盖一个 δ（`if halt then c else if heq then ¬c else c`）。
- A39：一般 4 输入函数算不出 9 门（覆盖集 ≤ 256 个），并给了 10 门的奇偶表。
- **论文要的下一句**：任何 4 输入布尔函数都能用**常数个门**实现，所以每格门数仍是常数，规模仍是多项式。**没有这一条，前面 A35 的多项式规模就断了。**

## 只读这几个
- `PvsNP/GateCountBound.lean`（`parityDag` 的 10 门构造法）
- `PvsNP/GateAlphabet.lean`（4 种门型）
- `PvsNP/CellDagFamily.lean`（`BitTM` / `δ` 的 4 输入形状）

## 任务（110–160 行）

1. **标准形（验收 1）**：
   ```lean
   def anyRuleDag (f : Bool → Bool → Bool → Bool → Bool) : DagModel.Dag
   theorem anyRuleDag_size : gates.length ≤ 具体常数（算出）
   theorem anyRuleDag_ok : 求值 = f a b c d
   ```
   用**真值表逐行 minterm 相加（DNF）**的做法，或者用 Shannon 展开，按你能证的写；常数按实际算出的写死。
2. **常数对不对（验收 2）**：`#eval` 打印门数，并证 `门数 ≤ 某个漂亮上界`（例如 60），**别写符号 O(1)**。
3. **接回规模（验收 3）**：
   ```lean
   theorem perCell_const : ∃ C, ∀ f, (anyRuleDag f).gates.length ≤ C
   theorem size_still_poly : ∃ C, ∀ t, 9 ≤ C ∧ 每格 C 门 ⇒ 总门数 ≤ C * t * (2*t+1)
   ```
   第二句把「每格常数 C」换成「总规模仍多项式」。
4. **数字**：`#eval`：`anyRuleDag` 门数、`C * t * (2t+1)` 在 `t=1..3` 的值；证 `(9:ℕ) ≠ C`（C 写成实际数字）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 构造里 `konst` **只许装输入位和常量 true/false**，不许把 `f` 的输出直接塞成常值门（A23 的教训）
- 🔴 常数必须算出来（哪怕 200 也行），不许写 `O(1)` 或 `∃ C` 就收工

## 判据
两条命令 EXIT=0；`anyRuleDag_size` 有具体数字 + `anyRuleDag_ok` 任意 4 输入 + `size_still_poly`

## 报告（≤ 9 行）
上界成没成（首句）｜用了什么标准形｜常数具体值｜`size_still_poly` 成没成｜数字｜
commit｜行数｜EXIT｜公理表
