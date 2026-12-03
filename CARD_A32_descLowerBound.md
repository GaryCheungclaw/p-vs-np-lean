# CARD A32 · 描述长度的信息论下界（不是只给上界）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/DescLowerBound.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/DescLowerBound.lean`｜**20 分钟**

## 背景
- A22 给的是**上界**：每门 12 位，`descBits t = 门数 × (2 + 2·(log2 N + 1))`。
- 论文里只有上界不够，审稿人会问「你这编码是不是浪费了」。需要一条**下界**：任何编码至少要多少位。
- 要小心：这是信息论下界（区分 4 种门型 + 指认输入下标），不是复杂度下界。**不许写成「因此 P≠NP」**。

## 只读这几个
- `PvsNP/GateAlphabet.lean`（`GateTy` / `perGateBits` / `indexBits` / `descBits`）
- `Mathlib.Data.Fintype.Card`（`Fintype.card` 与 `Nat.log2` 的引理）

## 任务（90–130 行）

1. **门型至少 2 位（验收 1）**：
   ```lean
   theorem type_needs_two : ∀ (enc : GateTy → List Bool),
     Function.Injective enc → ∀ g, 2 ≤ (enc g).length
   ```
   由 `card GateTy = 4` 与「长度 < 2 的二进制串只有 4 个，但都在长度 ≤1 里只有 3 个」推。
2. **索引至少 log2 N 位（验收 2）**：
   ```lean
   theorem index_needs_log (N) (enc : Fin N → List Bool) (h : Function.Injective enc) :
     ∀ i, Nat.log2 N ≤ (enc i).length
   ```
   或用「`2^L < N` ⇒ 长度 L 装不下」的形态，**按能证的写成定理**。
3. **合计下界（验收 3，核心）**：
   ```lean
   theorem desc_lower (t) : (2 + Nat.log2 (spaceTimeSize t)) * spaceTimeSize t ≤ descBits t
   ```
   并说明上界是它的常数倍：`descBits t ≤ 3 * ((2 + Nat.log2 (spaceTimeSize t)) * spaceTimeSize t)`（按实际常数写，证得动就证）。
4. **数字**：`#eval`：`t=1..3` 的 `descBits` 与下界两列；证 `(324:ℕ) ≠ 162`、`(2:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 这是**编码长度**的下界，注释里必须写明「与计算复杂度无关」，不许暗示任何 P vs NP 结论
- 🔴 下界证不动就退成「对具体 `t` 的有限情形」，并报清退到了哪一步

## 判据
两条命令 EXIT=0；`type_needs_two` + `desc_lower`；`324 ≠ 162`

## 报告（≤ 9 行）
下界成没成（首句）｜门型下界｜索引下界｜合计式｜数字｜
commit｜行数｜EXIT｜公理表
