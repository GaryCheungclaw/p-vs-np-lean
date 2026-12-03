# CARD A39 · 9 门到底覆盖多少：给出门数下界与一个 12 门构造

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/GateCountBound.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/GateCountBound.lean`｜**20 分钟**

## 背景（A38 的关键发现）
- A38 把 9 门提升到 `BitTM` 族，但为了让 `cellDagGen_value` 成立，`BitTM` 里必须带一个 `δ_selector` 字段，即 **δ 必须恰好是 `if halt then c else if heq then ¬c else c`**。
- 也就是说：**9 门表只能算这一个函数**。A38 还机检了 `exists_delta_not_in_family`（三位奇偶不在族内）。
- 这意味着「9 门/格」不是通用的，只是**一个特例的代价**。论文里必须把这件事量化，否则「每格 9 门」会被当成一般结论。

## 只读这几个
- `PvsNP/CellDagFamily.lean`（`BitTM` / `δ_selector` / `exists_delta_not_in_family` / `cellDagGen_size`）
- `PvsNP/GateAlphabet.lean`（门型只有 4 种：`konst/not/and/or`）

## 任务（100–140 行）

1. **9 门的必要性上界（验收 1）**：证
   ```lean
   theorem nine_gates_only_one_rule : ∀ B₁ B₂ : BitTM, B₁.δ = B₂.δ
   ```
   即族里所有机器的 δ 相同（直接由 `δ_selector` 推）。这条把 A38 的「退化」说死。
2. **任意 4 输入函数需要更多门（验收 2，核心）**：
   ```lean
   theorem four_input_needs_more : 存在一个 4 输入布尔函数，任何 ≤ 9 门的表都算不出
   ```
   做法：数「≤ 9 门、输入下标 < 自身」的表的总数上界，与 4 输入布尔函数的个数 `2^16 = 65536` 比较，给出具体不等式（例如表数 ≤ 某数 < 65536）。**常数要算出来**。
3. **一个显式构造（验收 3）**：
   ```lean
   def parityDag : DagModel.Dag   -- 算三位奇偶的表
   theorem parityDag_size : gates.length = 具体数（≥ 10）
   theorem parityDag_ok : 求值 = 奇偶
   ```
   门数按实际写，别硬凑 9。
4. **数字**：`#eval`：`2^16 = 65536`、表数上界、`parityDag` 门数；证 `(9:ℕ) ≠ 10`、`(65536:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 计数上界必须是**真不等式**（算出具体数字），不许写「有限」了事
- 🔴 构造的表不许用 `konst` 把答案直接塞进去（A23 的教训）；`konst` 只许装输入位
- 🔴 结论只许写「9 门只覆盖一个局部规则」，不许写成「任何机器都要 ≥ N 门」这种没证的话

## 判据
两条命令 EXIT=0；`nine_gates_only_one_rule` + 一个真不等式 + 一个 ≥10 门的显式表

## 报告（≤ 9 行）
三条各成没成（首句）｜不等式具体数字｜`parityDag` 门数｜数字｜
commit｜行数｜EXIT｜公理表
