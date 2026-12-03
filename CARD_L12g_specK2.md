# CARD L12g · 规格层第二步：`reach 2` ↔ 路径 ≤ 4 步

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchSpecK2.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchSpecK2.lean`｜**25 分钟**
- 背景：L12e 已证 k=0/1。本卡推进到 k=2，把「两次对半」的语义钉死：
  `reach 2 u v ⇔ 存在长度 ≤ 4 的路径`。这是 Savitch 归约的一次真实迭代，不是例子堆。

## 只读这几个
- `PvsNP/SavitchSpecK1.lean`（`Adj` / `Path` / `reach` / `reach_zero` / `reach_one`）
- 若 `Path` 定义在 K1 里是局部 `variable {n}`，注意 `n` 参数显式化

## 任务（130–190 行）

1. **`reach` 的两步展开**（先证辅助引理）：
   ```lean
   theorem reach_two_expand (G) (u v) :
       reach G 2 u v = true ↔ ∃ w, reach G 1 u w = true ∧ reach G 1 w v = true
   ```
   （由 `List.any_eq_true` + `finRange` 完备性；若 `finRange` 引理不好找，就先证
   `(List.finRange n).any p = true ↔ ∃ x, p x = true` 这个通用引理。）
2. **主定理（验收 1）**：
   ```lean
   theorem reach_two (G : Fin n → List (Fin n)) (u v : Fin n) :
       reach G 2 u v = true ↔ ∃ k ≤ 4, Path G u v k
   ```
   左到右：两次 `reach_one` 用 `w` 拼路径（`Path` 的 `step` 两次拼接需要一条「路径拼接」引理，先证它）。
   右到左：路径长度 ≤ 4 拆成两段 ≤ 2（中点是第 2 步或第 ⌈k/2⌉ 步），再套 `reach_one`。
   **拼接引理**：
   ```lean
   theorem Path.trans {u w v} {a b} : Path G u w a → Path G w v b → Path G u v (a + b)
   ```
3. **具体例子（验收 2）**：n=4 链 0→1→2→3：`reach 1 0 2 = true`、`reach 2 0 3 = true`、
   `reach 1 0 3 = false`、`reach 2 0 0`（自环与否按图）；`#eval` 打；给 `≠`。
4. **数字**：`#eval` 四个布尔；证 `(4:ℕ) ≠ 2`、`(2:ℕ) ≠ 1`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchSpecK1`；不改任何已有文件
- 证不动就降级为「→」方向 + 注明，禁止假定理

## 判据
两条命令 EXIT=0；`reach_two` 双向（或如实降级一个方向）；`4 ≠ 2`

## 报告（≤ 9 行）
k=2 双向成没成（首句）｜拼接引理｜链图四值｜数字｜
commit｜行数｜EXIT｜公理表｜降级与否
