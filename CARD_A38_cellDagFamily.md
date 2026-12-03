# CARD A38 · 把 9 门子图从 `demo` 提升到「一位符号机器族」

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/CellDagFamily.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/CellDagFamily.lean`｜**25 分钟**

## 背景（A37 点出的真缺口）
- A37：两条路线对上了，但**只在 `demo` 上**——因为 A24 的 `cellDag` 把 `demo` 写死了（签名不带 `M, c`）。
- 后果：`row_general`、`layer_inv`、`fullDag` 全都只对 `demo` 成立。论文里不能写「对某个演示机成立」。
- **诚实的边界**：任意 `M` 需要符号编码成 `log2|Γ|` 位、状态编码成多位，9 门就不够了。所以这张卡**只提升到「一位符号 + 一个停机位」的机器族**，这是能证的最大范围，超出的部分如实写明做不到。

## 只读这几个
- `PvsNP/CellDag.lean`（`cellDag` / `cellDag_value` / 9 门门型序列）
- `PvsNP/TuringMachine.lean`（`TM` 结构）
- `PvsNP/SpaceTime.lean`（`cellAt`）

## 任务（110–160 行）

1. **定义机器族（验收 1）**：
   ```lean
   structure BitTM where
     δ : Bool → Bool → Bool → Bool   -- (cell, atHead, halted) → 下一格值
     -- 只保留「一位符号、停机位、头是否在此」这三个输入
   ```
   写清它和 `demo` 的关系：`demo` 落在这个族里（给出一个 `BitTM` 实例 + 证明与 `demo` 一致）。
2. **参数化子图（验收 2，核心）**：
   ```lean
   def cellDagGen (B : BitTM) (t : ℕ) (p : ℤ) : DagModel.Dag
   theorem cellDagGen_size : gates.length = 9
   theorem cellDagGen_value (B) (t p) : 求值 = B.δ (cellAt t p) (headAt t = p) (halted)
   ```
   **门型序列必须还是那 9 种**，不许为了通用性换表。
3. **对 `demo` 的特化（验收 3）**：
   ```lean
   theorem cellDag_is_gen : cellDag = cellDagGen demoBitTM
   ```
   把 A24 的结论作为特例收回，说明没有推翻旧结果。
4. **数字**：`#eval`：`cellDagGen_size = 9`、`demo` 特化后的值；证 `(9:ℕ) ≠ 10`、`(9:ℕ) ≠ 12`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 注释里必须写明：**这是「一位符号」族，任意 `Γ`/`Q` 需要更多位、9 门不成立**；不许暗示已覆盖一般 TM
- 🔴 特化那一步证不出来就报「`demo` 的 δ 和 BitTM 接口差在哪」，不许删掉 `demo` 一致性只留参数化

## 判据
两条命令 EXIT=0；`cellDagGen` 9 门 + `cellDagGen_value` + `cellDag_is_gen`

## 报告（≤ 9 行）
族提升了没有（首句）｜族定义｜9 门还在不在｜`demo` 特化成没成｜边界怎么写的｜数字｜
commit｜行数｜EXIT｜公理表
