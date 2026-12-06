# 两条独立路线的表：逐项对齐（主控自己跑的）

**结论：306 项全部一致（口径换算后 0 处不符）。**

## 比的是什么
| 路线 | 表 | 文件 | 口径 |
|---|---|---|---|
| Lean | `f4tab n` | `PvsNP/Width3Capacity7Tables.lean` | n 点集内距离 1/2 的**无序**对数（最大） |
| Lean | `U4tab p q` | 同上 | p 集对 q 集「Q4 距离 ≤ 1」的**有序**对数（最大） |
| Python | `I(p)` | `scratch/indep306.py`（`#eval` 导出到 `scratch/py_tables.txt`） | **有序**对数（最大） |
| Python | `C(p,q)` | 同上 | **有序**对数（最大） |

## 数字
- Lean 侧导出 **306** 条（`f4tab 0..16` 17 条 + `U4tab` 17×17 共 289 条）
- Python 侧导出 **306** 条，无缺无多（`only_lean = 0`，`only_py = 0`）
- 直接逐项比：**15 处不符** —— 全部落在 `f4tab`，且**倍数恰好是 2**：
  `f4tab 2 = 1` vs `I(2) = 2`、`f4tab 8 = 24` vs `I(8) = 48`……
- 换算（`f4tab n` 对应 `I(n)/2`，因为一边数无序、一边数有序）后：**0 处不符**
- `U4tab p q` vs `C(p,q)`：**289 项逐个相等，0 处不符**（同口径，无需换算）
- 抽查关键值：`U4tab 8 8 = 32` = `C(8,8) = 32`；`U4tab 16 15 = 75`；`U4tab 16 16 = 80`；`f4tab 16 = 80` ↔ `I(16) = 160`

## 为什么这事重要
两条路线是**各自独立**算出来的：Lean 侧对 65536 个子集穷举后用 `native_decide` 硬化成表；Python 侧同样是 65536 子集穷举，但代码、口径组织、索引方式全不同。**306 项全对上，说明表本身没算错** —— 这正是之前那次「负项当上界」（`2*f4tab p - 2e`，`p=1` 时给 −4）能藏住的地方：错不在表，在那句算术。

## 复现
```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean scratch/dump_tables.lean > scratch/lean_tables.txt
uv run --python 3.11 --with numpy python scratch/dump_py_tables.py > scratch/py_tables.txt
# 逐项比（f4tab 换算 ×2）见本文件「数字」一节
```
