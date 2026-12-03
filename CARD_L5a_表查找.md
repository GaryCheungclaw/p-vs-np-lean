# CARD L5a · 表驱动模拟机 ①：转移表查找

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`d22efae`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`
- 🔴 不许跑全库 `lake build`；🔴 不许通读仓库；🔴 不改已存在文件
- 新文件：`PvsNP/TableLookup.lean`

## 1. 前情（已机检）

`PvsNP/InlineCertCompiler.lean`（452 行）：`decodeCert` 把九段一元 + `3km` 表项解出来，
表项格式已机检。`PvsNP/InlineSimInstance.lean`：`tabOK` 逐项界（`目标状态<k ∧ 目标符号<m ∧ 方向<3`）。

## 2. 任务（只做纯函数层，200–350 行）

### 2.1 表项与查找
先 grep 出 `InlineCertCompiler` 里表项的**真类型**（大概是 `ℕ × ℕ × ℕ` 或 `Fin k × Fin m × Fin 3`），
然后：
```lean
def lookup (T : List TableEntry) (st : ℕ) (sym : ℕ) : Option (ℕ × ℕ × ℕ)
```
语义：返回**第一个**与 `(st, sym)` 匹配的表项的目标。

### 2.2 规格定理（这段的核心）
- `lookup_none_iff`：`lookup T st sym = none ↔ ∀ e ∈ T, ¬ matches e st sym`
- `lookup_some_iff`：结果正确 ⟺ 表里存在匹配项，且返回的是第一项
- `lookup_det`：若 `tabOK T`（表内无重复的 `(st,sym)`），则结果唯一，与顺序无关

### 2.3 不做
- 🔴 不做机器（带、状态、移动）——下一段
- 🔴 不用 axiom 补洞

## 3. 判据
- 单文件 EXIT=0，零 error / 零 warning；零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每 10 分钟 commit；只 add 自己的新文件

## 5. 报告（≤ 20 行）
表项真类型、commit、行数、定理名、EXIT、公理表。
