# CARD A12 · 桥的语义半边：把 `M.δ` 编码成宽度 `w` 的局部布尔规则

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/DagSemantics.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/DagSemantics.lean`｜**25 分钟**
- 背景：A11 证完规模半边（`size = b + t·|S|`，`a = 2w-1 = 5`），
  语义半边三件套全缺：**配置编码**、**窗口局部性**、**与 `TM.step` 对齐**。本卡做前两件。

## 只读这几个
- `PvsNP/NaturalProofsBridge.lean`（`stepBlock` / `size_chainFrom` / `dag_size_of_runtime` / 差项登记）
- `TM.step` 定义所在文件（`grep -rn "def step" PvsNP/*.lean | head`）
- 有 `Dag` / `Circuit` 定义的文件（A11 用过，读同一个）

## 任务（110–160 行）

1. **配置编码（验收 1）**：定义 `enc : Cfg → List Bool`（或按库里已有编码，**别另发明**），
   并证两件：`enc` 单射、`enc` 长度 ≤ 某个关于 `n` 的界。
2. **窗口局部性（验收 2）**：证明「第 `i` 个顶点只依赖前 `w` 个顶点」这类陈述，
   给出一条真定理（哪怕只对具体 `w = 2` 的实例，也要真证）。
3. **一步对齐（验收 3）**：`theorem dag_step_agrees (c : Cfg) : evalDag (enc c) = some (enc (step c))` ——
   能证就证；证不动就退到「对 `|left| ≤ 3` 的有限配置族逐个验证」，并**明确说这是有限族**。
4. **数字**：`#eval`：`enc` 长度、某配置的顶点数；证 `(5:ℕ) ≠ 3`（窗口宽 vs 单步块宽，若真不等）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面模块；不改任何已有文件
- 编译一过立刻 commit
- 🔴 有限族验证必须标「有限族」，不许写成一般定理

## 判据
两条命令 EXIT=0；`enc` 单射 + 至少一条真定理；至少一个 `≠`

## 报告（≤ 9 行）
编码成没成（首句）｜局部性证到哪｜对齐证到哪（一般/有限族）｜数字｜
commit｜行数｜EXIT｜公理表
