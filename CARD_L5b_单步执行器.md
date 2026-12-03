# CARD L5b · 表驱动模拟机 ②：单步执行器（纯函数层）

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`23dec43`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`
- 🔴 不许跑全库 `lake build`；🔴 不许通读仓库；🔴 不改已存在文件
- 新文件：`PvsNP/SimStep.lean`

## 1. 前情（已机检）

`PvsNP/TableLookup.lean`（288 行，commit `23dec43`）：
- `TableEntry := SplitTable.Ent5`（当前状态、读符号、目标状态、目标符号、方向码）
- `lookup T st sym : Option target`，`lookup_none_iff` / `lookup_some_iff`（精确第一项）/ `lookup_det`
- 公理 ⊆ `{propext, Quot.sound}`

## 2. 任务（200–350 行，纯函数，不建 `TM`）

### 2.1 模拟配置
```lean
structure SimCfg where
  tape : List ℕ      -- 带内容（符号码）
  head : ℕ          -- 读头位置
  st   : ℕ          -- 当前状态码
```
（若库里已有等价结构，复用并说明；没有就自建在本文件。）

### 2.2 单步
```lean
def simStep (T : List TableEntry) (c : SimCfg) : Option SimCfg
```
语义：
- 取 `c.tape[c.head]`（越界按 0 补），`lookup T c.st sym`
- `none` ⇒ 返回 `none`（停机，模拟机的拒绝）
- `some (st', sym', dir)` ⇒ 写 `sym'` 到 `head`，`dir=0` 左移（`head` 为 0 时保持 0 并记录一个「撞墙」标记，别静默丢），`dir=2` 右移（不够长就补 0），`st := st'`

### 2.3 规格
- `simStep_none_iff`：`simStep = none ↔ lookup T c.st (c.tape[c.head]) = none`
- `simStep_some_tape`：单步后带上只有 `head` 那一格变了，其余逐字不变
- `simStep_det`：`NoDupKeys T` 时 `simStep` 结果与表的顺序无关
- `simRun`（n 步迭代，`Option` 短路）+ `simRun_add`：`simRun (t+s) = simRun s ∘ simRun t`（短路版）

### 2.4 不做
- 🔴 不建 `TM`、不做带编码（下一段）
- 🔴 不用 axiom 补洞

## 3. 判据
- 单文件 EXIT=0，零 error / 零 warning；零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每 10 分钟 commit；只 add 自己的新文件

## 5. 报告（≤ 20 行）
结构选择（复用还是自建）、commit、行数、定理名、EXIT、公理表。
