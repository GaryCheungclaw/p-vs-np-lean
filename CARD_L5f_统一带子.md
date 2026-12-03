# CARD L5f · 统一带子表示（去掉 `Safe` 前提）

## 0. 交接卡

- 目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`14d67ff`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`；缺 olean 用单模块 `lake build PvsNP.xxx`
- 🔴 不许跑全库；🔴 不许通读仓库；🔴 不改已存在文件；🔴 只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件：`PvsNP/SimStepExact.lean`

## 1. 为什么做这条

`SimStepCorrect.lean` 的 `simStep_encodes` 带前提 `Safe M c`：要求「左移时左带非空」「右移时右带非空」。
根因是两套带子表示不兼容：

- 真 `TM`（`TuringMachine.lean`）：拉链 `left : List Γ`（近→远）+ `head` + `right : List Γ`，**左移越界会插一格 `blank`**，右端显式保留一格 blank
- `SimStep.SimCfg`：单向右无限 `tape : List ℕ` + `head : ℕ`，越界只置 `bump`、不造格

这不是凑数的前提，是真实建模差异。本卡把它消掉。

## 2. 任务（350–500 行）

新文件里定义**与真 TM 拉链同构**的配置：
```lean
structure XCfg where
  left  : List ℕ   -- 近 → 远
  head  : ℕ
  right : List ℕ   -- 近 → 远
  st    : ℕ
```
（字段名/顺序随你，但必须让 `left`/`right` 与 `Cfg` 的 `left`/`right` 一一对应）

### 2.1 带子操作（与真 TM 逐分支对齐）
- 写：只改 `head` 符号
- 左移：`head :: left` 变成新 `right` 头，`left` 空则补 `blankCode`
- 右移：对称，`right` 空则补 `blankCode`
- 不需要 `bump`

### 2.2 主定理
```lean
theorem xstep_encodes (M : TM Q Γ) (c : Cfg Q Γ) :
    xstep (encTM M) (encCfgX c) = some (encCfgX (M.step c))
```
**不带任何 Safe 前提**。停机侧：`M.halted c → xstep = none`。

### 2.3 多步
`xrun_encodes`：`xrun t (encCfgX c) = some (encCfgX (M.run t c))`，同样无前提。

### 2.4 可选（时间够才做）
`SimStep.SimCfg` 与 `XCfg` 在「带子非空且 head 不在边界」时的等价转换引理，说明旧的 `Safe` 只是这个同构的边缘情形。

### 2.5 不做
- 🔴 不改 `SimStep.lean` / `SimStepCorrect.lean`（保留旧证，新文件独立）
- 🔴 不引新 axiom；不用 `native_decide`

## 3. 判据
- 单文件 `lake env lean` + `lake build PvsNP.SimStepExact` 均 EXIT=0，零 error / 零 warning
- 零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每 10 分钟 commit（只 add 自己的文件）

## 5. 报告（≤ 25 行）
`XCfg` 形状、`xstep` 的越界语义、commit、行数、定理名（确认无 `Safe` 前提）、EXIT、公理表。
