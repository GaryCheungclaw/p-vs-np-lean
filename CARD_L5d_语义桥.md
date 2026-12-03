# CARD L5d · 表驱动模拟机 ③：`simStep` 对真 TM 一步的语义桥

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`344375c`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`；缺 olean 就单模块 `lake build PvsNP.<文件>`
- 🔴 不许跑全库 `lake build`；🔴 不许通读仓库；🔴 不改已存在文件
- 新文件：`PvsNP/SimStepCorrect.lean`

## 1. 前情（已机检）

- `TableLookup.lean`：`lookup`、`lookup_none_iff`、`lookup_some_iff`、`lookup_det`
- `SimStep.lean`（341 行，`d063920`）：`SimCfg{tape,head,st,bump}`、`simStep`、`simRun`、
  `simStep_some_tape`、`simStep_det`、`simRun_add`

## 2. 任务（300–500 行，纯函数 + 编码，不建 `TM`）

### 2.1 编码
先读库里真 `TM` 结构（`TM Q Γ` 的字段：`step`/`start`/`accept`/`reject`/`blank` 之类，先 grep 确认）。
然后在**你的文件里**定义：
```lean
def encTM (M : TM Q Γ) [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ] :
    List TableEntry
def encCfg (c : Cfg Q Γ) : SimCfg
def decState : ℕ → Q   -- 与 encTM 用的编号一致
```
编码要求：`encTM` 逐条列出 `(q, a, step q a)`；编号用 `Fintype.equivFin` 之类的**固定枚举**，
自己定义清楚，不要依赖 `Classical.choice` 选出来的顺序（否则 `lookup_det` 用不上）。

### 2.2 主定理（本卡核心）
```lean
theorem simStep_encodes (M : TM Q Γ) (c : Cfg Q Γ) (hwf : …) :
    simStep (encTM M) (encCfg c) = some (encCfg (M.step c))
```
以及停机侧的对照：`M.step` 无定义/进入 halt 时 `simStep = none`（按库里真语义写，别硬套）。

### 2.3 推论
`simRun_encodes`：`simRun (encTM M) t (encCfg c) = some (encCfg (M.run t c))`（t 步）。

### 2.4 不做
- 🔴 不建真 `TM`
- 🔴 不用 axiom 补洞；碰到编码前提说不清就写成显式 `hwf`，并在报告里写清楚

## 3. 判据
- 单文件 EXIT=0，零 error / 零 warning；零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每 10 分钟 commit；只 add 自己的新文件

## 5. 报告（≤ 25 行）
TM 真字段、编码方案、commit、行数、定理名、`hwf` 到底要求什么、EXIT、公理表。
