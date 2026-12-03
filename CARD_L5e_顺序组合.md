# CARD L5e · TM 顺序组合 `seqTM`（步数/空间界）

## 0. 交接卡

- 目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`efb2dc0`（含 `8ee58be`）
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`；缺 olean 用单模块 `lake build PvsNP.xxx`
- 🔴 不许跑全库；🔴 不许通读仓库；🔴 不改已存在文件；🔴 不许 `git commit -a`（只 `git add` 自己的文件）
- 新文件：`PvsNP/SeqTM.lean`

## 1. 前情（已机检）

- `TableLookup.lean` / `SimStep.lean` / `EnumTM.lean`（`incTM`，恰好 `2N+2` 步，空间 `≤ N+1`）
- 库里已有真 `TM Q Γ` 结构与 `run`

## 2. 任务（300–500 行）

在**你的文件里**定义顺序组合：
```lean
def seqTM (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (bridge : …) : TM (Q₁ ⊕ Q₂) Γ
```
- 语义：`M₁` 进 halt（accept）后，控制权交给 `M₂` 的起点状态；`M₁` 的 reject 直接 propagate 成 reject
- 关键：`M₂` 的 `blank` / 读写字符集必须与 `M₁` 一致，用显式前提钉住

### 2.1 主定理
```lean
theorem seqTM_run (M₁ M₂) (hwf) (c : Cfg) (t₁ t₂ : ℕ)
    (h1 : M₁.run t₁ c = some c₁) (hstatus1 : …) :
    (seqTM M₁ M₂).run (t₁ + t₂) c = some ((step into M₂) …
```
写清 `M₂` 从 `c₁` 的带子继续、但状态换成 `M₂.start`；`t₂` 步后与 `M₂.run t₂ c₁'` 一致。

### 2.2 界
- `seqTM_steps_le`：`t ≤ t₁ + t₂`
- `seqTM_cells_le`：空间 ≤ `max(cells c 的追踪, M₂ 的界)`，写成可复用的显式形式
- 组合律：`seqTM (seqTM A B) C` 与 `seqTM A (seqTM B C)` 行为一致（可选，若时间够）

### 2.3 不做
- 🔴 不建新 `TM` 语义，不引新 axiom；前提说不清就显式 `hwf` 并在报告说明

## 3. 判据
- 单文件 EXIT=0，零 error / 零 warning；零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每 10 分钟 commit（只 add 自己的文件）

## 5. 报告（≤ 25 行）
`seqTM` 签名、`hwf` 到底要求什么、commit、行数、定理名、EXIT、公理表。
