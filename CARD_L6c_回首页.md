# CARD L6c · 回首页机 `rewindTM`（V2 布局上左扫到 `start`）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit
- 新文件 `PvsNP/RewindTM.lean`（若被占用用 `RewindV2TM.lean`）

## 1. 背景
`ShiftV2TM.lean`（`da3dbbf`，已机检）的挪头机停机时读头停在互换的两格之间，回不到带首。
后续每次「挪完头」都要能回到已知位置，否则模拟一步的相位接不上。

## 2. 任务（150–250 行）

```lean
def rewindTM : TM …   -- Γ = Option V2Sym
```
- 从任意位置一路左移，遇到 `start` 停 accept（读头停在 `start` 上）
- 撞 `none`（空白）⇒ reject，带子不变
- **带子一字不改**（只动读头）

### 2.1 定理
1. `rewind_run`：左侧距离 `d` 处是 `start` ⇒ 恰 `d+2` 步后 accept（`+2` 的来历写清：见 L5i/L5l 的 δ 语义差异）
2. `rewind_tape_eq`：左右带逐字不变
3. `rewind_steps_le`：`≤ 带长 + 2`
4. `rewind_reject`：撞空白 ⇒ reject 且带子不变
5. `rewind_wf`：`SeqTM.WF`
6. `decide` 小测两条

### 2.2 禁止
不引新 axiom；不用 `native_decide`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.RewindTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
状态数、`rewind_run` 步数常数的来历、commit、行数、EXIT、公理表。
