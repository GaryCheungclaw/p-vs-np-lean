# CARD L6t · 补 `writeState_run`（整段 m-归纳，小活）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/WriteStateRun.lean`

## 1. 只差这一步
`WriteStateFull.lean`（`1e1e42f`+`ecec337`）已证：位序 `range_bitAt`、块映射 `block_map`、往返 `writeState_align` + `writeState_align_read`。
唯一缺口：`writeState_run`（扫描 + 进块 + k 步写的整段）。

上轮提示：只剩 `run_write_aux` 的 m-归纳（左带 `(range m).map (bitAt ∘ (i+·)) |>.reverse`、`ys.drop m`）。

## 2. 任务（120–220 行）

1. `run_write_aux`：写段 m-归纳（m 已写位数）
2. `writeState_run`：总步数 = 扫描距离 + 1 + k，结论块 = `stateBlockR k n`、accept
3. `writeState_cells_eq`：cells 不变
4. 有余力：`writeState_reject`（写区不足，部分写语义）

## 3. 禁止
不引新 axiom；不用 `native_decide`；不改 `WriteStateTM2.lean` / `WriteStateFull.lean`（只 import）

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteStateRun` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
`writeState_run` 通没通、cells_eq / reject 通没通、commit、行数、EXIT、公理表。
