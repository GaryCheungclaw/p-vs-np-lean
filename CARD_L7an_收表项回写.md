# CARD L7an · 收 `writeEntryV3_run`（三步顺序，已给最短路径）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬时限，分段提交
- 新文件 `PvsNP/WriteEntryFull.lean`

## 1. 现成（`3cfe3b7`）
- ✅ `writeTM_sep_run`：写段整段定理，`k+1` 步，带面 = 前段 ++ `cell k v` ++ 后段
- ✅ `take_succ_last'`（Lean 4.35 没现成的，它接到 `List.take_concat_get`）
- ✅ `step_ws_left` / `step_ws_stay` / `run_bits` / `blkΓ` 一组

## 2. 上一轮给的最短路径（照着走，别自己发明）
> 先证 `take_succ_cons` 拆分 → `injection` 消 `a'`，
> 再用 `skip_cells` 两支证 `hfirst`，
> 最后照 `seqTM_run` 的 `run_inl/step_handoff/run_inr` 三连拼；
> `fieldTape` 三段拆分形态已试出（`hsplit` 用 `conv_lhs` + `map_append`）。

三处瓶颈原文：
1. `hfirst`（`t ≤ N` 时 tick 状态恰 `sqSt N t`）要对每个前缀实例化 `skip_cells`，`t = N` 与 `t < N` 分支
2. `fs[j]` 的证明使 `rw [hfs]` motive 非法，须走 `conv` 或 `take_succ_cons` + `injection`
3. `cfgAt` 结构等式 `congr 1` 后剩 `a' = a`，要先消再拼 take/drop

## 3. 任务（200–300 行）
按顺序做，每步一 commit：
1. `take_succ_cons` 拆分 + `injection`
2. `hfirst`（两支）
3. `writeEntryV3_run`：`(N+1)+1+(k+1)` 步，`fieldTape_setAt` 三段式
4. `decide` 小测：k=2/j=2/v=1，13 步

## 4. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改任何已有文件

## 5. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteEntryFull` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 6. 报告（≤ 12 行）
三步各成没成、`writeEntryV3_run` 成没成、commit、行数、EXIT、公理表。
