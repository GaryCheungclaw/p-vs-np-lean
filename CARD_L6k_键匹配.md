# CARD L6k · 表项键匹配机 `matchKeyTM`（有限控制，只比 q 与 a）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit
- 🔴 **硬时限 15 分钟**：到点停手，提交能过的部分，报告写清卡在哪
- 新文件 `PvsNP/MatchKeyTM.lean`

## 1. 规格（`SPEC_MATCH.md` 已定）
- 表项编码（`TableV3`）：`sep` + `stateBlock k q` + `stateBlock k a` + `stateBlock k q'` + `stateBlock k a'` + `stateBlock k d`
- **关键**：`stateBlock` 低位在前，机器若要「从块末向左读」用 Horner `2q+b`（见 `ReadBlockTM`）
- 本卡只做**一个表项**的键比对：从该项的 `sep` 起，读 q 块和 a 块，与给定常量比；不扫全表、不跳项

## 2. 任务（250–350 行）

```lean
def matchKeyTM (k q a : ℕ) : TM (Fin (2^(2*k) + 2)) (Option LSym)
```
（若 `2^(2k)` 太大不好算，改用两段状态：`Fin (2^k + 2) × Fin (k+2)` 的积类型，**前提是它仍是 `Fintype`**，报告里说明选择）

- 起点：读头在 `sep` 上（或在 sep 右邻，写清）
- 相位 1：读第一个块（q），与 `q` 比；不等 → 跳到 reject（或「跳过该项」的失败信号，二选一并写清）
- 相位 2：读第二个块（a），与 `a` 比
- 全对 → accept；带子一字不改

### 2.1 定理
1. `matchKey_accept`：该项 = `[sep, stateBlock k q, stateBlock k a, …]` 且 q,a 界内 ⇒ 恰 `2k + 常数` 步后 accept
2. `matchKey_reject_q` / `matchKey_reject_a`：分别在某块不等 ⇒ reject，步数精确
3. `matchKey_tape_eq`：左右带逐字不变
4. `matchKey_wf`：`SeqTM.WF`
5. `decide` 小测：k=3, q=5, a=2 命中；q 错；a 错

### 2.2 禁止
不引新 axiom；不用 `native_decide`；**状态里不许出现 `List`/`ℕ` 无界类型**

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.MatchKeyTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
**额外**：报告贴 `#check @matchKeyTM`，状态类型必须是 `Fin _` 或有限积

## 4. 报告（≤ 18 行）
状态类型选择、两相位步数、commit 列表、行数、EXIT、公理表、卡点。
