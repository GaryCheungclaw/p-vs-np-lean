# CARD L7l · V3 首次串机烟测（`rewindV3TM` → `seekTableTM`）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/V3PhaseDemo.lean`

## 1. 目的
V3 上已经有六台机器，但**没有一条线验证过它们能不能用 `seqTM` 接起来**（V2 那次 `PhaseDemo` 证明可行，但那是 V2 符号）。
本卡做 V3 的第一次集成烟测：回首页 → 越过 `endSt`，证明相位交接干净。

## 2. 任务（150–250 行）

```lean
def rewindThenSeek : TM _ (Option V3Sym) := seqTM rewindV3TM seekTableTM
```
- 先逐条核对 `seqTM` 前提：`blank` 一致、第二台 `WF`、`accept ≠ reject`、`inp` 一致 —— **四条逐条写结论**
- 若不满足，报告后降级结论，不许改别人的文件

### 2.1 定理
1. `rewindThenSeek_run`：从任意位置，恰 `(d₁+2) + 1 + (d₂+2)` 步后 accept，读头停在 `endSt` 右邻
2. `rewindThenSeek_steps`：步数拆分（三段相加，别化简）
3. `rewindThenSeek_tape_eq`：整条带子一字不改
4. `decide` 小测一条

### 2.2 禁止
不引新 axiom；不用 `native_decide`；不改 `RewindV3TM.lean` / `SeekTableV3TM.lean` / `SeqTM.lean`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.V3PhaseDemo` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
`seqTM` 四条前提逐条结论（本卡重点）、步数拆分、commit、行数、EXIT、公理表。
