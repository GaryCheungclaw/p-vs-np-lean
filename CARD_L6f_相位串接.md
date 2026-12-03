# CARD L6f · 第一次相位串接（`seqTM` 实战：挪头 → 回首页）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit
- 新文件 `PvsNP/PhaseDemo.lean`

## 1. 背景
`SeqTM.lean`（`seqTM`、`seqTM_run`、`seqTM_steps_le`、`WF`）已经机检，但**至今没有一条线真正用它串过两台真机器**。
本卡做一次集成烟测：把 `ShiftV2TM.shiftLTM` 和 `RewindTM.rewindTM` 串起来，
证明「挪头后正好回到 `start`」，步数 = 两段之和 + 1（交接步）。

## 2. 任务（150–300 行）

```lean
def shiftThenRewind : TM (… ⊕ …) (Option V2Sym) := seqTM ShiftV2TM.shiftLTM RewindTM.rewindTM
```
- 先核对 `seqTM` 的前提：两台 `blank` / `inp` 必须一致，`WF` 只对第二台要求 —— 逐条对着 `SeqTM.lean` 检查并写进文件头
- 若 `shiftLTM` 不满足 `seqTM` 的某条前提（例如它的 accept 需要额外约定），**先报告，不要硬改别人的文件**

### 2.1 定理
1. `shiftThenRewind_run`：对 `encodeV2 c` 形态的带子，恰当步数后状态 = 第二台的 accept、带子 = 挪头后的配置、读头在 `start`
2. `shiftThenRewind_steps`：步数 = `|left|+4 + 1 + (距离+2)`（按两台的实际步数填）
3. 若前提对不上：把结论降级成「前提 X 成立时…」，并把 X 逐字写清

### 2.2 禁止
不引新 axiom；不用 `native_decide`；不改 `ShiftV2TM.lean` / `RewindTM.lean` / `SeqTM.lean`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.PhaseDemo` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 20 行）
`seqTM` 三条前提**逐条**是否满足（这是本卡重点）、步数拆分、commit、行数、EXIT、公理表、卡点。
