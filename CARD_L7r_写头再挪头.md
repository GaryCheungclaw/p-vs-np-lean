# CARD L7r · 「写头值 → 右挪头」二连（`stepTM` 的 d=+1 半条腿）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/WriteThenShift.lean`

## 1. 目的
`stepTM` 的 d=+1 分支 = 先写新头值，再把头右移一格。两台机器都在 V3 上，符号层一致。
本卡验证这两台能不能直接串，以及串起来以后带面是否正好是「δ 执行完」的样子。

## 2. 任务（200–300 行）

```lean
def writeThenShiftRight (k v : ℕ) := seqTM (WriteHeadV3TM.writeHeadV3TM k v) ShiftRightV3TM.shiftRightV3TM
```
- 先逐条核对 `seqTM` 四条前提（`blank` / `WF` / `accept≠reject` / `inp`），逐条写结论
- **卡点预判**：写头值机停机后读头在哪？右挪头机要求「读头在 `hd` 上」。若对不上，需要一台「回 `hd`」的小机器插中间 —— **那就先报告，别硬串**，并给出该小机的建议签名

### 2.1 定理
1. `writeThenShiftRight_run`：恰 `写段 + 1 + 挪段` 步后带面 = 「头值 v、头位右移一格」的编码
2. `writeThenShiftRight_steps`：三段相加
3. `decide` 小测：k=1 端到端

### 2.2 禁止
不引新 axiom；不用 `native_decide`；不改任何已有文件

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteThenShift` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
四条前提结论、读头位置对不对得上（必答）、是否需要补中间机、commit、行数、EXIT、公理表。
