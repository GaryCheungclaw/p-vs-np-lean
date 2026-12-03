# CARD L7d · V3 上的状态读写机（`readStateV3TM`，低位在前，左走读）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/ReadStateV3TM.lean`

## 1. 决定（L7a `BITORDER_DECISION.md`）
- **全局低位在前（LSB-first）**，与 `Code.code` / `stateBlock` / `TapeV3.cell` 一致
- 读法：**右走到块尾，再左走 Horner**（`ReadBlockTM:14/:422` 是样板，`ReadHeadV3TM` 也是这样绕的）
- `Q = Fin (2^k + 2)` 够用，不用加相位

## 2. 任务（250–350 行）

```lean
def readStateV3TM (k : ℕ) : TM (Fin (2^k + 3)) (Option V3Sym)
```
- 扫描到 `endCfg`，进入状态格（`cell k s`，低位在前）
- 右走到格尾 `sep`，再左走 Horner `q ← 2q + b`，每个 `sep` 清零
- 读满 k 位 ⇒ accept，状态值 = s；坏位/空白 ⇒ reject
- 带子一字不改

### 2.1 定理
1. `readStateV3_find`：扫描距离与步数
2. `readStateV3_run`：值 = s，接受，给精确总步数
3. `readStateV3_tape_eq`
4. `readStateV3_reject`（坏位 / 撞空白）
5. `readStateV3_wf`
6. `decide` 小测：**k=2, s=1**（非回文值，`s=0/3` 会骗人 —— L7a 防错约定）

### 2.2 禁止
不引新 axiom；不用 `native_decide`；状态不许塞 List；头注必须声明「本机假定低位在前」

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.ReadStateV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
状态类型、总步数、非回文小测是否通过、commit、行数、EXIT、公理表。
