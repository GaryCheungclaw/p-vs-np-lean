# CARD L7bg · 57 步落 accept（补 `Sum.inl accP` 端到端）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限｜新文件 `PvsNP/StepAccept.lean`

## 现状与缺口（`a6867f8` 原文）
- ✅ `stepV2_shift_right_run`：57 步，落 `(phShift, go)`，头右移一格
- ❌ 缺口：`Sum.inl accP` 端到端落点仍未建（`pdelta` 语义所限）

## 任务（120–200 行）
让 57 步之后**真落到一个可判定的接受态**。

### 两条路，选一条并说明理由
**路 A：加末相位**
- `Ph` 再加一个 `phDone`，`phShift` 完成后的转移 ⇒ `phDone`
- 定义 `phaseAccept`：`state = runSt phDone x` 即接受
- 定理：`stepV2_accept_right`：57 + 1 步后 `phaseAccept`

**路 B：改判定口径**
- 定义 `IsAccepting cfg := cfg.state = runSt phShift tm.start ∧ cfg.head 在带的固定位置`
- 定理：`stepV2_accept_right`：57 步后直接 `IsAccepting`
- 理由：`pdelta` 把「接受」当相位跃迁，`Sum.inl` 本来就不该出现 —— 若如此，**明说这是更对的口径**

**先花 3 分钟读 `StepTMV2.lean` 的 `pdelta` 与 `accept` 定义，再选路。**

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepAccept` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
选哪条路 + 为什么（首句）、定理成没成、步数、commit、行数、EXIT、公理表。
