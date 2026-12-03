# CARD L7bv · 接线：`base rew5`（或挪头完成）→ `phAcc`/`phBad`

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/StepV2DecideWire.lean`

## 现状（`c119779`，248 行，全绿）
- ✅ `run_eq_of_ok`（**任意 n**，base 相位上两机运行逐字相同）、`run57_eq`、`run57_start`
- ✅ `pdeltaD_eq_of_ok`（base 上 `rfl`）
- ✅ `pdeltaD_reaches_halt` / `_bad`、`haltAccCfg_stepD`（停机真自环）
- ⬜ **缺口**：`nextD` 把 `base rew5` 映回 `base rew5`（自环），终结相位**还没有入口**
- ⬜ 本段只做「新表 + 不变性 + 停机」，接线留后续

## 任务（100–180 行）
把入口接上：
1. 想清楚：**什么时候算「这一步模拟完了」** —— 子机 `accept`（`pdelta` 的语义）还是出口构型（`IsAccepting`）？
2. 按选定口径改 `nextD`（新文件里定义 `nextW`，不改 `nextD`）
3. `phase_run_wire`：跑到终点后**一步**落 `Sum.inl accP`
4. `stepV2Decide_full`：从 init 到 halt，步数 = 57 + 1（或按实际）

### 硬要求
- **先回答第 1 条并写进文件头**，再动手
- 若「子机 accept」在这套相位机里根本不会触发（今天 `StepV2Dirs` 证过 `Sum.inl` 只能由 reject 支写出），那就说明：**接线口径必须换成出口构型**。明说。
- 做不完交第 1、2 条 + 缺口

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2DecideWire` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
第 1 条选了什么口径（首句 + 理由）、接线成没成、总步数、commit、行数、EXIT、公理表。
