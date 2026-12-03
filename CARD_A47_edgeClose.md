# CARD A47 — 把剩下三条单带控制边全部闭合（缺口 ①-b 收尾）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/SavitchEdgeClose.lean`（**唯一可写文件**）

## 背景（硬事实，别重新调研）
`OPEN_GAPS.md` §1 ①-b：`SavitchStackMachineOpen` 只差 **3 组**控制边没落到真 δ。
`PvsNP/SavitchRealControl.lean:25-46` 的「诚实边界」写清了为什么单带一步做不到：
1. `popRd → base`（空栈分支）：真 δ 的 `popRd` 不测空，无论栈空否都写空白转 `popMv`。要测空必须**再插 1 相**。
2. `depthInc → pushRd`：真 δ 里 `depthInc` 收在 `back`（`step_depthInc7`），设计图让它转 `pushRd`，差 **1 相**。
3. `merge* → depthDec`：同上，`mergeAll/mergeAny` 收在 `back`（`step_mergeAll7`/`step_mergeAny7`），差 **1 相**。

已闭合的对照样板（照抄手法，别发明）：
- `SavitchBackMerge.edge_back_merge`（commit `4b56c8d`）
- `SavitchBackOpenReadParent.edge_backOpen_readParent13`（commit `fefd656`）

## 要做
1. 新机器 `realTM9`（或 `TM9`，本文件内定义）：在 `realTM7`/`realTM8` 的 δ 上**插相**，只为让上面三条边各变成真一步。
   - 允许新增中间状态（例如 `popTest`、`depthIncGo`、`mergeGo`），**不许改已有文件的 δ**。
2. 三条边各一个定理，必须写成**真 δ 单步**（`step_*` 形式，跟 `SavitchBackMerge` 一样的口径）：
   - `edge_popRd_base`（空栈时 `popRd` 一步到 `base`）
   - `edge_depthInc_pushRd`
   - `edge_mergeAll_depthDec` 和 `edge_mergeAny_depthDec`
3. **不退化**：`realTM9` 与 `realTM8` 在**非新增相位**上的 δ 逐字相同（证一条 `agree_off_new` 之类的定理），并说明新增相各自只多走 **1 步**。
4. 步数账：给出「插相后一圈多几步」的**具体数字**（对 `w = 4, k = 5` 和 `w = 5, k = 13` 各 `#eval` 一次）。
5. `#eval`：三条边各跑一次，打印 `真/假`，必须全 `true`。

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- **只写 `PvsNP/SavitchEdgeClose.lean`**；绝不改 `SavitchRealControl.lean` / `SavitchControl.lean` / `SavitchStackTM.lean`
- 不要 `ls` 仓库；只读卡片 + `SavitchRealControl.lean`（前 60 行 + 需要的定理签名）/ `SavitchBackMerge.lean` / `SavitchBackOpenReadParent.lean`
- 只 `git add PvsNP/SavitchEdgeClose.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.SavitchEdgeClose`
- 零 sorry / admit / 新 axiom（公理 ⊆ `[propext, Classical.choice, Quot.sound]`）
- 编译过立刻 commit，message：`A47 三条控制边闭合: popRd->base/depthInc->pushRd/merge*->depthDec 真δ一步+插相代价N步; 数字<带≠>; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤10 行）
三条边各成没成（真 δ 单步 / 还是又只能到相位粒度）｜`agree_off_new` 有没有｜插相代价数字（带 ≠）｜没成的边断在哪一句话｜commit｜行数｜EXIT｜公理表
