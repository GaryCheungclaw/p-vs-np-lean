# CARD L15ah — 一台机器吃所有位宽（路线 C）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/ParamBlockMachine.lean`（唯一可写文件）

## 背景
现在库里是两套表述：
- 4 位线：`realTM24`（硬连线）+ `SavitchK14` 收口到 `k ≤ 14`
- 5 位线：复用 `realTM18b` + `startKw 5 k`，`CapstoneW5` 收口到 `k ≤ 30`

代码层面其实是**同一台** `realTM18b`（L15ag 已用 `rfl` 钉死 `w5_reuses_same_machine`），但论文表述是「两种机器」。这张卡把表述统一：一台机器、`w` 作参数。

## 要做（范围控制，只到单圈 + 一圈链）
1. `initW (w k : ℕ) : Cfg Q Alph`：`startKw w k` 的包装（直接引用，不重写）
2. `lapW (w k : ℕ) : ℕ`：跑完一圈的步数，给闭式或上界（`lapCostW w k` 已有就引用）
3. `one_lap_w`：`0 < w → k < 2^w → 跑完一圈状态 127 ∧ 块 = some k`（引用 `CapstoneW5` 的结论，写清在哪个 `w` 范围成立）
4. `three_laps_w`：`w = 4, 5, 6` 三个实例各跑 3 圈，逐圈块 = `some 1 / 2 / 3`，`decide` 级全 `true`
5. `same_machine`：显式定理——**4 位线与 5 位线是同一台机器**（用 `rfl` 或定义相等证明），论文里据此可说「一台机器的两个实例」
6. `gap_w4`：`14`（4 位线收口上界）与 `30`（5 位线收口上界）的差 = `16`，并写清这 16 就是「块宽多一位」带来的
7. 若第 3 条在 `w = 4` 时与 `SavitchK14` 的 `k ≤ 14` 对不上（历史上前者只到 13/14，后者到 30），**必须报出两者的前提差别**，不许硬说一致

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/ParamBlockMachine.lean`；不改 `SavitchK14` / `CapstoneW5` / `MainTableW5`
- 不要 `ls` 仓库；只读卡片 + 上述三文件的定理签名
- 只 `git add PvsNP/ParamBlockMachine.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.ParamBlockMachine`
- 零 sorry / admit / 新 axiom
- 编译过立刻 commit，message：`L15ah 一位宽一台机器: one_lap_w+3圈+同一台机+14vs30差16; 数字14≠30; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..6 各成了没有｜两条线前提有没有实质差别｜「同一台机器」怎么证的｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
