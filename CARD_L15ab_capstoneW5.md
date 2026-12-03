# CARD L15ab — 收口定理升到 5 位块：k ≤ 31

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/CapstoneW5.lean`（唯一可写文件）

## 背景
- L15p 的 `savitch_capstone` 是 **4 位块**版本，只能到 `k ≤ 13`（L15r 推到 14）
- L15y（`Round15Stuck.lean`）已证：4 位块的天花板是 **15**（第 15 圈写回丢位），而 **5 位块能跑到 31 圈**，`w5_top_read`：417 步读出 `some 31`
- 也就是说：如果想要「圈数多」，就该换 **5 位块**，但目前没有人把收口定理在 5 位块上重做一遍

## 要做
1. `capstone_w5`：5 位块版本的三条结论——跑完 `k` 圈后 `state = 127`、块 = `some k`、步数 = `417 + 前缀 + 32k`（具体公式以实际实测为准，写清每个常数怎么来的；不许照抄 4 位版的 305）
2. `no_overflow_w5`：`k ≤ 31 → 块不绕回`
3. `steps_poly_w5`：`totalW5 k ≤ C·k²`，**给出具体常数 C**（必须是从实际步数算出来的，不许留 `∃ C`）
4. `w5_beats_w4`：`31 > 15`，并写清这条对论文的意义（同一步数多项式下，5 位块支持的圈数是 4 位的两倍多）
5. `#eval` 对照：`k = 1, 2, 5, 15, 16, 30, 31` 七个点逐项与递归值比对，全 `true`；并证一个具体不等（如 `31 ≠ 30`）
6. 若 5 位块机器根本不存在（库里只有 4 位的 `realTM24`），**必须先说清楚**：是新建一台 `realW5` 还是复用参数化机器——不许假装已有

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/CapstoneW5.lean`；不改 `SavitchCapstone` / `SavitchK14` / `Round15Stuck`
- 只 `git add PvsNP/CapstoneW5.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.CapstoneW5`
- 零 sorry / admit / 新 axiom
- 步数常数必须实测得出，不许编；算不出来就报「哪一段步数没有公式」
- 编译过立刻 commit，message：`L15ab 5位块收口: k≤31+步数常数+压过4位; 数字31≠15; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..5 各成了没有｜5 位机器是新建还是复用｜步数常数多少（怎么来的）｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
