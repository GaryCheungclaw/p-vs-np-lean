# CARD A56 — 把「k 圈门槛」接到 Savitch 收口定理上（①-b 的条件版）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/SavitchLapCapstone.lean`（**唯一可写文件**）

## 背景（A54/A55 刚落地，直接引用，不要重算）
- **A54**（`PvsNP/SavitchPopAlignShift.lean`，`52fd050`）：整圈 `back→popTst→popRd→popMv→back` 4 真步；累计 `extraCells k = k`；`bandBudget n = W n·(3·W n+1)`，`n=4` 预算在 `k=52` 破。
- **A55**（`PvsNP/SavitchLapBound.lean`，`98f206f`）：`LapBoundOK n k s`（= `k + s ≤ bandBudget n`，核过）；紧的：`LapBoundOK 4 51 0` 成立、`¬ LapBoundOK 4 52 0`；`n=8` 是 `79` / `80`；反例 `gap_one_n4 : residueTape 52 0 = bandBudget 4 + 1`；已有一条 `run_k_laps_band_ok`。
- `OPEN_GAPS.md` ①-b 现状：三条出边 + `back→popTst` 都已闭合，**只差**「k 圈端到端 + 空间账」的装配。

## 要做（只做装配，不发明新引理）
1. `k_laps_capstone`（**核心**）：在 `LapBoundOK n k s` 下，把「机器跑 `k` 圈」的三件事一次说清：
   - 块读数 = `some (k+1)`（引 L15 线 / `one_lap_w` 的现成结论，能用几条拼几条）
   - 带宽 ≤ `bandBudget n`（引 `run_k_laps_band_ok`）
   - 步数 = `k · (单圈步数)`（给出**具体常数**，引 A54 的 4 真步 + 各相位原有步数；算不出来就给上下界并写清）
2. `capstone_conditional`：把上面包成一条「给定预算、给定圈数上限 ⇒ Savitch 栈机器能跑完」的定理，并**明确写出条件**（`LapBoundOK` + 输入长度界）。
3. **必须给一张数表**（`#eval` 或定理形式都行）：`n=4` 时 `k = 51` 能跑、`k = 52` 不满足条件；`n=8` 时 `79` 能、`80` 不能。数字要与 A55 逐字对上。
4. **诚实边界**：
   - 如果块读数那条拼不上（`Q18` vs `Fin 76` 类型对不齐之类），就只交「带宽 + 步数」两件，并写清块读数缺什么；
   - 不许把「条件成立时能跑」写成「无条件能跑」。
5. 给论文用一句判词：「任意 `k` 圈」在 `LapBoundOK` 之外不成立，撞界点 `n=4` 是 `k=52`、`n=8` 是 `k=80`。

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- **只写 `PvsNP/SavitchLapCapstone.lean`**；不改 `SavitchLapBound.lean` / `SavitchPopAlignShift.lean` / `SavitchK14.lean` / `CapstoneW5.lean`
- 不要 `ls` 仓库；只读卡片 + `SavitchLapBound.lean` 与 `SavitchPopAlignShift.lean` 的 `grep -n "^theorem\|^def"`
- 只 `git add PvsNP/SavitchLapCapstone.lean`，严禁 `git add -A`
- ❌ 不许 `lake env lean x.lean | head` 后报 EXIT=0：输出重定向，看 `grep -c "error:"` == 0
- 零 sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
- commit message：`A56 k圈收口: LapBoundOK下 块读数/带宽/步数三件(成几件写几件); n4 51!=52, n8 79!=80; 零sorry零axiom error:0`

## 报告（≤10 行）
三件各成没成｜步数常数是多少怎么算的｜条件写成了什么（逐字抄）｜两个实例数字对上了没｜拼不上的那件缺什么｜commit｜行数｜`error:` 计数｜公理表
