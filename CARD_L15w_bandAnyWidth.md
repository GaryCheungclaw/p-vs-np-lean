# CARD L15w — 任意带长下整圈保持（真一般版）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/BandAnyWidth.lean`（唯一可写文件）

## 背景
到昨天为止的链：
- L15q `band_ok_lap_holds_param`：只 decide 到带长 **18..22**，五个点
- L15u（`PvsNP/ReadSetBound.lean`，commit `c1cb1aa`）：已证 `ReadsWithin c → BandOK c`，且 `arbitrary_width_band_ok : 任意 w 都有 BandOK (cfW w)`、带长恰为 `w`

**缺的一环**：有了任意 `w` 的 `BandOK`，还没证**任意 `w` 的整圈保持**。这张卡就是补它。

## 要做
1. `sW (w : ℕ) : Cfg Q24 Alph`：带长 `w`、前 5 格是块、后面按 `padCells` 补齐的配置（可以引用 `ReadSetBound.cfW`，也可以自己写，但要写清与它的关系）
2. `sW_band_ok`：`11 ≤ w → BandOK (sW w)`（引用已有的任意宽度 BandOK 定理，不许重证）
3. `halts_any_w`：`11 ≤ w → 跑完一圈后状态 127 且块 = some 1`（**对任意 w**，不是 decide 枚举）
4. `lap_chain_any_w`：`11 ≤ w → 跑完 k 圈后状态 127、块 = some k`，对任意 `k` 归纳（引用 `SavitchCapstone.total` 系列，不重证步数）
5. `#eval` 对照：`w = 11, 12, 20, 30, 40` 五个带长各跑一圈，逐项打印读数与递归值，要求全 `true`；并证 `(11:ℕ) ≠ 12` 之类一个具体不等
6. 若第 3/4 步确实推不动（例如保持定理写死了 5 格块结构），**必须报出被写死的定理名与它假设的带长范围**，不许改 L15q 的定理来凑

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/BandAnyWidth.lean`；不改 `BandSuffices.lean` / `ReadSetBound.lean` / `BandPrecondition.lean`
- 只 `git add PvsNP/BandAnyWidth.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.BandAnyWidth`
- 零 sorry / admit / 新 axiom
- 编译过立刻 commit，message：`L15w 任意带长保持: 11≤w→整圈+k圈+实测5带长; 数字11≠12; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..5 各成了没有｜被写死的定理名（若有）｜实测 5 个带长结果（带 ≠）｜commit｜行数｜EXIT｜公理表
