# CARD L7ca · 通用 k 第三刀：扫描组（审计「易」档第 3 项）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/ScanGeneral.lean`

## 依据
`AUDIT_K_GENERAL.md`：「扫描组（6 条）」属**易**档。
审计顺序：SpaceLedgerV3 ✅（`42cdb16`）→ 原语组 ✅（`a834012`，4/4 已通用零重证）→ **扫描组** → 读机组 → WriteEntryFull → StepFinal 系谱。

## 任务（150–250 行）
扫这 6 条（`ScanTableV3` / `ScanMatchV3` / `MatchScanOpen` / `ScanLoopFull` / `ScanLoopCounted` / `ScanLoopLegs`）：
1. 逐条 audit 签名，标「已通用」或「钉 k=1」
2. 已通用的：给**统一闭式**（一轮步数、m 轮步数，显式含 k 与 m）
3. 钉住的：**只做难度最低的那一条**，其余列出缺口
4. `scan_loop_general`：m 轮全不符 ⇒ reject，步数 `m * (一轮)`，`k` 与 `m` 都自由

### 硬要求
- 先 audit，别一上来证
- 步数公式写成 `k`、`m`、`n` 的函数，别留 `N = 5(k+1)` 这种中间量（或保留但另外给展开式）
- 如果发现某条「易」档其实是假的，**明说**

## 判据
单文件 `lake env lean` + `lake build PvsNP.ScanGeneral` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
6 条里几条已通用（首句）、重证了哪条、闭式、commit、行数、EXIT、公理表。
