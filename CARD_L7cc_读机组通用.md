# CARD L7cc · 通用 k 第四刀：读机组（审计「易」档第 4 项）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/ReadGroupGeneral.lean`

## 依据
`AUDIT_K_GENERAL.md`：「读机组（5 条）」属**易**档。
已完工三刀：SpaceLedger ✅（`42cdb16`）、原语组 ✅ 4/4（`a834012`）、扫描组 ✅ 6/6（`c21a59e`）。

## 任务（150–250 行）
读机组五条：`Read3Fixed`（`read3Fixed_full`、`_qa`、`_q`）、`Read3Run`（`read3_q`）、`ReadFieldFull` / `ReadBlkOut`。
1. 逐条 audit，标「已通用」或「钉住」
2. 已通用的：给统一闭式 —— 读三字段 `7k+10`（已知）、读块 `k+1`、跳段 `N+1`，**确认这些是不是已经 `∀ k`**
3. 钉住的：只做难度最低那条
4. `read_all_general`：从入口到三值到位，步数 `k` 自由

### 硬要求
- 先 audit
- **特别注意**：`read3Fixed_full` 是 815 行那一坨，别通读；只 grep 签名 + 文件头
- 若发现某条要重证且很大，**列缺口就走**，别硬啃

## 判据
单文件 `lake env lean` + `lake build PvsNP.ReadGroupGeneral` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
5 条里几条已通用（首句）、重证了哪条、闭式、commit、行数、EXIT、公理表。
