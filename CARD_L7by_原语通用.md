# CARD L7by · 通用 k 第二刀：原语组四件套（审计「易」档第 2 项）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/PrimitivesGeneral.lean`

## 依据
`AUDIT_K_GENERAL.md`（`9a224c4`）：「Write* 四件套（8 条）」属**易**档 —— 签名已通用，只差拼装。
审计顺序：SpaceLedgerV3 ✅（`42cdb16`）→ **原语组** → 扫描组 → 读机组 → WriteEntryFull → StepFinal 系谱。

## 任务（150–250 行）
对四个写原语，各给一条**同类的通用 k 主定理**（合并成一条也行，但要覆盖四个）：
1. `writeHeadV3TM`（`StepBridges.writeHeadV3_run_cfg`）
2. `writeStateV3TM`（`writeStateV3_run_cfg`）
3. `writeEntryV3TM`（`WriteEntryFull.writeEntryV3_run`）
4. `WriteRewindShift.writeRewindShift_run`（三连）

每条形如：
- `theorem xxx_general (k : ℕ) …`：步数公式显式含 `k`，出口形态通用
- 若某个原语的 k=1 是被**证明内部**用掉的（不是签名），明说，并给出推广要动哪一行

### 硬要求
- **先 audit 一遍签名**：哪个已经通用就直接引用，别重证
- 真正要重证的那条，**只做那一条**
- 若发现「易」档有假（实际上难），**明说**

## 判据
单文件 `lake env lean` + `lake build PvsNP.PrimitivesGeneral` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
四个里几个已通用（首句）、重证了哪个、步数公式、commit、行数、EXIT、公理表。
