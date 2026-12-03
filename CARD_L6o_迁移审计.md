# CARD L6o · V2 → V3 迁移审计（不写 Lean，只出对照表）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- 🔴 不写 `.lean`、不跑 build、不 commit 代码
- 🔴 只用 `grep -nE '^(def|theorem|structure|inductive|abbrev)'`、`sed -n '1,40p'`、`git log --oneline -30`
- 产出：`MIGRATION_V2_V3.md`（≤ 100 行）

## 1. 背景
- `TapeV2`（`hd (n:ℕ)` 裸载荷）是**机器读不了载荷**的布局，已有人建的机器：`ShiftV2TM`、`RewindTM`、`ReadHeadTM`、`ReadStateTM`
- `TapeV3`（`d86ecc3`/`15cf2b2`）是扁平 k 位方块版，机器可逐格处理
- 两套符号不同（`V2Sym` vs `V3Sym`），机器不能直接混用

## 2. 要产出的对照表

### 2.1 逐个机器的迁移判断
表：机器 | 建在哪套符号 | 依赖 V2 的哪个特性 | 迁到 V3 需要改什么 | 工作量（小/中/大）
- `ShiftV2TM.shiftLTM/shiftRTM`
- `RewindTM.rewindTM`
- `ReadHeadTM.readHeadTM`
- `ReadStateTM.readStateTM`
- `WriteStateTM2.writeStateTM`（若已存在）
- `CmpBlkTM.cmpBlkTM`、`ReadBlockTM`、`WriteBlkTM`（这三台吃的是 `LSym`，可能不用迁 —— 判断并说明）

### 2.2 结论
- 哪些**必须重写**、哪些**只改符号映射**、哪些**不用动**
- 给出建议的重写顺序（按依赖）

### 2.3 V3 还缺什么
- `wfV3_iff_exists` 正向未证（L6l 自述）
- `hd` 之后的头格是「k 位块」还是「单格裸数」—— 从 V3 源码确认并写清
- 若 V3 的头格仍是裸数，明确标红：「V3 也没解决头符号可读性」

## 3. 判据
- 每条结论必须有源码依据（引用文件名 + 定义名）
- 不确定的写「待核」，不猜

## 4. 报告（≤ 12 行）
必须重写几台、只改映射几台、不用动几台、V3 头格是否可读（这句最重要）。
