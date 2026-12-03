# CARD L7ar · 循环本体：m 轮逐项比对（`scanLoop`）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬时限，分段提交
- 新文件 `PvsNP/ScanLoop.lean`

## 1. 全部弹药已就位
- `ScanMatchV3.roundTM`（`5a484fc`）：一轮组合 + 三档步数 + `scanTable_round_succ`（下一轮起点/末项 reject）
- `MatchScanOpen`（`69b052f`）：三条**开世界**版 + 帧引理 `run_state_frame`
- `ScanTableV3`（`78e267b`）：游标骨架 `sinc`/`cinc`/`run_prefix`

## 2. 任务（200–300 行）
把一轮推广成 **m 轮**：
- 对项数归纳：第 i 轮结束 ⇒ 从 `(i+1, 0)` 起步
- 命中即停（不再往下扫）
- 全部不符 ⇒ reject

### 2.1 定理
1. `scanLoop_round`：`i` 轮后配置 = `(i, 0)` 在下一项首（归纳步）
2. `scanLoop_miss_all`：m 轮全不符 ⇒ reject，步数 `m * (N+1 + 2k+3)`
3. `scanLoop_hit`：第 i 轮命中 ⇒ accept，步数按三档
4. 若时间够：`decide` 小测 m=2, k=1

### 2.2 做不完就交
「归纳步」一条（i → i+1）+ 缺口。**不许 sorry。**

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；状态不许 `List`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.ScanLoop` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
归纳步成没成（首句必答）、miss_all / hit 成没成、步数公式、commit、行数、EXIT、公理表。
