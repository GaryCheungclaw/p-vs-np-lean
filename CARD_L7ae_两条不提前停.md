# CARD L7ae · 补齐两条「不提前停」`readHeadV3` / `readStateV3`

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬时限，分段提交
- 新文件 `PvsNP/ReadNotHalted.lean`

## 1. 缺口原文（`1781192` L7z）
> `readHeadV3_not_halted_before` / `readStateV3_not_halted_before` 缺。
> 位置界对这两台**失效**（带子不动、读头往回走，终点 `|left|` 远小于步数）。
> 要走「相位分段 + 偏跑」：需要 `run_scan` / `run_bits_left` / `run_cellrev_one` / `run_cellrevs`
> 的 `take/drop` 偏跑版（各 ~25–30 行），再按 `i ≤ d / d+1 / 后面` 三段拼。

## 2. 任务（200–300 行）

两组，每组两步：
1. **偏跑引理**：把已有的 `run_scan` / `run_bits_left` / `run_cellrev_one` / `run_cellrevs`
   改造成「跑 j 步（j ≤ 全长）」的版本
2. **三段拼**：`i ≤ d` / `i = d+1` / `i > d+1` 三种情况，各自证明未到 accept

### 2.1 定理（按此顺序，每成一条 commit）
1. `run_scan_take`（偏跑）
2. `readHeadV3_not_halted_before`
3. `readStateV3_not_halted_before`
4. `decide` 小测：d=2 时，前 2 步不 halt、第 d+3 步 halt

### 2.2 不要做的事
- 不要重写那两台机器
- 不要用 `sorry`；做不完就交偏跑引理 + 说明还差哪一段

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改源机器文件

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.ReadNotHalted` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
两条 not_halted 成没成（首句必答）、偏跑引理写完几个、commit、行数、EXIT、公理表、缺口。
