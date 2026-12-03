# CARD L7ao · 把比对接进表遍历（`scanMatchV3`：逐项比对，命中就 accept）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬时限，分段提交
- 新文件 `PvsNP/ScanMatchV3.lean`

## 1. 两块现成
- `ScanTableV3.scanTableV3`（`78e267b`）：游标骨架，`m*(N+1)` 步扫完进 reject，`N = 5*(k+1)`；比对是孔
- `MatchScanFull.matchScan_*`（`ecfaa6f`/`60205f4`/`5f9a7ba`）：单次比对，命中 `2k+3` 步、不符 `k+2` / `2k+3`

## 2. 任务（250–350 行）
把「扫一项 → 比一次 → 不符就继续」串成一个循环。

### 2.1 最小可交付（按这个顺序）
1. **两段的组合**：`seqTM (skip to 项首) (matchScan)` 的一轮——只证「一轮」的 run 与步数
2. `scanMatch_one`：一轮不符 ⇒ 状态回到「下一项起点」、计数 +1、带面还原
3. 若时间够：`scanMatch_accept_hit`（命中那轮）

**循环本体（m 轮归纳）如果做不完，明确交出「一轮定理 + 归纳需要的形状」**，不许 sorry。

### 2.2 关键点
- 每轮结束读头在哪儿、下一轮从哪儿起 —— 写清，这是循环能接上的唯一前提
- 用 `ScanTableV3` 的 `sinc`/`cinc`/`run_prefix` 的形状

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；状态不许 `List`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.ScanMatchV3` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
一轮定理成没成（首句必答）、一轮步数、下一轮起点在哪、commit、行数、EXIT、公理表。
