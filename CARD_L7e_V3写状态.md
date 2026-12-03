# CARD L7e · V3 上的写状态机 `writeStateV3TM`（低位在前，等宽覆盖）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/WriteStateV3TM.lean`

## 1. 背景
- `TapeV3`：`… endCfg · cell k s · endSt`，格宽 `k+1`，**低位在前**（L7a 定案）
- `ReadStateV3TM`（另一条线在做）读它；本卡写它
- 写入必须**只覆盖 k 位，不动分隔符、不动 `endCfg`、长度不变**

## 2. 任务（200–300 行）

```lean
def writeStateV3TM (k s : ℕ) : TM (Fin (k + 4)) (Option V3Sym)
```
- 相位 1：右扫到 `endCfg`（`0` = 扫描）
- 相位 2：进入格内，逐位写 `s` 的 k 位（低位在前），`k` 步写完
- accept / reject（写区不足，部分写保留前缀）
- 头注声明「本机假定低位在前」

### 2.1 定理
1. `writeStateV3_run`：扫描距离 + k 步后该格 = `cell k s`，accept
2. `writeStateV3_cells_eq`：cells 不变
3. `writeStateV3_align`：写 s 再读回 s（若 `ReadStateV3TM` 已存在就引它；不存在就跳过并说明）
4. `writeStateV3_wf`
5. `decide` 小测：**k=2, s=1**（非回文）

### 2.2 禁止
不引新 axiom；不用 `native_decide`；状态不许塞 List

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteStateV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 12 行）
步数、往返是否通、commit、行数、EXIT、公理表。
