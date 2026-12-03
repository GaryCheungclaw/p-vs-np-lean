# CARD L7aj · 续 `read3TM` 三条 run（q'、a'、d 全读完）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`Read3Fields.lean` 只 import）｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬时限，每段一 commit
- 新文件 `PvsNP/Read3Run.lean`

## 1. 上一轮现状（`1ab6a85`，192 行）
- `read3TM` 全转移定义已落、`read3_wf`、sep/位单步引理、d 宽度与解码已证
- 状态 `Q3 k = Fin(2^k)³ × Fin 7 × Fin(2k+3)`
- 步数预算：全长 `7k+7`，末态 `(q',a',d)`，头停 `a'` 格 `sep`
- 未证：`read3_q` / `read3_qa` / `read3_full`

## 2. 任务（200–300 行）
按上一轮建议：**做状态嵌入模拟引理**，把 `readBlkOut.readBlkOut_run`（384 行已证）搬过来，别重证读相位。

### 2.1 三段（每段一 commit）
1. `read3_q`：读 q' 进第一槽
2. `read3_qa`：读 a' 进第二槽
3. `read3_full`：读 d 进第三槽，末态 `(q',a',d)`、头停 a' 格 `sep`

### 2.2 硬要求
- 状态嵌入引理要写清映射 `readBlkOut 状态 → Q3 里的某个分量`
- 做不完就交前两段 + 缺口，不许 sorry

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；状态不许 `List`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.Read3Run` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
段到第几（首句必答）、末态对不对、commit、行数、EXIT、公理表、缺口。
