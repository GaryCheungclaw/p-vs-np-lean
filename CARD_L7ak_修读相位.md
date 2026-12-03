# CARD L7ak · 修 `read3TM` 的读相位（加位数计数，让段 2/3 可达）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`Read3Fields.lean` / `Read3Run.lean` 只 import）｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬时限，分段提交
- 新文件 `PvsNP/Read3Fixed.lean`

## 1. 上一轮的硬发现（`08615a8`，必读）
> `Read3Fields.r3δ` 里 `phMove1/phReadA/phMove2/phReadD/phDone` 只在**条件**中出现，
> **没有任何转移写入它们**（读相位无位计数器；读完块落回上一格的 `sep` 与起始 `sep` 不可区分，
> 会继续读上一格的位）。所以 `read3_qa/full` 无法以 `startQ` 为起点连成一条 run。

⇒ 这是**设计缺口**，不是证明难度。修法已给：读相位加「已读位数」。

## 2. 任务（250–350 行）

在**新文件**里重定义一台 `read3FixedTM`（不要动原文件）：
- 读相位带 `cnt`（复用 `c` 槽或新槽，`cnt ≤ k`）
- 读满 `k` 位、遇 `sep` ⇒ 转 `phMove1`（而不是继续读）
- 三段：`phReadQ → phMove1 → phReadA → phMove2 → phReadD → phDone`

### 2.1 定理（每段一 commit）
1. `read3Fixed_q`：段 1，恰 `k+1` 步
2. `read3Fixed_qa`：段 1+2
3. `read3Fixed_full`：三段全通，末态 `(q',a',d)`，头停 a' 格 `sep`
4. `decide` 小测：k=2，q'=1、a'=2、d=1（都取非回文）

### 2.2 硬要求
- **必须证明相位真被写入**（给出写 `phMove1` 的那条转移，别只写在条件里）
- 做不完交前两段 + 缺口

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；状态不许 `List`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.Read3Fixed` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
段到第几（首句必答）、相位是否真被写入（贴转移名）、步数、commit、行数、EXIT、公理表。
