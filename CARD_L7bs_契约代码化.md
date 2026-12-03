# CARD L7bs · 把契约落成代码（`LayeredSim.lean`，约 60 行）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/LayeredSim.lean`

## 依据（`CONTRACT_LAYERED_SIM.md`，239 行，必读第 4 节与「明天建议」）
契约核心：
- **微段 `Leg`**：以子机 `accept` 收尾，只配 48 步九相位
- **宏段 `Seg`**：`M.run n c = c'` 等式，配 57 / 71 步
- 接缝两种：逐字 `SameTape`、`TapeBlankEq`（**单向**，禁止反向传下游腿）
- 已选路线 **② T 段归纳（定理层分层链）**

## 任务（50–90 行，小而精）
按契约落 60 行：
1. `structure Seg`（或 `def Seg`）：机器 + 步数 + 入口/出口构型 + `run` 等式字段
2. `Seg.trans_same`：逐字接缝的传递
3. `Seg.trans_blank`：带等价接缝的传递（**注意单向性**）
4. `Seg.chain`：T 段链条（List 折叠或递归）
5. 一条小测：用 71 步那两腿验证契约能表达

### 硬要求
- **别造新机器**，只做结构
- 类型要能直接被明天的卡用（参数化在机器与构型上，不写死）

## 判据
单文件 `lake env lean` + `lake build PvsNP.LayeredSim` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`Seg` 定义长什么样（首句，贴签名）、几条传递成没成、commit、行数、EXIT、公理表。
