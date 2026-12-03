# CARD S2-N104 · 代价总账：一台解释器跑 t 步，时间与空间都是多项式

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`3390184`（`lake` 在 `~/.elan/bin/lake`，PATH 里没有）

**可复用（只读）**：
- `PvsNP/InterpStepTM.lean`：`chain5 a' n width k' d`、`chain5_run_right/left`、`chain5_steps : 2L+8+1+(L+w+2)+1+w+1+(L+2)+1+4 = 4L+2w+20`、`chain5_noHalt_*`、`chain5_space_right`、`chainEntry`（入口配置）、`entryCfg_tape`
- `PvsNP/SimStepBridge.lean`：`chain5_tape_right_mirror`、`chain5_tape_left_mirror`、`revLeftCfg`
- `PvsNP/TapeLayout.lean`：`zLen`、`tapeFwd`；`PvsNP/FixedStateBlock.lean`：`layoutFixed`、`stateBlock_length`

## 1. 目标

新建 `PvsNP/InterpCost.lean`（250–400 行），把「一步的代价」升级成「跑 `t` 步的总账 + 多项式上界」。

要证：

1. **单步代价闭式**：给定 `L = cfg.left.length`、`w = width`，一步恰好 `4L + 2w + 20` 步（把上游 `chain5_steps` 用到 run 上，不要重新数）。
2. **迭代 t 步的总时间**：定义（或直接用递归）跑 `t` 步模拟的总步数，给出闭式或递推 + 归纳解。
   要求：**步数必须是精确等式或精确递推**，不许只给 `O(...)` 就完事。
3. **多项式上界**：存在一个显式的 `D : ℕ`（写死，例如 `D = 5`）使得
   `总时间 ≤ (n + 1) ^ D`，其中 `n` 是输入长度（你必须明确 `n` 的定义，并说明它和 `space`、`width` 的关系）。
   如果这个 `D` 依赖于 `|Γ|` 或 `width` 而不是常数，**照实说**，并给出正确的依赖形式。
4. **空间不涨**：整段 `t` 步跑完，`zLen` 不超过初始 `zLen + O(1)`（具体常数由你算出来并机检）。

## 2. 关键判据（自己先想清楚再写）

- `width`、`|left|`、`t` 三者谁是自变量？论文里要说的是「输入 `n` 的多项式」，所以你需要把 `|left|`、`width`、`t` 都界到 `n` 的函数上。
- **不要**假设 `t` 是常数：解释器的 `t` 是模拟的步数，可能是指数的。如果 `t` 不能界成多项式，**这个定理就必须诚实地说成「每步多项式」，而不是「总时间多项式」**。这一条必须先判断清楚，判断错了整张卡都白做。
- 先判真假：拿 `t = 2^n` 试一下，你的结论还成立吗？

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/InterpCost.lean`；不改任何已存在文件
- 250–400 行；单独一次 commit，`git add` 只加新文件
- 验证只跑 `~/.elan/bin/lake env lean PvsNP/InterpCost.lean`；**不许** `lake build`、全库、`gate.sh`
- 缺 olean 时只准 `lake env lean -o <path>.olean <file>`，一次一行
- 单次 lean 超 3 分钟就拆小引理

## 4. 形状别信我

今天第七次了：`rewindM` 零参数是假的（第 6 次），`hleft` 能去掉是假的（第 7 次）。
开工前 `/tmp` 用 `example` 试真假、试空前提、试「是不是只证到界」。汇报逐条回答。

## 5. 汇报格式

1. commit + 行数
2. 三条主定理的完整签名
3. lean 退出码
4. 单步 `4L+2w+20` 在 `L=3,w=2` 时的数字；`t` 步的总账闭式
5. `D` 到底是不是常数：是，给值；不是，给正确的依赖形式
6. 三条自检 + 卡点
