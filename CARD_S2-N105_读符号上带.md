# CARD S2-N105 · 把 `a'` 从参数变成「从带上读出来」

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`3390184`（`lake` 在 `~/.elan/bin/lake`）

**现状（这是本卡要消掉的缺口）**：
- `PvsNP/InterpStepTM.lean` 的 `chain5 (a' : Sym) …` 把「这一步要写什么符号」当成**外部参数**传进来
- 也就是说：解释器不是一个 `MachineCode → TM`，而是 `MachineCode × Sym → TM` 的一族
- 语义上没错（写什么由 `c.lookupRule` 决定），但「单台解释器」这句话就还不成立

**可复用（只读）**：
- `PvsNP/StateMoveTM.lean`：`fetchM`（从带上读出当前符号，`|left|+state+4` 步精确，整条带子逐字不动）
- `PvsNP/InterpStepTM.lean`：`chain5`、`chainEntry`
- `PvsNP/TapeLayout.lean`：`layout`、`layoutFixed`

## 1. 目标

新建 `PvsNP/ReadSymbolTM.lean`（250–400 行），做一台机器 `readSymM : TM Qrs Sym`：

**从带上读出当前被模拟机器的读头符号，把它搬到「搬运段要读的位置」**，让下游不再需要外部参数。

具体至少要证：

1. `readSymM_run`：从给定布局出发，精确 `k` 步后，带子上「写符号的输入位置」已经备好（步数给闭式）
2. `noHalt`：全程不停机
3. **带子逐字不变**（读出不是搬走）：如果你做不到「逐字不变」，就说清楚改了什么、为什么必须改
4. **接口定理**：把 `readSymM` 的出口形状与 `chain5` 的入口形状对上（可以是「喂给 `chain5` 时那个 `a'` 参数恰好等于读出的符号」的形式）

## 2. 别急着做大的

如果「读出 + 定位 + 搬到位」一次做不完，**按这个顺序拆，交到哪算哪**：

- 先只做「读出当前的 `Sym` 并存进状态里」（`fetchM` 已经有一半）
- 再做「根据读出的符号，跳到对应的搬符号子程序」（状态集设计，可能要用 `Fin c.m` 索引）
- 最后才做整台

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/ReadSymbolTM.lean`；不改任何已存在文件，尤其**不改 `chain5` 的签名**
- 250–400 行；单独一次 commit
- 验证只跑 `~/.elan/bin/lake env lean PvsNP/ReadSymbolTM.lean`
- 不许 `lake build` / 全库 / `gate.sh`；缺 olean 只准 `-o` 一次一行
- 单次 lean 超 3 分钟就拆小引理

## 4. 形状别信我（今天第 8 次）

我已经连错七次：`∀ S`、`∃ k ≤ 6`、`≤ +2`、`∀ w`、缺单射、`rewindM` 零参数、`hleft` 能去掉。
开工前 `/tmp` 用 `example` 试真假、试空前提、试是否只证到界。汇报逐条回答。

## 5. 汇报格式

1. commit + 行数
2. 主定理完整签名
3. lean 退出码
4. `k` 的闭式（并给一个具体数字实例）
5. 出口与 `chain5` 入口对接的确切形式
6. 三条自检 + 卡点
