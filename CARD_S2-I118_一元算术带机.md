# CARD S2-I118 · 一元算术带机（add / mul / compare）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`1b9a36e`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）
上游：`PvsNP/FiniteDeckTM.lean`（577 行，前九段铺带已绿；表段未做）
纪律：零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`；不改已存在 `.lean`；单文件 gate。

## 1. 目标

新建 `PvsNP/UnaryArithTM.lean`，交三台**有限状态单带机**（`TM (Fin k) (Fin m)`，k、m 取具体小数，状态里**不放无界计数器**，计数器放带上）：

1. `addTM`：输入 `1^a # 1^b`（`#` 为分隔标记），输出 `1^(a+b)`。
2. `mulTM`：输入 `1^a # 1^b`，输出 `1^(a*b)`。
3. `leTM`（或 `cmpTM`）：两段一元数比较，用 accept/reject（或带尾标记）给出 `a ≤ b`。

用途：下一张卡（表段）要拿 `3·k·m` 与「已读表项数」做比较；`k`、`m` 都是前面解码出来的一元数。

## 2. 硬要求

- **步数**：`mulTM` 用「重复加法」实现即可，给 `≤ C·(a+1)·(b+1)` 的二次界；`addTM` 给精确闭式或线性界；`leTM` 给线性界。
- **空间**：`mulTM` 输出 `a*b` 个 1，空间上界写 `≤ C·(a*b + a + b + 1)`；其余两台线性。
- **语义**：每台机器一条 `*_spec` 定理，逐字写「跑 ≤ 界 步后停机，且带子内容 = 期望值」；带子其余部分要么逐字不变，要么在注释里写清改了什么。
- **域**：只对良构输入（两段一元 + 分隔符）证语义；域外行为不要求，但机器必须全停机（不许卡死）。
- **状态数**：`Fin k` 固定，k 建议 ≤ 40；字母表固定（建议 4–6 个符号）。

## 3. 建议做法

- 先做 `addTM`（单次扫描 + 搬移），再做 `leTM`（并行走两段），最后 `mulTM`（外层扫 `b` 的每个 1，内层把 `a` 拷到结果段；拷完回到外层）。
- 拷贝时用「标记已读」的辅助符号，别把源段吃掉（或按需吃，写清）。
- 每台机器单独一条主定理；三条都过再提交。

## 4. 验收

- `lake env lean PvsNP/UnaryArithTM.lean` → EXIT=0，零 error / 零 warning / 零 sorryAx
- `#print axioms` 覆盖三条 `*_spec`，公理 ⊆ `{propext, Classical.choice, Quot.sound}`
- 一次 commit；不改已存在文件；不跑全库 build；不写 `SliceFinal`（不存在）

## 5. 汇报（一条消息）

1. commit + 文件 + 行数
2. 三台机器的 `k / m` 具体值 + 各自步数/空间界（闭式）
3. 三条 `*_spec` 逐字签名
4. gate：EXIT / error 数 / 公理集
5. 哪台没做完、卡在哪
