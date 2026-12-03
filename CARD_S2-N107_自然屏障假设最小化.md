# CARD S2-N107 · 自然证明屏障：把假设压到最小（并证严格更弱）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`9654a79`（`lake` 在 `~/.elan/bin/lake`）

必读（只读，不改）：
- `PvsNP/NaturalFinal.lean`：`NaturalAgainstPPoly`、`natural_barrier_dag_of_natural`、`natural_barrier_dag_closed`、`natural_barrier_dag_closed_at`
- `PvsNP/BarrierFinal.lean`：`natural_barrier_secure_dag_layer_weak`、`no_natural_property_dag_closed_final`
- `PvsNP/BarrierInf.lean`：`LargeInf`
- `PvsNP/BarrierBoth.lean`：`LargeInfUseful`（注意它开头自己声明「这是合并成更强前提，不是同时拿下」）
- `PvsNP/NaturalNoPatch.lean`、`NaturalDensity.lean`、`NaturalHeart.lean`
- `AUDIT2_自然性质三件套.md`、`AUDIT8_今晚四个文件.md`（已知的装饰前提清单）

## 1. 任务

新建 `PvsNP/NaturalMinimal.lean`（300–450 行），只做一件事：
**把 `natural_barrier_dag_closed` 这条主屏障定理的假设压到最小，并证明新假设严格更弱。**

具体要求：

1. 把现有主定理的假设逐条列出来（`NaturalAgainstPPoly C` 里其实打包了好几样：constructive / large / useful）
2. 拆开：`NaturalAgainstPPoly` 的**逐字定义**是什么，它内部哪几项被真正消费、哪几项没被消费
3. 给出一条**新的屏障定理**，假设只用真正被消费的那几项（其余不要求），结论不变或更强
4. **严格更弱**：给出一个具体的 `C`，使新假设成立而旧假设不成立（机检，不是口头说）

## 2. 关键判据

- 「严格更弱」必须有**机检反例**，否则不算
- 如果发现拆完之后不比原来弱（即原来那几项其实都是必要的），**照实说**，并给出「为什么必要」的机检理由（例如：去掉后结论变假的反例）
- 不要重复 `BarrierInf` / `BarrierBoth` 已经做过的事：`LargeInf`（去掉「每层都大」）和 `LargeInfUseful`（合并两个 ∃）已经在库里了，你要做的是**它们没覆盖的那部分**

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/NaturalMinimal.lean`；不改任何已存在文件
- 300–450 行；单独一次 commit
- 验证只跑 `~/.elan/bin/lake env lean PvsNP/NaturalMinimal.lean`
- 不许 `lake build` / 全库 / `gate.sh`；缺 olean 只准 `-o` 一次一行
- 单次 lean 超 3 分钟就拆小引理

## 4. 形状别信我（今天第 9 次）

我已连错八次（`∀ S`、`∃ k ≤ 6`、`≤ +2`、`∀ w`、缺单射、`rewindM` 零参数、`hleft` 能去掉、`layoutFixed` 含 reverse）。
开工前 `/tmp` 用 `example` 试真假、试空前提、试是否只证到界。逐条回答。

## 5. 汇报格式

1. commit + 行数
2. 旧假设的逐字定义 + 拆解表（哪几项被消费）
3. 新屏障定理完整签名
4. 「严格更弱」的机检反例（具体 `C` + 定理名）
5. lean 退出码 + 三条自检 + 卡点
