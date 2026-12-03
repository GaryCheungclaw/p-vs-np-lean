# CARD S2-N115 · 排雷：N101 四条名不副实 + 构建产物的洞

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`74927bf`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 任务 A：修 N101 的四条名不副实（只改注释与名字，不改证明体）

来源：N114 的缺陷清单 D8。逐条核，核完再改：

| # | 位置 | 问题 | 该怎么改 |
|---|---|---|---|
| 1 | `CarryTradeoffSharp.lean:362` `carry_tradeoff` | 是「伪权衡」：两条界不是同一量纲下的真权衡 | 注释写清它是「两条独立界的并列」，不叫权衡；若名字误导，加 `_indep` 后缀（**先 `grep` 全库引用，有下游就只改注释不改名**） |
| 2 | `:338` `C_cannot_deliver_three` | 因果写错（不是「C 不能给出三」） | 按实际结论改写注释 |
| 3 | `:55` `blockWidth` | 标签错（是 `Nat.log2 m + 1`，不是 ⌈log₂ m⌉） | 核对 `blockWidth_spec` 后把标签改正 |
| 4 | `BSteps` | 是 `def` 却被当定理讲 | 注释改成「定义，不是定理」 |

**铁律：先读代码，再读注释，再判断谁错。** 如果发现 N114 的判断本身有误（比如 `carry_tradeoff` 其实是真权衡），**照实说并把 N114 的判断推翻**，不许为了改而改。

## 2. 任务 B：补构建产物（D10）

`lake env lean` 不落盘，导致 `AlgWorldSeparation.olean`、`AlgBarrierConditional.olean` 缺失，
任何 import 它们的文件都编不过。做法：

```
lake build PvsNP.AlgWorldSeparation PvsNP.AlgBarrierConditional
```

（**只这两个模块**，不许全库 build。）补完确认 `SecondStepLedger.lean` 能直接 `lake env lean` 过。

## 3. 任务 C：D2 的影响面登记（不改定义）

`Algebrizing` 漏 `0 < nbits` 已在 `AlgWorldSeparation.lean` 补了 `AlgebrizingPos`。
本任务**不改 `AlgStatement.lean` 的定义**，只做影响面清单：

- `grep` 出所有 `Algebrizing` 的使用点（文件:行）
- 标出哪些是「`nbits = 0` 处会退化」的危险用法，哪些不受影响
- 写进 `SECOND_STEP_STATUS.md` 的缺陷表（**追加，不改别人的条目**）
- 给一行结论：**要不要动定义**（动/不动 + 理由 + 影响文件数）

## 4. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`
- 允许改：`CarryTradeoffSharp.lean`（仅注释/名字）、`SECOND_STEP_STATUS.md`（追加）
- **不许动**：`AlgStatement.lean` 的定义、`SliceGapProbe.lean`、`NaturalMinimal.lean`、`AlgWorldSeparation.lean`、`AlgBarrierConditional.lean` 的证明体
- 改完每个动过的文件都要 `lake env lean` 过
- 单独一次 commit（若动了两个文件就一次提交两个）
- 若把某个定理改名，必须 `grep` 全库确认无下游引用

## 5. 汇报格式

1. commit + 改了哪些文件
2. A 四条：逐条结论（真错 / N114 判断有误），改前改后各一句
3. B：两条 build 命令的输出（成功/失败）
4. C：`Algebrizing` 使用点数 + 危险用法数 + 「动不动定义」的结论
5. 有没有发现新雷
