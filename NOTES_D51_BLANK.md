# D51 · 抹白宽度去参数化 + 哨兵约定

> 文件：`PvsNP/SeamBridge2.lean`（新，只 import `PvsNP.SeamBridge`，不改任何已存在 `.lean`）
> 验证：`lake env lean PvsNP/SeamBridge2.lean` → `EXIT=0`
> 公理：`blankW_spec` {propext, Quot.sound}；其余 ⊆ {propext, Classical.choice, Quot.sound}
> 零 sorry / 零 admit。

## 1. 抹白宽度 `b` 去参数化 —— 成了

`SeamBridge.bridgeThenEval_run'` 里 `b` 是自由参数，只带一条 `|T| < b`
（`T` = 抹白前那块尾巴 `hw^{a-1} ++ embList (eRest …)`）。现在写死：

* `blankW (T : List ΓH) := T.length + 1`
* `blankW_spec : T.length < blankW T`（`unfold blankW; omega`，无 list 归纳）
* `seamBridge_run'`：`seamBridge_run` 的 `b := blankW 尾巴` 具体版（一步 `blankW_spec _`）
* `bridgeThenEval_run''`：`b` 具体化，**前提只剩 `ha : 1 ≤ W - mb - 2`**

结论：D50 报的「尾巴长度 < b」那条是纯簿记，抹白宽度不需要外部计数器，`|T|+1` 就够
（多抹的格子写 `hz`，`polyEvalFull_run` 对任意 `k` 成立，抹过头无害 —— 与 D50 判词一致）。

## 2. 哨兵约定 —— 查清了：合法参数下**永不触发**

问题：`ha : 1 ≤ W - mb - 2` 在 `W = mb + 2` 时卡死（偏移 `a = 0`）。

查 E 侧（`CrossSeam`、`Whole2Shim` 链）的实际参数域：

| 位置 | 约束 |
|---|---|
| `SixWrite.sixWrite_run:108` | `hmb3 : mb + 3 ≤ W` |
| `Whole2Align:247` | 同上 |
| `Whole2Run:322` | 同上 |
| `Whole2Shim:170` / `:370`（`whole2_run_aligned`） | 同上 |

E 侧成品定理链一路上都带 `mb + 3 ≤ W`，比 `mb + 2 ≤ W`（`hmb`）强一格。于是：

* `mb + 3 ≤ W ⇒ W - mb - 2 ≥ 1`，即 `a ≥ 1`，**哨兵永不触发**；
* `W = mb + 2` 那一格**不在 E 侧域内**：那会儿块 `z^{mb+3}` 从读头（`a = 0`，无 `w^a` 前缀）
  直接开始，`seamIn` 的出口形根本不属于本桥处理的那一族（`seamIn_right` 要 `hw ::` 打头）。

**替代约定**（不硬改 E 文件）：

* `sentinel_never (hmb3 : mb + 3 ≤ W) : 1 ≤ W - mb - 2`（`omega`）
* `bridgeThenEval_run'''`：把 `ha` 换成 E 侧**自身已有**的 `hmb3 : mb + 3 ≤ W` → 前提里再无哨兵
* `bridgeThenEval_run''''`：更彻底，`W` 参数化成 `mb + 3 + t`（哨兵由构造消失，`by omega` 收）；
  这是「全无条件」版：只剩 E 侧参数化本身，无任何额外假设

## 3. 剩余 / 交接

* 机器口径的最后一环仍是「E 侧出口整趟要和本桥的 `seamIn` 入口对齐」——
  即 `whole2_run_aligned` 的出口右文 = `eExitRight`（`CrossSeam.eExit_shape` 已 `exact` 对上，`rfl` 级）。
* 本线没做的：把 `bridgeThenEval_run''''` 往前接到 `whole2` 整趟起点（= 一条 `run` 的步数加法），
  这一步是纯簿记（`TM.run_add` + 两个步数常量相加），但需要动 `whole2Steps` 口径，留待 D52。
* 抹白宽度 `blankW` 依赖尾巴长度（`List.length`），若之后要「机器自算宽度」还得再加一台计数器 ——
  但既然「多抹无害」，喂一个足够大的粗上界（尾巴长度是 `W`、`|A|`、`|R6s|` 的仿射式，
  可取 `2*W + 8 + 2*|A| + |R6s|` 一类，具体常数需按 `encCellsW`/`tSeg` 逐段算）同样成立，`hb` 只是不等式。
