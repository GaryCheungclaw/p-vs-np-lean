# T26 · `OtmAccept` 的非前缀封闭实例（`PvsNP/PrefixGap.lean`）

## 结果（走「造出」那条路，已证）

| 定理 | 内容 |
|---|---|
| `walkTM` | `OTM (Fin 3) (Fin 2)`：状态 `0` 走右、`1` 接受、`2` 拒绝；读非 blank 右移，读 blank 进 `1` |
| `walkDec / jWalk` | `enumDecider jWalk = ⟨3, 2, walkTM, X*X⟩`（满射取编号，同 T24 套路） |
| `walk_run_one` | `[true]` 上 1 步，状态仍 `0`（时间界 `p.eval 1 = 1` 不够） |
| `walk_run_four` | `[true,true]` 上 4 步已到 `1`（第 3 步接受 + 驻点；`p.eval 2 = 4`） |
| `not_otmAccept_single` | `¬ OtmAccept jWalk [true]` |
| `otmAccept_double` | `OtmAccept jWalk [true,true]` |
| **`OtmAccept_not_prefix_closed`** | `∃ j s extra, OtmAccept j (s++extra) ∧ ¬ OtmAccept j s` |
| `OtmAccept_not_prefix_closed_ne` | 同上带 `s ≠ []`（正是 T25 假定的形状） |
| **`flipAccept_unsat_of_extension_gap`** | 前缀缺口 ⇒ `∀ Qb [DecidableEq Qb] (B), ¬ FlipAccept B j` |
| **`flipAccept_needs_prefix_gap`** | 在 `jWalk` 上：`∀ B, ¬ FlipAccept B jWalk` |
| `flipAccept_walk_contradiction` | 上面逐字展开（给定 `hflip` 直接 `False`） |
| `jReject_prefix_closed` | 恒假编号上（空真）前缀封闭成立——「无缺口」的对照 |

## 机理（为什么这能成）

`OtmAccept j y` ＝ `enumDecider j` 在 `p.eval |y|` 步内跑到 `accept`。
时间界**依赖证书长度**，所以「越长的证书给的时间越多」：`walkTM` 需要 `|y|+1` 步才读到 blank，
`p = X*X` 下 `|y| = 1` 只给 1 步（差一步，停在 `0`），`|y| = 2` 给 4 步（够，且接受后驻点）。
于是 `[true]` 假、`[true,true]` 真——前缀封闭在**真实编号**上被打破。

关键点：这不是改 `OtmAccept` 定义、也不是造新公理，而是抓住「时间界是长度的函数」
这一机器工程自由度；`enumDecider` 是满射，所以任何 `OracleDecider` 都有一个真编号。

## 对 `hsem` 意味着什么

`hsem` 本身**不受影响**（`hsem ⇔ EnumSem` 一分不丢）；受影响的是 T22/T24/T25 想给设备加的
**额外义务** `hflip`（`homeAt` 形状）：它在这类目标上**不可满足**，不是「被宽度守恒排除」，
而是**空规格**。所以：

* 想把 `FlipAccept` 当设备义务传下去，必须额外假设「`OtmAccept j` 在非空前缀上封闭」
  （`flipAccept_otmAccept_prefix_closed` 的逆），否则义务在 `jWalk` 这种目标上直接死掉；
* 更稳的路是换 `init` 形状（把「证书长度」从时间界里剥出来），或让设备义务只谈
  「`T x` 步内结果」而不谈 `homeAt` 形状 —— 这条路 T26 已给出明确边界。

## 审计

零 sorry/admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms` 全绿）；
未改任何已存在 `.lean`。`SyncLemma.olean` 首次用 `lake env lean -o …` 补过（未改源）。

## 剩余（如果要继续）

1. 若要把「非前缀封闭」升级为「`hsem` 层反例」：需要把 `jWalk` 的 `sliceLang jWalk q`
   具体算出来（`{x : q.eval |x| ≥ 2}` 那类），说明某台设备在某一族 `x` 上**必然**错——
   这属于设备构造（T2x 系列），不在 T26 范围。
2. `flipAccept_needs_prefix_gap` 只给「上一句的必要条件」；充分方向（前缀封闭 ⇒ 有机器）尚未证，
   目前只有两端的显式见证（恒真/恒假）。
