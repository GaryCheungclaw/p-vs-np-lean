# L251 · `compact8TM`：每 8 格保前 4 的写带机（`compactTM` 的 4 格延迟线镜像）

**文件**：`PvsNP/InterpBCompact8.lean`（新；**不改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/InterpBCompact8.lean` → 零 error；零 `sorry`/`admit`；
`#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`。

## 契约（来自 L249 `97bee0a`）

`keep4of8_expSeq : keep4of8 (expSeq mark pad blk ι ds) = (encList4 blk ds).map ι`
已把「出口带形」钉死。剩下的唯一义务 = 「**某台机**把纯数据压实 `keep4of8` 走出来」。
本文件造这台机。

## 机器 `compact8TM`（10 相位、4 格延迟线）

镜像 `MvFrontCompact.compactTM`：把 3 格延迟线的「左移 3」核心改成 **4 格延迟线「左移 4」**，
并加 8 相位驱动 `adv0..adv3`（越过被保的 4 格、回到下一块界标；`adv1` 读到空白即停机）。

单轮（`pre` 相、位置 `m`，`0..m-1` = 答案前缀 `P`，`m..` = 数据 `a b c d e f g h …`）：
1. `pre` 写界标 `none`（丢 `a`）；`up0`/`up` 右移到行尾空白；`back` 回最后数据格；
2. `scan` 向左扫、每格写 `d3`（4 格延迟线最老格 = 左移 4）；遇界标写 `d3` 转 `adv0`；
3. `adv0..adv3` 右移 4（越过新答案块 `e f g h`），回 `pre`（`m+4`）；`adv1` 见空白 ⇒ `done`。

## 交付（全部机检）

| 定理 | 内容 |
|---|---|
| `cmp8_not_halted` | 非 `done` 相位不停机（`Station.safe` 喂料） |
| `cmp_pre/up0/up_right/up_stop/up_nil/back/scan_left/scan_stop/adv0/adv1_halt/adv1_go/adv2/adv3/done_fix` | 逐相位**单步语义**（14 条，全 `rfl` 级） |
| `up_run8` | `up` 相 `|R|+1` 步到行尾空白（`R.reverse ++ g::L`，右带清空） |
| `scan_go8` | **4 格延迟线**向左压实核心：`|A|+2` 步，左带 `A ++ none::W` → 剩 `W`，出口 `adv0`+空延迟线，写出 `scanHead8`/`scanRight8` |
| `final_run` | 数据只剩 4 格 ⇒ `13` 步把其 blank 掉并停机 `done`（= `accept`） |
| `core_cost8` / `round_cost8` / `final_cost` | 步数 `O(n²)` 松量（`≤ 4·(n+4)²`） |

## 诚实口径：未写的部分

**外层「L 轮串接」的归纳 `rounds_run` 未机检。** 缺的是 `step8_run`：把单轮
`pre ▸ up ▸ back ▸ scan ▸ adv` 串成一个从 `pre` 到下一个 `pre` 的闭式（8 格块、4 格延迟线），
再对 `S.length = 8k+4` 归纳到 `final_run`。技术难点是跨轮的**不变式记账**：
`up` 落地是「最后数据格」而 `adv` 出口是「数据段首格」，两者之间要过一次
`List.reverse`（`up_run8` 的 `R.reverse` 与 `back` 的 `head/tail` 抵消），且每轮尾部
新写的 4 个 `none` 要并入下一轮的「已 blank 尾」。这部分与 L241/L247 同一条诚实线
（那两轮也如实留了外层缺口，见 `NOTES_L241 §4` / `NOTES_L247 §3`）。

**已闭合的数学**：`keep4of8` 规格（L249）+ 本文件的单轮本体（4 格延迟线核心 + 驱动相位
+ 全程不停机）+ 成本量级。剩下的是纯「串接记账」工程，不是新数学。

## 步数

* 单轮核心 `≈ 2n`（`n` = 数据段长）；`L` 轮总 `≈ 64L² = O(L²)`（待 `step8_run` 定 witness）。
* `budget_absorb` 是指数松量 ⇒ `64L²` 可吸收（同 `NOTES_L249 §5`）。
