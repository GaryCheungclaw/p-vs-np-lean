# NOTES_L267 · `compact8TM` 修正机 `fix8TM`：保**前 4** + 干净判停

文件：`PvsNP/InterpBCompact8Fix.lean`（**只新增**，未改任何已存在 `.lean`）
gate：`lake env lean PvsNP/InterpBCompact8Fix.lean` → **EXIT=0**，零 `sorry`/`admit`
公理：`fx_not_halted` 无；`up_run`/`scan_run`/`round8_last`/`round8_then_halt` 仅 `propext`；
`round8_last_cost` 为 `propext, Classical.choice, Quot.sound`（步数不等式）。

## 1. 选 A（不动 `scan` 核），三条理由

L260 §3 给了 A/B 两组。选 **A**：

1. **复用已机检的核心**：`scan` 相（4 格延迟线 + 界标）一字不改，`scan_go8` 的证明结构
   整段照抄成 `scan_run`（本文件）。B 要在 `scan` 里改写入语义，等于重证延迟线代数。
2. **判停天然正确**：每轮出口读头**恰好落在下一块的第一个待压格**，下一轮 `pre` 读到它；
   只有数据真跑完时 `pre` 才读到空白。**根因②（「每轮尾部 4 空白没人跳过」）不是被
   「加跳空白相位」绕过，而是根本不产生** —— 因为保前 4 之后，尾部那 4 格正是被丢弃的
   `x4..x7`，不会再被当作数据。
3. **方向自动正确**：`pre` 存 `x0`→`s0`，`up1..up3` 沿路存 `x1..x3`→`s1..s3`；`scan` 照旧
   整段左移 4（于是 `m..m+3` 暂时是 `x4..x7`），`r0..r3` 把这 4 格**覆盖回 `x0..x3`**。
   净效果 = 前缀 +4 收前 4、尾部左移 4、丢掉 `x4..x7` ⇒ **逐块保前 4**，与 `keep4of8` 同向。

## 2. 机器改动（全在新状态类型）

| 项 | `compact8TM`（L251） | `fix8TM`（本文件） |
|---|---|---|
| 状态 | 4 延迟格 | 4 延迟格 + **4 存档格 `s0..s3`** |
| 相位 | `pre,up0,up,back,scan,adv0..adv3,done` | `pre,up0,up1,up2,up3,up,back,scan,r0..r3,done` |
| `pre` | 写界标、转 `up0` | **非空白：存 `x0`→`s0`**、写界标、转 `up0`；**空白：直接 `done`（判停）** |
| `up1..up3` | — | 沿路存 `x1`→`s1`、`x2`→`s2`、`x3`→`s3` |
| `adv0..adv3` | 右移 4 格 | **`r0..r3`：把 `s0..s3` 写回界标右侧 4 格**，读头落下一块首格 |

## 3. 交付（全部机检）

| 定理 | 内容 |
|---|---|
| `fx_not_halted` | 非 `done` 相位不停机 |
| `fx_pre_go` / `fx_pre_halt` | `pre` 两分支（存 `x0`+写界标 / 读到空白即停机） |
| `fx_up0..fx_up3` | 右移 + 存档 `x1..x3` |
| `fx_up_right`/`fx_up_stop`/`fx_up_nil`/`fx_back` | 与 L251 同形 |
| `fx_scan_left`/`fx_scan_stop` | **与 L251 同形**（多带 4 存档格） |
| `fx_r0..fx_r3` | 写回 `s0..s3`、右移；`r3` 清存档并回 `pre` |
| `up_run` | `up` 相 `\|R\|+1` 步到行尾空白（存档格原样带过） |
| `scan_run` | `scan` 相 `\|A\|+2` 步闭式（与 L251 `scan_go8` 同形） |
| **`round8_last`** | **修正单轮闭式（8 格、`23` 步、保前 4）** |
| `round8_then_halt` | 单轮后再 `1` 步干净 `pre→done`（**对照 L260 `round2_halts` 的 7 步退化停机**） |
| `round8_last_cost` | `23 ≤ 4·12²` |

`round8_last` 逐字：

  `⟨pre,⊥,⊥⟩, P.reverse, x0, [x1..x7]` --23步--> `⟨pre,⊥,⊥⟩, x3::x2::x1::x0::P.reverse, ⊥, [⊥,⊥,⊥,⊥]`

对照 L260 `step8_run`：出口 `x7::x6::x5::x4::P.reverse`（**尾部 4**，且读头压在 4 空白上必停）。
⇒ 根因①（方向）在机器层面修掉，且有 `round8_then_halt` 作根因②的机检对照。

## 4. 还没做的（诚实口径）

1. **`round8`（带任意非空尾巴 `T` 的一般单轮）**：形式应与 `round8_last` 同构，出口
   `left = x3::x2::x1::x0::P.reverse`、`head = T` 的首格、`right = T.tail ++ [⊥,⊥,⊥,⊥]`，
   步数 `2·(8+|T|)+7`；证明上唯一的新活是 `up_run`/`scan_run` 在 `A = ([x5,x6,x7]++T).reverse
   ++ [x4,x3,x2,x1]` 上的两把数据层钥匙（照抄 L260 `scanHead8_append8`/`scanRight8_append8`
   的一般化写法，把尾部提出来）。
2. **`rounds_run`（`k` 轮归纳）**：`round8` 就位后按 `X = 前8格 ++ T` 做**强归纳**
   （`Nat.strong_induction_on X.length`，`|T| % 8 = 0` 由 `simp` 得），每轮吃 4 进前缀；
   步数总账 `8k(k+1)+7k + 1`。
3. **出口 = `keep4of8_expSeq` 左边**：`rounds_run` 出口左带 = `(keep4of8 X).reverse`，
   再套 L249 `keep4of8_expSeq` 即得（`X := expSeq mark pad blk ι ds`，长度恒 8 的倍数）。

**关键区别（相对 L260）**：`rounds_run` 现在是**工作量**问题，不再是**命题真假**问题 ——
`round2_halts` 那种「第二轮必停」在这台机器上**不再成立**（`round8_then_halt` 显示单轮后
读头落在下一块首格，若那里还有数据则继续压，只有真跑完才停）。

## 5. 时间账

50 分钟预算内交了：选型 + 机器 + 全相位单步语义 + `up_run`/`scan_run` + **单轮闭式（保前 4）**
+ 干净判停对照。§4 的三条按上面的配方可续（预计 1.5–2 小时 Lean）。
