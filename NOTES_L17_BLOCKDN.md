# L17 · 精确 `n^d + d` 块，一般 `d ≥ 2`（β 路线）

目标：把 `ExactPrinter.lean`（`7ea0247`）的缺口（一台把 `x` 变成「长度正好 `|x|^d + d`
的连续非空白块」的机器）补成**一般 `d ≥ 1`**，从而
`pspace_subset_oracleP_codeOracle2_general` **无条件**。
L15b 负责 `d = 1`（`PvsNP/ExactBlockD1.lean`，本线不读、不改、不复用其未提交代码）。

## 0. 字母表方案（先定这一件，这是全线的卡点）

**不用「每层一个标记叠在同一格」（那要 `2^d` 个符号或 `Fin d` 下标算术）。**
改用 **「乘法链」**：`n^d` = 从 1 个记号出发，做 `d` 轮「每个记号换 `n` 个记号」。
每轮只需要 *一块* 尺子（长度 `n`）和 *一个* 生长块，**层与层在时间上串行，空间上不叠**。

`Γ₅ = Fin 5`（与 `chain_emit_bits` / `codeEmitOTM` 同字母表，复合免费）：

| 符号 | 名字 | 用途 |
|---|---|---|
| `c0 = 0` | blank | 空白 / 区域分隔 / A 格消费后抹成空白 |
| `c1 = 1` | mark | T（尺子）、A（待乘块）、B（新块）的**记号** |
| `cX = 2` | X | T 的「本轮已用过」标记（左前缀） |
| `cH = 3` | wall | **A/B 之间的固定隔墙**（setup 写一格，永不移动） |
| `cC = 4` | anchor | **左端锚**（setup 写一格，`cnt` 紧贴其右，用于「走回最左」） |

带形（从左到右）：

```
[无限空白] anchor cnt_1..cnt_d  ␣  T(=1^n)  ␣  A  wall  B  [无限空白]
```

- `anchor`（cC）一格：**唯一**，`walk left until cC` 只有一个终点，不用「双空白」判别。
- `cnt = 1^d`：轮数计数器，**从右往左**消费成 `X`（`1^{d-j} X^j`），一轮一格。
- `T = 1^n`：尺子，来自 `x` 的格子（setup 把 `x` 的格子统一改写成 `c1`；位已经
  由 `chain_emit_bits` 发进缓冲了，`x` 的位信息不再需要）。
- `A`：当前被乘的块。**从左往右**逐格消费，消费即**抹成空白**（A 的剩余部分永远是
  一串 `1`，右边界是 `wall`）。
- `B`：本轮产物，写在 `wall` 右边第一个空白起，向右生长。

### 区域如何判读（全部是局部规则，无计数、无下标算术）

| 要找的东西 | 规则 |
|---|---|
| `anchor` | `walk left until cC` |
| `cnt_0` | `anchor` 右邻 |
| `T` 的头 | `T` = `anchor` 右数第二块：`cnt` 与 `T` 之间**恰一个空白** |
| `T` 的尾 | 从 `T` 头 `walk right until blank` |
| `A` 下一个未消费格 | 从 `T` 尾 `walk right over blanks`，遇 `1` 即 A 格，遇 `wall` 即 A 耗尽 |
| `B` 的写前沿 | `walk right until cH (wall)`，右移一格，再 `walk right over 1s until blank`，写 `c1` |
| `B` 的首格 | 同上，但不写 |
| 轮结束 | `A` 耗尽（`findA` 撞到 `wall`） |

`d` 只进**状态空间**，不进带子：状态 = `Fin (3d + C)`，
`[0,d)` = 「向左走 d 步」链，`[d,2d)` = 「写 d 个 `1`」链，`[2d,2d+C)` = 固定相位，
`[2d+C,3d+C)` = 「发 d 个 `true`」链。**所有固定相位都在 `d` 之后**，`δ` 只需
`if q.val < d then … else if q.val < d + d then … else if q.val < 2d + C then（查表）else（发 d 位）`，
证明里全靠 `omega`。

## 1. 机器分相（`emitPowTM d`）

1. **setup**：`sInit → sConv` 把 `x` 的格子全部改写成 `c1`（顺带把头带到 `x` 左端）；
   链 1 向左走 `d` 步；链 2 写 `d` 个 `c1`（= `cnt`）；`sWall` 走到 `T` 尾、右邻写 A 的
   唯一初始记号 `c1`、再右邻写 `wall`（cH）。带形到位。
2. **`d` 轮 grow**（`sRound …`）：每轮
   - `sRound`：回 `anchor`，看 `cnt_0`：`1` → 消费一格（走右数最后一个 `1` 写 `X`），
     进本轮；`X` → 轮数用完，转 emit。
   - `findA`：找 A 下一格；撞 `wall` → 本轮结束，回 `sRound`。
   - `procA`：把 A 格**抹成空白**；
   - **T 循环**（`sTLoop`）：`T` 头 `walk right over Xs` 到第一个 `1`；写 `X`；
     到 `B` 前沿写一个 `c1`；回 `anchor` 再回 `T` 头，重复；`T` 耗尽 → `sUnmark`
     把 `T` 的 `X` 全部改回 `c1`（尺子复原），回 `findA`。
   - 关键计数：**A 的每一格恰好产出 `n` 个 `B` 记号**（T 有 `n` 格，每格一次）。
3. **emit**：轮数用完时 `B` 的长度 = `n^d`。`emit` 相位：走到 `wall` 右邻，对每个 `c1`
   **发一个 `true`**（`wr = some true`），撞空白止 → 正好 `n^d` 个 `true`。
4. **收尾**：链 3 发 `d` 个 `true`（预算里的 `+ d`），再发一个 `false`
   （`unary` 的分隔符），进 `ask`。

于是 `emitPowTM d` 的缓冲增量 = `1^{n^d} ++ 1^d ++ [false]`，接上
`chain_emit_bits`（前缀 `1^n ++ [false] ++ x`）与 `codeEmitOTM (codeTail s)` 就是
`codeQuery s x (n^d + d)` 逐字。

## 2. 正确性骨架（要证什么）

| # | 引理 | 内容 | 估行 |
|---|---|---|---|
| W | 五条走路引理 | `walk left until cC` / `walk right until blank` / `… over blanks until non-blank` / `… over 1s until blank` / `… over Xs until non-X`，各对表列归纳 | 5×15 |
| C1 | 链 1/2 | 左走 `d` 步、写 `d` 个记号（对 `d` 归纳） | 40 |
| G1 | **T 循环** | `T = X^j 1^{n-j}` 起跑，每轮消耗一个 `1` 并写一个 `c1` 到 `B` 前沿，`n-j` 轮后 `T` 复原、`B` 长 `n-j` | 90 |
| G2 | **一轮** | `A` 有 `a` 格 ⇒ 一轮把 A 抹空、`B += n·a`、`cnt` 少一格、带形回到「`cnt` 右移一格」的标准形 | 80 |
| G3 | **d 轮** | 对 `d` 归纳：`d` 轮后 `B = n^d` | 60 |
| E | emit | `B = 1^{m}` ⇒ emit 相位发 `m` 个 `true` | 40 |
| P | 包装 | `oseq` 串四段 + 空串守卫 + `Fintype.equivFin` 重标定 = `PrintsExactQueryAt s (n^d+d)` | 150 |

步数：每轮 O(`n·a·(n+a+|B|)`)；G2 里 `a = n^{k}`、`|B| ≤ n^{k+1}`，
最坏一轮 `O(n^{2k+3})`，`k ≤ d` ⇒ 总步数 `O(n^{2d+3})`，取 `D = 2d+4` 即 `C·(n+1)^D`。
空间：`O(n^d)`（`B` 本身），接口只要求时间多项式，空间不入判据。

## 3. 与交接卡对口径

- `emitPowTM d`：`d` 是**常数**（机器族，`Fin (3d+C)` 状态）。✔ 与卡上「`d` 以常数给定」一致。
- 交付 6 条：`blockAlphabet`（本文 §0）、`emitPowTM`、`emitPow_run/_space`（= G3 + 步数界）、
  `exactBlockTM`、`printsExactQueryAt_general`、`pspace_subset_oracleP_codeOracle2_general`。
- `d = 0` 单独处理（`n^0 = 1`：只发一个 `true`，不进 grow）；`x = []` 走守卫（整串是常数，
  用 `codeEmitOTM (1^d ++ [false] ++ codeTail s)` 直接发）。

## 4. 施工记录

（见文末，边做边补）
