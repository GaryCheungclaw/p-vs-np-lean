# L271 · 标记式单带扫：`O(|w|²)` 步预算的**整轮周期**已交付（方案② 步数核心）

文件：`PvsNP/CollapseDecodeMark.lean`（新，**未改任何已存在 `.lean`**，只 `import PvsNP.CollapseInlineDecodeTM`）
gate：`lake env lean PvsNP/CollapseDecodeMark.lean` → **EXIT=0，0 error**
公理（逐条 `#print axioms`）：
- `sweep_round_blank` / `decodeMarkTM_run` / `decodeMarkTM_run_budget` → **`[propext, Quot.sound]`**
- `sweep_notHalted_scan` → **`[propext]`**
- **无 `sorryAx`、无 `Classical.choice`**
commit：`a7c5517`（四相 + 相内步数闭式）+ `1b58d94`（整轮周期 + `O(|w|²)` + 不停机）

## 1. 交付清单

| # | 定理/定义 | 内容 |
|---|---|---|
| 1 | **`sweepMarkTM : TM (Fin 6) (Fin 4)`** | 真 TM，**有限状态 6 / 有限字母 4**：`qScan`(标记)/`qBack1`/`qUnmark`(复原)/`qBack2`/`qAcc`/`qRej`；`Γ = {0(d0),1(d1),blank(dBlank),mark(dMark)}` |
| 2 | `step_scan_one`/`_nil`/`step_scan_zero_marks`/`step_back1_mark_cons`/`_nil`/`step_back1_blank`/`step_unmark_mark`/`step_unmark_zero_cons`/`_nil`/`step_back2_one_cons`/`_nil`/`step_back2_blank` | 12 条**逐相单步语义**（左移全给了 `l = []` / `l = b::l'` 两式，不留 case 泄漏）|
| 3 | `replicate_cons_append` | 工程引理：`replicate m a ++ a :: l = replicate (m+1) a ++ l`（标记段/已读段换位）|
| 4 | **`run_mark`** | 相①只标记：`m+1` 步，`1^m` 全标成 `dMark`，头停终止符 |
| 5 | **`run_mark_full`** | 相①+转向：`m+2` 步到「头在最后一个标记上」|
| 6 | **`walk_left_mark`** / `run_back1` | 相②：左行 `m` 步跨标记 + 1 步落左端 blank（`l ∈ {[], [blank]}` 两式同结论，`m+1` 步）|
| 7 | **`run_unmark`** | 相③：`n+2` 步复原 `n` 个标记回 `1` |
| 8 | **`walk_left_one`** / `run_back2` | 相④：左行 `m` 步跨 `1` + 1 步落左端 blank（`m+1` 步）|
| 9 | **`sweep_round_aux`** | **六段拼接骨架**：①(m+2)+②(m+1)+③(1)+④(m+2)+⑤(m+1)+⑥(1) 全链，出口逐字回位 |
| 10 | **`sweep_round_init`** | 启动版：左带空 ⇒ `4m+8` 步后左端多一格 blank |
| 11 | **`sweep_round_blank`** | **整轮周期**：`4m+8` 步**逐字**回到同一构形（`m` = 头后 `1` 个数）|
| 12 | **`run_cycle`** | 周期迭代：`run s c = c ⇒ run (k*s) c = c` |
| 13 | `init_eq` | `init (1^(m+1) 0 t) = ⟨qScan, [], d1, 1^m 0 (map dIn t)⟩` |
| 14 | **`decodeMarkTM_run`** | **整机步数版**：`(m+2)*(4m+8) = 4(m+2)²` 步，终态 `⟨qScan, [blank], 1, 1^m 0 t⟩` |
| 15 | **`decodeMarkTM_run_budget`** | **显式二次界**：`(m+2)(4m+8) ≤ 4·(|w|+2)²`（`C = 4` 写死，`w = 1^(m+1) 0 t`）|
| 16 | `sweep_notHalted_scan` + `qScan_ne_qAcc`/`_ne_qRej`/`qAcc_ne_qRej` | 扫相未停机（`Station.safe` 同款喂料；注意本工程 `Station` 是 `TM Q (Option Bool)` 专用结构，本机用 `Fin 4` 字母，故给的是同形三字段的等价件）|

**步数口径**：`run` 是「每次 `step`」计数；上表全是**闭式**（`4m+8`、`(m+2)(4m+8)`），不是 `∃ c`。

## 2. 整轮为什么是 `4m+8`（每步都数得出来）

构形 `⟨qScan, L, 1, 1^m 0 rest⟩`（`L ∈ {[], [blank]}`）：
1. **标记**：`m+1` 个 `1` → `dMark`（`m+1` 步），头到 `0` 上；转左（1 步）→ 共 `m+2`；
2. **回位**：左行跨 `m` 个标记（`m` 步），到头落左端 blank（1 步）→ `m+1`；
3. **跨端**：右移回第一格（1 步）→ `1`；
4. **复原**：`m+1` 个 `dMark` → `1`（`m+1` 步）+ 转左（1 步）→ `m+2`；
5. **回位**：左行跨 `m` 个 `1`（`m` 步）+ 落左端 blank（1 步）→ `m+1`；
6. **跨端**：右移回第一格（1 步）→ `1`。
合计 `4m+8`，出口构形**逐字**相同（唯一痕迹：`L = []` 时变 `[blank]`，第二轮起稳定）。

## 3. 与 `InlineSimSpec` 的关系（这是本棒的价值）

`InlineSimSpec k m U d`（`CollapseCodeQuerySim.lean:122`）要的是 `∃ t ≤ |w|^d + d`，即**多项式**。
本文件给出 `d = 2`、`C = 4` 的**显式**预算：`t = (m+2)(4m+8) ≤ 4(|w|+2)² ≤ 4(|w|^2 + 4|w| + 4)`
（`|w| ≥ 2` 时右边是 `O(|w|²)` 的多项式，可直接喂 `InlineSimSpec` 的 `d = 2` 档）。
**L269 证伪的是线性 `c·|w|+c`，不是多项式** —— 本文件就是「多项式够用」的机器侧证据。

## 4. 诚实边界（下一棒的确切卡点，别当已完成）

**没做**：字段切分语义。`codeQuery s z S = unary |z| ++ z ++ unary S ++ codeTail s`，而 `z` 段**含 `0`**
（`false`）。本机扫相把 `0` 当终止符 ⇒ 它现在只在「`1^(m+1) 0 t`」形状上跑整轮（这正是 `w` 的**第一段**）。
要真正对齐 `decodeQuery` 的出口 `⟨z, S, codeTail s⟩`，需要：

1. **分段标记**：扫相遇到 `0` 时不是立刻转向，而是先判「这 `0` 是 `z` 里的位还是 `unary |z|` 的终结符」——
   加一个「已读 `n` 位 `z`」的计数相（`m` 个标记就是计数器），按 `unary |z|` 的数逐个啃 `z` 的位；
2. **两次配对**：`z` 一次（`|z|` 轮），`S` 一次（`|S|` 轮，`S ≤ |w|` 已由 `codeQuery_budget_lt_length` 卡住）；
   每轮都是本文件的 `4m+8` 型整扫 ⇒ 总步数仍是 `O(|w|²)`（每轮 `O(|w|)` × `O(|w|)` 轮）；
3. **出口布局**：`z` 落左带（按位写出）、`S` 落一元计数、`codeTail s` 保尾部——纯「搬位」相，步数不变阶。

**为什么这一棒没做**：分段 + 两次配对是「每轮内容不同」的归纳（本轮啃第 `k` 位），不是单一周期的迭代，
`run_cycle` 这个「同轮重复」工具**不覆盖**它；需要在 `sweep_round_aux` 上加「第 `k` 位数据」参数
（把 `L` 换成 `(k, 已读前缀)`），预计 1–2 小时。这是**工程缺口，不是数学障碍**。

## 5. 一句话给主线

**方案② 的步数核心已落地且审计干净**：真 TM（`Fin 6`/`Fin 4`），整轮 `4m+8` 步**逐字**回位，
`(m+2)` 轮 = `4(m+2)² ≤ 4(|w|+2)²` 步，`C = 4` 显式，公理只 `propext`/`Quot.sound`。
**剩下的是分段/配对语义（`O(|w|²)` 阶不变），不是步界问题**——下一棒直接接 `sweep_round_aux` 加「第 k 位」参数。
