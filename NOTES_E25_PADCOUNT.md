# E25 · 精确垫片口径 `j = k - e`（计数层落地）

承接 `NOTES_E24_PADEXACT.md §4.3`「写计数版是纯机械活（估 40–60 分钟）」。
本轮把这句话兑现：**计数层全绿**，`j = k - e` 是恒等式（不是估计）。

## 0. 一句话

`polyEvalFull` 的机器构成**确实含 `mulU` 段**（`CoeffPerRound.iterStep` 每拍 = `coeffTM`
取数 ▸ `HornerIter` 一拍，而 `mulOut` 明确把乘积块 `hw^{a*n}` 写到 `[hz]` 右侧的空白里），
所以 E24 判为假的「`j = k` 逐字版」路线 **(b)** 正确：只能走 `j = k - min(k,e)`。

## 1. 机器构成核对（10 分钟项，结论）

| 段 | 定义处 | 是否吃空白 |
|---|---|---|
| `CoeffStream.coeffTM.run (feedSteps c)`（取数） | `CoeffPerRound.iterStepF_feed` | 出口右带 = `rest`，**不写空白**（只读） |
| `HornerIter.iterStep a n c` | `HornerIter.lean:48` | 出口 = 下一轮 `roundIn`，**含 `mulU`** ⇒ 吃 |
| `EvalTail.roundInT` / `StreamEnd.streamEnd` | `EvalTail.lean:119` | 尾巴保持契约，段内**已用 `run_pad_rep` 只给 `≤`** |

依据：`mulOut a n L = cfH 9 (hz^{a+n+1} ++ L) (hw^{a*n} ++ [hz])` —— 乘积块落在
`roundIn` 那唯一一格 `hz` 的**右侧**，而那几格在无尾版里根本不在右带上，
`pad` 恰好铺在那里 ⇒ 被当工位吃掉。`addU` 的进位链全部落在左带，才是唯一 `j = k` 的机。

## 2. 本轮正面交付（`PvsNP/PadCount.lean`，全绿）

| 引理 | 内容 |
|---|---|
| `danger M c` | `c.right = [] ∧ (M.δ …).2.2 = Dir.right ∧ ¬ M.halted c`（唯一掉格形状） |
| `drop M c` | 单步掉格量 ∈ {0,1}（`if danger then 1 else 0`） |
| `sub_min_self` | **`j - min j E = j - E`** ⇒ 全篇只用截断减法，`min` 消失 |
| `move_right_nil_pad` | `M.move s l a (replicate j blank) right = pad (replicate (j-1)) (M.move s l a [] right)` |
| `step_pad_danger` | 危险支单步精确掉一格 |
| **`step_pad_count`** | `step (pad (replicate j)) = pad (replicate (j - min j (drop M c))) (step c)` |
| **`run_pad_count`** | **主定律**：`run n (pad (replicate j blank) c) = pad (replicate (j - cnt M n c) blank) (run n c)`，任意 TM / 任意 n / 任意 j |
| `run_pad_count_zero` | `cnt = 0` ⇒ 逐字交换（回收 E24 的 `run_pad_exact` 口径） |
| `run_pad_count_le` | `j - cnt ≤ j`（单调：垫片只减不增 ⇒ `∃ j ≤ k` 自动） |
| **`pad_comp`** | 复合：`G ∘ F` 的计数 = `E₁ c + E₂ (F c)` —— **「`e` 由各机 `e` 相加」的形式化** |
| `run_comp_pad_count` | 同机两段 `run` 复合，计数相加 |
| `pad_inj` | `pad p` 在右带上是右拼接 ⇒ 单射（用来把两条出口式对齐，见 §3） |

关键点：`cnt M n c` **与 `j` 无关**（先数危险步，再用截断减法一次性扣），
所以计数可跨段相加 —— 这正是 `pad_comp` 需要的形式。

`#print axioms`：`step_pad_count` / `run_pad_count` = `[propext, choice, Quot.sound]`；
`pad_comp` = `[propext]`。零 sorry、零 admit。

## 3. `polyEvalFull_count_run` / `seamThenEval_count_run` 怎么一行落地（未落，精确缺口）

需要的东西现在是**纯接口**，缺的只有「每段的 `cnt` 具体值」：

1. 入口就是 `pad` 形（**定义即成立**，`rfl`）：
   `EvalTail.dEntryRightT a n T = dEntryRight a n ++ T` ⇒
   `roundInT a n L (replicate k hz) = pad (replicate k hz) (roundInT a n L [hz])`。
2. 段 1（`runFK`，含 `mulU`）：用 **`pad_comp` 沿 `iterStep` 逐拍折叠**，
   每拍 `E = cnt coeffTM (feedSteps c) X + cnt hornerStep … (…)`（`feed` 段 `cnt = 0`，
   因为只读不写空白 ⇒ `run_pad_count_zero` 直接给 0）。
3. 段 2（`streamEnd`，单台 TM）：`run_pad_count StreamEnd.streamEnd m C₁` 一行。
4. 两式对齐：`polyEvalFull_run` 给 `pad (hz^j) evalOut`（`j ≤ k`），
   `pad_comp` 给 `pad (hz^{k - E}) evalOut`，`evalOut` 右带 = `[]`（`evalOut_def`），
   于是 `pad_inj` 一行得 **`j = k - E`**，`E` = 各段 `cnt` 之和。

**剩余**：把 2 里 `hornerStep` 的 `cnt` 算成闭式（`mulU` 那一相要逐相归纳读头位置，
E24 §4.1 已判这是唯一的体力活），即 `e_mulU = a*n` 那种几何计数。
`addU` 型（`cnt = 0`）已由 `run_pad_count_zero` 免费拿下。

## 4. 判据

`lake env lean PvsNP/PadCount.lean -> EXIT=0`（仅 `if_neg/if_pos` 弃用 warning + 两条
unusedSectionVars lint）。零 sorry / 零 admit；未改任何已存在 `.lean`
（仅为让 import 可用而补了 `PadExact.olean`：`lake env lean -o … PvsNP/PadExact.lean`）。
