# L22 · 第 4 段（`UniversalFinS4.lean`）：定宽状态块 + 常数偏移搬运 + 移头 + 整步规格

交付文件：`PvsNP/UniversalFinS4.lean`（**EXIT=0**，零 `sorry` / 零 `admit`）
提交：`b28c320` → `748fc68` → `a685249` → `a3d0eda`（按段落的粒度分的）
唯一改动文件：`PvsNP/UniversalFinS4.lean`（+ 本 NOTES）。没碰 S1/S2/S3、没跑 `lake build`/`tools/gate.sh`。

---

## 1. 这一段到底做完到哪一步（一句话版）

- **§2 定长搬运 `copySpanTM` —— 全绿**（含一趟到位、宽度不变、逐格正确）。
- **§3 移头 `moveHeadTM` —— 绿**（按 `dir` 码三分支，一步落地成 `TM.move`）。
- **§4 整步 —— 到「字段级规格」这一层**：`simStepSpec = stepByEntry`（未停机时 = `M.step`）、
  六段步数拆解（`run_six`）、步数账（`simStepSteps`）、状态块整块改写（`writeStateBlock`）。
  **差的是「六段机器实现 + `run` 归纳」那一层**，见 §5 的缺口清单。

## 2. `copySpanTM` 的规格（第 2 段收尾，这一段才通）

`copySpanTM d`（`K = 3d + 5`）——「源区在头格，目标区在 `d` 格外」的定长搬运机。
一个**回合**（`2d+1` 步）：读源格 → 右走 `d` → 写目标格 → 左走 `d` → 落位（头前进 1 格，
源区一格上左带、目标区一格被写）。

| 引理 | 规格 | 步数 |
|---|---|---|
| `copySpan_round_false/true` | 持 `false`/`true` 时一个回合：`(l, some c, mid ++ none :: after)` ↦ `(some c :: l, mid.headD, mid.tail ++ some c :: after)` | `2d+1` |
| `copySpan_round` | 按位（`false`/`true`）分派上一条 | `2d+1` |
| `copySpan_go` | `n < |bs|` 个回合：左带攒逆序前 `n` 位、头前进 `n`、目标区前 `n` 格 = 源前 `n` 位 | `n(2d+1)` |
| **`copySpan_run`** | **一趟搬完 `|bs|+1` 格**：`(l, some b, bs.map some ++ pad ++ 空白区 ++ after)` ↦ `((some b::bs.map some).reverse ++ l, none, 残余空白 ++ (some b::bs.map some) ++ after)` | `(|bs|+1)(2d+1)` |
| **`copySpan_space`** | 终点 `Cfg.width` = 起点 `Cfg.width`（一格都不多吃） | — |
| **`copySpan_correct`** | 带子上从源区起点量 `d` 格开始的那 `|bs|+1` 格 = 源区本身（`tapeOf` 上 `drop (|l| + d)`） | — |

`tapeOf`（本文件新加）：`c.left.reverse ++ c.head :: c.right`，把 zipper 摊成一整条。

### 2.1 一个必须记的坑（今天踩到并修掉的）

WIP 里 `copySpan_go` 的**右带收尾写的是 `... ++ (none :: after)`**——这条**不成立**：
每个回合都要把写位前方那一格空白吃掉，空白计数必须随回合**递减**。
正确写法是

```
目标区前 n 格  ++  List.replicate (bs.length - n) none  ++  after
```

（起始 `n = 0` 时是整段 `replicate |bs| none`；`n = |bs|-1` 时正好剩 1 格供最后一回合写。）
按 `none :: after` 写的话，Succ 步里会得到 `(none :: after)` 需要等于 `after` 的荒谬目标——
**这不是 rw 的技巧问题，是命题本身假**。今天第一次复跑报的 920/923 两处 rw 失败就是这个的尾巴。

### 2.2 另一个必须记的坑：`++` 是**左**结合

`infixl:65 " ++ "`，`::` 更紧。所以

```
some b :: List.map some bs ++ none :: X   ≡   (some b :: bs.map some) ++ (none :: X)
```

**不是** `some b :: (...)`。这决定了 `List.drop_succ_cons`（要头是真 cons）能不能用：
先 `List.cons_append` 把 `(a::l) ++ l'` 掰成 `a :: (l ++ l')`，再 `drop_succ_cons`。
今天 5 次 rw 失败里至少 3 次是这个。

### 2.3 rw 手法备忘（下次省时间）

- 只在**一处**改写时用 `nth_rewrite`（`nth_rewrite 1 [show d = (d-1)+1 from by omega]`）。
  普通 `rw` 会把 `d` 在所有子项里一起换掉，`d - bs.length - 2` 会被改烂。
- 要在等式**内部**里整段改写又不想污染另一边：`conv_lhs => rw [...]`，或先证成一个
  `have : 左 = 右`（用 `conv_lhs` 证），再 `rw [have]`。
- 需要「按 `A.length + n` 切」的时候尽量用**显式实例**：
  `rw [drop_append_length_add (some b :: bs.map some) _ (d - bs.length - 1)]`，
  比让 unifier 自己猜稳得多。
- `List.replicate k a` 的三条常用：`List.replicate_succ`、`length_replicate`、
  `copySpan_run` 里新加的 `drop_replicate_none_append : (replicate k none ++ X).drop k = X`。

## 3. 状态总数（这一段之后）

| 机器 | 状态数 | 备注 |
|---|---|---|
| `leftHomeTM` / `rightHomeTM` / `eraseTM`（S1） | 3 | 走带基本件 |
| `walkTM`（S3） | 4 | 从地标走 `n` 格（`n ≤ d` 常数） |
| **`copySpanTM d`** | **`3d + 5`** | 本文件 §2；`d` 是源区到目标区的偏移 |
| **`moveHeadTM`** | **6** | 本文件 §3；`0/1/2` = 左/右/不动，`3` = 落点，`4/5` 接受/拒绝 |
| `simStepTM`（未实现，见 §5） | `5(3w+5) + 6 + 常数` | 五段 `copySpan(w)` + 一段移头 + 分派 |

`w` = 字段宽（一个模拟符号/状态块占 `w` 格）；`copySpan_run` 要求 `|区块| + 1 ≤ d`，
所以「相邻字段间距 `d`」必须满足 `w + 2 ≤ d`（见 §5 的 `simStepSteps`）。

## 4. §3 移头 `moveHeadTM` —— 做到了什么、没做什么

**做到了**：`δ` 完全由状态码决定（不给 `dir` 编译期硬编码），

```
moveHead_run : (moveHeadTM).run 1 ⟨c, l, a, r⟩ = moveHeadTM.move ⟨3⟩ l a r (dirOfCode c)   (c ≤ 2)
```

即「`dir` 码 → 一步落地」，而且落点用的就是 `TM.move`——跟模拟机 `TM.step` 完全同一套带子搬法。
这就是第 3 段那台 `step_eq_stepByEntry` 需要的「移头那一半」。

**没做（明确划界）**：把这次移动**搬进布局**（`Lrev | 头格 | R` 边界要挪一格）。
在 `Option Bool` 三符号字母表里，头格没有特殊记号，所以「挪边界」= 变长区段整体移一位，
这件事**不是** `copySpanTM` 的实例（它要求 `|源| + 1 ≤ d`，变长源区必然越界），
需要一个**变长移位原语**（swap-walk：往一侧走到空白定界，再反向一遍、把读到的符号顺移一格）。
三符号下反向遍**没有终止判据**（头格与数据格同形），所以这一步真正的解法是
**给头格加记号**（`w` 格块的填充位里留一种「标记形态」），即 NOTES_S3 §4.2(B) 说的
「头格 `w` 格」——那是布局级重设计，不属于本段。

## 5. 第 5 段（跑 `T` 步 + `SimSpecAt`）拆解

### 5.1 接口（本段已经交付的）

- `simStepSpec M c = stepByEntry M c.state c.head c.left c.right`
- `simStepSpec_eq_step : ¬ M.halted c → simStepSpec M c = M.step c`（**字段级正确性**，直接接 S3）
- `run_six : M.run (n₁+…+n₆) c = M.run n₆ (… (M.run n₁ c))`（六段接力，`run_add` 五次）
- `simStepSteps w d = 5·(w·(2d+1)) + 1`（五段搬运 + 移头一步）
- `writeStateBlock : stateBlock w q' ++ (布局).drop (stateBlock w q).length = 布局[q := q']`

### 5.2 第 5 段要证的形状（建议按这个切）

```
SimSpecAt (T : ℕ) (c : Cfg) : Prop
  := decTape (run (T * simStepSteps w d) (encTape c)) = some (M.run T c)
```

拆成三块（每块都可独立 gate）：

1. **一跳**：`enc (stepByEntry M q a l r) = 布局级一跳 (enc (q,l,a,r))`。
   - 载体：本段 `writeStateBlock` + 头格写（待补，见 5.3）+ `copySpan_run` 五次（每段搬 `w` 格）
     + `moveHead_run`（`dir` 码 = `entryOf` 的 `dir` 字段）。
   - 关键前提：`d ≥ w + 2`（`copySpan_run` 的 `|bs|+1 ≤ d`，`|bs|+1 = w`）。
   - 估：**180–240 行**（大头是五次 `copySpan_run` 的布局对齐：每次都要 `take/drop` 把布局
     切成「源区 ++ 间隙 ++ 目标区」，`fixedStateCode_*` 那几个现成的 drop 引理能省一半）。
2. **不动点**：`M.halted c → 布局级不动机`（读到 `accept`/`reject` 就原地）。
   估：**40–60 行**。
3. **归纳**：`T` 归纳把 1+2 串成 `SimSpecAt T`；每步步数固定（`simStepSteps`），
   所以 `run (T+1)*k = run k (run T*k)` 用 `TM.run_add` 一次。
   估：**60–80 行**。

**合计 ~280–380 行**（S3 NOTES 里给 120–150 是只算了第 3 块，1、2 两块当时没估进去；
按今天 `copySpan_run` 的实际体量（~90 行）外推，五段布局对齐跑不掉 200 行）。

### 5.3 本段明确没做的（第 5 段的入口缺口）

1. **头格写** `writeHeadCell`：位子 `(stateBlock w q).length + 1 + |lrev|`，写成
   `take i ++ a' :: drop (i+1)`。列表账已想清（`List.take_append` + `take_succ_cons` +
   `fixedStateCode_drop_head`），**没写**（时间预算）——这是最容易补的一条（~20 行）。
2. **六段 δ 拼接**（`simStepTM` 的实现）：需要「状态偏移 glue」——把 `copySpanTM`/`moveHeadTM`
   的状态区间平移后拼进一台机器，并证 `glue` 在 A 的状态上等于 A 的 `δ`。S1–S4 里
   **没有现成 `TM.seq`**，这是第 5 段 1 号块的前置件。建议先写**通用** `seqTM`
   （`K = kA + kB`，`δ` 按 `q < kA` 分派，A 的接受态映射到 B 的起点），估 **60–80 行 +
   一条 `run_seq` 引理（A 跑 `n` 步到接受态 → B 接着跑）**。这一步做完，1 号块的 240 行就只剩对齐。
3. **布局级「移头」**（§4 说的变长移位）：见 §4 的划界。要么加头格记号（改布局定义），
   要么承认这一步只能靠「整段 `Lrev`/`R` 也一起移」的方案——后者会改动
   `fixedStateCode` 的偏移不变式，牵动全段，**不建议在下一次会话里顺手做**。

## 6. 交接要点（给下一位）

- 门：`export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/UniversalFinS4.lean; echo EXIT=$?`
  （现在 EXIT=0）。**别**跑 `lake build`。
- 想加 §5 的东西：**新开文件** `UniversalFinS5.lean`（import S4），不要在 S4 上继续堆。
- `copySpan_run` 的空白计数是 `replicate (|bs| - n) none`（**不是** `none :: after`），
  任何时候要重新表述这条引理，先照 §2.1 核一遍。
- 三处 rw 失败的老坑按 §2.2/§2.3 处理（`++` 左结合 / `nth_rewrite` / 显式实例化）。
