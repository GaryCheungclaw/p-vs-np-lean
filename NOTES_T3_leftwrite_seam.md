# T3 左向 · 接缝单（2026-11-26 22:4x，分支 `leftw2_261126`）

> 给接手的人。左向这一条的现状、卡点、以及「接回主链」要做的三件活（都有定理/实测背书）。

## 一、已经绿的（本分支提交）

| 提交 | 内容 |
|---|---|
| `0933616` | `Safe` / `cr_one` / `cr_toSepAny`（任意 `X`）/ **`roundL_safe`**（一轮 `2|Z|+2j+8` 步不停机） |
| `d42e244` | **`roundsL_safe`** / **`exitL_safe`** / **`writeL_run`** / **`writeL_safe`**（`copyRun` 整段不停机） |
| `6aaa3db` | **`copyRunL = munchRun ▸ copyRun`**（`TM.seq`，整趟 run + 步数账 + 安全半句） |
| `1cfa5f2` | **接缝判定**：`navLOut_left_mem_x` + **`navL_seam_hL`**（`hL` 拿不到）+ 左向整趟三组 `#eval` + 本单 |
| `ec70444` | `rev_append_cons` / `cellW_rev_head` / **`ctxW_head`** / **`navLOut_split`**（拼 `navL` 的拆分件）+ 本单 |
| `872b42e` | refactor：删掉那条拿不到的 `hL`（`roundL`/`roundsL`/`exitL`/`writeL_*`/`copyRunL_*`） |
| `e6934a0` | **`leftRound_run_aux` / `leftRound_run` / `leftRound_safe`** —— 左向整趟（`navL ▸ munchRun ▸ copyRun`）的 run 等式 + 全程不停机 |

`PvsNP/StepLeftSeam.lean` 现有定理（零 sorry、公理只 propext/Classical.choice/Quot.sound）：

* `x_mem_rep_x_succ` · `navLOut_left_mem_x` · **`navL_seam_hL`** —— 第一道墙（已拆）
* `rev_append_cons` · `cellW_rev_head` · **`ctxW_head`** · **`navLOut_split`** —— 拼 `navL` 的拆分件
* `leftRest_ne_s` / `leftRest_ne_x` —— 写段跨过段的 `s`/`x`-free
* **`leftRound_run` / `leftRound_safe`** —— 左向整趟 run 等式 + 全程不停机（`leftRound_run_aux` 一起给）
* `leftRound` / `leftRoundIn` / `leftMstep` / `leftWriteOut` / `leftRoundOut` —— 形状定义

## 二、左向整趟的形状账（`scratch/probe_seam.lean`，`#eval` 真跑，三组都落状态 `8`）

```
leftRound = navL ▸ munchRun ▸ copyRun            （navLsteps + 1 + [3(z0+1)+2 + 1 + 写段]）
```

| 组 | W q m k a v z0 A' | Rest 长 | 总步数 | 出口格子表 |
|---|---|---|---|---|
| 1 | 5 1 2 1 3 2 1 `[]` | 10 | **138** | `[(2,f),(1,t),(3,f),(2,f)]` |
| 2 | 6 3 1 2 4 1 2 `[]` | 12 | **205** | `[(1,f),(2,t),(4,f),(1,f)]` |
| 3 | 6 2 2 1 2 3 0 `[(0,f)]` | 12 | **159** | `[(2,f),(0,f),(1,t),(2,f),(3,f)]` |

组 1 出口物理带子（每格长 `W=5`）：

```
ss x x z w w | s | o o o z w | o o x w w | o o o o z | o o o z w | s | o o ⟨z⟩
   状态槽(q=1)    镜像(2)     目标=encHeadW 5 1  旧头(a=3)     v=2        残余复原
```

逐字核过的四件事：目标格 = `encHeadW W k`；旧头格 = `encCellW W a`；`v` 格原样；残余段复原成
`s :: o^(k+1) :: z :: R6`；每格长仍 `W`（原地改写）；头**左移一格**。
⚠️ 写段轮数必须是 `k+1`（= 残余段的 `o` 数），不是镜像格的 `m`——拿错会停在状态 `2`。

## 三、接回主链：**不能逐字喂回 `oneStepIn`**，差三处

1. **`hL` 拿不到（已证，全参数；已删）**：`copyRunL_spec` 要 `hL : ∀ c ∈ g :: L1, c ≠ x`，
   而 `navL` 出口左文里状态槽被 `readState` 涂成 `x^(q+1)`（`navLOut_left_mem_x`），
   任何 `o^(z0+1) ++ g :: L1` 的拆法都让 `hL` 失败（**`navL_seam_hL`**）。
   ⇒ **删 `hL`**：它只是个「顺路带上」的假设，证明里没用过
   （`roundL` 的假设就是 `_hL`，`roundsL`/`exitL`/`writeL_*`/`copyRunL_*` 一路只把它往下传）。
   要删的位置：`StepLeftWrite.lean` 里 `roundL`(255) `roundsL`(400) `exitL` `writeL_run`
   `writeL_safe` `copyRunL_spec` `copyRunL_safe` 的签名 + 3 处调用点。
   删掉之后 `navLOut_split`（已证）就能把 `navL` 出口喂进 `munchRun`。
2. **状态槽 + 头位置**：出口是 `x^(q+1) z w^(W-q-2)`、头停在残余段 `z`；`oneStepIn` 要
   `o^(q+1) …`、头在状态槽第一个 `o`。⇒ 要 dir=1 那套尾巴
   `toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0`。
   **好消息**：出口左文结构与 `stepA` 出口（`midA`）同形
   `o^(k+1) ++ s :: (X2 ++ s :: (X3 ++ s :: P))`，且 `X3.rev = x^(q+1) ++ z :: w^(W-q-2) = swC0 W q`
   —— 五台**机本身原样能复用**，只是 `seg_*` 的形状引理写死在 dir=1 的 `swCells`/`swTail` 上，
   要按左向的 `X2` 重写形状定理。
3. **格子表尾部多一格**：左向出口 = `(m,f) :: A' ++ (k,t) :: (a,f) :: (v,f) :: []`（头格后**两格**），
   `navLIn`/`oneStepIn` 要 `((m,f) :: A) ++ (a,t) :: (v,f) :: []`（头格后**恰好一格**）。
   原因：右向把头后那格 scratch 吃掉当新头格，左向的新头格是**左边的** `z0` 格，所以 `v` 格留着。
   ⇒ `navL` 入口尾部一般化成「头格后任意尾部（无 `x`）」。带长不变（**不是**插格），也不能删格
   （带长单调）。这一步同样是让 `phase12` 出口（`encCellsW W A ++ o^(v+1)` 之后还挂着 `B`）能直接
   喂左向的前提 —— dir=1 那边 `B = []` 是巧合。

做完 1/2/3 就能按 dir=1 的同一张循环表跑（`oneStepL ▸ phase12`，`phase12` 与方向无关）。

## 四、建议的下一步（按性价比）

0. ~~删 `hL` + 写 `leftRound_run`~~ —— **已完成**（`872b42e` / `e6934a0`）。
1. 尾巴（b）：给 `toMark3/rearm/slotWriteS/slotNavX/toSlot0` 写左向形状引理
   （机器不动，估 200–300 行）。
2. 最后 `navL` 尾部一般化（估 80–120 行，`navL_run_aux` 的 `hrest`/`Rsrc` 已经是大段拼接，
   大概率只要把 `encCellsW W [(v,false)]` 换成 `encCellsW W ((v,false) :: tail)` 一类的重写）。

## 五、纪律/环境

* gate（`lake build PvsNP` + audit + docs）：3309 jobs 绿、244 条定理公理全白、185 文件文档核对过。
* 测：`scratch/probe_seam.lean`（`navL` 出口 / 左向整趟出口 / `oneStepIn` 入口，三组参数）。
* ⚠️ 本次会话期间发现有**另一个实例**在同一 worktree 上写 `PvsNP/StepLeftWrite.lean`（21:21–21:23
  两次写入 + 提交 `b063081`/`10ea90c`）。我这个实例刻意**不再改** `StepLeftWrite.lean`，
  新东西全放 `PvsNP/StepLeftSeam.lean`。谁接手请先 `git log`/`git status` 确认没人并发写。
