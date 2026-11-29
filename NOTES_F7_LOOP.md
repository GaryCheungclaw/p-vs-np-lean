# F7 · `askRound`（可续一问）+ `askSingleDecider`（真 `SpaceDecider`）

仓库 HEAD 起点 `76eddde`（F6）。本文件新增 `PvsNP/AskLoop.lean`，**未改任何已有 .lean**。

## 1. 为什么要 `askRound`

F6 的 `askSingle` 整趟落 `⟨Sum.inr 1, [], ans, r'⟩`：状态 `1` 是写回机的**可续不动点**，
不是 `writeAns` 的 accept（`2`）。所以

* `askSingle` 自己**永远不接受** → 装成 `SpaceDecider` 后恒判 false；
* `askSingle.seq X` 的第二段**永远启动不了**（`seq` 只在 `M.accept` 处交接）。

修法：`writeAnsAcc` = 写回机但 `accept := 1`（写回后停住的那格），δ 一字不动；
`askRound := hangHalt.seq writeAnsAcc`。于是 `accept` 恰是本轮终点，可以**再 `seq` 一台 `askRound`**。

## 2. 交出的东西（全绿，零 sorry）

| 名字 | 内容 |
|---|---|
| `writeAnsAcc` / `writeAnsAcc_run_one` / `writeAnsAcc_noHalt_zero` | 可续写回机 + 一步写回 + 入口不停 |
| `askRound` | `hangHalt ▸ writeAnsAcc`（可续一问） |
| `askRound_run` | `(t+1+(k+2)+(1+b+1))+1+1` 步落 `⟨Sum.inr 1, [], ans, r'⟩`（本机 accept） |
| `askRound_space` | 出口格数 `= 1 + |r'|` |
| `eState` / `askSingleDecider` | `askRound` 经 `TM.reindex` 装进 `SpaceDecider`（照 F5 `askDecider`） |
| `askSingleDecider_run` | 换名后的整趟 run（落 `eState (Sum.inr 1)`） |
| `askSingleDecider_accepts_reindex` | 换名不改判定 |
| `acceptsInSpaceBound_of_run` | 通用：出口已 accept + 步数够 + 途中格数 ≤ SB ⇒ `= true` |
| `askSingleDecider_accepts` | 界够（`T ≥ 整趟`、`SB ≥ 途中格数`）⇒ 判 true |

公理：`{propext, Quot.sound, Classical.choice}`。

## 3. 多 ask：能接上，但**每圈长一格**（重要）

`askRound.seq askRound` 真能跑：`decide` 小例（`oneAsk` + `idleAcc`，输入 `[true]`）

* 第 8 步：第一问完（`Sum.inr 1`，带子 `⟨[], true, [true]⟩`）；
* 第 9 步：`seq` 交接进第二台机入口 `Sum.inr (Sum.inl (Sum.inl 0))`；
* 第 17 步：第二问也完，落 `Sum.inr (Sum.inr 1)`，带子 `⟨[], true, [true, true]⟩`。

⚠️ **带子每圈涨 1 格**：一轮的语义是「把 `头格 + 右带` 当查询块搬到右边、跑子机、写回」，
所以一轮把 `⟨[], a, r⟩` 变成 `⟨[], ans, a :: r⟩` —— `|right|` +1。N 圈后
`cells = 1 + |x| + N`（线性，仍可入 PSPACE 账，但**不能再说「循环不涨格」**）。

**循环的精确不变量（给下一棒）**：每圈
`⟨inl (inl M.start), [], a, r⟩ --T--> ⟨inl (inr 1), [], ans, a :: r⟩`，
`T = (t+1+(k+2)+(1+b+1))+1+1`，其中 `t` 是内层机从 `⟨M.start,[],a,r⟩` 首进 `ask` 的步数、
`k = 0`（左带空）、`b` 子机步数。

## 4. 还剩什么（诚实）

- ❌ **`askRound_run_from`（任意起始格局版）没做**：`askRound_run` 及 F6 全链都以 `M.init x`
  为入口，第 2 圈的入口是 `⟨[], ans, a::r⟩`，**不是** `M.init` 形（`init` 要求头是 `M.inp b`）。
  需要的引理：把 `hang_detect_prov` / `hangHalt_pre_run` / `hangHalt_noHalt` 三处的
  `(M.init x)` 换成任意 `c`（`c.state = M.start`、`c.left = []`）。
  好消息：**底层全是任意格局版**（`AskHang.run_mirror` / `run_to_scan` / `scan_run` /
  `run_emb` / `run_dispatch_sub` 都吃 `c` 或 `r'`），只有 `AskHang.hang_pre_run` 是 init 形，
  它自己的证明里 init 只用了一次平凡的 `cases x <;> rfl`。所以这三处是**机械换壳**（~130 行），
  不涉及新数学。
- ❌ N 圈（`N > 2`）没做：接缝公式已对上（每圈 `T` + 交接 1），缺的就是上面那条 `_from`。
- ❌ 自指那步（decider 喂回自己）、`SliceGap`/`CollapseFinal` 接线没碰（同 F5/F6 §7）。
- ❌ `|z| ≤ n^e + e`（查询长有界）仍是调用方假设（同 F5/F6 §7）。

## 5. 名字清单（给下一棒 grep）

`PvsNP.AskLoop`：`writeAnsAcc` · `writeAnsAcc_run_one` · `writeAnsAcc_noHalt_zero` · `askRound` ·
`askRound_run` · `askRound_space` · `eState` · `askSingleDecider` · `askSingleDecider_k/m` ·
`askSingleDecider_run` · `askSingleDecider_accepts_reindex` · `acceptsInSpaceBound_of_run` ·
`askSingleDecider_accepts` · `Smoke`（4 条 decide 小例）

验证：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AskLoop.lean`（零报错）。
