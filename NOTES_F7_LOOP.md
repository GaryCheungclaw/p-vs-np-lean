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

## 3. 多 ask：真做了**两圈**（`askPair_run`），且发现每圈 +1 格

**接缝**：`askRound.accept = 写回可续态 1`，所以 `TM.seq` 能交接 ——
`askPair := askRound.seq askRound`，`seq` 在第 8 步接受后 1 步把带子交给第二台机入口
`Sum.inr (Sum.inl (Sum.inl 0))`。

**任意起始格局版**（这一棒的关键新增，之前 F6 全链都是 `M.init x` 入口）：

| 名字 | 内容 |
|---|---|
| `hang_detect_prov_from` | 检测段出处（`c : Cfg Q Γ` 任意起步） |
| `hang_pre_run_from` / `hangHalt_pre_run_from` | `t+1+(k+2)` 步到 `pending`（任意起步） |
| `hangHalt_run_from` | `t+1+(k+2)+(1+b+1)` 步落 `Ctl.acc`（任意起步） |
| `hangHalt_noHalt_from` | 到 `t+1+(k+2)+(1+b)` 步都不落停机态（任意起步） |
| `askRound_run_from` | **一问整趟（任意起步）**：`⟨inl (inl c.state), c.left, c.head, c.right⟩` → `⟨inr 1, [], ans, r'⟩` |
| `askRound_noHalt_from` | 一问在 `T-1` 步内不落 accept/reject |
| `askRound_init_eq` | `(askRound).init x = ⟨inl (inl (M.init x).state), ...⟩` |
| **`askPair_run`** | **两圈一台机**：总步数 `T₁ + 1 + T₂`（`Tⱼ = (tⱼ+1+(kⱼ+2)+(1+bⱼ+1))+1+1`）落 `⟨inr (inr 1), [], ans, r''⟩` |
| **`askPair_space`** | 两圈出口格数 `= 1 + |r''|` |

第二圈的假设用 `∀ r'` 打包（`h₂ : ∀ r', (M 从 ⟨M.start,[],ans,r'⟩ 起 t₂ 步进 ask 的全部前提) ∧ ...`），
因为 `r'` 是第一圈跑完才知道的余带。

### ⚠️ 带子每圈涨 1 格（重要发现）

一轮的语义是「把 `头格 + 右带` 当查询块搬到右边、跑子机、写回」，所以一轮把
`⟨[], a, r⟩` 变成 `⟨[], ans, a :: r⟩` —— `|right|` +1。N 圈后 `cells = 1 + |x| + N`
（线性，仍可入 PSPACE 账，但**不能再说「循环不涨格」**——`askLoop_space` 那种说法是错的，
所以这一棒**没有**写它，只给精确的 `1 + |r''|` + decide 小例里看得见的 +1）。

`decide` 小例（`oneAsk` + `idleAcc`，输入 `[true]`）：
第 8 步 `Sum.inr 1` / 带子 `⟨[], true, [true]⟩`；第 9 步交接；第 17 步 `Sum.inr (Sum.inr 1)` /
带子 `⟨[], true, [true, true]⟩`。

## 4. 还剩什么（诚实）

- ❌ **N 圈通用**（`N > 2`）没做：两圈的所有零件都齐了，剩下的只是「按 ℕ 递归把 `seq` 叠起来」
  的簿记——状态类型随 `N` 嵌套（`loopState 0 = S₀`、`loopState (n+1) = loopState n ⊕ S₀`），
  递归定理要带一族 `(tⱼ, kⱼ, bⱼ)` 数据。**没有新数学**，是纯工程。
  更省事的做法：单状态空间 + 圈数计数（`Fin (N+1) × ((Q ⊕ Ctl Qs) ⊕ Fin 4)`，`δ` 在
  `Sum.inr 1` 处把计数 +1 并回到 `inl (inl M.start)`，计数满则接受），
  需要补「跨半步」的单步引理。
- ❌ `|z| ≤ n^e + e`（查询长有界）仍是调用方假设（同 F5/F6 §7）。
- ❌ 自指那步（decider 喂回自己）、`SliceGap`/`CollapseFinal` 接线没碰（同 F5/F6 §7）。
- ⚠️ `askSingleDecider` 的 `_accepts` 是「界够就判真」+「换名不改判定」两条，
  **不是** F5 `askDecider_accepts` 那种「无 ask 分支与内层机逐位相同」——因为 `askRound`
  的语义是「问一答就接受」，不问就永远不接受，跟内层机的判定本来就不是一回事。

## 5. 名字清单（给下一棒 grep）

`PvsNP.AskLoop`：`writeAnsAcc` · `writeAnsAcc_run_one` · `writeAnsAcc_noHalt_zero` · `askRound` ·
`askRound_run` · `askRound_space` · `eState` · `askSingleDecider` · `askSingleDecider_k/m` ·
`askSingleDecider_run` · `askSingleDecider_accepts_reindex` · `acceptsInSpaceBound_of_run` ·
`askSingleDecider_accepts` · `mapEmb_inl_cfg` · `hang_detect_prov_from` · `hang_pre_run_from` ·
`hangHalt_pre_run_from` · `hangHalt_run_from` · `hangHalt_noHalt_from` · `askRound_run_from` ·
`askRound_init_eq` · `askRound_noHalt_from` · `askPair_run` · `askPair_space` · `Smoke`（4 条 decide）

验证：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/AskLoop.lean`（零报错）。
公理：`propext` / `Quot.sound` / `Classical.choice`（无 sorryAx）。
