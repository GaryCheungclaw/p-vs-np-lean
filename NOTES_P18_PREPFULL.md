# P18 第六棒：`PrepFullH`（整条 prep 链焊死）

起点 `87a7fa3`（全绿 3466 jobs）→ 本轮新增 `PvsNP/PrepFullH.lean`，全量 **3469 jobs** 绿。
零 `sorry`、零 `admit`；未改任何已绿件（除 `PvsNP.lean` 一行 import、`Audit.lean` 加一段）。

## 1. 两处接缝的正解

| 缝 | 差 | 解 |
|---|---|---|
| `cMove3` 出口 → `mulTape` 入口 | 出口读头压 `hz`；`entry` 要求压第一格 `hw` | **`kickTM`**：一步右移（`accept = 0`，1 步） |
| 同上，左带 | 右移把 `hz` 推进左带 ⇒ `[hz]`；`entry` 要 `[]` | **`mulTape_pad_run`**：`mulδ 1 = (2,·,left)`，第一步本来左移；`move left` 从 `[]` 与从 `[hz]` **落到同一格局** `⟨2,[],hz,hw::rest⟩` ⇒ 多一格空白无害，出口逐字 `exit` |

`mulTape_pad_run` 是本轮的关键件：它把「踢一步」的副作用正式消掉，出口带子逐字不变。

## 2. 交付（零 sorry）

| # | 定理 | 内容 |
|---|---|---|
| ① | `kick_run` / `kick_noHalt` | 1 步右移；途中不停机 |
| ② | `cMove_walk_state` / **`cMove_noHalt`** | 走段中状态恒 `2`；`q+m+g+5` 步内不进停机态 |
| 缝 | **`mulTape_pad_run`** | `∃ s, mulTape.run s (padC a b T) = exit a b T ∧ NoHaltG …` |
| 形 | `blk_cons` / `srOutTape_eq_mbEntry` | `blk ++ T = hw :: blkTail`；`c3SrOut` 右带 = `moveBlk_noHalt` 入口形（`++` 重排） |
| 段 | `mbWall_run` / `srMbWall_run` / `mulSrMbWall_run` / `kickMulSrMbWall_run` | 逐段真串（每段一条 `seq_run_nh`） |
| 主 | **`full_run`** | `cMove ▸ kick ▸ mulTape ▸ srTM ▸ moveBlk ▸ wall` **六台一条定理**：`⟨·, blkRev ++ [hz], hs, hm::T⟩` ↦ `⟨·, hw^(q*m+g) ++ [hm], hz, hz^(q+m+2) ++ ho::c0::hm::T⟩` |
| 合 | **`prepFull_run`** | `prepRun` 段 + `full_run` 段，磁带逐字相接（`trace = []`、外层左带空那一档） |

`full_run` 的步数：`(q+m+g+5) + 1 + (1 + 1 + s_mul) + 1 + 1 + N_mb + 1 + (2*(q*m+g)+3)`，
其中 `s_mul = 1 + (N_mul - 1)`（`N_mul` 来自 `mulTape_noHalt`，`mulTape_steps` 给 ≤ `100X^4`），
`N_mb` 来自 `moveBlk_noHalt`（`moveBlkSteps` 同口径）。

## 3. 与下游的差（下一棒）

1. **`prepRun` 的交接**：`prepRun_run` 出口态是 `Sum.inr (Sum.inr (some (0, hz)))`（`revTM` 的走段起点态），
   `prepRunTM.accept = Sum.inr (Sum.inr none)` —— 两者不等，`TM.seq` 的交接步打不着。
   补法：给 `revTM` 一个「走完就 `none`」的收尾变体，或一条格局级交接引理（`seq` 的语义放宽，
   只能用于记账，不能当真 TM 步）。
2. **一般档（`trace ≠ []`）**：`kick` 之后左带是 `hz^N ++ L0`（弃置区 + 外层左带），
   `mulTape` 第 2 步 `mulδ 2 = (3, hx, left)` 会往左多踩，`L0` 里若有 `ho` 会认错分隔符。
   所以一般档还需一台「清左带」机（或 `mulTape` 的空白填充稳健性引理）。
   `full_run` 只覆盖 `trace = []`、`L0 = []`（弃置区恰好一格）那一档。
3. `full_run` 的出口已经是 `countAux` 的入口形（`wall_run` 的交货形）；接 `skipMulTM`
   只差把 `c0 :: hm :: T` 尾巴按 `cfgIn` 口径记账。

## 4. 坑（下次照抄）

1. **深度嵌套 `Sum` 的状态空间**：`RoundH.QT ⊕ (ℕ ⊕ RevCellsH.QH)` 的 `DecidableEq` 实例合成默认打不通，
   要照 `PrepSeqH` 抄三行：`set_option maxHeartbeats 2000000` / `maxRecDepth 200000` /
   `synthInstance.maxSize 4096`。
2. **假设名别用 `hm`/`hg`**：它们与 `HeadTM3.hm`（`ΓH` 符号）撞名，`[hm]` 会被当成 `List.cons (1 ≤ m)`。
   本文件一律 `hq1 hm1 hg1`。
3. `replicate q hw = hw :: replicate (q-1) hw`：`rw [show q = q-1+1, List.replicate_succ]` 会把 `q`
   在 `q-1` 里也换掉 ⇒ 用 `cases q` + `simp [List.replicate_succ]`。
4. `run (k+1) c` 与 `run k (step c)` 是 **rfl**（定义就是后者），做「删掉一步」的换算不用引理。
5. `seq_run_nh` 的 `cm : Cfg Q₂` 是**后段**的状态类型（state 位随便填），不是前段的；
   嵌套串接时容易填错（填成 `Cfg ℕ` 就报 `Cfg (ℕ⊕ℕ)` 不符）。
6. `And P (定理名 …)` 里第二项要写**命题**，不能写定理（定理是证明，type 不是 `Prop`）——
   要拼合取就把第二段的 `∃ …` 原样抄一遍，再在证明里 `exact 定理名 …`。
