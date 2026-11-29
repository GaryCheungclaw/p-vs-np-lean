# NOTES_D2_FRONTUNARY · D2 第一段后半交接卡（2026-11-29）

**一句话**：前端机的**第一相**做成了真机——`unaryTM` 把 `TM.init x` 在 `2|x|+4` 步内变成
`⟨accept, [], some false, 1^{|x|} ++ [none]⟩`（切题、零 sorry、不停机、`decide` 真跑），
并把「`ChainFront` 前一半」固定成接口 `FrontHalf`。剩的是 **Horner 求值**（`1^n ↦ 1^{q.eval n}`）
与 **计数器/表段铺设**——两截都给了精确入口/出口。

## 1. 本段交付（`PvsNP/ChainFrontUnary.lean`，448 行，绿）

| 名字 | 内容 |
|---|---|
| `unaryTM : TM (Fin 6) (Option Bool)` | 字母表与整链一致；`inp = some`、`blank = none`；6 状态（0 走到左空白 / 1 写标记 `0` / 2 右扫改写 / 3 回扫 / 4 接受 / 5 拒绝） |
| `unarySteps x = 2 * |x| + 4` | **闭式步数**（D1 主定理 `p x + 1 + N` 直接吃） |
| **`unaryTM_run`** | **主定理**：`run (unarySteps x) (init x) = ⟨4, [], some false, 1^{|x|} ++ [none]⟩` |
| `unaryTM_blank` / `unaryTM_inp` | `blank = none`、`inp = some`（接 `TM.seq`） |
| `rewrite_run` / `return_run` | 右扫 / 左扫两个相位的**整段真跑**（所有中间步都能算） |
| `rewrite_state` / `return_state` | 两个相位的**状态轨迹**（不停机的原料） |
| **`unaryTM_noHalt`** | **交接前不停机**（一般 `x`，接受侧也证了，不是只证拒绝侧）：`j < p x ⇒ 状态 ≠ 4 ∧ ≠ 5` |
| `UnaryEntry k` / `unaryTM_front` | 出口 ↔ 一元块入口 `⟨[], some false, 1^k⟩` 的 `PaddedTape`（q=1） |
| **`FrontHalf` / `unaryTM_frontHalf`** | 把 `ChainFront` 的 `blank` / 出口带形（对 `UnaryEntry`）/ 不停机 三字段固定成结构 + 实例 |
| `unaryTM_run_zero/one/two` | **内核 `decide`** 真跑：`|x| = 0,1,2` 三条（不是 `native_decide`） |

公理：`propext` / `Quot.sound` / `Classical.choice`（`#print axioms` 已贴在文件尾）。
**没改**任何已有 `.lean`；只 `import PvsNP.EnumChainFull` 与 `PvsNP.Counter`。
⚠️ 准备：`PvsNP/EnumChainFull.olean` 当时**不在 `.lake/build` 里**（`.lean` 在、olean 丢了），
我用 `lake env lean -o .lake/build/lib/lean/PvsNP/EnumChainFull.olean PvsNP/EnumChainFull.lean`
原地重生成了一次（源文件一字未改，2.9 s，重生成后 axioms 与 D1 交接卡一致）。没有跑 `lake build`。

## 2. `ChainFront` 已满足到哪（逐字段）

| `ChainFront` 字段 | 状态 |
|---|---|
| `P : TM QP (Option Bool)` | ✅ `unaryTM` |
| `P.blank = none` | ✅ `unaryTM_blank` |
| `p x` 闭式 | ✅ `2|x| + 4` |
| `P.run (p x) (P.init x) = ⟨P.accept, L, a, R⟩` | ✅ 逐字（`unaryTM_run`） |
| `∀ j < p x, 状态 ≠ accept ∧ ≠ reject` | ✅ `unaryTM_noHalt`（一般 `x`） |
| `PaddedTape (entryTape B l (mOf x)) ⟨L,a,R⟩` | 🟡 **只到一元块**（`UnaryEntry (|x|)`）。到 `entryTape` 还差 `mOf` 的求值 + 计数器 + 表段（§3） |
| `mOf` | ❌ 下一站（Horner） |

## 3. 下一站的**精确接口**（两截）

### 站 H（Horner 乘法链）：`1^n ↦ 1^{q.eval n}` — 估 400–700 行

- **入口带形**（本段出口 = 它的入口，`PaddedTape` 意义上，q=1）：
  `⟨H.start, [], some false, 1^n ++ rest⟩`（头在标记 `0` 上，块在右边，远端可多空白）。
  即 `PaddedTape (UnaryEntry n) (tap (.))` 就够，不必逐字。
- **出口合同**：`H.blank = none`、`H.inp = some`，且
  `H.run (hsteps coeffs n) ⟨H.start, [], some false, 1^n ++ rest⟩ = ⟨H.accept, [], some false, 1^{polyEval coeffs n} ++ rest⟩`
  （`rest` 原样保留 ⇒ 可以直接接下一站；`polyEval` 用 `PvsNP.EvalPolyTM.polyEval`，`foldr` 语义）。
- **前提**：`1 ≤ polyEval coeffs n`（链要 `hm : 1 ≤ mOf x`）⇒ 真实例把「`q.eval |x| ≥ 1`」写进 `dom`。
- **现成件**：`polyEval` + `polyEvalSteps`/`polyEvalSpace`（语义与步数闭式，`EvalPolyTM.lean:51/86`）；
  `mulTape`（`CntRefill3H` 的 `hw^q ho hw^m ho hw^g ho T` → 乘积）、`addG_run`（加常数）、
  `mulTM/tabTM`（`ArithTM`，消耗式）、`dupTM`（`1^a ↦ 2a`，但 `Γ₄`，要移植到 `Option Bool` ≈120 行）。
- **已知卡点（D1 已记录，仍在）**：乘法相需要「先把 `acc` 段 `o^n z` 铺出来」= **一元块 materialize 成 k 份**；
  `dupTM` 只有倍增、`tabTM/mulTM` 是消耗式。站 H 的真实工作量主要在这台「复制机」。

### 站 C+T（计数器 `0^m` + 表段抄写 + 头归位）— 估 550–900 行

- 入口：`⟨C.start, [], some false, 1^m ++ rest⟩`（= 站 H 出口）。
- 出口必须 `PaddedTape` 到 `entryTape B l m`，即
  `⟨chainTM.start, [], some true, 1^{m-1} ++ [some false] ++ tab ++ 0^m⟩`，其中 `tab = l.flatMap CodeBits.unary`。
- 需要的三小件：①`1^m → 1^m 0 0^m`（把一元块复制成 `0` 计数器，`dupTM` 同族，改写成 `some false`）；
  ②`tab` 抄写（`l` 是常数列表 ⇒ 可做成参数化抄写机，`unary` 见 `CodeOracle.lean:50`）；
  ③**头从标记挪到第一个 `1`**（右移一格：`CntRefill3H.srTM` 就是干这个的，可直接用，含 `sr_run`）。
- 拼好后：`FrontHalf`（本段）+ `H` + `C+T` 三段 `TM.seq`，`mOf := fun x => polyEval coeffs |x|`，
  立刻可填 D1 的 `ChainFront`，`chainFront_accept_iff` 直接给「真实实例上判定 ⟺ 被拒候选」。

### 空间账（前端自己的 30–60 行）

`unaryTM` 的带子长度 ≤ `|x| + 2`（右扫不涨、左扫不涨、只多一个标记格），
即 `≤ 2·(|x|+1)^1`，可直接对上 D1 §4 的 `Cs = 2, Ds = 1`（因子 2 吸收）。
要用 `Cfg.space` 写一条 `unaryTM_space_le`；本段没写（不是阻塞项）。

## 4. 诚实清单

1. 本段只做**一元物化**。`1^{|x|}` 到位 ≠ `m = q.eval |x|` 到位；后者是站 H 的活。
2. `FrontHalf` 是**我自己起的名字**（不是 D1 的 `ChainFront` 的字段），用意是让下一站能直接
   `refine ⟨…⟩` 填另外两字段；它不影响 D1 的任何定理。
3. 出口带形是 `some false`（标记 `0`）**在头**、`1^{|x|}` 在右、远端一格空白。
   下一站若想「头直接在一元块第一个 `1` 上」，需要 `srTM` 那一步（1 步，已有零件）。
4. 本段所有 `decide` 都是**内核** `decide`（公理表干净，无 `Lean.ofReduceBool`）。
