# L9b · B 路线（精确预算打印机）：接口落地 + 缺口定位

仓库：`projects/frontier/p-vs-np-lean`；新文件：**`PvsNP/ExactPrinter.lean`**（唯一新增 `.lean`）。
gate：`lake env lean PvsNP/ExactPrinter.lean` → **EXIT=0**；零 sorry / 零 admit；
axioms = `{propext, Classical.choice, Quot.sound}`（`accK_pow*` 只 `{propext}`）。

## 0. 一句话结论（先看这个）

**第 4 条做成了（作为归约），第 5 条只有条件版，第 1–3 条没做。**
本棒把 `PSPACE ⊆ OracleP codeOracle2` 的 B 路线压到**一条**打印义务上，并证明
「这条义务 ⇒ 主定理」；**义务本身（造那台吐 `1^{|x|^s.d + s.d}` 的机器）没有造**。
剩余工作**不是逻辑问题，是一台机器**（详见 §3 的三条实现路线与行数估计）。

## 1. 交付清单（`PvsNP/ExactPrinter.lean`）

| # | 名字 | 内容 |
|---|---|---|
| 1 | `PolyBoundedSteps` | 步数多项式界 `C·(n+1)^D`（与仓库 `PolyStep` 同形，单独定义避免名字冲突）|
| 2 | `polyBoundedSteps_succ` | 多跑一步仍多项式（§3 用它把打印步数抬成判定步数）|
| 3 | `PrintsExactQueryAt s g`（def）| **缺口的最锐形式**：OTM 在多项式步内停在**询问态**，缓冲**逐字等于** `codeQuery s x (g |x|)`；另带四条接口条件（`ask` 非停机态、`yes=accept`、`no=reject`、`accept≠reject`）|
| 4 | `PrintsExactQuery s`（def）| 目标口径：`g n = n^s.d + s.d` |
| 5 | `PrintedLang s g`（abbrev）| 打印机要判的语言 `{x | acc(s.M,x,g|x|)}` |
| 6 | **`exactQueryPrinterAt_of_prints`** | **主引理**：`PrintsExactQueryAt s g` ⇒ `ODecidesInTime M codeOracle2 (PrintedLang s g) (p.eval ·)`，`p = C·(X+1)^D + 1` |
| 7 | **`exactQueryPrinter_holds`** | `PrintsExactQuery s` ⇒ `PSPACE.ExactQueryPrinter s`（L6 定义的结构）|
| 8 | **`pspace_subset_oracleP_codeOracle2_of_prints`** | `(∀ s, PrintsExactQuery s) ⇒ PSPACE ⊆ OracleP codeOracle2`（**条件版**主定理）|
| 9 | `ExactPrinterGap` + `…_of_gap` | 同一条义务的具名版（交接卡引用用）|
| 10 | `padLen_printer_offByOne` | **为什么必须精确**：`∃ s x`，`padLen (s.d+1)|x|` 接受、`|x|^s.d + s.d` 拒绝（复用 `BudgetGap.ceTM`）|
| 11 | `accK_pow` / `accK_pow_one` | `HornerIter.accK n 0 k a = a·n^k`；`a=1` 时 = `n^k`（**机器验过的数值身份**：现成迭代件正好吐 `n^d`）|

### 主引理（第 6 条）证明骨架（真的只差「一步」）

`hpt : x ↦` 第 `T|x|` 步状态 = `ask`、缓冲 = `codeQuery s x (g|x|)`。于是

1. `haskA/haskR` ⇒ 询问态**不是**停机态 ⇒ `ostep` 走「问 oracle」那支：
   `orun (T+1) = M.answer c (codeOracle2 c.buf)`；
2. `hyes/hno` ⇒ 落点状态 = `if 答案 then accept else reject` ⇒ 第 `T+1` 步必停机；
3. `codeOracle2_codeQuery`（`CodeOracleRoute.lean`，点值等式）把答案换成 `acc(s.M,x,g|x|)`；
4. 停机后多跑不动（`OTM.orun_of_halted`），把 `T+1` 抬到 `p.eval |x| = C(|x|+1)^D+1`。

即：**打印机的语义部分完全免费，全部成本在「造出那一串」**。

## 2. 缺口已收窄成什么（这是本棒最重要的判断）

仓库现成的打印链（`Chain5/6` + `PadQueryOTM` + `CodeEmit`，已被 `CodePrinter.lean` 装成
`codePrinterOTM`）**已经会打印**

```
unary |x| ++ x ++ unary blkL.length ++ codeTail s        （= codeQuery s x blkL.length）
```

其中 `blkL` 是 `padChainTM` 造的连续非空白块（`PadProof.pad_run_shape`，`Chain3.lean:114`），
且只有**一个**性质不对：`blkL.length ≥ |x|^d`（**≥，不是 =**，`PowProof.finish_shape` 的长度是
`2·blk m b` 这种 2 的幂闭式）。

**所以 B 路线的全部剩余内容 = 一台机器，把输入 `x` 变成「连续非空白块，长度正好 `|x|^s.d + s.d`」。**
其余三段（`unary|x|`、`x`、`codeTail`）与 `padQuery` 的缓冲契约都已证。

三条硬证据：

* `grep -rn "replicate (n \^\|replicate (.*\^.*) hw" PvsNP/*.lean` → **空**：仓库没有任何
  「精确 `n^d` 块」的产出定理（只有 `≥ n^d` 的 `pad_run_shape`）。
* `grep -rn "mulU_run"` → `MulU.lean:1096`：`mulU` 给**精确**乘积
  `hw^a ++ hx ++ hw^b ↦ hz^{a+b+1} ++ hw^{a*b} ++ [hz]`，但它是 `TM ℕ ΓH`（状态 `ℕ`、字母
  `Fin 10`），且**吃右带空白**（`PadExact.mulU_pad_exact_refute`，`PadExact.lean:137`）——段搬运没白送。
* `HornerIter.accK`（`HornerIter.lean:65`）+ 本文件 `accK_pow_one`：迭代式 `a ↦ a·n+0` 走 `d` 轮
  = `n^d`，`runK_run`（`HornerIter.lean:98`）给了闭式落点 `roundIn (n^d) n (hzPrefix ++ L)`。
  **但 `runK_run` 是「函数级迭代」**：`iterStep` 由 `mulU / roundMove / addU / tmplReemit` 拼成，
  其中 `tmplReemit n`、`roundMoveSteps (a*n+c) n` 这些**步数是按输入长度刻的机器族**，
  不是一台 `TM (Fin k) (Fin m)`。把它变成一台机器，是 B 路线真正的工作量。

## 3. 三条实现路线（含缺件与估计行数）——下一棒从这里挑

### B-α 把 `HornerIter` 迭代变成一台 TM（吃掉现成乘法与加法的准确性）

缺件：

| # | 缺什么 | 现有零件 | 估计 |
|---|---|---|---|
| α1 | **单台 TM 的循环控制**：`while 计数器未耗尽 do 一拍`（一拍 = `mulU→roundMove→addU→tmplReemit`，四个子机的状态要嵌进一个 `Fin`）| `TM.seq`（`Seq.lean`）、`TM.seq_run_append_cfg_free`、`stampTM` | 300–500 行 |
| α2 | **段搬运**：`mulU` 输出 `hz^{a+b+1} ++ hw^{ab} ++ [hz]`，下一拍要把它当 `roundIn` 入口用 | `RoundMove`/`TmplReemit`/`Reemit*`/`DropSeg*`（D 线 30+ 文件）| 150–250 行 |
| α3 | **字母表/状态收口**：`TM ℕ ΓH` → `TM (Fin k) (Fin m)`（`Finitize.finitize` 要常数 `StateBounded`）；再包成 `OTM (Fin k) (ΓH=Fin 10)`（**注意**：`ExactQueryPrinter` 只要求 `OTM (Fin k) (Fin m)`，`m` 可自选 ⇒ **不需要转 Γ₅**）| `Finitize.lean:74`、`StateBounded`（`:35`）| 100–200 行 |
| α4 | 空间/步数账 + 与 `padQuery`/`codeEmit` 的缓冲拼接 | `PadQueryOTM.padQuery_run`（`:174`）、`CodeEmit.codeEmit_run`（`:108`）、`OSeqProof.run_oseq` | 100–200 行 |

合计 **650–1150 行**。风险：`tmplReemit` 的步数是按 `n` 刻的，**「一台机器」这一步可能真要重写**
那段迭代（那样就上浮到 1000+）。

### B-β 不用算术机：`d` 层嵌套循环直接用「块当计数器」+ 逐格发位（**推荐**）

思路：`n^d` = `d` 层全遍历的次数。第 `i` 层扫一遍长度 `n` 的块；最内层每次发 1 位。
总发位数 = `n^d`，总步数 `≈ n^d·O(n·d)` = 多项式（`d` 固定），空间 `O(n·d)`。
**不需要乘法、不需要复制、不需要 `padChain`**。代价：

| # | 缺什么 | 估计 |
|---|---|---|
| β1 | 一台 `OTM (Fin (f d)) Γ₅`：状态编码「层号 + 相位」，`δ` 按层号查表；字母表要能放下**每层一个标记符**（或每层一块独立区域）| 150–250 行 |
| β2 | 归纳式 run 引理：`pass_i` 的带形不变量（各层标记位置、已发位数 `= ∏_{j>i}`），对 `d` 归纳 | 200–350 行 |
| β3 | 与 `unary|x| ++ x` 前缀、`codeTail` 尾段拼接（`oseq` + 缓冲契约）| 80–150 行 |
| β4 | `+ d`（常数个额外 `true`）与步数多项式上界 | 30–60 行 |

合计 **460–810 行**，与交接卡 450–850 的估计一致。**难点**：多层标记会叠在同一格上
（外层格也会被内层标记）⇒ 要么字母表带 `2^d` 种组合，要么**每层用一块独立区域**（那就回到「复制
块」的问题，`DupTM2.dupTM2` 有 `1^a ↦ X^a # C^a` 但它的 run 引理是 `decide` 版，没有一般 `a` 版；
见 `DupTM2.lean:37`）。**先决定这一件事，再开工。**

### B-γ oracle 辅助计数（把乘法外包给 oracle）——不推荐

让机器逐位打印、每次问 oracle「三元组 `(a,b,c)` 是否 `a*b=c`」来决定何时停。省掉乘法机，
但**要造一台「乘法检查」`SpaceDecider`**（`Fin` 状态、正确性证明，≥ 400 行），且每轮查询串
要重打（`O(n^{2d})` 步，仍是多项式）。总价更高，只在 β 的标记问题解不开时才走。

## 4. 为什么不能拿 `padLen` / 单调性顶（本文件机器验过的反例）

`padLen_printer_offByOne`：`s = ⟨3,2,ceTM,0⟩` 时精确预算恒为 `1`，链上预算 `padLen 1 1 = 46`；
`ceTM` 在 46 下接受、在 1 下拒绝。即

```
acc(·, padLen) 是 acc(·, 精确) 的**过近似**，反方向假
```

⇒ `ExactQueryPrinter` 里的预算函数**不能**换成任何 `≥` 它的可打印函数，`g` 必须是 `n^d + d` 本身。
（与 `BudgetGap.naive_padLen_bridge_fails`（`BudgetGap.lean:80`）、`acceptsInSpace_not_mono_space` 一致。）

## 5. 交接口径（对交接卡逐条）

| 卡条目 | 状态 | 落点 |
|---|---|---|
| 1 `exactPrinterTM`（造机器）| **✗ 未做** | 接口已定死：`PrintsExactQueryAt`；机器=§3 的 β（推荐）或 α |
| 2 `exactPrinter_run`（逐字带形 + 步数）| **✗ 未做** | 依赖 1 |
| 3 `exactPrinter_space`（空间界）| **✗ 未做** | 依赖 1 |
| 4 `exactQueryPrinter_holds` | **✓ 做了（归约形式）** | `exactQueryPrinter_holds`、`exactQueryPrinterAt_of_prints` |
| 5 `pspace_subset_oracleP_codeOracle2` **无条件** | **✗ 只有条件版** | `pspace_subset_oracleP_codeOracle2_of_prints` / `…_of_gap`（前提 = `∀ s, PrintsExactQuery s`）|
| 6 `NOTES_L9B_PRINTER.md` | ✓ | 本文件 |

**下一步最小的可交付**（本棒摸清的**最短**路径，省一天工）：

1. **前缀段已经免费**：`Chain1.chain_emit_bits`（`PvsNP/Chain1.lean:173`，Γ₅）已经证出
   「位块 `ys` → 缓冲 `1^{|ys|} ++ [false] ++ ys.map bitOf`」，就是 `unary |x| ++ x`，
   出口形是 `⟨⟨⟨3, ys.reverse ++ [0], 0, []⟩, buf⟩`（头停在块后空白、块全在左带）。
   **不需要重造**（本棒 §2 说「已证」就是它，不是 `queryChainOTM` 那一整条）。
2. **预算段 = 在左带上再走一遍**：从那个出口往左走，每读一个非空白格发一个 `true`，
   撞空白后再补 `K` 个 `true` + 一个 `false` ⇒ 缓冲多出 `unary (|x| + K)`。
   一台 `Fin 6` 机器、遍历引理 `orun (|M|+1) ⟨⟨1, M ++ l, g, r⟩, pre⟩ = ⟨⟨1, l, 0, g :: M.reverse ++ r⟩, pre ++ 1^{|M|+1}⟩`
   （对 `M` 归纳，~40 行）。取 `K = 1` 就是 `d = 1` 的精确预算 `|x| + 1`。
3. **尾段免费**：`CodeEmit.codeEmit_run`（`CodeEmit.lean:108`）接 `codeTail s`。
4. **空输入守卫**：`chain_emit_bits` 要 `ys ≠ []`；`x = []` 时整个查询串是常数
   `[false] ++ [true] ++ [false] ++ codeTail s`，用 `codePrinterOTM` 那种「守卫态直接落」的写法补掉
   （~60 行，参考 `CodePrinter.lean:50` 的 `δ` 第一支）。

拼起来 ≈ **250–400 行**，产出 `PrintsExactQueryAt s (fun n => n + 1)`，于是
**`ExactQueryPrinter s` 对 `s.d = 1` 无条件成立**（再由 §4 转成
「弱口径 `O(n)` 空间见证的语言 ⊆ `P^{codeOracle2}`」这一条**真定理**，虽然只是切片）。
一旦这条拼通，B 路线只剩「把 `n+1` 换成 `n^d+d`」⇒ 就是 §3 的 β1/β2（≡ 精确块）。

## 6. 施工记录

* 只新增 `PvsNP/ExactPrinter.lean` + 本 NOTE；未改任何已存在 `.lean`。
* 为了让 `import PvsNP.PspaceOracle` 能过，跑了 `lake build PvsNP.PspaceOracle`
  （该模块 `.olean` 原本缺席；只编这一个模块，未跑全量 `lake build`）。
* 编译告警只有 `if_pos/if_neg` 系列 deprecation（仓库既有风格，不影响 gate）。
