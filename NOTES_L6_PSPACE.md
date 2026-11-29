# L6 · `PSPACE ⊆ OracleP codeOracle2`

仓库：`projects/frontier/p-vs-np-lean`；文件：`PvsNP/PspaceOracle.lean`（253 行，13 定理，零 sorry）。
HEAD 起点 `742e592`（L5 收口）。

## 0. 一句话（先看这个）

**第 2 条没做到无条件成立；第 1 条（`PSPACE ⊆ DSPACEStrict`）没证出来。**
原因是它等价于**一台机器**（「clocked 解释器」），不是语义搬运能绕过的。
本棒把路线压到**一条显式义务**上，并把义务写成最省心的两种形状（§4 / §5），
剩下的是机器工程，不是逻辑问题。

## 1. 自查（交接卡要求的 grep）

```
grep -rn "PSPACE ⊆ OracleP\|dspaceStrict_subset\|DSPACEStrict_subset_OracleP" PvsNP/*.lean
```
只有三处相关结论：

| 定理 | 位置 | 说明 |
|---|---|---|
| `DSPACEStrict_subset_PSPACE` | `ClockStrict.lean:42` | **反方向**（严格 ⊆ 弱） |
| `DSPACEStrict_subset_OracleP_codeOracle2` | `CodeOracleStrict.lean:369` | ✅ 已绿，前提是 `hs : InSpaceStrictly`（`:307`）|
| `PSPACE ⊆ OracleP codeOracle2` | **无** | 本棒的目标 |

另外 `SliceOAssemble.lean:20-22` 早就写过这句话：「方向经 `DSPACEStrict ⊆ PSPACE` 接不到 `PSPACE ⊆`」。

## 2. 交付清单（`PvsNP/PspaceOracle.lean`）

| # | 定理 | 内容 |
|---|---|---|
| 1 | `haltsInSpace_of_accepts` | `acceptsInSpace = true` ⇒ `HaltsInSpace`（弱口径**只缺拒绝侧**停机）|
| 2 | `inSpaceStrictly_iff` | `InSpaceStrictly ↔ InSpaceWeakly ∧ ∀ x, HaltsInSpace` |
| 3 | `pow_add_le_pow_add` | `a ≤ b ⇒ n^a + a ≤ n^b + b`（含 `0^0 = 1` 边界）|
| 4 | `dspaceStrict_raise_index` | 严格见证的指数 `d ↦ d' ≥ d` 语言不变（**空间指数随便抬**）|
| 5 | `PSPACEHalting`（def）| 缺口义务的语义形式：每个 PSPACE 语言都有**全停机**见证 |
| 6 | `pspace_subset_dspaceStrict_iff` | `PSPACE ⊆ DSPACEStrict ↔ PSPACEHalting` |
| 7 | `mem_dspaceStrict_of_halting` | 给定 `TM (Fin k) (Fin m)` + `d`，在 `n^d+d` 内处处停机且判 `L` ⇒ `L ∈ DSPACEStrict` |
| 8 | `mem_dspaceStrict_of_clockedRun` | **clocked 运行 ⇒ DSPACEStrict**（四条账面：空间/停机/`configCount` 预算/判定）|
| 9 | `pspace_subset_oracleP_codeOracle2_of_dspaceStrict` | **主定理**（前提 = 第 1 条）|
| 10 | `pspace_subset_oracleP_codeOracle2_of_haltingWitness` | 主定理（前提 = `PSPACEHalting`）|
| 11 | `pspace_subset_oracleP_codeOracle2_of_clockedMachine` | 主定理（前提 = 「每语言一台全停机机」）|
| 12 | `pspace_subset_oracleP_codeOracle2_of_clockedRun` | 主定理（前提 = 限步仿真机 + 四条账面）|
| 13 | `ExactQueryPrinter` + `pspace_subset_oracleP_codeOracle2_of_exactPrinter` | **另一条同价路线**：打印机吐精确预算 ⇒ 主定理（**不要停机口径**）|
| 14 | `codeOracle_collapse_of_strict` | 接 `CodeOracleRoute.codeOracle_route_of_slice`：整条坍缩路线只剩两条具名义务 |

**出口规格对照**：主定理的前提 `PSPACE ⊆ DSPACEStrict` 正是交接卡第 1 条的结论；
`PSPACEHalting` / clockedRun 两版是它的**拆解**（都 ⇔ 严格口径，见定理 6、8），
不是新假设。检验：`lake env lean PvsNP/PspaceOracle.lean` → EXIT=0，无 sorry，
axioms = `{propext, Quot.sound, Classical.choice}`。

## 3. 第 1 条为什么化不动（四条路，逐条排除）

### 3.1 不能「直接用同一台见证机」
`PSPACE` 的见证只在**接受侧**有预算内停机；`x ∉ L` 时允许永不停机 / 越界返回 `none`。
`DSPACEStrict` 要 `HaltsInSpace` 两边都成立，所以必须**换机器**（空间指数可以变，见定理 4）。

### 3.2 `ClockStrict.tableTM_strict_decides` 帮不上
`ClockStrict.lean:97` 的前提就是 `h : InSpaceStrictly M L S` —— 拿它证 `InSpaceStrictly` 是循环。
它解决的是「严格见证被解释成表驱动机后仍然严格」，不是「弱 ⇒ 严格」。

### 3.3 `tableTMOf` 不能当 `SpaceDecider`
`Clock.tableTMOf : TM (Fin k) (Fin m) → TM ℕ ℕ`：状态与字母表都成了 `ℕ`。
`Finitize.finitize`（`Finitize.lean:74`）只能 `TM ℕ ΓH → TM (Fin k) ΓH`，
且要 **常数** `StateBounded M k`（`:35`）。表驱动机的字母表是 `ℕ`，桥接不过去。

### 3.4 不能把整个配置塞进状态
`TM` 允许无限状态（`UniversalSim.lean` 的「空心性」），但 `SpaceDecider` 要 `Fin k`；
`StateBounded` 是**与输入无关**的常数界，装不下随 `n` 增长的配置/计数器。
所以「状态里放配置」这条路在 `SpaceDecider` 口径下不成立。

### 3.5 「问 oracle 同一台机器」本来不需要停机 —— 但需要**精确预算**
`codeOracle2` 的点值等式（`CodeOracleRoute.lean` `codeOracle2_codeQuery`）是
`codeOracle2 (codeQuery s z S) = true ↔ acceptsInSpace s.M z S = true`：
预算写多少就答多少。所以只要打印机吐 `S = |x|^s.d + s.d`，**弱口径直接够**，不需要停机。
问题在链上预算 `padLen (s.d+1) |x|` **超预算**，而「大预算 ⇒ 小预算」是假的：
`BudgetGap.naive_padLen_bridge_fails`（`BudgetGap.lean:69`）给了具体反例
（`ceTM`：预算 1 拒、预算 46 收）。这就是本缺口存在的全部原因。

## 4. 缺口清单 A：clocked 解释器（补第 1 条的正路）

目标（接口已经由本文件 `mem_dspaceStrict_of_clockedRun` 定死）：造一台 `TM (Fin k) (Fin m)`，
输入 `x`，跑 `steps |x|` 步（`steps` 取 `configCount k m (|x|^d+d)` 就够），全程空间 `≤ |x|^d + d'`，
停机后 `state = accept` ⟺ `x ∈ L`。空间多项式、时间指数级都行（`DSPACE` 不管时间）。

| # | 缺什么 | 现有零件 | 缺的量 |
|---|---|---|---|
| A1 | **从带子解出 `TMData`**（`k,m,d,start,accept,reject,blank,inp,表`）| `SpaceEnum.spaceDeciderOf` / `encodeData`（codec 已证往返）；`DecodeState` / `DecodeSym` / `Lookup5` / `SetStateTM` | Nat.unpair 一元算术 + 整段装配：**~400–800 行** |
| A2 | **二进制步数计数器到 `configCount`** | `CountBits` / `LogTM` / `CntFullUncond` / `CountedLog`（零件全在）| 「装进同一台机 + 进位到指数长度」：**~200–400 行** |
| A3 | **表驱动单步 + 停机检测** | `UnivKernel`（语义：`stepData`/`runData`）；P 线 `UniformStep` / `StepUniformH` / `UniformStepFinal`（物理单步在造）| 收口 + 与本机符号表对齐：**~200–500 行** |
| A4 | **空间账**（`≤ n^d+d'`）| `SpaceAccount` / `SpaceBoundTM` / `SpaceLedger` | 逐段账：**~100–200 行** |

合计 **900–1800 行，跨 6–10 个文件**。判断：**不要从零开工** —— A3 与 P 线
（`NOTES_P17`/`P18`/`P30`/`P31` 那批 `UniformStep*`）是同一台机器，等 P 线收口再接最省。
套接口：机器造好后，用 `mem_dspaceStrict_of_clockedRun` 一次性落 `DSPACEStrict`；
若只给 `PolyStep space`（不给显式 `d`），用 `PolyInterface.spaceDecider_d_of_configFit`（`:100`）
先取 `d`，再用 `Clock.haltsInSpace_of_haltsInTime`（`:97`）补 `HaltsInSpace`。

## 5. 缺口清单 B：精确预算打印机（绕开停机口径，可能更短）

目标：对给定 `s : SpaceDecider`，造多项式时间 oracle 机，吐出
`codeQuery s x (|x|^s.d + s.d)`（内容三段：`unary |x| ++ x ++ unary S ++ codeTail s`）。
本文件 `ExactQueryPrinter` + 定理 13 已证明「有这个 ⇒ 主定理」。

| # | 缺什么 | 现有零件 | 缺的量 |
|---|---|---|---|
| B1 | `1^{|x|}`（一元长度）| `LenPrinter` / `ChainFrontUnary` | 已有，只需接口：**~50 行** |
| B2 | `1^{n^d}`（**精确**幂）| `MulU.mulU_run`（`:1096`，精确 `hw^{a*b}` + 步数）；`HornerUnary.horner_chain`（求值骨架）| 「迭代 `d−1` 次乘法 + 布局对接」：**~300–600 行** |
| B3 | 拼 `codeTail s`（常数尾）| `CodeEmit.codeEmitOTM`（发射器已证）| 接 `oseq` 并核 buffer：**~100–200 行** |

合计 **~450–850 行**，但要读懂 `CountedChain` / `Chain6` 的 `QsC` 状态与带子形状（耦合深）。
优点：**完全不碰停机口径**，也不需要新的解释器；缺点：`d` 是变量，得做成「按 `s.d` 展开」。

## 6. 结论 / 交接口径

* **第 2 条**：条件版成立（定理 9–12、13），无条件版**没有**。
* **第 1 条**：没证；`pspace_subset_dspaceStrict_iff` 证明它 ⇔ `PSPACEHalting`，
  即「每个 PSPACE 语言有一台全停机见证」——这台机器不存在于仓库。
* **缺口条数**：**2 条路线，各 1 台机器**（A：clocked 解释器 900–1800 行；B：精确预算打印机 450–850 行）。
  数学上**没有**第二条更便宜的缺口；`BudgetGap` 的反例否掉了「链上预算直接桥」。
* **谁接**：若 P 线（`UniformStep*`）先收口，走 A（直接吃 `mem_dspaceStrict_of_clockedRun`）；
  若想避开解释器，走 B（先证 `ExactQueryPrinter`，主定理零额外成本）。
* **下游**：`codeOracle_collapse_of_strict`（定理 14）已经把坍缩路线写成
  「`PSPACE ⊆ DSPACEStrict` + `SliceGapFor codeOracle2` ⇒ `∃ A, P^A = NP^A`」，
  不再需要动 `CodeOracleRoute` / `SliceOAssemble`。
