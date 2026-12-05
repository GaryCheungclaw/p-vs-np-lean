# Williams 60% · M2d 下一步方案（2026-12-05）

设计线文档。只出方案：未改任何 `.lean`，未跑 `lake build`。事实来源是仓库 `grep` + 下面标出的 file:line；
另在 `/tmp/m2d_check.lean` 上单独试通了一条 10 行的新否定命题（未入库，见 §2-C0）。
基线 `ce976e2`。`lake env lean PvsNP/WilliamsHardened.lean` 本轮重跑 EXIT=0。

**一句话结论**：M2a–c 已经把语法、参数、复合代价都做出来了，但主定理的假设表**仍然是空真的**——
这次不在 `hFits`（M1f 已修），而在 `(hW, hEW')` 这一对。下一步该修接口，不该上 TC⁰。

## 1 M2a–c 的断点，哪些能直接接到下一条真引理

| 卡 | 落地 | 已机检（可引用的内容） | 真正的断点 | 能直接接的真引理 |
|---|---|---|---|---|
| **M2a** | `THRCircuit.lean`（356 行，`3d43252`） | `GateT` 六构造子（and/or/not/inp/thr/mod）、`eval`、`truthTable`、`thr_strictly_stronger`（单门 122 条 / 单调 ≤2 门 2863 条全枚举） | 无步数语义：`eval` 是结构递归，`bruteTHRSAT` 的代价只取 `size`；`CircuitT` 的深度是 `layers.length`，**空层电路恒 `false`**（不是恒等门） | `SavingSolver (THRClassD 1) k` 的非空实例（只当反空真护栏，见 §2-A） |
| **M2b** | `BreakpointScan.lean`（489 行，`d30127a`） | `breakpoint_characterization`：`ChainRuns d k c ↔ 1≤k ∧ c=1 ∧ 3≤d`（`:260`）；`chainRuns_311`；`witness_is_the_311_point`（`:303`） | `d` 是**规模指数**（`SrC c n = n^(c+2) ≤ (n^c)^d`，`:74/:86`），**不是电路深度**；`c≥2` 必断是**仓库 NEXP 定义**的产物——`NEXP NT L := ∃k, NT (2^(n+k+1))`，而 `nexp_in_fast_two` 证它无条件 `⊆ NTIME(2^(n²)/n²)` | `minimal_point` + `hCost_general`（把 k 的门槛写成显式函数，见 §2-B） |
| **M2c** | `ThrComposition.lean`（412 行，`c56e6f8`） | `compose_preserves_saving`（内层 `k+1` ⇒ 外层 `k`，`:280`）、`orCost_le`、`k1_composition_no_saving`（`:300`） | 只对「逐叶枚举」复合模型成立；`SYMComp` 的可满足性被归约成 OR 的可满足性，**对称门本身没有独立算法** | `thr_tower_upper`：d 层衰减恰为 `k−d`（= `depth_needs_saving` 的真语法实例） |

两处勘误（可直接核对）：
1. `QUEUE_AUTO.md` 把 **M2c 记成「IKW 精确化」**，但 `c56e6f8` 的实际内容是 `ThrComposition`；IKW 的精确化在 `EasyWitnessConcrete.lean`（M1c）。
2. Williams 链（`WilliamsArith` / `WilliamsHardened` / `BreakpointScan` / `ThrComposition` / `TC0Barrier` / `TC0Requirements`）**都不在 `verify_all.sh` 的 62 项固定清单里**，只有全库逐文件审计覆盖 → 没有回归护栏。

## 2 三个候选

### A（TC⁰ 尝试）把三堵墙落到真语法

```lean
def THRClassD (t : Nat) : RouteWilliams3.CircuitClass          -- Σ d ≤ t, CircuitT n d
theorem thrFlat_sat_iff (n : Nat) (c : CircuitT n 1) (h1 : c.layers.length = 1) :
    (∃ x : List Bool, x.length = n ∧ c.eval x = true) ↔ (阈值 w ≤ n)
theorem thrFlat_solver (k : Nat) (hk : 1 ≤ k) : SavingSolver (THRClassD 1) k
theorem thr_tower_upper (k d : Nat) (hdk : d ≤ k) (n : Nat) (T : Tower (THRClassD 1) n d) :
    T.cost (thrFlat_solver k).time ≤ 2 ^ n / (n + 2) ^ (k - d)
```

依赖：`THRCircuit` / `ThrComposition` / `SavingDecay` / `OptimalDepth`。**400–700 行**。
死点：(1) `CircuitT` 没有取反的输入字面量，单门阈值 SAT 退化成 `w ≤ n`，算法无内容；
(2) `SavingSolver.time` 是**声明字段**、不与 `decide` 挂钩，所以「0 步判定」合法——
这条定理说的是声明成本模型，不是计算（`ASSESSMENT_DEPTH4` §2 第 1 条）；(3) 只出**上界**，
任何「TC⁰-SAT 不能更快」的读法都是假定理。

### B（参数断点具体化）

```lean
theorem minimal_point {d k c : Nat} (hc : 1 ≤ c) (h : ChainRuns d k c) : 3 ≤ d ∧ 1 ≤ k ∧ c = 1
theorem hCost_general (k n : Nat) (hk : 1 ≤ k) (hn : k * k + 11 ≤ n) :
    n + n + 2 ^ n / (n + 2) ^ k ≤ 2 ^ n / n
theorem k_not_a_time_breakpoint (k n : Nat) (hk : 1 ≤ k) (hn : 11 ≤ n) :
    n + n + 2 ^ n / (n + 2) ^ k ≤ n + n + 2 ^ n / (n + 2) ^ 1
```

依赖：`BreakpointScan` / `WilliamsHardened`（`cost_fits`、`sq_mul_le_two_pow`，目前只有 `k=1, N₀=11`）。
**150–300 行**。死点：闭式 `N(k)` 猜错（`k=2..6` 现在只有 `#eval`，必须先代数字验，否则必翻车）；
`(n+2)^k` 的归纳需要 `(1+2/n)^k ≤ 2` 型不等式；把「k 越大界越松」误读成「k 是断点」。

### C（Easy witness 接口修复）★ 推荐

**C0（30–60 行；已在 `/tmp` 试通，未入库）**：

```lean
theorem fixedW_pair_unsat :
    ¬ ∃ (W : Nat → List Bool → List Bool → Prop) (d : Nat) (Sew : Nat → Nat),
        WitnessSystem NTToy W ∧
        (∀ (L : BinLang) (n : Nat) (x : List Bool), x.length = n → L x →
          ∃ e : ACC0Concrete.Circuit n d, ACC0Concrete.Circuit.size e ≤ Sew n ∧
            W n x (ACC0Concrete.truthTable e))
```

证明只有 10 行：`hEW' trueLang 0 []` 造出见证，直接撞 `no_witnessSystem_with_witness`
（`EasyWitnessConcrete.lean:102`）。**含义：`williams_acc0_hardened` 在 `NTToy`（以及任何同时含 `Σ*`、`∅`
的 NT，含真实 NEXP）上假设表不可满足，主定理仍是空真**——`hardened_nonvacuous` 只逐条给了模型，
没有给过 `hW` 与 `hEW'` 的联合模型（联合模型不存在，否则定理为假）。

**C1（250–400 行）**：

```lean
theorem williams_acc0_hardened_L
    (d : Nat) (NT : (Nat → Nat) → BinLang → Prop)
    (W : BinLang → Nat → List Bool → List Bool → Prop)
    (Sew Sr : Nat → Nat) (N₀ : Nat)
    (hW : WitnessSystemL NT W)
    (hEW : EasyWitnessCircuitsL (ACC0Concrete.toCircuitClass d) NT W (fun n => n) Sew)  -- = IKW
    (hRed : SuccinctRefutationL (ACC0Concrete.toCircuitClass d) W (fun n => n) Sew Sr)
    (hAlg : WilliamsConcrete.ConcreteACCSATAlgorithm d)
    (hSize : ∀ n, N₀ ≤ n → Sr n ≤ hAlg.sizeLimit n)
    (hFits : WilliamsArith.HFitsPure Sew 1 N₀)
    (hCost : ∀ n, N₀ ≤ n → n + Sew n + hAlg.time n ≤ 2 ^ n / n)
    (hGuess : GuessAndSolveEvCost NT (ACC0Concrete.toCircuitClass d) (fun n => n))
    (hTier : ¬ WilliamsEngine.InFastEv NT (fun n => 2 ^ n / n)) :
    ¬ RouteWilliams3.NEXPSubsetC NT (ACC0Concrete.toCircuitClass d)
```

依赖：`EasyWitnessConcrete`（`witnessSystemL_machine:156`、`ikw_iff_easyWitnessCircuits:219`、
`williams_acc0L:380`）、`WilliamsHardened`（`engine_of_solver_cost`）、`WilliamsConcrete`。
死点：(a) 不能直接复用 `williams_acc0L`——它的 `hTier` 是 `NEXPTierGapEv`（全 c），
`WilliamsHardened` §1 已机检为假，必须自己重走 c=1 + 成本的引擎；(b) `SuccinctRefutationL` 与
`SuccinctRefutationConcrete` 的 `W` 签名不同，`succinctRefutation_bridge` 不适用，要重做 60–100 行；
(c) 非空真证书只能逐条给，**这一点必须写进文件头**，否则下一轮还会把「逐条有模型」当成「联合可满足」。

**C2（真数学，800–1500 行，两周内不建议）**：IKW 的非平凡实例 = `BitLangInNE` / `PairBitLangInNE`
（`EasyWitnessDag` 头部点名的两个缺口）。死点：`NondetTM` 没有「从运行轨迹抽见证 + 字典序最小」的转移表编码。
补一条更正：`truthTable_getElem`（`ACC0Concrete`）已机检，`ASSESSMENT_DEPTH4` §2 第 4 条「语义桥缺失」
对**具体** `ACC0Concrete.Circuit` 已过期，只剩抽象 `CircuitClass` 那一层。

## 3 三类事实（引用时按这张表写，不许混）

| 类别 | 内容 |
|---|---|
| **已机检** | §1 表内全部；另 `acc0_no_parity_of_depth`（`ACC0NoParity:125`）、`no_acc0_parity_at_1025`（`:176`）、`acc0_no_parity_of_depth_binMod`（`ACC0ModBinaryCircuit:220`）、`degree_le_of_depth_binMod`（`:173`）、`deg_le_two_pow_depth`（`CircDegreeDepth:160`）、`mod3Fn_eq_degree_two`（`ModThreeDegreeClose:269`）、`degree_lower_bound_route_dead`（`:310`）、`brute_does_not_save`、`three_walls`、`tierGapEv_unsat`、`no_witnessSystem_with_witness`、`ewUncond_strictly_stronger_than_ikw` |
| **文献** | `NEXP ⊄ ACC⁰`（Williams 2011/2014，`references.md` 有 DOI）；`PARITY ∉ AC⁰`（FSS81/Håstad86）、`MOD₃ ∉ AC⁰[2]`（Smolensky87）——本库**未收录**；IKW02 只有条目、未读原文；Ren–Williams 2024 `references.md:67` 标「Crossref 无匹配」→ 按**未核对**处理 |
| **未证／计划** | `FastTHRSAT`（=`NoFastTHRSAT` 的否定，公开问题）；`PARITY ∉ ACC⁰∘THR`（本库连陈述都没有）；C0/C1/C2 一个都没入库；「(3,1,1) 唯一可行点」中 `c=1` 那一半是**仓库 NEXP 定义**的推论，不是关于真 NEXP 的定理 |

口径提醒（写论文时必须带）：仓库的 `NEXP` 是 `NTIME(2^{n+O(1)})`，比文献 NEXP（`∪_c NTIME(2^{n^c})`）小，
所以已机检链的结论应写成「该 NEXP₁ ⊄ ACC⁰」，弱于 `[Wi11]`。

## 4 一句判断

**两周投 C0→C1**：它是唯一能把主定理从「假设表自相矛盾」救成「IKW + ACC⁰-SAT ⇒ 分离」的一步，
且每步都有明确降级（C0 必成，30–60 行；C1 若卡在 `W` 签名桥，降级为一份精确的接口不匹配报告，仍是可交付物）。
A 只产声明式上界、B 只是账；两者留作 C1 的副产物（B 的 `hCost_general` 顺手可补）。
