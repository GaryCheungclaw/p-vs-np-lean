# FINAL_CLAIM_AUDIT — `FINAL_CLAIM.md` 逐条机检核对

- 审计对象：`FINAL_CLAIM.md`（2026-12-06 22:28 版，2949 B，43 行）
- 代码基线：`PvsNP/*.lean`，HEAD `39af2c4`
- 工具：Lean **v4.35.0**（`lean-toolchain`）+ mathlib `v4.35.0`；命令 `lake env lean`
- 方法：**不采信文件注释**。逐条写 `#print axioms <全名>`，原样记录输出；另用 `grep` 逐文件数 `native_decide`；对 4 个原本没有 `.olean` 的模块先 `lake build` 再查（否则 `import` 直接失败）。
- 本报告只读：未改 `FINAL_CLAIM.md`，未改任何 `.lean`；临时核对文件只在 `/tmp`。

## 0. 环境与工程发现（影响可信度，先记三条）

| # | 发现 | 证据 |
|---|---|---|
| E1 | `ParityDnfTight`、`ParityCnfLower`、`ACC0BinaryXor`、`HakenTwoXBarrier` 四个模块**原本没有 `.olean`**；任何 `import PvsNP.<模块>` 的消费者会直接报 `object file ... does not exist`。也就是说这几条此前**无法被 import 级核对**，只能靠读注释。本轮已 `lake build` 补上（9111 jobs，51s）。 | `lake env lean` 报 `object file .../PvsNP/ParityDnfTight.olean does not exist` |
| E2 | `bgs_separation` 在**同一命名空间 `PvsNP` 下有两条**：`Verifier.lean:75`（无条件）与 `RouteBGS.lean:120`（带 `BGSDiagonalization` 前提）。两份不能同时 `import`。 | `import PvsNP.Verifier` + `import PvsNP.RouteBGS` → `error: environment already contains 'PvsNP.bgs_separation'` |
| E3 | 另有一份独立第二证明 `PvsNP.bgs_separation_unconditional`（`BGSStage.lean`，`∃ A : Oracle, OracleP A ≠ OracleNP A`），与主引用**同公理、无前提**。主结论第一句因此有两份互不依赖的机检背书。 | 见 §2.1 输出 |

## 1. 总表（15 条：FINAL_CLAIM 直接引用 11 条 + 关联/兜底 4 条）

公理一栏是 `#print axioms` **原样输出**。`native_decide` 一栏：全部为「否」，且 `#print axioms` 未出现 `Lean.ofReduceBool` / `Lean.trustCompiler`（见 §3）。

| # | FINAL_CLAIM 引用 | 实际声明位置 | 真实命题（节选，逐字） | 前提 | `#print axioms` 实测 | 判定 |
|---|---|---|---|---|---|---|
| 1 | `bgs_separation`（L11） | `PvsNP/Verifier.lean:75` | `∃ B, OracleP B ≠ OracleNP B` | 无 | `[propext, Classical.choice, Quot.sound]` | **无条件** ✅ |
| 2 | `barrier_pair_of_sliceGap`（L12） | `PvsNP/BarrierWitness.lean:114` | `SliceGapFor codeOracle2 → (∃ A, OracleP A = OracleNP A) ∧ (∃ B, OracleP B ≠ OracleNP B)` | `SliceGapFor codeOracle2` | `[propext, Classical.choice, Quot.sound]` | **条件式**（前提未证） ✅ |
| 3 | *（文档未引）* | `PvsNP/CollapseExactD0Final.lean:388` | `pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2` | 无 | `[propext, Classical.choice, Quot.sound]` | **无条件** ⚠️ 漏引 |
| 4 | `parity_dnf_exact`（L19） | `PvsNP/ParityDnfTight.lean:173` | `(parityDNF n).length = 2 ^ (n - 1)` | `hn : 0 < n` | `[propext, Classical.choice, Quot.sound]` | 无条件（除 `n ≥ 1`） ⚠️ |
| 5 | *（关联）* | `PvsNP/ParityDnfTight.lean:179` | `parity_size_exact : size (parityDNF n) = n * 2 ^ (n - 1)` | `hn : 0 < n` | `[propext, Classical.choice, Quot.sound]` | 同上 |
| 6 | `parity_cnf_sharp`（L20） | `PvsNP/ParityCnfLower.lean:380` | `(∃ φ, φ 算 PARITY ∧ φ.length = 2^(n-1)) ∧ ∀ φ, 算 PARITY → 2^(n-1) ≤ φ.length` | `hn : 0 < n` | `[propext, Classical.choice, Quot.sound]` | 无条件（除 `n ≥ 1`） ⚠️ |
| 7 | `parityCNF_tight`（L20 括注） | `PvsNP/ParityCnfLower.lean:374` | 上界 + 正确性：`∀x, cnfEval … = parityN … ∧ (parityCNF n).length = 2^(n-1)` | `hn : 0 < n` | `[propext, Classical.choice, Quot.sound]` | 只给上界（**不含最小性**） |
| 8 | `acc0_no_parity_of_depth`（L24） | `PvsNP/ACC0NoParity.lean:125` | `(2:F)≠0 → C.WellFormed → C.ModTrivial → (∀x, C.eval x = parityBool n x) → n ≤ 2 ^ C.depth` | `h2, hWF, hmod, hcomp` | `[propext, Classical.choice, Quot.sound]` | 无条件（量词式） ⚠️ |
| 9 | `acc0_binXor_no_parity_of_depth`（L25） | `PvsNP/ACC0BinaryXor.lean:361` | `… C.BinXorSet … → ¬∃ C, C.depth ≤ d ∧ C 算 PARITY`（`2^d < n`） | `h2, 1≤n, 2^d<n` | `[propext, Classical.choice, Quot.sound]` | 无条件（量词式） ⚠️ |
| 10 | `binXor_no_parity_at_1025`（L26） | `PvsNP/ACC0BinaryXor.lean:370` | `¬∃ C, C.WellFormed ∧ C.BinXorSet ∧ C.depth ≤ 10 ∧ ∀x:Fin 1025→Bool, C.evalX…=parityBool 1025 x`（`F := ℚ`） | **无**（完全封闭） | `[propext, Classical.choice, Quot.sound]` | **无条件** ✅ |
| 11 | `php_width_ge`（L30） | `PvsNP/ResolutionWidth.lean:216` | `IsRefutation π (php n) → n ≤ proofWidth π` | `IsRefutation` | `[propext, Classical.choice, Quot.sound]` | 无条件但**平凡** ✅ |
| 12 | `struct_width_ge_k`（L31） | `PvsNP/HakenStructWidth.lean:206` | `1≤k → k≤n → IsRefutationW σ (restrictCNF (ρS k) (php n)) → k ≤ proofWidthW σ` | `1≤k≤n` + 反驳 | `[propext, Classical.choice, Quot.sound]` | 无条件（量词式） ✅ |
| 13 | `no_single_step_contradiction`（L32） | `PvsNP/HakenTwoXBarrier.lean:188` | `0<n → n ≤ 2*k → ¬ (transferBound n k < n)`，`transferBound n k = n(k+1)/k` | `0<n, n≤2k` | `[propext, Classical.choice, Quot.sound]` | 无条件（量词式） ⚠️ L32 数字错 |
| 14 | `no_nonvacuous_witness`（L37） | `PvsNP/HakenConditionalSize.lean:184` | `2≤n → ¬∃ π, (∀c∈π, ∀l∈c, l.1 < vOf n) ∧ ¬ BadBound n … π (rhoOf n)` | `2≤n` | `[propext, Classical.choice, Quot.sound]` | **无条件** ✅ |
| 15 | *（文档外，兜底）* | `PvsNP/Main.lean:12` | `P_ne_NP : P ≠ NP` | —（`sorry`） | `[propext, **sorryAx**, Classical.choice, Quot.sound]` | **未证 / 假声明** ❌ 见 §2.8 |

> 表中「无条件（量词式）」= 定理本身是一个**全称蕴含**（对任意电路/证明，若满足结构前提则结论成立），证明里没有未证参数；这是下界的标准形态，但**不是**文档 L21/L27 写的「无前提」。

## 2. 点名条目逐条（原样输出）

复现命令：

```bash
cd projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
lake build PvsNP.ParityDnfTight PvsNP.ParityCnfLower PvsNP.ACC0BinaryXor PvsNP.HakenTwoXBarrier   # E1：补 olean
lake env lean /tmp/audit_final.lean    # 条目 4-15（除 1/2/3）
lake env lean /tmp/audit_final2.lean   # 条目 1/3
lake env lean /tmp/ax_bw.lean          # 条目 2 单独跑（避免 E2 撞名）
```

### 2.1 `bgs_separation` — `PvsNP/Verifier.lean:75`

```lean
theorem bgs_separation : ∃ B, OracleP B ≠ OracleNP B := by
  refine ⟨bgsOracle, fun hEq => ?_⟩
  have hin : testLang bgsOracle ∈ OracleNP bgsOracle := testLang_mem_OracleNP _
  rw [← hEq] at hin
  exact testLang_not_mem_OracleP_bgs hin
```

```
'PvsNP.bgs_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 公理：三条标准公理，**无 `sorryAx`**。
- `native_decide`：文件内 0 处。
- 判定：**无条件**，与 L11 完全一致。
- 附加：第二份独立证明 `PvsNP.bgs_separation_unconditional`（`BGSStage.lean`）
  `'…' depends on axioms: [propext, Classical.choice, Quot.sound]` ——同样干净、无前提。
- ⚠️ 但见 E2：`RouteBGS.lean:120` 有同名条件式版本，**引用必须带文件**（FINAL_CLAIM 带了，正确）。

### 2.2 `barrier_pair_of_sliceGap` — `PvsNP/BarrierWitness.lean:114`

真实声明（比 L12 引的**多一个合取项**）：

```lean
theorem barrier_pair_of_sliceGap :
    SliceGapFor codeOracle2 →
      (∃ A : List Bool → Bool, OracleP A = OracleNP A) ∧
        (∃ B : List Bool → Bool, OracleP B ≠ OracleNP B) :=
  fun h => ⟨exists_collapse_of_sliceGap h, bgs_separation⟩
```

```
'PvsNP.barrier_pair_of_sliceGap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 公理干净；`native_decide` 0 处；判定：**条件式**。
- 前提 `SliceGapFor` 的定义：`PvsNP/TqbfRoute.lean:130`，
  `SliceGapFor A := ∀ j q, ∃ s : SpaceDecider, ∀ x, acceptsInSpace s.M x (|x|^s.d + s.d) = true ↔ x ∈ oracleSliceLang A j q`。
- 这个缺口**不是黑箱**（`PvsNP/SliceGapProbe.lean` 三条机检）：
  - `sliceGapFor_iff_forall_slice_mem_pspace`（:101）：`SliceGapFor A ↔ ∀ j q, oracleSliceLang A j q ∈ PSPACE`（双向、无条件）；
  - `sliceGapFor_iff_oracleNPSlice_subset_pspace_of_relativeDeciders`（:211）：在**额外假设** `RelativeDecidersInP A` 下 `SliceGapFor A ↔ OracleNPSlice A ⊆ PSPACE`；
  - 它被具名为开放缺口：`OpenGaps.SliceGapOpen ↔ SliceGapFor codeOracle2`（`OpenGaps.lean:116`）。
  - 另一条收口路径：`CertSearchAssemble.sliceGapFor_of_components`（:371）说明它**只差一台具体机器 + 判定正确性**。
- 判定：L12 写的「可满足性未证」**在本库内成立**，但措辞不准（见 §4-S1）。

### 2.3 `pspace_subset_OracleP_unconditional_final` — `PvsNP/CollapseExactD0Final.lean:388`

```lean
theorem pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_OracleP_of_smallD ExactGapSmallD_final
```

```
'PvsNP.pspace_subset_OracleP_unconditional_final' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 公理干净；`native_decide` 0 处；**无前提**；判定：**无条件**。
- 意义：`RelativizationBarrier.lean:177` 的坍缩接线 `oracleP_eq_oracleNP_codeOracle2_of_sliceGap` **只用这一条 + `SliceGapFor`**。
  所以坍缩世界离无条件**只差 `SliceGapFor` 一格**，不是两格。
- ❌ FINAL_CLAIM **完全没引它**（见 §4-S2）。

### 2.4 `php_width_ge` — `PvsNP/ResolutionWidth.lean:216`

```lean
theorem php_width_ge {n : ℕ} {π : ResProof} (h : IsRefutation π (php n)) :
    n ≤ proofWidth π
```

```
'PvsNP.ResolutionWidth.php_width_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 公理干净；`native_decide` 0 处；判定：**无条件但平凡**。
- 平凡性有独立机检：`axiomWidth_php`（:191）给出 `axiomWidth (php n) = max n 2`（`n ≥ 2` 时即 `n`）；`php_tradeoff_degenerates`（:237）
  证明「不比公理宽的反驳」的 tradeoff 只含 `2^0 ≤ |π|+1`，**零规模信息**。
- L30 的括注「仅公理宽度，无规模后果」**准确**。✅

### 2.5 PARITY 三条（+1）

```
'PvsNP.ParityDnfTight.parity_dnf_exact'   depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.ParityDnfTight.parity_size_exact'  depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.ParityCnfLower.parity_cnf_sharp'   depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.ParityCnfLower.parityCNF_tight'    depends on axioms: [propext, Classical.choice, Quot.sound]
```

| 定理 | 行 | 前提 | `native_decide` | 备注 |
|---|---|---|---|---|
| `parity_dnf_exact` | 173 | `0 < n` | 0 处 | 项数**恰** `2^(n-1)` |
| `parity_size_exact` | 179 | `0 < n` | 0 处 | 字面量 `n·2^(n-1)` |
| `parity_cnf_sharp` | 380 | `0 < n` | 0 处 | **双向**（构造 + 最小性），这才是「紧」 |
| `parityCNF_tight` | 374 | `0 < n` | 0 处 | 只有上界 + 正确性，**不声称最小** |

- 文件头 `ParityCnfLower.lean:32` 自称「不用 `native_decide`」——**实测 0 处，属实**。
- ⚠️ L21「无前提」不准确：四条都要 `hn : 0 < n`。

### 2.6 AC⁰ 两条（+封闭例）

```
'PvsNP.ACC0NoParity.acc0_no_parity_of_depth'    depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.acc0_binXor_no_parity_of_depth'          depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.binXor_no_parity_at_1025'                depends on axioms: [propext, Classical.choice, Quot.sound]
```

| 定理 | 行 | 前提 | 结论 |
|---|---|---|---|
| `acc0_no_parity_of_depth` | 125 | `h2 : (2:F) ≠ 0`、`C.WellFormed`、`C.ModTrivial`、`hcomp` | `n ≤ 2 ^ C.depth` |
| `acc0_binXor_no_parity_of_depth` | 361 | 同上 + `1 ≤ n`、`2^d < n`（`_hn` 实际未用） | `¬∃ C, …` |
| `binXor_no_parity_at_1025` | 370 | **无** | `F=ℚ, d=10, n=1025` 的封闭否定 |

- 公理全部干净；`native_decide` 0 处。
- 「有界扇入」**属实**：`ACC0Syntax.lean` 的 `Gate.and`/`Gate.or` 是**二元**门（`arity = 2`）；
  `WellFormed` 只允许 `arity ≤ C.fanin`；`ModTrivial`（`ACC0Algebraize.lean:67`）排掉真 MOD 门。
  所以这是「二元扇入、常数深度」的片段 —— 按标准术语是 **NC⁰ 型**，不是无界扇入的 AC⁰（见 §4-S4）。
- ⚠️ 但 L27「无前提」不对：前两条带 4 个假设；只有 `binXor_no_parity_at_1025` 是真封闭。
- 建议补引 `no_acc0_parity`（:144，类级不存在性）——FINAL_CLAIM 只引了电路级形式。

### 2.7 Resolution 侧屏障三条

```
'PvsNP.HakenStructWidth.struct_width_ge_k'          depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.HakenTwoXBarrier.no_single_step_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.HakenConditionalSize.no_nonvacuous_witness'  depends on axioms: [propext, Classical.choice, Quot.sound]
```

- `no_single_step_contradiction`（:188）：`¬ (transferBound n k < n)`，其中 `transferBound n k = n(k+1)/k`（:104）。
  在 `n=8, k=4` 读数 `10 > 8`（:216 `#eval` 实测 `(1/4, 10)`）。
  所以缺口是**比 `n` 多 `(k+1)/k - 1 = 1/k` 倍**（`k=n/2` 时正好 `n+2`），**不是「2 倍」**。
- `no_nonvacuous_witness`（:184）逐字证实 §「空真」判断：旧条件式 size 界同时要求 `hvars` 与 `¬BadBound`，
  而 `badBound_of_hvars` 证明 `hvars ⇒ BadBound`。FINAL_CLAIM L37 **准确**。✅
- `native_decide`：三个文件各 0 处。

### 2.8 库内唯一的 `sorry`：`P_ne_NP` — `PvsNP/Main.lean:12`

```lean
theorem P_ne_NP : P ≠ NP := sorry
```

```
'PvsNP.P_ne_NP' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

- 文件注释自称「intentional permanent sorry」；但根模块 `PvsNP.lean:3` **`import PvsNP.Main`**，
  所以整库消费者默认带着这条假声明。
- 🔴 **本条已过时（2026-12-07 01:32 复核，HEAD `00d3707`）**：占位已在 commit `89a90ec` **删除**，
  `PvsNP/Main.lean` 现在只剩注释 + 空 namespace，`#print axioms PvsNP.P_ne_NP` 会报 unknownIdentifier。
  现在全库 `sorry` = 0、显式 `axiom` = 0。下面这段 `#print axioms` 输出是**当时**的记录，不要再照抄。
- 它**不在** FINAL_CLAIM 的结论表里（对），但 L43「没有一条无条件断言真实世界的 `P` 与 `NP` 不等」
  **没有排除它**，读者跑 `#print axioms PvsNP.P_ne_NP` 会直接看到 `sorryAx`。见 §4-M5。

## 3. `native_decide` 专项审计

| 检查 | 结果 |
|---|---|
| 11 个相关文件 `grep -c native_decide` | 全部 0（唯一命中是 `ParityCnfLower.lean:32` 的**注释**「不用 `native_decide`」） |
| `#print axioms` 是否出现 `Lean.ofReduceBool` | 15 条全部**没有** |
| `#print axioms` 是否出现 `Lean.trustCompiler` | 全部**没有** |
| 是否出现 `sorryAx` | 只有 `P_ne_NP`（不在结论表） |

结论：**FINAL_CLAIM 引用的 11 条定理，零 `native_decide`、零 `sorryAx`、零新 `axiom`**（`grep "^axiom "` 全库 0 命中）。

## 4. 与文档不符清单（10 处：5 处必须改，5 处建议改）

### 必须改（M）

| # | 位置 | 文档原话 | 实测 | 为什么必须改 |
|---|---|---|---|---|
| **M1** | L3（与 L38 联动） | 「## 主结论（唯一一条，**无条件**）」 | 主结论第二句带 `SliceGapFor codeOracle2`；L38 自己写「上面第二句…**不是主结论**」 | 标题「无条件」是**过度声明**，且与本文 L5/L12/L38 自相矛盾。主结论只能是「一条无条件 + 一条条件式」或「两条，其一条件式」 |
| **M2** | L5 vs L11/L12 | L5：`A` 分离、`B` 坍缩；L11：`∃ B` 分离；L12：`∃ A` 坍缩 | 同一文档两套字母，**完全互换** | 读者按表核对会查反。统一为「`B` 分离 / `A` 坍缩」或反之 |
| **M3** | L21、L27 | 「公理依赖：…；**无前提**」 | `parity_dnf_exact`/`parity_cnf_sharp` 要 `0 < n`；`acc0_no_parity_of_depth` 要 `h2/hWF/hmod/hcomp` | 「无前提」字面为假。应写「除 `n ≥ 1` / 除电路结构假设」或改写成量词式 |
| **M4** | L32 | 「单步限制转移**差 2 倍**，压不到 n」 | `transferBound n k = n(k+1)/k`：`n=8,k=4 → 10`，差 `1/k` 倍（`n/2` 界处 = `n+2`）。「2 倍」是**阈值** `n ≤ 2k` 的因子 | 数字错。AGENTS 规矩：写进文档的数必须先代具体数字验 |
| **M5** | L43 | 「没有一条无条件断言真实世界（无 oracle）的 `P` 与 `NP` 不等」 | `PvsNP/Main.lean:12` 的 `P_ne_NP : P ≠ NP` 就是无条件断言，公理含 `sorryAx`，且被根模块 import | 句子按字面为假。必须加一句「唯一例外是 `P_ne_NP`，为 `sorry`，不在任何结论表中」 |

### 建议改（S）

| # | 位置 | 文档原话 | 实测 | 建议 |
|---|---|---|---|---|
| **S1** | L12 | 「`SliceGapFor codeOracle2`，**可满足性未证**」 | 库里它是**具名开放缺口** `OpenGaps.SliceGapOpen`（`OpenGaps.lean:116`），且机检等价于 `∀ j q, oracleSliceLang codeOracle2 j q ∈ PSPACE`（`SliceGapProbe.lean:101`）；在 `RelativeDecidersInP codeOracle2` 下亦等价于 `OracleNPSlice codeOracle2 ⊆ PSPACE`（:211） | 改成「前提未被本库证明（= 缺口① `SliceGapOpen`；逐格等价于 `NP^PSPACE ⊆ PSPACE`）」。另：所引句子是**弱化版**，原定理还含 `∃B, P^B ≠ NP^B` 合取项 |
| **S2** | L9–L12 表 | 只列两条（分离/坍缩） | `pspace_subset_OracleP_unconditional_final`（`CollapseExactD0Final.lean:388`）**无条件**，坍缩接线只用它 + `SliceGapFor` | 表下加一行：「`PSPACE ⊆ P^{codeOracle2}` 已无条件机检，坍缩离无条件只差 `SliceGapFor` 一格」 |
| **S3** | L18、L23、L29 | 「（无条件）」 | 三条支撑都是**全称蕴含**，带结构前提 | 改「无额外未证假设（下界取量词形式：对任意电路/证明，若…则…）」 |
| **S4** | L23、L43 | 「有界扇入 AC⁰」 | 形式化对象是**二元扇入** AND/OR/NOT + 无真 MOD 门、任意常数深度 ⇒ NC⁰ 型片段 | 写「二元扇入、常数深度的 AC⁰ 片段（NC⁰ 型）」，避免与「AC⁰ = 无界扇入」的标准术语冲突 |
| **S5** | L19/L20/L24/L25/L30/L31/L32 | 只写裸名（`parity_dnf_exact` 等） | 多数在子命名空间（`PvsNP.ParityDnfTight` / `PvsNP.ResolutionWidth` / `PvsNP.HakenStructWidth` / `PvsNP.HakenTwoXBarrier`），`#print axioms parity_dnf_exact` 直接 `unknown identifier` | 写全名，或注明「命名空间见文件」。（`bgs_separation` / `barrier_pair_of_sliceGap` 在 `PvsNP` 顶层，没问题） |

## 5. 结论

1. **主结论的两句都真**：分离句无条件（两条互不依赖的证明，公理均只有 `propext/choice/Quot.sound`）；
   坍缩句条件式，前提是具名缺口 `SliceGapOpen`。
2. **没有发现「假定理」**：11 条引用全部存在、全部可 `#print axioms`、全部零 `sorryAx`、零 `native_decide`、零 `sorry`。
3. **过度声明只有一处、但很要紧**：L3「主结论（唯一一条，无条件）」。
   这句话同时被 L5（第二句带前提）和 L38（第二句「不是主结论」）否证，属于**文档内部自相矛盾**，
   不能只改标点——要么标题去掉「无条件」，要么把坍缩句移出「主结论」并单列为条件项。
4. **数字错误一处**：L32「差 2 倍」（实际差 `1/k` 倍）。
5. **边界声明需要一句补丁**：`P_ne_NP : P ≠ NP := sorry`（`PvsNP/Main.lean:12`，公理含 `sorryAx`，被根模块 import）必须被显式点名排除，否则 L43 在字面上不成立。
6. 结论表本身**可以照用**：每条都标了条件式/无条件，只有上述措辞与符号需要修。

### 必须改的句子（可直接替换）

- L3 → `## 主结论（一条无条件 + 一条条件式）`
- L5 → 统一字母：`**存在 oracle \`B\` 使 \`P^B ≠ NP^B\`（无条件）；存在 oracle \`A\`，在具名前提 \`SliceGapFor codeOracle2\` 下使 \`P^A = NP^A\`（条件式）。**`
- L21 → `公理依赖：\`propext, Classical.choice, Quot.sound\`；前提仅 \`n ≥ 1\`。`
- L27 → `公理依赖同上；\`binXor_no_parity_at_1025\` 无前提，前两条带电路结构假设。`
- L32 → `no_single_step_contradiction：\`k ≥ n/2\` 时转移上界 \`n(k+1)/k > n\`（\`n=8,k=4\` 读数 10），即该路线给不出 \`n ≤ w\` 的矛盾`
- L43 → 末尾追加：`唯一例外是 \`PvsNP/Main.lean:12\` 的 \`P_ne_NP : P ≠ NP\`，它是 \`sorry\`（公理含 \`sorryAx\`），不在任何结论表中，不得引用。`

---

_审计人：Claim-Audit 子线 · 2026-12-06 · 只读审计，未改动 `FINAL_CLAIM.md` 与任何 `.lean`_
