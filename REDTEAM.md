# REDTEAM.md — 对 `CLAIMS.md` 的对抗性复核（C1–C8）

- 立场：**审稿人**，不是队友。目标是把 `CLAIMS.md` 里每一句能说错的话找出来。
- 做法：只读。对 C1–C8 逐条 `grep` 出被引用的 Lean 定理，读**完整签名**（不含证明体），
  与中文描述逐字对照。**未编译、未跑内核检查器、未改任何已有文件。**
- 因此：关于「零 sorry / 只依赖三个公理」这类**元数据**，本文件只能核对文档与 `#print axioms`
  行是否存在，不能独立复核（见附录 B）。

## 总账

| 条目 | 判定 | 一句话 |
|---|---|---|
| C1 严格空间类塌缩 | ✅ 一致 | 类型逐字就是这个包含式 |
| C2 主定理字面形态 | ✅ 一致 | 弱口径 caveat 与 `AUDIT_REVIEW` §1/§2 对得上（"形式上否"） |
| C3 相对化屏障两见证 | ⚠️ 夸大 | 最后那条"纯逻辑件"引用的定理类型多一个合取项，描述对不上 |
| C4 BGS 分离 | ⚠️ 夸大 | 结论比教科书 BGS 窄：`OracleNP` 是切片式，不是真 `NP^A` |
| C5 testLang ∈ NP^A | ✅ 一致 | 量词、机器、步数全对 |
| C6 空间语义三引理 | ✅ 一致 | 三条类型都对，`flipTM` 的 1/2 也逐字对 |
| C7 自然证明计数内核 | ⚠️ 夸大 | `Large` 是"存在 n₀"，描述写成"在每层"，按定义读是假的 |
| C8 代数化第一层 | ✅ 一致 | `[Fact p.Prime]` 是 `algOracle` 自己的参数，不是额外假设 |

**0 条 ❌，3 条 ⚠️，5 条 ✅。** 另有 §四 验证表里一条独立问题（附录 A），比 C1–C8 任何一条都硬。

---

## C1 ✅ 一致

CLAIMS：
> `PvsNP.DSPACEStrict ⊆ PvsNP.OracleP PvsNP.codeOracle2`
> 定理：`PvsNP.headline_strict`

Lean（`PvsNP/HeadlineStrict.lean:27`）：
```lean
theorem headline_strict : DSPACEStrict ⊆ OracleP codeOracle2
```
`DSPACEStrict`（`PvsNP/ClockStrict.lean:39`）：
```lean
def DSPACEStrict : Set Language :=
  {L | ∃ s : SpaceDecider, InSpaceStrictly s.M L (fun n => n ^ s.d + s.d)}
```
`InSpaceStrictly`（同文件 :28）要求 `HaltsInSpace M x (S x.length) ∧ (x ∈ L ↔ acceptsInSpace … = true)`
—— `HaltsInSpace` 是**空间**钟停机（`Clock.lean` §1），不是步数钟。方向、量词、口径全对。

两条旁支也对：
- `headline_strict_via_pspace : DSPACEStrict ⊆ OracleP codeOracle2`（:34）—— 同型。
- `headline_strict_witness (s : SpaceDecider) (L : Language)
  (h : InSpaceStrictly s.M L (fun n => n ^ s.d + s.d)) : L ∈ OracleP codeOracle2`（:41）
  —— 确实是"逐见证形式"，描述没夸大。

唯一可挑的：`SpaceDecider.k / m` 是任意的（`SpaceSim.lean:77`），所以 `DSPACEStrict` 是
"所有有限状态/字母表单带机"的并，不是"某一台机"。但 `TM` 本身单带（`TuringMachine.lean:33`），
所以 CLAIMS 不用改。

## C2 ✅ 一致（caveat 也基本对）

CLAIMS：
> `PSPACE ⊆ PvsNP.OracleP PvsNP.codeOracle2`，其中 `PSPACE` 是**本仓库定义的弱口径 PSPACE**
> … "限时模拟 + 单带 + 输入计入空间 + 超时算拒绝"的类，不是教科书 DSPACE 的并集。

Lean（`PvsNP/CollapseExactD0Final.lean:388`）：
```lean
theorem pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2
```
零假设，签名里没有任何参数 —— "无条件"成立。

`PSPACE`（`PvsNP/SpaceSim.lean:130`）：
```lean
def PSPACE : Set Language :=
  {L | ∃ s : SpaceDecider,
    ∀ x, x ∈ L ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true}
```
`acceptsInSpace`（`SpaceSim.lean:64`）= `acceptsInSpaceBound x S (configCount k m S)`，
越界返回 `none → false`。所以"限时模拟 / 超时算拒绝 / 输入计入空间（`Cfg.space` 算整条带）"全对。
`k, m` 任意但 `TM` 单带 —— "单带"也对。

关于"不是教科书 DSPACE 的并集"：这是**形式上**的说法，`AUDIT_REVIEW.md` §1/§2 的原话就是
"形式上否；数学上应等价（桥未证）"，CLAIMS 也点到了这两节。**不算失真**，但建议把
"不是并集"改成"形式上是另一种写法（数学上预计等价，桥未形式化）"，否则读者会以为类更小。

## C3 ⚠️ 夸大（最后一条：引用类型与描述不符）

前两段没问题：

```lean
-- BarrierWitness.lean:59
theorem bgsOracle_separates : OracleP bgsOracle ≠ OracleNP bgsOracle
-- BarrierWitness.lean:67
theorem barrier_separation_uncond : ∃ B : List Bool → Bool, OracleP B ≠ OracleNP B
-- BarrierWitness.lean:114
theorem barrier_pair_of_sliceGap :
    SliceGapFor codeOracle2 →
      (∃ A : List Bool → Bool, OracleP A = OracleNP A) ∧
        (∃ B : List Bool → Bool, OracleP B ≠ OracleNP B)
-- BarrierWitness.lean:122
theorem barrier_pair_of_middle
    (hP : OracleP codeOracle2 ⊆ PSPACE)
    (hS : OracleNPSlice codeOracle2 ⊆ PSPACE) : …
```
"不等号半边无条件 / 等号半边有条件 / 两条中间包含显式写进签名" —— 逐字对。

**问题在最后一句**：
> 无条件的纯逻辑件：`PvsNP.barrier_pair_iff_slice_absorb`（一对见证 ⟺ 存在 oracle 的 NP 切片被 `P^A` 吞）

实际类型（`BarrierWitness.lean:140`）：
```lean
theorem barrier_pair_iff_slice_absorb :
    ((∃ A : List Bool → Bool, OracleP A = OracleNP A) ∧
        (∃ B : List Bool → Bool, OracleP B ≠ OracleNP B)) ↔
      ((∃ A : List Bool → Bool, OracleNPSlice A ⊆ OracleP A) ∧
        (∃ B : List Bool → Bool, OracleP B ≠ OracleNP B))
```
**两边各多一个 `∃ B, OracleP B ≠ OracleNP B` 合取项**，CLAIMS 把它整段省掉了。
省掉之后左边写成"一对见证"（还算对），右边写成"存在 oracle 的 NP 切片被吞"（少了合取项）——
这句话的左右两边不是这条定理的类型。真正逐字对应 CLAIMS 那句话的是隔壁
`barrier_collapse_iff_slice_absorb`（`BarrierWitness.lean:77`，无分离合取项）。

严重度：低（内容能从另一条定理拿到，且 `B` 半边本来无条件真），但这是"引错定理"，
审稿人会直接问"你引的这条 type 里 `∃B` 去哪了"。

**建议改写**：
> 无条件的纯逻辑件有两条：
> `barrier_collapse_iff_slice_absorb`：`(∃A, P^A = NP^A) ⟺ (∃A, OracleNPSlice A ⊆ P^A)`；
> `barrier_pair_iff_slice_absorb`：在**再加上**分离见证 `∃B, P^B ≠ NP^B` 之后，两边的等价仍成立。

另外 C3 里"`PSPACE ⊆ P^{codeOracle2}` 才是无条件的那一头"用的是**弱口径** `PSPACE`，
但这一段没重复 C2 的 caveat。建议加四个字"（弱口径）"。

## C4 ⚠️ 夸大（结论比 BGS 1975 窄：`OracleNP` 不是教科书 `NP^A`）

CLAIMS：
> C4. BGS 分离（无条件）`∃ B, OracleP B ≠ OracleNP B`
> 定理：`PvsNP.bgs_separation`（`PvsNP/Verifier.lean:75`）

签名（`Verifier.lean:75`）：
```lean
theorem bgs_separation : ∃ B, OracleP B ≠ OracleNP B
```
零假设 ✔。但 `OracleNP` 的定义（`Relativization.lean:141`）是
```lean
def OracleNP (A : List Bool → Bool) : Set Language :=
  OracleP A ∪ OracleNPSlice A
```
而 `OracleNPSlice`（:127）要求见证语言 `W ∈ OracleP A`、证书长度**恰为** `q.eval |x|`、
且 `W` 对 `x` 是 **x-oblivious** 的（只通过长度依赖 `x`）。教科书
`NP^A = {L | ∃ V ∈ P^A, ∀x, x∈L ↔ ∃y, |y| ≤ q|x|, V(x,y)}` 里 `V` 可以看 `x`、可以用 `pair x y`。
仓库自己把后者写成 `OracleNPPair`（:132），注释是 "documentation / future strengthening" ——
**没有证**。

于是 `P^B ≠ OracleNP B` 是对一个**更小的** NP 类做的分离，比真 BGS 弱。
"BGS 分离（无条件）"这个标题会让读者以为拿到了 1975 年那条定理；拿到的其实是
"BGS 论证在切片式 NP 口径下的版本"。这属于"结论更窄"的夸大。

**建议改写**：
> C4. BGS 分离（切片式 `NP^A` 口径，无条件）
> `∃ B, PvsNP.OracleP B ≠ PvsNP.OracleNP B`，其中 `OracleNP = OracleP ∪ OracleNPSlice`
> 是**切片式**（x-oblivious、证书长度精确多项式）的 `NP^A`，比教科书的 pair-verifier 版**窄**；
> pair 版（`OracleNPPair`）没有证。分类本身是已证的分离，但不要把它当成教科书 BGS 的全部。

同一条 caveat 应同步到 C5 与 §五（"把相对化屏障的两个见证都形式化了"）。

## C5 ✅ 一致

CLAIMS：
> `∀ A, PvsNP.testLang A ∈ PvsNP.OracleNP A`
> 定理：`PvsNP.testLangInNP`；具体数字：`queryOTM` 在 `|y| + 2` 步内停机并接受当且仅当 `A y = true`

Lean：
```lean
-- RouteBGS.lean:109
def TestLangInNP : Prop := ∀ A : Oracle, testLang A ∈ OracleNP A
-- TestLangInNP.lean:86
theorem testLangInNP : TestLangInNP          -- 证法：fun A => Or.inr (…)
-- TestLangInNP.lean:64
theorem certCheck_linear_clock (A : Oracle) (y : List Bool) :
    queryOTM.toTM.halted (queryOTM.orun A (y.length + 2) (queryOTM.oinit y)).cfg ∧
      ((queryOTM.orun A (y.length + 2) (queryOTM.oinit y)).cfg.state = queryOTM.accept ↔
        A y = true)
```
量词 `∀ A` 是定义里就有的，`Oracle` = `List Bool → Bool`（`RouteBGS.lean:63`）。
"`|y|+2` 步"是**恰好**在第 `|y|+2` 步停机（不是"某步之前"），描述写"在 … 步内"稍宽但方向无害。
`toTM` 是去掉 buffer 的底层 TM，语义在 `OracleVerifiers.queryOTM_decides` 里桥过 —— 这点 CLAIMS 没写，可加可不加。

唯一提醒（同 C4）：这里的 `∈ OracleNP A` 是切片式 NP。

## C6 ✅ 一致

```lean
-- SemanticLemmas.lean:65
theorem configCount_ge (k m S : ℕ) :
    k * (∑ i ∈ Finset.range S, (i + 1) * m ^ (i + 1)) ≤ configCount k m S
-- :108
theorem acceptsInSpace_mono_of_halts {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {S S' : ℕ} (hSS : S ≤ S') {c : Cfg (Fin k) (Fin m)}
    (h : M.runInSpace S (configCount k m S) (M.init x) = some c)
    (hh : M.halted c) :
    acceptsInSpace M x S' = acceptsInSpace M x S
-- :149
theorem acceptsInSpace_not_mono_example :
    acceptsInSpace flipTM [true] 1 = false ∧ acceptsInSpace flipTM [true] 2 = true
```
- "格局数上界够用"：不等式方向是"真实可达格局数 ≤ configCount" ✔（没反）。
- "停机后加大预算不改变判定"：`hh : M.halted c` 是**前提**，CLAIMS 用"停机后"三个字带到了 ✔。
- "`S = 1` 判 false、`S = 2` 判 true"：逐字 ✔。

一个可挑的点：`acceptsInSpace_mono_of_halts` 要求的是"在预算 `S`、`configCount k m S` 步内
**已经跑到一个停机格局**"，比"停机"更强（必须在该预算内停机）。描述"停机后"略简，但不失真。

## C7 ⚠️ 夸大（把 `∃ n₀` 写成了"每层"）

CLAIMS：
> 若某个性质**在每层**至少占一半真值表（`Large`），且该性质排除所有小电路（`Useful`），
> 则**每个足够大的层**上至少一半真值表不能由该规模的电路计算。

Lean（`NaturalProofsCore.lean:77`）：
```lean
def Large (P : ∀ n, Set (TruthTable n)) : Prop :=
  ∃ n₀, ∀ n ≥ n₀, 2 * (Finset.univ.filter (· ∈ P n)).card ≥ 2 ^ (2 ^ n)
```
```lean
-- :180
theorem large_useful_half_not_small {P : ∀ n, Set (TruthTable n)} {size : ℕ → ℕ}
    (hL : Large P) (hU : Useful P size) :
    ∃ n₀, ∀ n ≥ n₀,
      2 * (Finset.univ.filter (fun t : TruthTable n => ¬ Small n (size n) t)).card
        ≥ 2 ^ (2 ^ n)
```
- **结论**（"每个足够大的层上至少一半"）✔ 逐字。
- **前提**写成"在每层至少占一半" ✘：`Large` 是 `∃ n₀ ∀ n ≥ n₀`。
  按定义读，"每层"在小 `n` 上就是假的（可以 `P n = ∅` 而仍 `Large`）。
  这正是 CLAIMS 自己列出的翻车点（"至少一半" vs "存在 n₀"）——只是翻在了前提那半句。

严格说这不是"定理被夸大"（前提加强后的命题仍然为真，是原定理的推论），但它是
**对 `Large` 这个定义的错误描述**，而 CLAIMS 用括号把 `Large` 直接挂在后面，读者会当成定义。

**建议改写**：
> 若某个性质**在某个 n₀ 之后每一层**至少占一半真值表（`Large := ∃ n₀, ∀ n ≥ n₀, 2|P n| ≥ 2^(2^n)`），
> 且该性质排除所有小电路（`Useful`），则**同一个 n₀ 之后**每层至少一半真值表不是 `size n` 电路能算的。
> （逐层版不成立：`n < n₀` 那几层没有保证。）

副条"仓库 `Large` 与内核 `Large` 不是同一个量"✔：`NaturalProofs.lean:121`
`∃ c n₀, ∀ n ≥ n₀, 2^(2^n) ≤ |C n| · 2^(c·n)`，与内核的固定 ½ 确实不同；
`repo_threshold_below_half`（`NaturalProofsBridge.lean:105`）证的正是
`2 * 2^(2^n − c·n) < 2^(2^n)`（`c ≥ 1, n ≥ 2`），支持"仓库阈值可低于一半"。
但注意：这条是纯算术事实，**"反过来只在 c=0 成立"没有对应定理**（bridge 文件里只有
`large_of_core_large` 一个方向 + 这段注释）。建议把"只在 c=0 成立"降级为"c=0 时可反推（本节注释，无独立定理）"。

## C8 ✅ 一致

```lean
-- MultilinearExtension.lean:100 / 107 / 121
theorem extPoly_eval {n : ℕ} (f : (Fin n → Bool) → Bool) (a : Fin n → Bool) :
    MvPolynomial.eval (cubePt (R := R) a) (extPoly (R := R) f) = if f a then (1 : R) else 0
theorem extPoly_multilinear {n : ℕ} (f : …) : Multilinear (extPoly (R := R) f)
theorem extPoly_unique {n : ℕ} {f : …} {P : MvPolynomial (Fin n) R}
    (hP : Multilinear P) (h : ∀ a, eval (cubePt a) P = if f a then 1 else 0) :
    P = extPoly (R := R) f
```
`variable {R : Type*} [CommRing R]` —— 不是域、不要素性、不要 `CharZero`。"存在且唯一"✔。

```lean
-- AlgOracle.lean:106
theorem algOracle_cube {n : ℕ} (A : Oracle) (p : ℕ) [Fact p.Prime] (x : Fin n → Bool) :
    algOracle A p (cubePt (R := ZMod p) x) = if A (encPt x) then (1 : ZMod p) else 0
-- :152
theorem algOracle_congr {n : ℕ} {A A' : Oracle} (p : ℕ) [Fact p.Prime]
    (h : ∀ x : Fin n → Bool, A (encPt x) = A' (encPt x)) :
    algOracle (n := n) A p = algOracle (n := n) A' p
```
关于 `[Fact p.Prime]`：这是 `algOracle`/`algOraclePoly` **自己签名里就有的参数**
（`AlgOracle.lean` §3），不是定理额外加的假设，所以"无条件"这一档不因此失效。
（文件头也明说：这一层素性用不到，保留是为与上层域论证口径一致。）

两个可以更精确的地方（都不算夸大）：
1. "在布尔点上等于原 oracle" —— 实际等于 `if A … then 1 else 0`，是 0/1 嵌入后的值，
   不是 `A` 本身（`ZMod p` 与 `Bool` 类型不同）。建议写"等于 `A` 的 0/1 值"。
2. "一致 ⇒ 扩展相等（`algOracle_congr`）" —— `algOracle_congr` 的"一致"是
   **两个 oracle 在长度 n 的串上取值相同**，不是"某个多项式与 oracle 在立方体上一致"；
   后者是 `algOracle_eval_eq_of_multilinear`。引对了定理名，只差一句话。

---

## 附录 A 🔴 `§四 验证方式` 里的 lean4lean 行与仓库内日志冲突（C1–C8 之外，但更硬）

CLAIMS §四：
> | lean4lean（olean 级重放） | 5 个模块 | **本模块声明全过**；不是独立内核，口径见 `VERIFY.md` |

仓库里唯一一条机器日志 `VERIFY_RUNS.md`（2026-12-04 02:37，跑 `scripts/reproduce.sh`）：
```
con-leche  → RC=0 (0), ok, --verified 397993
con-ron    → RC=0 (0), ok, --verified 397993
lean4lean  → RC=1  (FAIL)
leanchecker→ RC=0 (0), ok
```
同一份文档的 `VERIFY.md` §5「工具现状（状态截至 01:30）」表里，lean4lean 写的是
**❌ 版本不匹配**、leanchecker 写的是 **待跑**。

也就是说：**三个文件互相矛盾，而唯一被记录下来的机器结果里 lean4lean 是失败**。
`VERIFY.md` 里另有一节写"重建后已跑通（03:00 手工）"，但那条不在 `VERIFY_RUNS.md` 里
（该文件是 append-only，最后一条就是 02:37 的 FAIL），无法复现。

CLAIMS 恰好把这一行摆在了"可复现"的表里，并配了"本模块声明全过"。这是整份文档里
**唯一一条被自己的日志直接否掉的陈述**，而且它属于"交叉验证"叙事的支撑项。

**建议**：
> | lean4lean（olean 级重放） | 5 个模块 | ⚠️ 2 个模块通过（手工，未入日志）；`CollapseExactD0Final` 的脚本记录是 **RC=1 FAIL**（版本不匹配），口径见 `VERIFY.md` §5 |

或者：把 03:00 那次手工 `--verbose` 的输出追加进 `VERIFY_RUNS.md` 再引用它。否则不要写"全过"。

## 附录 B `§五 一句话口径` 的三处需要限定

1. "**全部定理**零 sorry，只依赖三个标准公理" —— 这是全库陈述，不是 C1–C8 里哪一条。
   本文件只核到：C1–C8 涉及的 14 个文件里 `sorry/admit` 只出现在注释中；
   没有发现 `axiom` 声明。**没有复核 `#print axioms` 的实际输出**（按任务要求不跑内核）。
   建议改成"本文件列出的各条定理"而不是"全部定理"，除非 `VERIFY.md` 里有全量审计。
2. "把相对化屏障的**两个见证**都形式化了" —— 分离见证是无条件的（C3/C4 ✔），
   坍缩见证是 `SliceGapFor codeOracle2 → …` 条件式。中文"都形式化了"读起来像"都无条件证了"。
   建议："分离见证无条件形式化；坍缩见证在一条显式切片假设下形式化"。
3. "严格空间类落进单个 oracle 的多项式时间类" ✔（C1 逐字）。这句没问题，可以保留。

## 附：本文件没做的事

- 没有编译，没有跑 `leanchecker`/`con-leche`/`con-ron`/`lean4lean`/`nanoda`；
- 没有核 `#print axioms` 的真实输出（只核了这些行存在）；
- 没有审 `§二 条件式 K1–K3`（不在任务范围），但扫了一眼：K1/K2 的"诚实评价"与
  签名一致（假设承担全部重量），K3 是文档指向，没有定理主张。
