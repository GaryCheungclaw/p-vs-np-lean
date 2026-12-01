/-
S2-N71 · 按第三轮审计（`AUDIT3_新定理账.md` W1 / W4 / W5）改真

## 这张卡做什么

审计机检出的两件事：

1. **W1**：`BarrierBoth.natural_barrier_both` 的 `hBoth : LargeInfUseful C`
   在证明里 `∀ N` 只取 `N = 1`、`∀ f` 只取给定的 `F`
   （`BarrierBoth.lean:91` 那一行 `hc₀ 1 F hF`）。
   也就是说「合并两条无穷」这个前提**在证明层面只用了同一层**，
   `LargeInfUseful` 比需要的强得多。
2. **W4 / W5**：`oracleNP_eq_oracleP_of_sliceGap` 的 `hSlice : SliceGapFor A`
   整条前提**是冗余的** —— `SpaceDecider` + 精确预算只被用来当「该语言 ∈ PSPACE」，
   一旦把前提收紧成「每片切片语言 ∈ `P^A`」，`hSlice` 一个字都用不上。

本文件只新建、不改任何已有文件。

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.BarrierBoth
import PvsNP.BarrierFinal
import PvsNP.RelativizationBarrier

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.BarrierSingle

open PvsNP.Natural
open PvsNP.DagModel
open Classical

/-! ## §1 单层头条（W1）：只吃一层，不量词全层、不量词全 `P/poly` -/

/-- **单层头条**：`ConstructiveWeak` + **一层** `n ≥ 1` 上 `LargeAt C c n`
+ 该层有 `P/poly` 族 `F` 逃出 `C` + 「从 `1` 起尺寸敏感安全」⇒ `False`。

与 `BarrierBoth.natural_barrier_both` 比：前提里**没有** `LargeInf`、
没有 `LargeInfUseful`，**没有** `∀ N`、**没有** `∀ f`。
审计的观察是 `natural_barrier_both` 的证明只用到 `N = 1` 与给定的 `F`，
所以这就是它真正需要的全部前提。

（`F` 的 `P/poly` 成员资格在本条里用不上 —— 保留它只为与旧头条形状对齐，
使 `natural_barrier_both` 成为本条的**直接特例**。） -/
theorem natural_barrier_single (C : Property)
    (hcon : PvsNP.BridgeOpen.ConstructiveWeak C)
    (c n : ℕ) (hn : 1 ≤ n) (hnL : PvsNP.BarrierInf.LargeAt C c n)
    (F : BoolSeq) (hF : F ∈ PPoly) (hnU : F n ∉ C n)
    (hsec : ∀ c' : ℕ, SecureAgainstSmallDag C c' 1) : False := by
  -- 弱构造性 ⇒ 桥（与 `BarrierBoth` §3 同一条取法）。
  obtain ⟨L, k, m₀, M, p, hdec, hC⟩ := hcon
  obtain ⟨K, hbridge⟩ :=
    PvsNP.BridgeOpen.polyTimeBridge_closed_exists_weak C L k m₀ M p hdec hC
  -- 常数对齐：把「给定层常数 `c`」抬到 `max c (K+1)`（安全假设对所有常数都成立，
  -- 所以这一步不花任何代价）。
  set c' : ℕ := max c (K + 1) with hcdef
  have hcc' : c ≤ c' := le_max_left _ _
  have hKc' : K + 1 ≤ c' := le_max_right _ _
  -- `LargeAt` 对常数单调。
  have hlarge : PvsNP.BarrierInf.LargeAt C c' n :=
    PvsNP.BarrierInf.largeAt_mono_c hnL hcc'
  -- 桥 + 规模记账 ⇒ 本层判定器是小 DAG。
  have hsize : HasDagCircuitOfSize (testFn C n) (2 ^ (c' * n)) :=
    PvsNP.SizeArith.hasDagCircuitOfSize_mono
      (polyTimeBridge_to_smallDag C K hbridge n hn)
      (pow_le_pow_right' (a := 2) (by norm_num) (Nat.mul_le_mul_right n hKc'))
  -- 安全假设抬高到本层（`n₀ = 1` ⇒ `n`）。
  have hsecn : SecureAgainstSmallDag C c' n :=
    PvsNP.Natural.secure_mono (hsec c') hn
  exact natural_barrier_secure_dag_layer C c' n hlarge hsize hsecn (F n) hnU

/-- **旧头条是它的特例**：`LargeInfUseful` 只取 `N = 1` 与给定的 `F`，
就给出本条所需的单层前提。这条也顺带证明「`∀ N` / `∀ f` 是真的用不上」。 -/
theorem natural_barrier_both_of_single (C : Property)
    (hcon : PvsNP.BridgeOpen.ConstructiveWeak C)
    (hBoth : PvsNP.BarrierBoth.LargeInfUseful C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1)
    (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  obtain ⟨c₀, hc₀⟩ := hBoth
  obtain ⟨n, hn, hnL, hnU⟩ := hc₀ 1 F hF
  exact natural_barrier_single C hcon c₀ n hn hnL F hF hnU hsec

/-! ## §2 删掉冗余前提（W4 / W5）：切片落在 `P^A` 里就够了 -/

/-- **最弱前提版坍缩**：只要「每个切片语言都在 `P^A` 里」，就有 `P^A = NP^A`。

审计 W4：`RelativizationBarrier.oracleNP_eq_oracleP_of_sliceGap` 的 `hSlice`
（`SliceGapFor A`）在证明里只被用来产出一句 `oracleSliceLang A j q ∈ PSPACE`，
再由 `hPS : PSPACE ⊆ P^A` 落进 `P^A`。把这两条合成一条
（直接假设切片 ∈ `P^A`），`hSlice` 与 `hPS` 都不再需要。 -/
theorem oracleNP_eq_oracleP_of_sliceInPSPACE (A : List Bool → Bool)
    (h : ∀ j q, oracleSliceLang A j q ∈ OracleP A) : OracleP A = OracleNP A := by
  classical
  refine Eq.symm ((oracleNP_eq_oracleP_iff_slice_subset A).2 ?_)
  rintro L ⟨W, hW, q, hq⟩
  obtain ⟨j, hdec⟩ := OracleP.exists_enum hW
  have hL : L = oracleSliceLang A j q := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hyW⟩ := (hq x).1 hx
      have hacc := (hdec y).2.2 hyW
      simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval]
      exact decide_eq_true ⟨y, hy, hacc⟩
    · intro hev
      simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval] at hev
      obtain ⟨y, hy, hacc⟩ := of_decide_eq_true hev
      have hyW : y ∈ W := (hdec y).2.1 hacc
      exact (hq x).2 ⟨y, hy, hyW⟩
  rw [hL]
  exact h j q

/-- **W5 形状 ⇒ W4 形状**：`∀ j q, 切片 ∈ PSPACE` 配 `PSPACE ⊆ P^A` 就是上面那条
的充分条件（也是卡里给的 `codeOracle2` 写法所用形状）。 -/
theorem oracleNP_eq_oracleP_of_sliceInPSPACE' (A : List Bool → Bool)
    (h : ∀ j q, oracleSliceLang A j q ∈ PSPACE) (hPS : PSPACE ⊆ OracleP A) :
    OracleP A = OracleNP A :=
  oracleNP_eq_oracleP_of_sliceInPSPACE A (fun j q => hPS (h j q))

/-- 卡上的 `codeOracle2` 版（一行推论，前提已收成审计认可的弱形状）。 -/
theorem oracleNP_eq_oracleP_codeOracle2_of_sliceInPSPACE
    (h : ∀ j q, oracleSliceLang codeOracle2 j q ∈ PSPACE) :
    OracleP codeOracle2 = OracleNP codeOracle2 :=
  oracleNP_eq_oracleP_of_sliceInPSPACE' codeOracle2 h
    pspace_subset_OracleP_unconditional_final

/-! ## §3 四个头条：按前提强度排序（前提越弱 ⇒ 结论越强）

    ┌────────────────────────────────────────────────────────────────────────┐
    │ 定理                                    真正用到的前提                    │
    ├────────────────────────────────────────────────────────────────────────┤
    │ ① natural_barrier_single  ★最强（前提最弱）                              │
    │    · ConstructiveWeak C                                                │
    │    · 存在 c 与 n ≥ 1：LargeAt C c n          ← 单层，无 ∀ N             │
    │    · 给定 F (∈ P/poly，本条其实不用) 在该层逃出  ← 无 ∀ f              │
    │    · ∀ c, SecureAgainstSmallDag C c 1                                  │
    │                                                                        │
    │ ② natural_barrier_both  = ① 的直接特例                                  │
    │    · ConstructiveWeak C                                                │
    │    · LargeInfUseful C = ∃ c, ∀ N ∀ f∈P/poly, ∃ n≥N, LargeAt ∧ f n ∉ C n │
    │      （证明里 ∀ N 只取 N=1、∀ f 只取给定 F ⇒ 实际强度 = ①）             │
    │    · ∀ c, SecureAgainstSmallDag C c 1                                  │
    │                                                                        │
    │ ③ natural_barrier_inf   （BarrierInf）                                  │
    │    · ConstructiveWeak C                                                │
    │    · UsefulAgainstPPoly C（每层都有 P/poly 族逃出）                     │
    │    · LargeInf C = ∃ c, ∀ N, ∃ n ≥ N, LargeAt C c n（两条无穷独立取）    │
    │    · ∀ c, SecureAgainstSmallDag C c 1                                  │
    │                                                                        │
    │ ④ no_natural_property_dag_closed_final （BarrierFinal）★最弱（前提最强）│
    │    · 旧口径：规模假设写成全 m 量词 + m = 0 补丁                         │
    └────────────────────────────────────────────────────────────────────────┘

    强度链（前提强度 ≥ 方向）：① ≤ ② ≤ ③ ≤ ④
      · ① ≤ ②：`natural_barrier_both_of_single`（本文件，一句 obtain）
      · ② ≤ ③：未机检（`LargeInfUseful` 与 `UsefulAgainstPPoly + LargeInf`
        的反方向是 BarrierBoth.lean:60-66 自己登记的未机检推理；本卡没碰）
      · ③ ≤ ④：`BarrierInf` 文件头声明的重写关系，本卡没碰

    另：§2 的 `oracleNP_eq_oracleP_of_sliceInPSPACE` 是本文件对相对化那条
    （`oracleNP_eq_oracleP_of_sliceGap` = hSlice + hPS）的弱化，前提少一条。 -/

end PvsNP.BarrierSingle

/-! ## 公理审计 -/

#print axioms PvsNP.BarrierSingle.natural_barrier_single
#print axioms PvsNP.BarrierSingle.natural_barrier_both_of_single
#print axioms PvsNP.BarrierSingle.oracleNP_eq_oracleP_of_sliceInPSPACE
#print axioms PvsNP.BarrierSingle.oracleNP_eq_oracleP_of_sliceInPSPACE'
#print axioms PvsNP.BarrierSingle.oracleNP_eq_oracleP_codeOracle2_of_sliceInPSPACE
