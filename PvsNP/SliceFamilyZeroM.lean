/-
# L121 · `hzeroM` 的机器内容：零预算链接受 ⟺ `RejB B []`

`SliceFamilyV6.sliceFamilyCorrectOn_v6` 的唯一机器槽 `hzeroM` 是（逐字）：

```
OAcceptsInSpace (sliceMachineForAll B l (HofPin 0 c1) CT d q).M A x
    |x|^d+d  (configCount …)   ↔   RejB B []        （当 q.eval |x| = 0）
```

## 本文件机检了什么（不许夸大）

| # | 定理 | 内容 |
|---|---|---|
| 1 | `chain0_accepts_iff_rejB` | `(∃T, 前端 ▸ 链 跑到接受态) ↔ RejB B []`，**无条件** |
| 2 | `accepts_imp_rejB` | `hzeroM` 的 **(⇒) 半边，任意 `S T`，无条件** |
| 3 | `rejB_imp_accepts_of_trace` | `(⇐)` 半边：接受 ⟸ **一条显式轨迹账 `htrace`** |
| 4 | `hzeroM_iff_of_trace` | ⇒ ⇒ `hzeroM`（任意 `S T`）**⟺ `htrace`** |
| 5 | `hzeroM_pin_of_trace` | V6 逐字形状（`Hof := HofPin 0 c1`，`S/T` 取 `sliceMachineForAll` 的）已填 |
| 6 | `eq_nil_of_eval_zero` | `coeffsOf q = [0,c1]` 且 `q.eval |x| = 0` ⇒ `x = []`（零预算只在空输入） |
| 7 | `coeffsOf_ne_zero_zero` | `coeffsOf q ≠ [0,0]` ⇒ V6 的 `c1 = 0` 子情形自动为假 |

## 判断（本文件的实质结论）

**`hzeroM` 不是机器语义缺口**：机器半（「零预算链接受 ⟺ `RejB B []`」）已是定理
（`SliceFamilyChain0.chainFront0_decides` 经 `SliceFamilyFront0` 的 `ChainFront` 实例；
L67/L72），本文件把它接到 `OAcceptsInSpace` 的 `(⇒)` 半边，**零残余**。

剩下的唯一残余是**数值预算搬运**：从 `RejB B []` 造出 `htrace`
（即 `T0 ≤ configCount k 3 (|x|^d + d)` 与 m=0 的 space 账 ≤ `|x|^d + d`）。
本文件**不**声称已造，`hzeroM_iff_of_trace` 把它写成了精确的 `⟺`。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyFront0
import PvsNP.SliceFamilyPinFront
import PvsNP.SliceFamilyCoeffs

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyZeroM

open Polynomial
open PvsNP (OAcceptsInSpace)
open PvsNP.EvalPolyTM (polyEval)
open PvsNP.SliceFamilyFront (Station oneEntry frontTM)
open PvsNP.SliceFamilyCoeffs
  (coeffsOf polyEval_coeffsOf sliceMachineForAll sliceMachineForAll_OAccepts_iff)
open PvsNP.SliceFamilyPinFront (HofPin station_pin)
open PvsNP.SliceFamilyLang (RejB)
open PvsNP.EnumChain (chainTM)
open PvsNP.EnumLoop (CleanHaltsPTB)
open PvsNP.EnumChainFull (entryTape)

/-! ## §1 复合整链的简写 -/

/-- 复合整链 `前端 ▸ 枚举链`（与 `sliceMachineForAll … .M` 的 `Fin` 换名之前的本体同一）。 -/
noncomputable abbrev compTM {Qb QH QCT : Type} [DecidableEq Qb] [DecidableEq QH] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) :=
  (frontTM (Hof (coeffsOf q)) CT).seq (chainTM B l.length)

/-! ## §2 系数形状：`coeffsOf q = [0,c1]` 的算术与不可退化 -/

/-- `polyEval [0,c1] n = c1 * n`。 -/
theorem polyEval_pair_zero (c1 n : ℕ) : polyEval [0, c1] n = c1 * n := by
  simp [PvsNP.EvalPolyTM.polyEval]

/-- `q.eval n = c1 * n`（只要 `coeffsOf q = [0,c1]`）。 -/
theorem eval_of_coeffs_pair {q : ℕ[X]} {c1 : ℕ} (h : coeffsOf q = [0, c1]) (n : ℕ) :
    q.eval n = c1 * n := by
  rw [← polyEval_coeffsOf q n, h, polyEval_pair_zero]

/-- `coeffsOf q = [0,c1]` ⇒ `natDegree q = 1`。 -/
theorem natDegree_of_coeffs_pair {q : ℕ[X]} {c1 : ℕ} (h : coeffsOf q = [0, c1]) :
    q.natDegree = 1 := by
  have hlen : q.natDegree + 1 = 2 := by
    have := congrArg List.length h
    simp only [PvsNP.SliceFamilyCoeffs.coeffsOf_length, List.length_cons,
      List.length_nil] at this
    omega
  omega

/-- `coeffsOf q = [0,c1]` ⇒ `q.coeff 1 = c1`。 -/
theorem coeff_one_of_coeffs_pair {q : ℕ[X]} {c1 : ℕ} (h : coeffsOf q = [0, c1]) :
    q.coeff 1 = c1 := by
  have hdeg := natDegree_of_coeffs_pair h
  have hmap : coeffsOf q = [q.coeff 0, q.coeff 1] := by
    have hrange : List.range (1 + 1) = [0, 1] := by decide
    simp only [PvsNP.SliceFamilyCoeffs.coeffsOf, hdeg, hrange, List.map_cons, List.map_nil]
  rw [hmap] at h
  exact (List.cons_eq_cons.mp (List.cons_eq_cons.mp h).2).1

/-- **`c1 ≠ 0`**：`coeffsOf q = [0,c1]` 时 `c1` 是一次项系数，是首项系数。 -/
theorem coeff_one_ne_zero {q : ℕ[X]} {c1 : ℕ} (h : coeffsOf q = [0, c1]) : c1 ≠ 0 := by
  have hdeg := natDegree_of_coeffs_pair h
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.natDegree_zero] at hdeg
    omega
  have hlead : q.coeff q.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq0
  rw [hdeg, coeff_one_of_coeffs_pair h] at hlead
  exact hlead

/-- **`coeffsOf q ≠ [0,0]`**：V6 的 `c1 = 0` 子情形不可能（首项系数非零）。 -/
theorem coeffsOf_ne_zero_zero (q : ℕ[X]) : coeffsOf q ≠ [0, 0] :=
  fun h => coeff_one_ne_zero h rfl

/-- **零预算只在空输入**：`coeffsOf q = [0,c1]` 且 `q.eval |x| = 0` ⇒ `x = []`。 -/
theorem eq_nil_of_eval_zero {q : ℕ[X]} {c1 : ℕ} (hcoeffs : coeffsOf q = [0, c1])
    {x : List Bool} (h0 : q.eval x.length = 0) : x = [] := by
  have hc1 : c1 ≠ 0 := coeff_one_ne_zero hcoeffs
  have h : c1 * x.length = 0 := by
    rw [← eval_of_coeffs_pair hcoeffs x.length]
    exact h0
  rcases Nat.mul_eq_zero.mp h with hc | hn
  · exact absurd hc hc1
  · exact List.eq_nil_of_length_eq_zero hn

/-! ## §3 机器半：零预算链接受 ⟺ `RejB B []`（无条件，可达性口径） -/

/-- **零预算整链判定（可达性口径，无条件）**：`polyEval (coeffsOf q) |x| = 0` 时，
复合整链从 `x` 出发能到接受态 ⟺ `RejB B []`。

就是 `SliceFamilyFront0.sliceChainFront_zero_accepts_iff`（L72；内部是
`SliceFamilyChain0.chainFront0_decides`，即 L67 的 `m = 0` 轨迹账）。 -/
theorem chain0_accepts_iff_rejB {Qb QH QCT : Type} [DecidableEq Qb]
    [DecidableEq QH] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) (x : List Bool)
    {hsteps ctsteps : ℕ → ℕ}
    (hHq : Station (Hof (coeffsOf q)) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval (coeffsOf q) n)) hsteps)
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    {b : ℕ} (hclean : CleanHaltsPTB B 0 b 1)
    (hx0 : polyEval (coeffsOf q) x.length = 0) :
    (∃ T : ℕ, ((compTM B l Hof CT q).run T ((compTM B l Hof CT q).init x)).state
        = (compTM B l Hof CT q).accept) ↔ RejB B [] :=
  PvsNP.SliceFamilyFront0.sliceChainFront_zero_accepts_iff B l (coeffsOf q)
    (Hof (coeffsOf q)) CT hHq hCT hblank hne hsA hsR hl x hclean hx0

/-! ## §4 `hzeroM` 的 (⇒) 半边：任意 `S T`，无条件 -/

/-- **接受 ⇒ `RejB B []`**（`hzeroM` 的 (⇒) 半边）：复合机在**任意**预算 `S T` 内
（含 space 界）接受 `x`，则 `RejB B []`。零假设、零数值残余。 -/
theorem accepts_imp_rejB {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool) (q : ℕ[X])
    (x : List Bool) (S T : ℕ) {hsteps ctsteps : ℕ → ℕ}
    (hHq : Station (Hof (coeffsOf q)) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval (coeffsOf q) n)) hsteps)
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    {b : ℕ} (hclean : CleanHaltsPTB B 0 b 1)
    (hx0 : polyEval (coeffsOf q) x.length = 0)
    (hO : OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x S T) :
    RejB B [] := by
  have ha := ((sliceMachineForAll_OAccepts_iff B l Hof CT d q A x S T).mp hO).1
  exact (chain0_accepts_iff_rejB B l Hof CT q x hHq hCT hblank hne hsA hsR hl hclean hx0).mp
    ⟨T, ha⟩

/-! ## §5 `hzeroM` 的 (⇐) 半边：⟸ 一条显式轨迹账 `htrace` -/

/-- **轨迹账 ⇒ 接受**（`hzeroM` 的 (⇐) 半边）：若存在 `T0 ≤ T`，机器在 `T0` 步落到
接受态、且 `t ≤ T0` 全程 space ≤ `S`，则 `OAcceptsInSpace … S T` 成立。

这就是 `hzeroM` 剩下的**全部数值内容**：`T0` 的步数界 + m=0 的 space 界。 -/
theorem OAccepts_of_trace {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool) (q : ℕ[X])
    (x : List Bool) (S T : ℕ)
    (htrace : ∃ T0 : ℕ, T0 ≤ T ∧
      ((compTM B l Hof CT q).run T0 ((compTM B l Hof CT q).init x)).state
          = (compTM B l Hof CT q).accept ∧
      ∀ t ≤ T0, ((compTM B l Hof CT q).run t ((compTM B l Hof CT q).init x)).space ≤ S) :
    OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x S T := by
  obtain ⟨T0, hT0, hacc, hsp⟩ := htrace
  set F := compTM B l Hof CT q with hF
  refine (sliceMachineForAll_OAccepts_iff B l Hof CT d q A x S T).mpr ⟨?_, ?_⟩
  · rw [show T = T0 + (T - T0) by omega, TM.run_add,
      TM.run_of_halted (M := F) (Or.inl hacc) (T - T0)]
    exact hacc
  · intro t ht
    by_cases h1 : t ≤ T0
    · exact hsp t h1
    · have ht0 : T0 < t := Nat.lt_of_not_le h1
      have hEq : F.run t (F.init x) = F.run T0 (F.init x) := by
        rw [show t = T0 + (t - T0) by omega, TM.run_add,
          TM.run_of_halted (M := F) (Or.inl hacc) (t - T0)]
      rw [hEq]
      exact hsp T0 le_rfl

/-- **`hzeroM`（任意 `S T`）⟺ 轨迹账**：⇒ 半边无条件（§4），⇐ 半边就是 `htrace`。 -/
theorem hzeroM_iff_of_trace {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool) (q : ℕ[X])
    (x : List Bool) (S T : ℕ) {hsteps ctsteps : ℕ → ℕ}
    (hHq : Station (Hof (coeffsOf q)) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval (coeffsOf q) n)) hsteps)
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    {b : ℕ} (hclean : CleanHaltsPTB B 0 b 1)
    (hx0 : polyEval (coeffsOf q) x.length = 0)
    (htrace : ∃ T0 : ℕ, T0 ≤ T ∧
      ((compTM B l Hof CT q).run T0 ((compTM B l Hof CT q).init x)).state
          = (compTM B l Hof CT q).accept ∧
      ∀ t ≤ T0, ((compTM B l Hof CT q).run t ((compTM B l Hof CT q).init x)).space ≤ S) :
    OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x S T ↔ RejB B [] :=
  ⟨accepts_imp_rejB B l Hof CT d A q x S T hHq hCT hblank hne hsA hsR hl hclean hx0,
    fun _ => OAccepts_of_trace B l Hof CT d A q x S T htrace⟩

/-! ## §6 V6 逐字形状：`Hof := HofPin 0 c1`，`S/T` 取 `sliceMachineForAll` 的 -/

/-- **`hzeroM` 的 V6 形状（填到数值残余）**：`coeffsOf q = [0,c1]`、`q.eval |x| = 0`，
预算取 `sliceMachineForAll … .S/.T`，结论 `OAcceptsInSpace ↔ RejB B []`。

所有机器槽都是本文件内部消掉的（`hH` 由 `station_pin` 供，`hCT` 是输入）；
剩下的只有 `htrace`（`T0 ≤ configCount …` + m=0 的 space 账）。 -/
theorem hzeroM_pin_of_trace {Qb QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (hl : l ≠ [])
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool)
    {c1 : ℕ} (q : ℕ[X]) (x : List Bool)
    (hcoeffs : coeffsOf q = [0, c1]) (h0 : q.eval x.length = 0)
    {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {b : ℕ} (hclean : CleanHaltsPTB B 0 b 1)
    (htrace : ∃ T0 : ℕ,
      T0 ≤ (sliceMachineForAll B l (HofPin 0 c1) CT d q).T x.length ∧
      ((compTM B l (HofPin 0 c1) CT q).run T0
            ((compTM B l (HofPin 0 c1) CT q).init x)).state
          = (compTM B l (HofPin 0 c1) CT q).accept ∧
      ∀ t ≤ T0,
        ((compTM B l (HofPin 0 c1) CT q).run t
          ((compTM B l (HofPin 0 c1) CT q).init x)).space
          ≤ (sliceMachineForAll B l (HofPin 0 c1) CT d q).S x.length) :
    OAcceptsInSpace (sliceMachineForAll B l (HofPin 0 c1) CT d q).M A x
        ((sliceMachineForAll B l (HofPin 0 c1) CT d q).S x.length)
        ((sliceMachineForAll B l (HofPin 0 c1) CT d q).T x.length)
      ↔ RejB B [] := by
  have hx0 : polyEval (coeffsOf q) x.length = 0 := by
    rw [polyEval_coeffsOf]; exact h0
  exact hzeroM_iff_of_trace B l (HofPin 0 c1) CT d A q x _ _
    (station_pin 0 c1 q hcoeffs) hCT hblank hne hsA hsR hl hclean hx0 htrace

/-- **`hzeroM` 的 (⇒) 半边（V6 逐字形状，零残余）**：不需要 `htrace`，也不需要
任何步数/空间账 —— 复合机在 `sliceMachineForAll` 的预算内接受 ⇒ `RejB B []`。 -/
theorem hzeroM_pin_mp {Qb QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (hl : l ≠ [])
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool)
    {c1 : ℕ} (q : ℕ[X]) (x : List Bool)
    (hcoeffs : coeffsOf q = [0, c1]) (h0 : q.eval x.length = 0)
    {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {b : ℕ} (hclean : CleanHaltsPTB B 0 b 1)
    (hO : OAcceptsInSpace (sliceMachineForAll B l (HofPin 0 c1) CT d q).M A x
        ((sliceMachineForAll B l (HofPin 0 c1) CT d q).S x.length)
        ((sliceMachineForAll B l (HofPin 0 c1) CT d q).T x.length)) :
    RejB B [] := by
  have hx0 : polyEval (coeffsOf q) x.length = 0 := by
    rw [polyEval_coeffsOf]; exact h0
  exact accepts_imp_rejB B l (HofPin 0 c1) CT d A q x _ _
    (station_pin 0 c1 q hcoeffs) hCT hblank hne hsA hsR hl hclean hx0 hO

end SliceFamilyZeroM
end PvsNP

/-! 公理审计：只应出现 `propext` / `Classical.choice` / `Quot.sound`。 -/
#print axioms PvsNP.SliceFamilyZeroM.polyEval_pair_zero
#print axioms PvsNP.SliceFamilyZeroM.eval_of_coeffs_pair
#print axioms PvsNP.SliceFamilyZeroM.coeff_one_ne_zero
#print axioms PvsNP.SliceFamilyZeroM.coeffsOf_ne_zero_zero
#print axioms PvsNP.SliceFamilyZeroM.eq_nil_of_eval_zero
#print axioms PvsNP.SliceFamilyZeroM.chain0_accepts_iff_rejB
#print axioms PvsNP.SliceFamilyZeroM.accepts_imp_rejB
#print axioms PvsNP.SliceFamilyZeroM.OAccepts_of_trace
#print axioms PvsNP.SliceFamilyZeroM.hzeroM_iff_of_trace
#print axioms PvsNP.SliceFamilyZeroM.hzeroM_pin_of_trace
#print axioms PvsNP.SliceFamilyZeroM.hzeroM_pin_mp
