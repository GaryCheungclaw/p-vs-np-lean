/-
# L52 · `coeffsOf`：把 `q : ℕ[X]` 物化成系数列表（前端机的最后一块）

## 要解决的缺口（`NOTES_L50_HALT.md` §5.1 的精确陈述）

`SliceFamilyCorrect`（`FinalBGS.lean:135`）对**所有** `q : ℕ[X]` 量化，而
`selChain` 的 `m` 是常数参数（`not_lang_of_fixed_m` 机检了常数 `m` 必不够）。
L39/L50 已有前端机 `sliceChainFront`：`mOf x = polyEval coeffs |x|` 由 Horner 站 `H`
物化 —— 但它吃的是**给定的** `coeffs : List ℕ`，而且 `sliceChainFront_accepts_iff`
要 `hq : ∀ n, q.eval n = polyEval coeffs n`。仓库里**没有**
`coeffsOf : ℕ[X] → List ℕ`，所以 `hq` 只能对常数多项式成立。

## 本文件交付（全部真命题，零 sorry）

1. **`coeffsOf q`**（`:64`）：`(List.range (q.natDegree + 1)).map q.coeff`
   —— 从不依赖任何编码的、`q` 自身的系数函数读出；
2. **`polyEval_coeffsOf`**（`:116`）：`polyEval (coeffsOf q) n = q.eval n`
   —— `hq` 的**无条件全 `q` 版**。核心是 `polyEval_map_range`（`:106`，
   `foldr` 语义 = `∑ i ∈ range k, f i * n^i`）＋ Mathlib 的
   `Polynomial.eval_eq_sum_range`；
3. **`mem_rejectedCandLang_eval_iff`**（`:142`）：把 L48 `rejB_iff_sliceOf` 的
   「常数 `m`（`hq : ∀ n, q.eval n = m`）」前提换成 `m := q.eval x.length`
   —— 这是「全 `q`」那一半语言桥；
4. **`sliceMachineForAll`**（`:158`）：`ℕ[X] → SliceMachine`，
   `q ↦ sliceMachineFront B l (Hof (coeffsOf q)) CT d`；
5. **`sliceMachineForAll_accepts_iff`**（`:209`）：**∀ `q`**，
   前端 + 链的接受 ⟺ `x ∈ sliceOf W q`，`m = q.eval |x|` **由机器算出来**
   （不再是参数），前提里没有 `hq`。
6. **步数账**（§5）：`exists_d_frontSteps_coeffsOf`（`:247`）—— `d` 由 `q` 的多项式增长
   给出（`polyStep_eval q`），不再依赖 `coeffs` 数据。
7. **机器级桥（§6）**：`sliceMachineForAll_OAccepts_iff`（`:298`，`OAcceptsInSpace`
   摊回「跑 `T` 步到接受 ∧ 全程空间 ≤ `S`」）+ `mem_sliceOf_of_OAccepts`（`:344`，
   `SliceFamilyCorrect` 的右⇒左一半，全 `q`）。

⚠️ 仍然**没有**做的事（不假装）：`SliceFamilyCorrect` 的 oracle 版
（`W ∈ OracleP A` 的内层是 `OTM`，要 `SliceFamilyOracle.chainOTM` 的前端版本）
与预算半的实例化 —— 见 `NOTES_L52_COEFFS.md` §3。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyHalt

namespace PvsNP
namespace SliceFamilyCoeffs

open Polynomial
open PvsNP.EvalPolyTM (polyEval polyEval_cons)
open PvsNP.EnumChainFull (entryTape)
open PvsNP.SliceFamilyFront (Station oneEntry frontTM frontSteps frontState_card)
open PvsNP.SliceFamilyLang (RejB mem_rejectedCandLang)
open PvsNP.EnumLoop (CleanHaltsPTB)
open PvsNP (sumFinEquiv)
open PvsNP.SliceFamilyFin (gammaEquiv otmOfTM)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 1. `coeffsOf`：`q` 的系数列表 -/

/-- `q` 的系数列表：`[q.coeff 0, q.coeff 1, …, q.coeff q.natDegree]`
（`polyEval` 的口径：`coeffs = [c₀,c₁,…]` 表示 `c₀ + c₁n + c₂n² + …`）。

只依赖 `q` 自身的 `coeff` 函数，不需要任何「多项式的编码」——
这也是为什么 `sel : (W) → ℕ[X] → SliceMachine` 可以直接按 `q` 造机器。 -/
noncomputable def coeffsOf (q : ℕ[X]) : List ℕ :=
  (List.range (q.natDegree + 1)).map q.coeff

@[simp] theorem coeffsOf_length (q : ℕ[X]) : (coeffsOf q).length = q.natDegree + 1 := by
  simp [coeffsOf]

/-- `coeffsOf q` 永不为空（至少带上常数项）。 -/
theorem coeffsOf_ne_nil (q : ℕ[X]) : coeffsOf q ≠ [] := by
  intro h
  have := coeffsOf_length q
  rw [h] at this
  simp at this

/-- 零多项式：`coeffsOf 0 = [0]`（`polyEval [0] n = 0 = 0.eval n`）。 -/
theorem coeffsOf_zero : coeffsOf (0 : ℕ[X]) = [0] := by
  simp [coeffsOf]

/-! ## 2. `polyEval (coeffsOf q) = q.eval`（`hq` 的全 `q` 版）

`polyEval cs n = cs.foldr (fun c acc => acc * n + c) 0`（`EvalPolyTM.lean:54`，
**从高次往低次** Horner）。`coeffsOf q` 是 `f = q.coeff` 在 `range (natDegree+1)` 上的像，
所以要把「`foldr` 语义」换成「有限和」，再用 `Polynomial.eval_eq_sum_range`。 -/

/-- **带初值的 `foldr`**：`foldr f v cs = v * n^|cs| + foldr f 0 cs`
（`v` 就是被后面所有系数乘出来的那个尾常数）。 -/
theorem foldr_affine_from (cs : List ℕ) (n v : ℕ) :
    cs.foldr (fun c acc => acc * n + c) v = v * n ^ cs.length + polyEval cs n := by
  induction cs with
  | nil => simp [polyEval]
  | cons c cs ih =>
      rw [List.foldr_cons, ih, polyEval_cons, List.length_cons, pow_succ]
      ring

/-- **追加一个系数**：`polyEval (cs ++ [c]) n = polyEval cs n + c * n^|cs|`。 -/
theorem polyEval_append_singleton (cs : List ℕ) (c n : ℕ) :
    polyEval (cs ++ [c]) n = polyEval cs n + c * n ^ cs.length := by
  show (cs ++ [c]).foldr (fun c acc => acc * n + c) 0 = _
  rw [List.foldr_append]
  have hc : ([c] : List ℕ).foldr (fun c acc => acc * n + c) 0 = c := by simp
  rw [hc, foldr_affine_from cs n c, Nat.add_comm]

/-- **`foldr` 语义 = 有限和**：`polyEval (map f (range k)) n = ∑ i ∈ range k, f i * n^i`。 -/
theorem polyEval_map_range (f : ℕ → ℕ) (n : ℕ) :
    ∀ k : ℕ, polyEval ((List.range k).map f) n = ∑ i ∈ Finset.range k, f i * n ^ i
  | 0 => by simp [polyEval]
  | k + 1 => by
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        polyEval_append_singleton, polyEval_map_range f n k, Finset.sum_range_succ,
        List.length_map, List.length_range]

/-- **主定理**：`q` 的系数列表在 `polyEval` 口径下算出来的就是 `q.eval`
（对所有 `q`、所有 `n` 无条件成立）。 -/
theorem polyEval_coeffsOf (q : ℕ[X]) (n : ℕ) :
    polyEval (coeffsOf q) n = q.eval n := by
  rw [coeffsOf, polyEval_map_range, ← Polynomial.eval_eq_sum_range]

/-- 两个常用实例（仓库里出现的两个具体多项式）：把 `hq` 从「常数」改成「真的对得上」。 -/
theorem polyEval_coeffsOf_X (n : ℕ) : polyEval (coeffsOf (Polynomial.X : ℕ[X])) n = n := by
  rw [polyEval_coeffsOf, Polynomial.eval_X]

theorem polyEval_coeffsOf_C (c n : ℕ) :
    polyEval (coeffsOf (Polynomial.C c : ℕ[X])) n = c := by
  rw [polyEval_coeffsOf, Polynomial.eval_C]

/-- `q.eval` 是 `PolyStep`，所以 `polyEval (coeffsOf q)` 也是（同一个函数）。 -/
theorem polyStep_polyEval_coeffsOf (q : ℕ[X]) :
    PolyStep (fun n : ℕ => polyEval (coeffsOf q) n) :=
  PolyStep.mono (polyStep_eval q) (fun n => by rw [polyEval_coeffsOf])

/-! ## 3. 语言桥：`m = q.eval |x|` 的拒绝候选 ⟺ 切片

L48 的 `rejB_iff_sliceOf` 要求 `hq : ∀ n, q.eval n = m`（`q` 是常数多项式）。
换成 `m := q.eval x.length` 之后，这条前提消失：切片那一侧的长度恰是
`q.eval x.length`，两侧逐字对齐。 -/

/-- **全 `q` 的语言桥**：`x` 属于「长度 `q.eval |x|` 的被拒候选」
⟺ `x ∈ sliceOf W q`。前提 `hbr` 只逐串说「`B` 干净拒绝 ⟺ 属于 `W`」，
不含切片、不含复合机。 -/
theorem mem_rejectedCandLang_eval_iff {Qb : Type} [DecidableEq Qb]
    {B : TM Qb (Option Bool)} {W : Language}
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (RejB B y ↔ y ∈ W))
    (q : ℕ[X]) (x : List Bool) :
    x ∈ rejectedCandLang B (q.eval x.length) ↔ x ∈ sliceOf W q := by
  rw [mem_rejectedCandLang, mem_sliceOf]
  exact ⟨fun ⟨s, hs, hrej⟩ => ⟨s, hs, (hbr _ s hs).mp hrej⟩,
    fun ⟨s, hs, hsW⟩ => ⟨s, hs, (hbr _ s hs).mpr hsW⟩⟩

/-! ## 4. 接进 `sliceChainFront`：`∀ q, SliceMachine`

`Hof : List ℕ → TM QH (Option Bool)` 是「Horner 站」的家族（按系数列表硬连线；
`Hof coeffs` 的规格就是 `Station … (fun n => oneEntry (polyEval coeffs n))`）。
`q` 只通过 `coeffsOf q` 进去 —— 这就是「`m = q.eval |x|` 由机器算出来」的落点。 -/

/-- **`ℕ[X] → SliceMachine`**：`q ↦ 前端机(B, l, Hof (coeffsOf q), CT) + 枚举链`。 -/
noncomputable def sliceMachineForAll {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) : ℕ[X] → SliceMachine :=
  fun q => SliceFamilyFront.sliceMachineFront B l (Hof (coeffsOf q)) CT d

@[simp] theorem sliceMachineForAll_k {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (q : ℕ[X]) :
    (sliceMachineForAll B l Hof CT d q).k
      = Fintype.card (SliceFamilyFront.FrontState QH QCT Qb l) + 1 := rfl

@[simp] theorem sliceMachineForAll_alph {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (q : ℕ[X]) :
    (sliceMachineForAll B l Hof CT d q).m = 3 := rfl

@[simp] theorem sliceMachineForAll_d {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (q : ℕ[X]) :
    (sliceMachineForAll B l Hof CT d q).d = d := rfl

/-- 空间预算 `S n = n^d + d`（`SliceMachine.S` 的定义体）。 -/
@[simp] theorem sliceMachineForAll_S {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d n : ℕ) (q : ℕ[X]) :
    (sliceMachineForAll B l Hof CT d q).S n = n ^ d + d := rfl

/-- 步数预算 `T n = configCount k 3 (n^d+d)`（`SliceMachine.T` 的定义体）。 -/
@[simp] theorem sliceMachineForAll_T {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d n : ℕ) (q : ℕ[X]) :
    (sliceMachineForAll B l Hof CT d q).T n
      = configCount (Fintype.card (SliceFamilyFront.FrontState QH QCT Qb l) + 1) 3 (n ^ d + d) := rfl

/-- **语言半（全 `q`，`m = q.eval |x|` 机算）**：前端 + 链在接受态可达
⟺ `x ∈ sliceOf W q`。

前提（都**不提 `x`、不提 `q`、不提切片**，除了 `hm` 这个非退化条件）：
1. `hH`：Horner 站家族 `Hof` 的规格（每段 `1^n ↦ 1^{polyEval coeffs n}`）；
2. `hCT`：计数器站把 `1^m ↦ entryTape B l m`；
3. `B` 的形状条件（`chainFront_accept_iff` 要的那串）；
4. `hbr`：`B` 干净拒绝 ⟺ 属于 `W`（逐串，长度无关，所以全 `q` 通用）；
5. `hclean`：每个长度 `m` 的候选在 `b m` 步内干净停机。

对比 L50 `selChain_lang`：那里的 `m` 是参数、`hq` 要求 `q` 常数；这里没有 `hq`。 -/
theorem sliceMachineForAll_accepts_iff {Qb QH QCT : Type}
    [DecidableEq Qb] [Fintype Qb] [DecidableEq QH] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval coeffs n)) (hsteps coeffs))
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    {W : Language} (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, CleanHaltsPTB B m (b m) 1)
    (q : ℕ[X]) (x : List Bool) (hm : 1 ≤ q.eval x.length) :
    (∃ T : ℕ, (((frontTM (Hof (coeffsOf q)) CT).seq
          (EnumChain.chainTM B l.length)).run T
        (((frontTM (Hof (coeffsOf q)) CT).seq
          (EnumChain.chainTM B l.length)).init x)).state
      = ((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).accept)
      ↔ x ∈ sliceOf W q := by
  have hq : ∀ n : ℕ, q.eval n = polyEval (coeffsOf q) n :=
    fun n => (polyEval_coeffsOf q n).symm
  have hcl : CleanHaltsPTB B (polyEval (coeffsOf q) x.length) (b (q.eval x.length)) 1 := by
    rw [polyEval_coeffsOf]; exact hclean (q.eval x.length)
  have hm' : 1 ≤ polyEval (coeffsOf q) x.length := by rw [polyEval_coeffsOf]; exact hm
  have key := SliceFamilyFront.sliceChainFront_accepts_iff (QH := QH) (QCT := QCT)
    (hsteps := hsteps (coeffsOf q)) (ctsteps := ctsteps)
    B l (coeffsOf q) (Hof (coeffsOf q)) CT
    (hH (coeffsOf q)) hCT hblank hne hsA hsR hl q hq x hcl hm'
  exact key.trans (mem_rejectedCandLang_eval_iff hbr q x)

/-! ## 5. 步数账：`d` 只依赖 `q`（`polyStep_eval q`），不再依赖 `coeffs`

L50 的 `exists_d_frontSteps_bound` 已经把「枚举那一截」压进 `configCount`，
但它要 `hpe : PolyStep (fun n => polyEval coeffs n)` 与 `hfront`（逐点）。
这里把 `coeffs` 换成 `coeffsOf q`：`hpe` 无条件可得（`polyStep_polyEval_coeffsOf`），
只剩 `hfront` 这一条真正的枚举步数界。 -/

/-- **`∃d` 步数账（全 `q` 版）**：`d` 由 `q` 的多项式增长给出。 -/
theorem exists_d_frontSteps_coeffsOf (b k mw : ℕ) (hk : 1 ≤ k) (hmw : 1 ≤ mw)
    (q : ℕ[X]) (hsteps ctsteps : ℕ → ℕ)
    (hfront : ∀ n : ℕ, 2 * n + 6 + hsteps n + ctsteps (polyEval (coeffsOf q) n)
      ≤ 2 ^ (polyEval (coeffsOf q) n) * (b + 2 * polyEval (coeffsOf q) n + 7)
        + (b + polyEval (coeffsOf q) n + 2)) :
    ∃ d : ℕ, ∀ x : List Bool,
      frontSteps (coeffsOf q) hsteps ctsteps x ≤ configCount k mw (x.length ^ d + d) :=
  SliceFamilyHalt.exists_d_frontSteps_bound b k mw hk hmw (coeffsOf q)
    (polyStep_polyEval_coeffsOf q) hsteps ctsteps hfront

/-- 逐点版（与 L50 `frontSteps_le_configCount` 同形，`coeffs := coeffsOf q`）。 -/
theorem frontSteps_le_configCount_coeffsOf {k mw : ℕ} (hk : 1 ≤ k) (hmw : 1 ≤ mw)
    (q : ℕ[X]) (hsteps ctsteps : ℕ → ℕ) (x : List Bool) (b d : ℕ)
    (hfront : 2 * x.length + 6 + hsteps x.length + ctsteps (polyEval (coeffsOf q) x.length)
      ≤ 2 ^ (polyEval (coeffsOf q) x.length)
          * (b + 2 * polyEval (coeffsOf q) x.length + 7)
        + (b + polyEval (coeffsOf q) x.length + 2))
    (hS : 3 * polyEval (coeffsOf q) x.length + b + 8 ≤ x.length ^ d + d) :
    frontSteps (coeffsOf q) hsteps ctsteps x ≤ configCount k mw (x.length ^ d + d) :=
  SliceFamilyHalt.frontSteps_le_configCount hk hmw (coeffsOf q) hsteps ctsteps x b d hfront hS

/-! ## 5. 机器级：`OAcceptsInSpace` 摊成「跑 `T` 步到接受 ∧ 全程空间 ≤ `S`」

`SliceFamilyCorrect` 的右端就是 `OAcceptsInSpace`。这里把 `sliceMachineForAll` 的
`OAcceptsInSpace` 摊回到**整链的跑/空间**（与 `SliceFamilyFin.sliceMachineFin_OAccepts_iff`
同构，只是把「枚举链」换成「前端 + 枚举链」）：结构性缺口就只剩两条数值事实
（枚举那一截的步数界、前端 + 链的空间界），见 NOTES §3。 -/

set_option maxHeartbeats 2000000 in
/-- **前端 Gamma 形态的整条轨迹**：`(Fin` 形 + `Fin 3` 字母表 `)` 的跑 = 原整链跑之后
先换状态名（`Fintype.equivFin`）再换符号（`gammaEquiv`）。 -/
theorem sliceChainFrontGamma_run {Qb QH QCT : Type}
    [DecidableEq Qb] [Fintype Qb] [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (H : TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (t : ℕ) (x : List Bool) :
    (SliceFamilyFront.sliceChainFrontGamma B l H CT).run t
        ((SliceFamilyFront.sliceChainFrontGamma B l H CT).init x)
      = ((((((frontTM H CT).seq (EnumChain.chainTM B l.length)).run t
            (((frontTM H CT).seq (EnumChain.chainTM B l.length)).init x)).reindex
          (Fintype.equivFin (SliceFamilyFront.FrontState QH QCT Qb l))).mapSym gammaEquiv)) := by
  have hM : SliceFamilyFront.sliceChainFrontGamma B l H CT
      = (((frontTM H CT).seq (EnumChain.chainTM B l.length)).reindex
          (Fintype.equivFin (SliceFamilyFront.FrontState QH QCT Qb l))).mapSym gammaEquiv := rfl
  rw [hM]
  rw [mapSym_init gammaEquiv
        (((frontTM H CT).seq (EnumChain.chainTM B l.length)).reindex
          (Fintype.equivFin (SliceFamilyFront.FrontState QH QCT Qb l))) x,
      mapSym_run gammaEquiv gammaEquiv.injective _ t, TM.reindex_init, TM.reindex_run]

set_option maxHeartbeats 2000000 in
/-- **`sliceMachineForAll` 的 `OAcceptsInSpace` 摊平**（无额外前提，纯桥）。 -/
theorem sliceMachineForAll_OAccepts_iff {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (q : ℕ[X])
    (A : List Bool → Bool) (x : List Bool) (S T : ℕ) :
    OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x S T ↔
      ((((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).run T
          (((frontTM (Hof (coeffsOf q)) CT).seq
            (EnumChain.chainTM B l.length)).init x)).state
        = ((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).accept ∧
       ∀ t ≤ T, (((frontTM (Hof (coeffsOf q)) CT).seq
            (EnumChain.chainTM B l.length)).run t
          (((frontTM (Hof (coeffsOf q)) CT).seq
            (EnumChain.chainTM B l.length)).init x)).space ≤ S) := by
  set F := (frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length) with hF
  set e := Fintype.equivFin (SliceFamilyFront.FrontState QH QCT Qb l) with he
  have h := SliceFamilyFin.otmOfTM_fin_OAccepts_iff
    (SliceFamilyFront.sliceChainFrontGamma B l (Hof (coeffsOf q)) CT) A x S T
  refine (show OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x S T
      ↔ OAcceptsInSpace ((otmOfTM (SliceFamilyFront.sliceChainFrontGamma
            B l (Hof (coeffsOf q)) CT)).reindex
          (sumFinEquiv (Fintype.card (SliceFamilyFront.FrontState QH QCT Qb l)) 1))
          A x S T from Iff.rfl).trans ?_
  refine h.trans ?_
  constructor
  · rintro ⟨ha, hs⟩
    refine ⟨?_, fun t ht => ?_⟩
    · rw [sliceChainFrontGamma_run] at ha
      exact e.injective ha
    · have := hs t ht
      rw [sliceChainFrontGamma_run] at this
      simpa [mapSym_space, Cfg.reindex_space] using this
  · rintro ⟨ha, hs⟩
    refine ⟨?_, fun t ht => ?_⟩
    · rw [sliceChainFrontGamma_run]
      exact congrArg e ha
    · rw [sliceChainFrontGamma_run]
      simpa [mapSym_space, Cfg.reindex_space] using hs t ht


set_option maxHeartbeats 2000000 in
/-- **`SliceFamilyCorrect` 的右 ⇒ 左一半（全 `q`，机器级）**：只要 `sliceMachineForAll`
在**任意**空间/步数预算下接受 `x`，就有 `x ∈ sliceOf W q`。

（反方向还要「`T` 足够大」这条步数界 —— 见 `exists_d_frontSteps_coeffsOf` 与 NOTES §3；
那条是数值账，不是结构性缺口。） -/
theorem mem_sliceOf_of_OAccepts {Qb QH QCT : Type}
    [DecidableEq Qb] [Fintype Qb] [Fintype QH] [Fintype QCT]
    [DecidableEq QH] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool)) (d : ℕ)
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval coeffs n)) (hsteps coeffs))
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    {W : Language} (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, CleanHaltsPTB B m (b m) 1)
    (q : ℕ[X]) (x : List Bool) (hm : 1 ≤ q.eval x.length)
    (A : List Bool → Bool) (S T : ℕ)
    (h : OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x S T) :
    x ∈ sliceOf W q := by
  have ha := ((sliceMachineForAll_OAccepts_iff B l Hof CT d q A x S T).mp h).1
  exact (sliceMachineForAll_accepts_iff B l Hof CT hH hCT hblank hne hsA hsR hl hbr b hclean
    q x hm).mp ⟨T, ha⟩

end SliceFamilyCoeffs
end PvsNP

#print axioms PvsNP.SliceFamilyCoeffs.polyEval_coeffsOf
#print axioms PvsNP.SliceFamilyCoeffs.mem_rejectedCandLang_eval_iff
#print axioms PvsNP.SliceFamilyCoeffs.sliceMachineForAll_accepts_iff
#print axioms PvsNP.SliceFamilyCoeffs.exists_d_frontSteps_coeffsOf
#print axioms PvsNP.SliceFamilyCoeffs.sliceChainFrontGamma_run
#print axioms PvsNP.SliceFamilyCoeffs.sliceMachineForAll_OAccepts_iff
#print axioms PvsNP.SliceFamilyCoeffs.mem_sliceOf_of_OAccepts
