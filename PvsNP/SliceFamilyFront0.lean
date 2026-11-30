import PvsNP.SliceFamilyChain0

/-!
# L72 · 零预算前端：`frontTM` 在 `m = 0` 上的 `ChainFront` 实例

`SliceFamilyChain0.sliceFamilyCorrect_all_pigeon_zero_chain0`（`:805`）要吃一条
`hfront0`：

```
hfront0 : ∀ q, ChainFront B l (fun _ => 0) (fun x => q.eval x.length = 0)
             (frontTM (Hof (coeffsOf q)) CT) (pq q)
```

即 `frontTM = unaryTM ▸ (H ▸ CT)` 在 `mOf ≡ 0` 时把 `x` 变成**零候选**的整链入口
（`entryTape B l 0`）。本文件把它建出来（`SliceFamilyFront.sliceChainFront` 的 `m = 0` 版）。

## `1 ≤ m` 到底用在哪

`EnumChainFull.chainFront_accept_iff` 里 `hm : 1 ≤ mOf x` **只出现两次**
（`:296`、`:300`），两处都是往 `EnumInit.stripClose_decides` 里喂参数：
`stripClose_decides` 要在候选区 `c :: cs` 上跑「剥段 → 枚举 → 收尾」，
所以至少要有一个候选（`1 ≤ m`）。

`ChainFront` 本身（`P.blank = none` + 出口带形 + 交接前不停机）**与 `m` 无关**，
`TM.seq` 的拼装也**与 `m` 无关**。所以在 `m = 0` 上：
* **前端半边一字不改**（同一个 `Station.comp` / `InitStation.comp` 证明）；
* 唯一的差别是出口带要写 `entryTape B l 0` 而不是 `entryTape B l (polyEval coeffs |x|)`，
  靠 `dom` 上的假设 `polyEval coeffs |x| = 0` 改写；
* 判定那半边换成同文件的 `SliceFamilyChain0.chainFront0_decides`（用 `chain0_decides`，
  不需要 `1 ≤ m`）。

判据：零 sorry / 零 admit；不改任何已存在文件。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyFront0

open PvsNP.EnumChainFull (ChainFront entryTape PaddedTape)
open PvsNP.EvalPolyTM (polyEval)
open PvsNP.ChainFrontUnary (unaryTM unaryTM_blank)
open PvsNP.SliceFamilyFront
  (Station InitStation oneEntry frontTM frontSteps init_ofTap unaryInitStation)
open PvsNP.EnumChain (chainTM)
open PvsNP.SliceFamilyLang (RejB)
open PvsNP.SliceFamilyCoeffs (coeffsOf polyEval_coeffsOf)
open PvsNP.SliceFamilyChain0 (chainFront0_decides)

/-! ## 1. `m = 0` 的 `ChainFront` 实例（`dom` 上用「候选数 = 0」） -/

/-- **`ChainFront` 实例（`mOf ≡ 0`）**：与 `SliceFamilyFront.sliceChainFront` 逐字同构，
只在出口带形那一步用 `hzero` 把 `entryTape B l (polyEval coeffs |x|)` 改写成
`entryTape B l 0`。

前端半边（`unaryTM ▸ (H ▸ CT)`）完全不动 —— `ChainFront` 不依赖 `1 ≤ m`。 -/
theorem sliceChainFront_zero_of {Qb QH QCT : Type} [DecidableEq Qb]
    [DecidableEq QH] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (coeffs : List ℕ)
    (H : TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    {hsteps ctsteps : ℕ → ℕ}
    (hH : Station H (fun n => oneEntry n) (fun n => oneEntry (polyEval coeffs n)) hsteps)
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    {dom : List Bool → Prop}
    (hzero : ∀ x : List Bool, dom x → polyEval coeffs x.length = 0) :
    ChainFront B l (fun _ => 0) dom (frontTM H CT)
      (frontSteps coeffs hsteps ctsteps) := by
  refine ⟨?_, ?_⟩
  · show unaryTM.blank = none
    exact unaryTM_blank
  · intro x hx
    have hinner : Station (H.seq CT) (fun n => oneEntry n)
        (fun n => entryTape B l (polyEval coeffs n))
        (fun n => hsteps n + 1 + ctsteps (polyEval coeffs n)) :=
      Station.comp hH (Station.pre (fun n => polyEval coeffs n) hCT)
    have hfront : InitStation (unaryTM.seq (H.seq CT))
        (fun n => entryTape B l (polyEval coeffs n))
        (frontSteps coeffs hsteps ctsteps) :=
      InitStation.comp unaryInitStation hinner
    obtain ⟨L, a, R, hrun, hpad⟩ := hfront.exit x
    rw [init_ofTap (unaryTM.seq (H.seq CT)) x]
    refine ⟨L, a, R, hrun, ?_, fun j hj => hfront.safe x j hj⟩
    rw [hzero x hx] at hpad
    exact hpad

/-- **`hfront0` 的直接填法**（`SliceFamilyChain0.sliceFamilyCorrect_all_pigeon_zero_chain0`
的那个 `hfront0` 槽，逐字形状）：`Hof (coeffsOf q)` + `CT`，步数 `frontSteps`。

唯一用到 `q` 的地方：`dom x` 说 `q.eval |x| = 0`，配合 `polyEval_coeffsOf`
得到 `polyEval (coeffsOf q) |x| = 0`。 -/
theorem sliceChainFront_zero_hfront0 {Qb QH QCT : Type} [DecidableEq Qb]
    [DecidableEq QH] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval coeffs n)) (hsteps coeffs))
    (hCTs : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (q : Polynomial ℕ) :
    ChainFront B l (fun _ : List Bool => 0) (fun x : List Bool => q.eval x.length = 0)
      (frontTM (Hof (coeffsOf q)) CT)
      (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps) :=
  sliceChainFront_zero_of B l (coeffsOf q) (Hof (coeffsOf q)) CT
    (hH (coeffsOf q)) hCTs
    (fun x hx => by rw [polyEval_coeffsOf]; exact hx)

/-! ## 2. 判定双向（`m = 0`）：接受 ⟺ `RejB B []` -/

/-- **零预算整链判定（`m = 0` 的 `ChainFront` 版）**：前端交出不带候选的入口
（`mOf ≡ 0`），则 `P ▸ chainTM` 从 `x` 起能到接受态 ⟺ `RejB B []`。

与 `SliceFamilyFront.sliceChainFront_accepts_iff` 对应：把 `1 ≤ m` 前提和
`rejectedCandLang` 换成 `chainFront0_decides` 的 `RejB B []`。 -/
theorem sliceChainFront_zero_accepts_iff {Qb QH QCT : Type} [DecidableEq Qb]
    [DecidableEq QH] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (coeffs : List ℕ)
    (H : TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    {hsteps ctsteps : ℕ → ℕ}
    (hH : Station H (fun n => oneEntry n) (fun n => oneEntry (polyEval coeffs n)) hsteps)
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (x : List Bool) {b : ℕ} (hclean : PvsNP.EnumLoop.CleanHaltsPTB B 0 b 1)
    (hx0 : polyEval coeffs x.length = 0) :
    (∃ T : ℕ, (((frontTM H CT).seq (chainTM B l.length)).run T
        (((frontTM H CT).seq (chainTM B l.length)).init x)).state
      = ((frontTM H CT).seq (chainTM B l.length)).accept)
      ↔ RejB B [] := by
  have hfront : ChainFront B l (fun _ => 0)
      (fun y : List Bool => polyEval coeffs y.length = 0)
      (frontTM H CT) (frontSteps coeffs hsteps ctsteps) :=
    sliceChainFront_zero_of B l coeffs H CT hH hCT (fun _ hy => hy)
  exact chainFront0_decides hfront (fun _ => rfl) hblank hne hsA hsR hl hx0 hclean

end SliceFamilyFront0
end PvsNP

#print axioms PvsNP.SliceFamilyFront0.sliceChainFront_zero_of
#print axioms PvsNP.SliceFamilyFront0.sliceChainFront_zero_hfront0
#print axioms PvsNP.SliceFamilyFront0.sliceChainFront_zero_accepts_iff
