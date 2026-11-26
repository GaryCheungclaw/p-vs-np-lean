import PvsNP.PolyAssemble
import PvsNP.ChainJoin
import PvsNP.BranchMirror

/-!
# T9 逐段多项式化：把每段步数写成「输入长度的多项式」

`PolyAssemble` 给出的是**代数**界：`StepA.stepAsteps W q k a v A ≤ 8(N+1)²`，其中 `N` 压住
`W`、`|A|`、`k`、`a`、`v`。要把它变成 `PolyStep (fun n => …)`（`n = |x|`），还差一步：
**规模量本身必须是输入长度的多项式**。

本文件把这一步做成显式的**假设**（因为 `W`、`|A|`、`m`、`k` 与 `|x|` 的关系由 codec 层负责，
本层不假设、也不伪造）：

```
hW : PolyStep W        -- 格宽是多项式
hL : PolyStep (|A|)    -- 表长是多项式
hk : PolyStep k        -- 抄写源长是多项式
…

```

也就是说，本文件交付的是**条件结论**：

> 若各规模函数是多项式、且满足该段的几何约束（逐点），则该段步数是多项式。

一条都不少，也一条都不多。缺的那条（规模 ≤ 输入长度的多项式）在 `NOTES_T9_gaps.md`
的清单里逐条列出。

判据：零 sorry / 零 admit，公理只有 propext / Classical.choice / Quot.sound。
-/

namespace PvsNP

/-! ## 1. 统一的规模包：`Nf := W + k + a + v + |A| + 3` -/

/-- 规模包（`+3` 而不是 `+1`：`|A| + 2 ≤ Nf`、`3 ≤ Nf` 都要无条件下成立）。 -/
def scalePack (W k a v : ℕ → ℕ) (Af : ℕ → List (ℕ × Bool)) : ℕ → ℕ :=
  fun n => W n + k n + a n + v n + (Af n).length + 3

/-- 规模包是 `PolyStep`（`+` 封闭的直接套用）。 -/
theorem scalePack_polyStep {W k a v : ℕ → ℕ} {Af : ℕ → List (ℕ × Bool)}
    (hW : PolyStep W) (hk : PolyStep k) (ha : PolyStep a) (hv : PolyStep v)
    (hL : PolyStep (fun n => (Af n).length)) : PolyStep (scalePack W k a v Af) := by
  have h1 : PolyStep (fun n => W n + k n) := PolyStep.add hW hk
  have h2 : PolyStep (fun n => W n + k n + a n) := PolyStep.add h1 ha
  have h3 : PolyStep (fun n => W n + k n + a n + v n) := PolyStep.add h2 hv
  have h4 : PolyStep (fun n => W n + k n + a n + v n + (Af n).length) :=
    PolyStep.add h3 hL
  have h5 : PolyStep (fun n => W n + k n + a n + v n + (Af n).length + 3) :=
    PolyStep.add h4 (PolyStep.const 3)
  exact h5

/-! ## 2. 逐段 -/

/-- **阶段 1–6（`StepA.stepAsteps`）**。几何约束逐点给出；规模量各自是多项式。 -/
theorem stepAsteps_polyStep (W q k a v : ℕ → ℕ) (Af : ℕ → List (ℕ × Bool))
    (hW : PolyStep W) (hk : PolyStep k) (ha : PolyStep a) (hv : PolyStep v)
    (hL : PolyStep (fun n => (Af n).length))
    (hqW : ∀ n, q n + 2 ≤ W n) (haW : ∀ n, a n + 2 = W n)
    (hvW : ∀ n, v n + 2 ≤ W n) (hkW : ∀ n, k n + 2 ≤ W n - 1) :
    PolyStep (fun n => StepA.stepAsteps (W n) (q n) (k n) (a n) (v n) (Af n)) := by
  refine polyStep_of_le_quad 8 (scalePack_polyStep hW hk ha hv hL) (fun n => ?_)
  exact stepAsteps_le_quad (W n) (q n) (k n) (a n) (v n) (Af n) (scalePack W k a v Af n)
    (by have := hqW n; omega) (haW n) (by have := hvW n; omega)
    (by have := hkW n; omega) (by unfold scalePack; omega) (by unfold scalePack; omega)

/-- **试一个候选（`StepB.oneStepSteps`）**。 -/
theorem oneStepSteps_polyStep (W q m k a v : ℕ → ℕ) (Af : ℕ → List (ℕ × Bool))
    (hW : PolyStep W) (hk : PolyStep k) (ha : PolyStep a) (hv : PolyStep v)
    (hm : PolyStep m) (hL : PolyStep (fun n => (Af n).length))
    (hqW : ∀ n, q n + 2 ≤ W n) (haW : ∀ n, a n + 2 = W n)
    (hvW : ∀ n, v n + 2 ≤ W n) (hkW : ∀ n, k n + 2 ≤ W n - 1) :
    PolyStep (fun n => StepB.oneStepSteps (W n) (q n) (m n) (k n) (a n) (v n) (Af n)) := by
  have hN : PolyStep (fun n => scalePack W k a v Af n + m n) :=
    PolyStep.add (scalePack_polyStep hW hk ha hv hL) hm
  refine polyStep_of_le_quad 24 hN (fun n => ?_)
  exact oneStepSteps_le_quad (W n) (q n) (m n) (k n) (a n) (v n) (Af n)
    (scalePack W k a v Af n + m n)
    (by have := hqW n; omega) (haW n) (by have := hvW n; omega)
    (by have := hkW n; omega) (by unfold scalePack; omega) (by unfold scalePack; omega) (by omega)

/-- **阶段 12（`ChainJoin.phase12Steps`）**。 -/
theorem phase12Steps_polyStep (W k : ℕ → ℕ) (Af : ℕ → List (ℕ × Bool))
    (hW : PolyStep W) (hk : PolyStep k) (hL : PolyStep (fun n => (Af n).length)) :
    PolyStep (fun n => ChainJoin.phase12Steps (W n) (k n) (Af n)) := by
  refine polyStep_of_le_quad 4
    (scalePack_polyStep hW hk (PolyStep.const 0) (PolyStep.const 0) hL) (fun n => ?_)
  exact phase12Steps_le_quad (W n) (k n) (Af n) (scalePack W k 0 0 Af n)
    (by unfold scalePack; omega) (by unfold scalePack; omega) (by unfold scalePack; omega) (by unfold scalePack; omega)

/-- **阶段 9▸10▸11（`StepB.tail3steps`）**。 -/
theorem tail3steps_polyStep (npad u pad2 kk : ℕ → ℕ)
    (hn : PolyStep npad) (hu : PolyStep u) (hp : PolyStep pad2) (hk : PolyStep kk) :
    PolyStep (fun n => StepB.tail3steps (npad n) (u n) (pad2 n) (kk n)) := by
  have hN : PolyStep (fun n => npad n + u n + pad2 n + kk n + 3) :=
    PolyStep.add (PolyStep.add (PolyStep.add (PolyStep.add hn hu) hp) hk)
      (PolyStep.const 3)
  refine polyStep_of_le_quad 10 hN (fun n => ?_)
  exact tail3steps_le_quad (npad n) (u n) (pad2 n) (kk n) (npad n + u n + pad2 n + kk n + 3)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **左分支镜像（`BranchMirror.tail3Lsteps`）**。 -/
theorem tail3Lsteps_polyStep (npad u v : ℕ → ℕ)
    (hn : PolyStep npad) (hu : PolyStep u) (hv : PolyStep v) :
    PolyStep (fun n => BranchMirror.tail3Lsteps (npad n) (u n) (v n)) := by
  have hN : PolyStep (fun n => npad n + u n + v n + 3) :=
    PolyStep.add (PolyStep.add (PolyStep.add hn hu) hv) (PolyStep.const 3)
  refine polyStep_of_le_quad 16 hN (fun n => ?_)
  exact tail3Lsteps_le_quad (npad n) (u n) (v n) (npad n + u n + v n + 3)
    (by omega) (by omega) (by omega) (by omega)

/-! ## 3. 整趟：k 趟 × 每趟 + 头尾 -/

/-- 枚举循环的整段步数账（`k` 趟账的合成形；`k` 是**多项式**时才成立）。
`perRound` 是单趟步数，`init`/`tail` 是前后固定段。 -/
theorem enumDeciderSteps_polyStep (init perRound rounds tail : ℕ → ℕ)
    (hi : PolyStep init) (hp : PolyStep perRound) (hr : PolyStep rounds)
    (ht : PolyStep tail) :
    PolyStep (fun n => init n + rounds n * perRound n + tail n) :=
  PolyStep.add (PolyStep.add hi (PolyStep.mul hr hp)) ht

/-- 每趟「试一个候选 + 收尾」的合计（`oneStepSteps + 1 + tail3steps`）仍是多项式。 -/
theorem perRoundSteps_polyStep (W q m k a v npad u pad2 kk : ℕ → ℕ)
    (Af : ℕ → List (ℕ × Bool))
    (hW : PolyStep W) (hk : PolyStep k) (ha : PolyStep a) (hv : PolyStep v)
    (hm : PolyStep m) (hL : PolyStep (fun n => (Af n).length))
    (hn : PolyStep npad) (hu : PolyStep u) (hp : PolyStep pad2) (hkk : PolyStep kk)
    (hqW : ∀ n, q n + 2 ≤ W n) (haW : ∀ n, a n + 2 = W n)
    (hvW : ∀ n, v n + 2 ≤ W n) (hkW : ∀ n, k n + 2 ≤ W n - 1) :
    PolyStep (fun n => StepB.oneStepSteps (W n) (q n) (m n) (k n) (a n) (v n) (Af n)
      + 1 + StepB.tail3steps (npad n) (u n) (pad2 n) (kk n)) :=
  PolyStep.add
    (PolyStep.add (oneStepSteps_polyStep W q m k a v Af hW hk ha hv hm hL hqW haW hvW hkW)
      (PolyStep.const 1))
    (tail3steps_polyStep npad u pad2 kk hn hu hp hkk)

end PvsNP
