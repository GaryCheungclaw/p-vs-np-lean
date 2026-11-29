/-
# L50 · 换极性机器 `swapHalt` + 前端步数账

## 要解决的两件事（L48 `NOTES_L48_SLICELANG.md` §6.2 的 l-c 与 l-e）

1. **`swapHalt` 机器**：L48 证出枚举整链的语言是 `sliceOf Vᶜ q`（`selChain_lang_compl`），
   而目标口径是 `sliceOf V q`。修正办法不是改陈述，是把喂进去的验证器换成
   **补判定器**：`B.swapHalt`（`accept` / `reject` 两个字段互换，`δ`、`ask`、`yes`、`no`、
   `wr` 一字不动）。本文件证：
   * `swapHalt_orun`：换极性**不改变轨迹**（逐字相同，任何步数）；
   * `swapHalt_accepts_iff`：`swapHalt` 的「∃ 步数接受」= 原机的「∃ 步数拒绝」；
   * `CleanHaltsB_O_swapHalt`：干净停机规格搬运（仅仅是两个出口的次序 `∨`/`∧` 互换）；
   * `DecidesHome_swapHalt`：原机 `homeAt` 形判定 `V` ⇒ 换极机判定 `Vᶜ`
     （这里**真正**用了 `CleanHaltsB_O` 的出口唯一性：`rejO_iff_not_mem` 的同款对齐论证）；
   * `selChain_lang`：`selChain B.swapHalt` 的语言 = `sliceOf V q`（**不带 `ᶜ`**）。

2. **步数账**（L36 §5 缺口 5）：`frontSteps … x ≤ configCount k mw (|x|^d + d)`。
   纯算术：`frontSteps` 摊成 `2|x| + 6 + hsteps |x| + ctsteps (polyEval coeffs |x|)`，
   再把「枚举那一截」的 `2^m * (b + 2m + 7) + (b + m + 2)` 用
   `enum_steps_le_two_pow`（`2^(3m+b+8)`）塞进 `configCount`。
   两条产出：逐点版 `frontSteps_le_configCount`、`∃d` 版 `exists_d_frontSteps_bound`
   （`d` 直接取 `enum_budget_fits` 给的那个）。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。 -/

import PvsNP.SliceFamilyLang
import PvsNP.SliceFamilyFront
import PvsNP.SliceFamilyAssembly
import PvsNP.CollapseFinal

namespace PvsNP

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## §1 换极性机器：`OTM.swapHalt`

`TM` 侧仓库已有 `TM.swapOut`（`CollapseFinal.lean:60`）与 `swapOut_run` / `swapOut_step`。
`OTM` 是 `TM` 的扩展结构，`accept`/`reject` 是**继承**的字段，所以直接结构性更新即可；
`orun` 的四个依赖（`toTM.halted`、`toTM.step`、`ask`、`yes/no`、`wr`）逐个不动。 -/

/-- accept / reject 互换。其余字段（含 `δ`、`ask`、`yes`、`no`、`wr`）原样。 -/
def OTM.swapHalt {Q Γ : Type} (M : OTM Q Γ) : OTM Q Γ :=
  { M with accept := M.reject, reject := M.accept }

theorem OTM.swapHalt_toTM {Q Γ : Type} (M : OTM Q Γ) :
    M.swapHalt.toTM = M.toTM.swapOut := rfl

@[simp] theorem OTM.swapHalt_start {Q Γ : Type} (M : OTM Q Γ) : M.swapHalt.start = M.start := rfl
@[simp] theorem OTM.swapHalt_accept {Q Γ : Type} (M : OTM Q Γ) : M.swapHalt.accept = M.reject := rfl
@[simp] theorem OTM.swapHalt_reject {Q Γ : Type} (M : OTM Q Γ) : M.swapHalt.reject = M.accept := rfl
@[simp] theorem OTM.swapHalt_blank {Q Γ : Type} (M : OTM Q Γ) : M.swapHalt.blank = M.blank := rfl
@[simp] theorem OTM.swapHalt_ask {Q Γ : Type} (M : OTM Q Γ) : M.swapHalt.ask = M.ask := rfl
@[simp] theorem OTM.swapHalt_yes {Q Γ : Type} (M : OTM Q Γ) : M.swapHalt.yes = M.yes := rfl
@[simp] theorem OTM.swapHalt_no {Q Γ : Type} (M : OTM Q Γ) : M.swapHalt.no = M.no := rfl
@[simp] theorem OTM.swapHalt_wr {Q Γ : Type} (M : OTM Q Γ) (q : Q) (g : Γ) :
    M.swapHalt.wr q g = M.wr q g := rfl

/-- 换极性不动「停机」谓词（两个出口只换了次序）。 -/
theorem OTM.swapHalt_halted {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (c : Cfg Q Γ) :
    M.swapHalt.toTM.halted c ↔ M.toTM.halted c := by
  rw [OTM.swapHalt_toTM]
  exact TM.swapOut_halted M.toTM c

/-- 换极性不动单步（`ostep` 只看 `halted` / `step` / `ask` / `answer` / `wr`，全部原样）。 -/
theorem OTM.swapHalt_ostep {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (c : OCfg Q Γ) : M.swapHalt.ostep O c = M.ostep O c := by
  have hT : M.swapHalt.toTM = M.toTM.swapOut := OTM.swapHalt_toTM M
  have hhalt := fun c => OTM.swapHalt_halted M c
  unfold OTM.ostep
  by_cases h : M.toTM.halted c.cfg
  · rw [if_pos ((hhalt c.cfg).2 h), if_pos h]
  · rw [if_neg (fun hx => h ((hhalt c.cfg).1 hx)), if_neg h]
    unfold OTM.plain
    rw [hT, TM.swapOut_step]
    rfl

/-- 换极性不动 `t` 步轨迹。 -/
theorem OTM.swapHalt_orun {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg Q Γ), M.swapHalt.orun O t c = M.orun O t c
  | 0, c => rfl
  | t + 1, c => by
      show M.swapHalt.orun O t (M.swapHalt.ostep O c) = M.orun O t (M.ostep O c)
      rw [OTM.swapHalt_ostep]
      exact OTM.swapHalt_orun M O t (M.ostep O c)

/-- 换极性不动初始格局。 -/
theorem OTM.swapHalt_oinit {Q Γ : Type} (M : OTM Q Γ) (x : List Bool) :
    M.swapHalt.oinit x = M.oinit x := rfl

/-- **换极性只翻判定**：`swapHalt` 某步接受 ⟺ 原机某步拒绝。 -/
theorem OTM.swapHalt_accepts_iff {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (O : List Bool → Bool) (x : List Bool) :
    (∃ t : ℕ, (M.swapHalt.orun O t (M.swapHalt.oinit x)).cfg.state = M.swapHalt.accept)
      ↔ (∃ t : ℕ, (M.orun O t (M.oinit x)).cfg.state = M.reject) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← OTM.swapHalt_orun M O t (M.oinit x), ← OTM.swapHalt_oinit M x] at *
    simpa only [OTM.swapHalt_accept] using ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [OTM.swapHalt_orun, OTM.swapHalt_oinit]
    simpa only [OTM.swapHalt_accept] using ht

/-- 换极性不动空间：同一格局，`space` 只读带子。 -/
theorem OTM.swapHalt_acceptsInSpace {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (O : List Bool → Bool) (x : List Bool) (S T : ℕ) :
    ((M.swapHalt.orun O T (M.swapHalt.oinit x)).cfg.state = M.swapHalt.accept ∧
        ∀ t ≤ T, (M.swapHalt.orun O t (M.swapHalt.oinit x)).cfg.space ≤ S)
      ↔ ((M.orun O T (M.oinit x)).cfg.state = M.reject ∧
        ∀ t ≤ T, (M.orun O t (M.oinit x)).cfg.space ≤ S) := by
  have h1 : M.swapHalt.orun O T (M.swapHalt.oinit x) = M.orun O T (M.oinit x) := by
    rw [OTM.swapHalt_orun, OTM.swapHalt_oinit]
  have h2 : ∀ t, M.swapHalt.orun O t (M.swapHalt.oinit x) = M.orun O t (M.oinit x) := by
    intro t; rw [OTM.swapHalt_orun, OTM.swapHalt_oinit]
  rw [h1, OTM.swapHalt_accept]
  constructor
  · intro ⟨h, hs⟩; exact ⟨h, fun t ht => by rw [← h2 t]; exact hs t ht⟩
  · intro ⟨h, hs⟩; exact ⟨h, fun t ht => by rw [h2 t]; exact hs t ht⟩

end PvsNP

namespace PvsNP
namespace SliceFamilyHalt

open Polynomial
open PvsNP.EvalPolyTM (polyEval)

/-! ## §2 干净停机 / 判定器规格搬运 -/

/-- `CleanHaltsB_O` 对换极机器仍成立（只是 `∨` / `∧` 各换一次次序）。 -/
theorem CleanHaltsB_O_swapHalt {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (A : List Bool → Bool) {m b : ℕ} (hc : EnumLoopOracle.CleanHaltsB_O B A m b) :
    EnumLoopOracle.CleanHaltsB_O B.swapHalt A m b := by
  intro bs hbs
  obtain ⟨t, ht, hexit, hexcl⟩ := hc bs hbs
  have horun : ∀ k : ℕ, B.swapHalt.orun A k (EnumLoopOracle.ohomeAt B.swapHalt.start bs [])
      = B.orun A k (EnumLoopOracle.ohomeAt B.start bs []) := by
    intro k
    rw [OTM.swapHalt_orun]
    rfl
  refine ⟨t, ht, ?_, ?_⟩
  · rw [horun t]
    rcases hexit with h | h
    · exact Or.inr h
    · exact Or.inl h
  · intro i hi
    rw [horun i]
    obtain ⟨h1, h2⟩ := hexcl i hi
    exact ⟨h2, h1⟩

/-- **换极判定器**：原机在长度 `m` 的候选上「干净接受 ⟺ 属于 `V`」
⇒ 换极机「干净接受 ⟺ 属于 `Vᶜ`」。

这里的实质内容是 `CleanHaltsB_O` 的**出口唯一性**（与 `rejO_iff_not_mem` 同一套对齐论证）：
两个出口不能同时达成，所以「不接受」必须走拒绝出口。 -/
theorem DecidesHome_swapHalt {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (A : List Bool → Bool) (V : Language) {m b : ℕ}
    (hne : B.reject ≠ B.accept) (hc : EnumLoopOracle.CleanHaltsB_O B A m b)
    (hdec : SliceFamilyLang.DecidesHome B A V m b) :
    SliceFamilyLang.DecidesHome B.swapHalt A (Vᶜ) m b := by
  intro y hy
  have horun : ∀ k : ℕ, B.swapHalt.orun A k (EnumLoopOracle.ohomeAt B.swapHalt.start y [])
      = B.orun A k (EnumLoopOracle.ohomeAt B.start y []) := by
    intro k
    rw [OTM.swapHalt_orun]
    rfl
  -- 目标摊成「原机的拒绝出口 ⇔ 不在 V」
  have hL : (∃ t : ℕ, t ≤ b ∧ B.swapHalt.orun A t (EnumLoopOracle.ohomeAt B.swapHalt.start y [])
        = EnumLoopOracle.ohomeAt B.swapHalt.accept y [])
      ↔ (∃ t : ℕ, t ≤ b ∧ B.orun A t (EnumLoopOracle.ohomeAt B.start y [])
          = EnumLoopOracle.ohomeAt B.reject y []) := by
    constructor
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      rw [horun t] at he
      simpa only [OTM.swapHalt_accept] using he
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      rw [horun t]
      simpa only [OTM.swapHalt_accept] using he
  rw [hL, Set.mem_compl_iff]
  -- 目标：原机的「`≤ b` 步内到拒绝出口」 ⇔ `y ∉ V`
  obtain ⟨t, ht, hexit, hexcl⟩ := hc y hy
  have hacciff : (∃ t' : ℕ, t' ≤ b ∧ B.orun A t' (EnumLoopOracle.ohomeAt B.start y [])
      = EnumLoopOracle.ohomeAt B.accept y []) ↔ y ∈ V := hdec y hy
  constructor
  · rintro ⟨k, hk, hrej⟩ hmem
    obtain ⟨t', ht', hacc⟩ := hacciff.mpr hmem
    have hhaltT : B.toTM.halted (B.orun A k (EnumLoopOracle.ohomeAt B.start y [])).cfg :=
      hrej ▸ SliceFamilyLang.ohomeAt_halted_reject B y
    have hhaltA : B.toTM.halted (B.orun A t' (EnumLoopOracle.ohomeAt B.start y [])).cfg :=
      hacc ▸ SliceFamilyLang.ohomeAt_halted_accept B y
    have hEq : B.orun A k (EnumLoopOracle.ohomeAt B.start y [])
        = B.orun A t' (EnumLoopOracle.ohomeAt B.start y []) := by
      rcases Nat.le_total k t' with h | h
      · exact (SliceFamilyLang.orun_le_const B A hhaltT h).symm
      · exact SliceFamilyLang.orun_le_const B A hhaltA h
    exact SliceFamilyLang.ohomeAt_accept_ne_reject B hne y (hacc.symm.trans (hEq.symm.trans hrej))
  · intro hnot
    have hnotacc : ¬ (∃ t' : ℕ, t' ≤ b ∧ B.orun A t' (EnumLoopOracle.ohomeAt B.start y [])
        = EnumLoopOracle.ohomeAt B.accept y []) := fun h => hnot (hacciff.mp h)
    rcases hexit with h | h
    · exact absurd ⟨t, ht, h⟩ hnotacc
    · exact ⟨t, ht, h⟩

/-- `Vᶜ` 的切片 = `V` 的切片（左右同一条陈述）。 -/
theorem sliceOf_compl_compl (V : Language) (q : ℕ[X]) : sliceOf (Vᶜ : Language)ᶜ q = sliceOf V q := by
  ext x
  simp only [sliceOf, Set.mem_setOf_eq, Set.mem_compl_iff, not_not]

/-! ## §3 语言半（原口径 `V`，不带 `ᶜ`）

把 `selChain B.swapHalt` 喂给 L48 的 `selChain_lang_compl`：换极机判定 `Vᶜ`，
枚举循环问「被拒绝了」，于是认出的正好是 `sliceOf (Vᶜ)ᶜ q = sliceOf V q`。 -/

/-- **语言半（`m` 固定，原口径）**：`selChain` 喂**换极**验证器时，
「∃ 步数接受」⟺ `x ∈ sliceOf V q`。

前提（L48 同款，全部不提 `x`、不提切片；且都是原机 `B` 上的条件）：
内层机形状 + `CleanHaltsB_O B A m b` + `DecidesHome B A V m b` + `hq : q.eval ≡ m`。 -/
theorem selChain_lang {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m d : ℕ) (hm : 1 ≤ m) (hl : l ≠ [])
    (A : List Bool → Bool) (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none) (b : ℕ)
    (hc : EnumLoopOracle.CleanHaltsB_O B A m b)
    {V : Language} (hdec : SliceFamilyLang.DecidesHome B A V m b)
    {q : ℕ[X]} (hq : ∀ n : ℕ, q.eval n = m) (x : List Bool) :
    (∃ T : ℕ,
        ((SliceFamilyLang.selChain B.swapHalt l m d).M.orun A T
            ((SliceFamilyLang.selChain B.swapHalt l m d).M.oinit x)).cfg.state
          = (SliceFamilyLang.selChain B.swapHalt l m d).M.accept)
      ↔ x ∈ sliceOf V q := by
  have key := SliceFamilyLang.selChain_lang_compl (Qb := Qb) (B := B.swapHalt) l m d hm hl
    A (by rw [OTM.swapHalt_blank]; exact hblank) (Ne.symm hne)
    (by rw [OTM.swapHalt_start, OTM.swapHalt_accept]; exact hsR)
    (by rw [OTM.swapHalt_start, OTM.swapHalt_reject]; exact hsA)
    (by rw [OTM.swapHalt_ask, OTM.swapHalt_accept]; exact haskR)
    (by rw [OTM.swapHalt_ask, OTM.swapHalt_reject]; exact haskA)
    (fun g => by rw [OTM.swapHalt_wr, OTM.swapHalt_accept]; exact hwrR g)
    (fun g => by rw [OTM.swapHalt_wr, OTM.swapHalt_reject]; exact hwrA g)
    b (CleanHaltsB_O_swapHalt B A hc)
    (V := Vᶜ) (DecidesHome_swapHalt B A V hne hc hdec) hq x
  refine key.trans ?_
  rw [sliceOf_compl_compl]

/-! ## §4 前端步数账（L36 §5 缺口 5）

`frontSteps = unarySteps x + 1 + (hsteps |x| + 1 + ctsteps (polyEval coeffs |x|))`
（`SliceFamilyFront.frontSteps_eq`，`unarySteps x = 2|x| + 4`）。记 `m := polyEval coeffs |x|`。
两条算术事实：

* `2^m * (b + 2m + 7) + (b + m + 2) ≤ 2^(3m + b + 8)`（`enum_steps_le_two_pow`）；
* `2^(3m+b+8) ≤ configCount k mw S`，只要 `3m+b+8 ≤ S`（`two_pow_le_configCount_of_le`）。

所以「`2|x| + 6 + hsteps + ctsteps ≤` 枚举那一截」+「`3m+b+8 ≤ |x|^d + d`」⇒ `frontSteps` 预算。 -/

/-- **逐点步数账**：给定「枚举那一截」的界与指数预算，`frontSteps` 压进 `configCount`。 -/
theorem frontSteps_le_configCount {k mw : ℕ} (hk : 1 ≤ k) (hmw : 1 ≤ mw)
    (coeffs : List ℕ) (hsteps ctsteps : ℕ → ℕ) (x : List Bool) (b d : ℕ)
    (hfront : 2 * x.length + 6 + hsteps x.length + ctsteps (polyEval coeffs x.length)
      ≤ 2 ^ (polyEval coeffs x.length) * (b + 2 * polyEval coeffs x.length + 7)
        + (b + polyEval coeffs x.length + 2))
    (hS : 3 * polyEval coeffs x.length + b + 8 ≤ x.length ^ d + d) :
    SliceFamilyFront.frontSteps coeffs hsteps ctsteps x
      ≤ configCount k mw (x.length ^ d + d) := by
  have h1 : SliceFamilyFront.frontSteps coeffs hsteps ctsteps x
      = 2 * x.length + 6 + hsteps x.length + ctsteps (polyEval coeffs x.length) := by
    rw [SliceFamilyFront.frontSteps_eq']
    omega
  rw [h1]
  refine hfront.trans ?_
  have h2 : 2 ^ (polyEval coeffs x.length) * (b + 2 * polyEval coeffs x.length + 7)
      + (b + polyEval coeffs x.length + 2)
      ≤ 2 ^ (3 * polyEval coeffs x.length + b + 8) :=
    enum_steps_le_two_pow b (polyEval coeffs x.length)
  exact h2.trans (two_pow_le_configCount_of_le hk hmw hS)

/-- **`∃d` 步数账**：`d` 由「枚举那一截」的增长次数构造 —— 与 `enum_budget_fits`
用的是同一个引擎（`exists_d_le_of_polyStep`），这里把它作用在
`n ↦ 3·polyEval coeffs n + b + 8` 上（即 `2^(3m+b+8)` 的指数）。 -/
theorem exists_d_frontSteps_bound (b k mw : ℕ) (hk : 1 ≤ k) (hmw : 1 ≤ mw)
    (coeffs : List ℕ) (hpe : PolyStep (fun n : ℕ => polyEval coeffs n))
    (hsteps ctsteps : ℕ → ℕ)
    (hfront : ∀ n : ℕ, 2 * n + 6 + hsteps n + ctsteps (polyEval coeffs n)
      ≤ 2 ^ (polyEval coeffs n) * (b + 2 * polyEval coeffs n + 7)
        + (b + polyEval coeffs n + 2)) :
    ∃ d : ℕ, ∀ x : List Bool, SliceFamilyFront.frontSteps coeffs hsteps ctsteps x
      ≤ configCount k mw (x.length ^ d + d) := by
  have hq : PolyStep (fun n : ℕ => 3 * polyEval coeffs n + b + 8) :=
    PolyStep.add (PolyStep.add (PolyStep.mul (PolyStep.const 3) hpe) (PolyStep.const b))
      (PolyStep.const 8)
  obtain ⟨d, hd⟩ := exists_d_le_of_polyStep hq
  refine ⟨d, fun x => frontSteps_le_configCount hk hmw coeffs hsteps ctsteps x b d ?_ ?_⟩
  · exact hfront x.length
  · exact hd x.length

/-! ## §5 两半合并：预算半（L47 `BufBudgetRun`）+ 语言半 ⇒ `SliceFamilyCorrect`

`SliceFamilyCorrect`（`FinalBGS.lean:126`）逐字是「`x ∈ sliceOf W q` ⇔
`T |x|` 步停在接受态且全程 `space ≤ S |x|`」。仓库已有的装配器
`sliceFamilyCorrect_of_lang_space` 要的是 `SliceFamilySpace`（逐时刻 `space ≤ S`）。
但 L47 实际交付的预算半是更强的 `SliceFamilyBudget`（`space + buf ≤ S`），
所以中间只需要一步「`space ≤ space + buf`」。本节的
`sliceFamilyCorrect_of_lang_budget` 就是这两半的合口。

⚠️ 对 `selChain`（`m` 固定）本身**不能**直接套：`SliceFamilyCorrect` 对**所有** `q` 量化，
而 `selChain` 的 `m` 是常数（`not_lang_of_fixed_m` 机检了这一步认不出非常数切片）。
要套必须用前端机把 `m = q.eval |x|` 物化（缺口 G-F，`coeffsOf` 不在本轮）。 -/

/-- 预算半（`space + buf ≤ S`）⇒ 空间半（`space ≤ S`）。 -/
theorem SliceFamilySpace_of_bufBudget {A : List Bool → Bool}
    {sel : (W : Language) → ℕ[X] → SliceMachine}
    (hB : SliceFamilyBudget A sel) : SliceFamilySpace A sel := by
  intro W q hW x t ht
  have h := hB W q hW x t ht
  show ((sel W q).M.orun A t ((sel W q).M.oinit x)).cfg.space ≤ (sel W q).S x.length
  simp only [SliceMachine.S] at h ⊢
  omega

/-- **两半合口**：语言半（`SliceFamilyLang`）+ 预算半（`SliceFamilyBudget`，L47）
⇒ `SliceFamilyCorrect`。 -/
theorem sliceFamilyCorrect_of_lang_budget {A : List Bool → Bool}
    {sel : (W : Language) → ℕ[X] → SliceMachine}
    (hL : SliceFamilyLang A sel) (hB : SliceFamilyBudget A sel) :
    SliceFamilyCorrect A sel :=
  sliceFamilyCorrect_of_lang_space hL (SliceFamilySpace_of_bufBudget hB)

end SliceFamilyHalt
end PvsNP

#print axioms PvsNP.OTM.swapHalt_orun
#print axioms PvsNP.OTM.swapHalt_accepts_iff
#print axioms PvsNP.SliceFamilyHalt.CleanHaltsB_O_swapHalt
#print axioms PvsNP.SliceFamilyHalt.DecidesHome_swapHalt
#print axioms PvsNP.SliceFamilyHalt.selChain_lang
#print axioms PvsNP.SliceFamilyHalt.frontSteps_le_configCount
#print axioms PvsNP.SliceFamilyHalt.exists_d_frontSteps_bound
#print axioms PvsNP.SliceFamilyHalt.SliceFamilySpace_of_bufBudget
#print axioms PvsNP.SliceFamilyHalt.sliceFamilyCorrect_of_lang_budget
