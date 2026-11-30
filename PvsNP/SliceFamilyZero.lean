import PvsNP.SliceFamilyPigeon
import PvsNP.SliceFamilyLang

/-!
# L62b · 退化格（`q.eval |x| = 0`）：`hzero` 的真内容 = `¬ RejB B []`

`sliceFamilyCorrect_all_pigeon`（`SliceFamilyPigeon.lean:294`）只剩两条真前提：`hspace` 与
`hzero`。本文件处理 `hzero`。

## 结论（先说答案）

`hzero` 的**语言半**（`q.eval |x| = 0 → x ∉ sliceOf W q`）**不是**缺口，而是一条
**必要条件**，且它的真内容被本文件算清：

* `q.eval |x| = 0` 时，切片里只可能躺着一个候选 —— **空串**：
  `x ∈ sliceOf W q ↔ [] ∈ W`（`mem_sliceOf_eval_zero`，无条件，零前提）。
  所以 `q.eval = 0` 的切片是 **`univ` 或 `∅`**，非黑即白。
* 再叠上 `hbr`（`RejB B y ↔ y ∈ W`，取 `m = 0, y = []`）：
  `hzero` 的语言半 **⟺ `¬ RejB B []`**（`evalZero_lang_iff`）。
  而 `hbr` 已经逼出 `W = {y | RejB B y}`（每个 `y` 都有 `y.length = y.length`），
  所以这条等价也等于说 **「`B` 不在空串上拒绝」⟺「`[] ∉ W`」**。

**这不可能由其它前提推出**：`[] ∈ W` 是完全合法的输入（`hbr`/`hclean`/`hblank`/`hne`
全都允许；本文件给了一台具体机器 `rejAllTM` 把它坐实，见 §4）。
换句话说：`hzero` 的**语言半恒真不了**，`sliceOf` 的定义本身让 `q = 0` 这一格吃掉一切。

## 交付

| 名字 | 内容 |
|---|---|
| `mem_sliceOf_eval_zero` | `q.eval |x| = 0 ⇒ (x ∈ sliceOf W q ↔ [] ∈ W)`（无条件）|
| `sliceOf_eval_zero_dichotomy` | 同上，写成「切片 = `univ` 或 `∅`」|
| `not_mem_sliceOf_of_nil_not_mem` | `[] ∉ W` ⇒ 零预算格全不在切片 |
| `rejB_nil_iff` | `hbr` 取 `m = 0`：`RejB B [] ↔ [] ∈ W` |
| **`evalZero_lang_iff`** | 语言半 **⟺ `¬ RejB B []`**（双向，一个前提都不多）|
| `hzero_fst_imp_not_rejB_nil` | 同上，拆成单向可用形式 |
| `hzero_fst_forces_nil_not_mem` | 语言半 ⇒ `[] ∉ W`（**这是对 `W` 的真约束**）|
| `hzero_language_half_fails` | `W = univ` 时语言半**恒假**（反例）|
| `rejAllTM` 一族（§4）| 具体机器：除 `hzero` 外所有 `B` 侧前提都成立、且 `RejB B []` 为真 ⇒ 反例坐实 |
| **`sliceFamilyCorrect_all_pigeon_zero`**（§5）| `hzero` 槽被填成 `[] ∉ W` + 显式残余 `hchain0`（零预算链不接受的**诚实**前提）|

## 还差什么（诚实清单）

`hzero` 的**机器半**（零预算下 `chainOf` 不接受）本文件**没有**证；它被显式留在
`hchain0` 里。原因：仓库里 `chainTM` / `stripTM` 的每一层定理（`chainTM_init_eq`、
`stripClose_decides`、`revInv_allPT_gen`…）都以 `1 ≤ m` 为前提（`hm`），零预算那条
（`0 tab` 入口 ⇒ 剥段跳过计数相 ⇒ 空候选 `[]` 进 `loopTM`）没有任何现成机器层结果。
判据：这条大概率同样等价于 `¬ RejB B []`（`m = 0` 时唯一候选就是 `[]`），
但要证就得多写一整段 `m = 0` 的 `stripTM` / `loopTM` 轨迹账（本文件不放）。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyZero

open Polynomial
open PvsNP.EnumLoop (homeBlanks homeBlanks_state_self CleanHaltsPTB)

/-! ## 1. 零预算切片：只可能是 `univ` 或 `∅`

`sliceOf W q = {x | ∃ y, |y| = q.eval |x| ∧ y ∈ W}`。`q.eval |x| = 0` 时候选 `y` 被迫为空，
于是「`x` 在切片里」和 `x` **完全无关**，只问 `[] ∈ W`。 -/

variable {W : Language}

/-- **零预算切片的判定**：`q.eval |x| = 0` ⇒ `x ∈ sliceOf W q ↔ [] ∈ W`。
无条件（不需要 `hbr`、不需要机器任何性质）。 -/
theorem mem_sliceOf_eval_zero {q : ℕ[X]} {x : List Bool}
    (h0 : q.eval x.length = 0) :
    x ∈ sliceOf W q ↔ ([] : List Bool) ∈ W := by
  rw [mem_sliceOf]
  constructor
  · rintro ⟨y, hy, hyW⟩
    have hy0 : y.length = 0 := by rw [hy]; exact h0
    have hye : y = [] := List.eq_nil_of_length_eq_zero hy0
    rwa [hye] at hyW
  · rintro hnil
    exact ⟨[], by rw [List.length_nil]; exact h0.symm, hnil⟩

/-- **二分**：零预算格上，切片要么是全体、要么是空集（与 `x` 无关）。 -/
theorem sliceOf_eval_zero_dichotomy {q : ℕ[X]} {x x' : List Bool}
    (h0 : q.eval x.length = 0) (h0' : q.eval x'.length = 0) :
    (x ∈ sliceOf W q ↔ x' ∈ sliceOf W q) :=
  (mem_sliceOf_eval_zero h0).trans (mem_sliceOf_eval_zero h0').symm

/-- `[] ∉ W` ⇒ 零预算格全不在切片里。 -/
theorem not_mem_sliceOf_of_nil_not_mem (hnil : ([] : List Bool) ∉ W)
    {q : ℕ[X]} {x : List Bool} (h0 : q.eval x.length = 0) :
    x ∉ sliceOf W q :=
  fun hx => hnil ((mem_sliceOf_eval_zero h0).mp hx)

/-- **对 `W` 的硬约束**：语言半（`hzero` 的前一半）本身就是在说 `[] ∉ W`。
取 `q = 0`、`x = []` 即可（`0.eval 0 = 0`），连 `hbr` 都不需要。 -/
theorem hzero_fst_forces_nil_not_mem
    (h : ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 → x ∉ sliceOf W q) :
    ([] : List Bool) ∉ W := by
  intro hnil
  have h0 : (0 : ℕ[X]).eval ([] : List Bool).length = 0 := by simp
  exact h 0 [] h0 ((mem_sliceOf_eval_zero h0).mpr hnil)

/-! ## 2. `RejB` 在空候选上：`hbr` 取 `m = 0` -/

section RejB

variable {Qb : Type} [DecidableEq Qb]

/-- `hbr` 取 `m = 0`、`y = []`：空串被干净拒绝 ⟺ 空串在语言里。 -/
theorem rejB_nil_iff (B : TM Qb (Option Bool))
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB B y ↔ y ∈ W)) :
    SliceFamilyLang.RejB B [] ↔ ([] : List Bool) ∈ W :=
  hbr 0 [] rfl

/-- **主等价**：`hzero` 的语言半 **⟺ `¬ RejB B []`**。

一个前提都不多：向右只需要 `hbr` 在 `m = 0` 那一条；向左只需要 §1 的判定。 -/
theorem evalZero_lang_iff (B : TM Qb (Option Bool))
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB B y ↔ y ∈ W)) :
    (∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 → x ∉ sliceOf W q)
      ↔ ¬ SliceFamilyLang.RejB B [] := by
  constructor
  · intro h hr
    have hmem : ([] : List Bool) ∈ W := (rejB_nil_iff B hbr).mp hr
    have h0 : (0 : ℕ[X]).eval ([] : List Bool).length = 0 := by simp
    exact h 0 [] h0 ((mem_sliceOf_eval_zero h0).mpr hmem)
  · intro h q x h0 hx
    exact h ((rejB_nil_iff B hbr).mpr ((mem_sliceOf_eval_zero h0).mp hx))

/-- 单向可用形式（`hzero` 的语言半 ⇒ `¬ RejB B []`）。 -/
theorem hzero_fst_imp_not_rejB_nil (B : TM Qb (Option Bool))
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (h : ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 → x ∉ sliceOf W q) :
    ¬ SliceFamilyLang.RejB B [] :=
  (evalZero_lang_iff B hbr).mp h

/-- 反向可用形式（`¬ RejB B []` ⇒ `hzero` 的语言半），**填槽就靠它**。 -/
theorem hzero_fst_of_not_rejB_nil (B : TM Qb (Option Bool))
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (h : ¬ SliceFamilyLang.RejB B []) :
    ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 → x ∉ sliceOf W q :=
  (evalZero_lang_iff B hbr).mpr h

end RejB

/-- **`hzero` 的形状分解**：把机器半抽成 `P`，`hzero` 正好是
「语言半（⟺ `¬ RejB B []`）∧ 机器半」。这就是 `hzero` 的全部真内容。 -/
theorem hzero_shape {Qb : Type} [DecidableEq Qb] {P : ℕ[X] → List Bool → Prop}
    (B : TM Qb (Option Bool))
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB B y ↔ y ∈ W)) :
    (∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 → (x ∉ sliceOf W q ∧ P q x))
      ↔ (¬ SliceFamilyLang.RejB B [] ∧
          ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 → P q x) := by
  constructor
  · intro h
    exact ⟨(evalZero_lang_iff B hbr).mp (fun q x h0 => (h q x h0).1),
      fun q x h0 => (h q x h0).2⟩
  · rintro ⟨hn, hP⟩ q x h0
    exact ⟨(evalZero_lang_iff B hbr).mpr hn q x h0, hP q x h0⟩

/-! ## 3. 反例：`W = univ` 时语言半恒假

这一条只用到 §1，不用任何机器 —— 它说明「`hzero` 的语言半」不是命题证明题，
而是**对语言 `W` 的先决条件**。 -/

theorem hzero_language_half_fails :
    ¬ (∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 →
        x ∉ sliceOf (Set.univ : Language) q) := by
  intro h
  have h0 : (0 : ℕ[X]).eval ([] : List Bool).length = 0 := by simp
  exact h 0 [] h0 ((mem_sliceOf_eval_zero (W := (Set.univ : Language)) h0).mpr
    (Set.mem_univ []))

/-! ## 4. 反例坐实：一台「一步落拒绝态」的机器

`hzero` 不可推的另一半顾虑是「也许别的机器侧前提排除了 `RejB B []`」。
这里正面给出反例机器 `rejAllTM`（3 个状态，一步落到拒绝态、带子原封不动）：
`hblank` / `hne` / `hsA` / `hsR` / `CleanHaltsPTB` 全部成立，且 **`RejB B []` 为真**。
于是 `hbr` 取 `W = univ` 后，除 `hzero` 外的全部机器侧前提都被满足，
而 `hzero` 的语言半恒假（§3）。所以 `hzero` **必须留在前提里**（或改 `sliceOf`）。 -/

/-- 3 态「全拒绝」机：`0 = start`、`1 = accept`（永不进）、`2 = reject`；
`δ` 一律写回原符号、不动头、跳到 `2`。 -/
def rejAllTM : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun _ g => (2, g, Dir.stay)

/-- `homeBlanks` 只差状态那一格。 -/
theorem homeBlanks_state_congr {Q : Type} (q q' : Q) (bs : List Bool) (k : ℕ) :
    (⟨q', (homeBlanks q bs k).left, (homeBlanks q bs k).head,
        (homeBlanks q bs k).right⟩ : Cfg Q (Option Bool)) = homeBlanks q' bs k := by
  cases bs <;> rfl

/-- `rejAllTM` 在任意非停机态上的步：一步回到 `2`、带子逐字不变。 -/
theorem rejAllTM_step_general (c : Cfg (Fin 3) (Option Bool))
    (hq : c.state ≠ 1) (hq2 : c.state ≠ 2) :
    rejAllTM.step c = ⟨(2 : Fin 3), c.left, c.head, c.right⟩ := by
  have hnh : ¬ (c.state = (1 : Fin 3) ∨ c.state = (2 : Fin 3)) := by
    rintro (h | h)
    · exact hq h
    · exact hq2 h
  show (if (c.state = (1 : Fin 3) ∨ c.state = (2 : Fin 3)) then c else
      (⟨(2 : Fin 3), c.left, c.head, c.right⟩ : Cfg (Fin 3) (Option Bool)))
    = ⟨(2 : Fin 3), c.left, c.head, c.right⟩
  rw [ite_eq_right hnh]

/-- `rejAllTM` 从「`q` 在家 + 一格空白」（`q` 非停机态）一步回到 `2` 在家、带子逐字不变。 -/
theorem rejAllTM_step (q : Fin 3) (hq : q ≠ 1) (hq2 : q ≠ 2) (y : List Bool) :
    rejAllTM.step (homeBlanks q y 1) = homeBlanks 2 y 1 := by
  rw [rejAllTM_step_general _ (by rw [homeBlanks_state_self]; exact hq)
    (by rw [homeBlanks_state_self]; exact hq2)]
  exact homeBlanks_state_congr q 2 y 1

/-- 起点一步即拒绝（任意候选，含空串）。 -/
theorem rejAllTM_run_one (y : List Bool) :
    rejAllTM.run 1 (homeBlanks rejAllTM.start y 1) = homeBlanks rejAllTM.reject y 1 := by
  show rejAllTM.step (homeBlanks (0 : Fin 3) y 1) = homeBlanks 2 y 1
  exact rejAllTM_step 0 (by decide) (by decide) y

/-- **`RejB rejAllTM y` 对每个 `y` 都成立**（含 `y = []`）。 -/
theorem rejAllTM_rejB (y : List Bool) : SliceFamilyLang.RejB rejAllTM y :=
  ⟨1, rejAllTM_run_one y⟩

/-- `hblank` 一栏。 -/
theorem rejAllTM_blank : rejAllTM.blank = none := rfl

/-- `hne` 一栏。 -/
theorem rejAllTM_reject_ne_accept : rejAllTM.reject ≠ rejAllTM.accept := by
  show (2 : Fin 3) ≠ 1
  decide

/-- `hsA` 一栏。 -/
theorem rejAllTM_start_ne_accept : rejAllTM.start ≠ rejAllTM.accept := by
  show (0 : Fin 3) ≠ 1
  decide

/-- `hsR` 一栏。 -/
theorem rejAllTM_start_ne_reject : rejAllTM.start ≠ rejAllTM.reject := by
  show (0 : Fin 3) ≠ 2
  decide

/-- **`hclean` 一栏**：任意长度 `m` 的候选上都是「一步干净拒绝」（`b = fun _ => 1`）。 -/
theorem rejAllTM_clean (m : ℕ) : PvsNP.EnumLoop.CleanHaltsPTB rejAllTM m 1 1 := by
  intro bs _
  refine ⟨1, le_rfl, Or.inr (rejAllTM_run_one bs), ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  show ((homeBlanks (0 : Fin 3) bs 1).state) ≠ 1 ∧
    ((homeBlanks (0 : Fin 3) bs 1).state) ≠ 2
  rw [homeBlanks_state_self]
  exact ⟨by decide, by decide⟩

/-- **`hbr` 一栏**（`W = univ`）：`RejB rejAllTM y ↔ y ∈ univ`。 -/
theorem rejAllTM_hbr :
    ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB rejAllTM y ↔ y ∈ (Set.univ : Language)) :=
  fun _ y _ => ⟨fun _ => Set.mem_univ y, fun _ => rejAllTM_rejB y⟩

/-- **反例总装**：`hzero` 的所有**机器侧**前提（`hblank` / `hne` / `hsA` / `hsR` /
`hclean` / `hbr`（取 `W = univ`））都被这台机器同时满足，而 `RejB rejAllTM []` 为真
⇒ `hzero` 的语言半恒假（§3）。所以 `hzero` 不是「待证缺口」，是**对 `W` 的先决条件**。 -/
theorem rejAllTM_meets_hypotheses :
    rejAllTM.blank = none ∧ rejAllTM.reject ≠ rejAllTM.accept ∧
      rejAllTM.start ≠ rejAllTM.accept ∧ rejAllTM.start ≠ rejAllTM.reject ∧
      (∀ (m : ℕ) (y : List Bool), y.length = m →
        (SliceFamilyLang.RejB rejAllTM y ↔ y ∈ (Set.univ : Language))) ∧
      (∀ m : ℕ, PvsNP.EnumLoop.CleanHaltsPTB rejAllTM m 1 1) ∧
      SliceFamilyLang.RejB rejAllTM [] :=
  ⟨rejAllTM_blank, rejAllTM_reject_ne_accept, rejAllTM_start_ne_accept,
    rejAllTM_start_ne_reject, rejAllTM_hbr, rejAllTM_clean, rejAllTM_rejB []⟩

/-- **`hzero` 反例**（结论形式）：机器侧前提全真、`RejB B []` 真，而语言半假。 -/
theorem hzero_not_derivable :
    SliceFamilyLang.RejB rejAllTM [] ∧
      ¬ (∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 →
          x ∉ sliceOf (Set.univ : Language) q) :=
  ⟨rejAllTM_rejB [], hzero_language_half_fails⟩

/-! ## 5. 填槽：把 `hzero` 换成「`[] ∉ W` + 零预算链不接受」

`hzero` 逐字是「语言半 ∧ 机器半」。本文件把**语言半**换成 §1 的真判据
（等价形式 `[] ∉ W`，由 `hzero_fst_of_not_rejB_nil` 供给），
**机器半**留成显式的 `hchain0`（诚实残余：零预算下链不接受）。

这条装配定理与 `sliceFamilyCorrect_all_pigeon` 的前提清单只差：
`hzero` ⇒ `hnil`（`[] ∉ W`）+ `hchain0`。 -/

section Fill

open PvsNP.SliceFamilyFront (Station oneEntry frontTM FrontState)
open PvsNP.SliceFamilyCoeffs (coeffsOf sliceMachineForAll sliceMachineForAll_OAccepts_iff)
open PvsNP.EnumChainFull (entryTape)
open PvsNP (OAcceptsInSpace)

variable {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
  [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]

/-- **`hzero` 槽填好版**：与 `sliceFamilyCorrect_all_pigeon` 同结论，
`hzero` 被拆成 `hnil : [] ∉ W`（真判据，§1 已证）与 `hchain0`（零预算链不接受的诚实残余）。 -/
theorem sliceFamilyCorrect_all_pigeon_zero
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool) {W : Language}
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps coeffs))
    (hCTs : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, PvsNP.EnumLoop.CleanHaltsPTB B m (b m) 1)
    (hspace : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ∀ t ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
        ((chainOf B l (Hof (coeffsOf q)) CT).run t
            ((chainOf B l (Hof (coeffsOf q)) CT).init x)).space
          ≤ (sliceMachineForAll B l Hof CT d q).S x.length)
    (hnil : ([] : List Bool) ∉ W)
    (hchain0 : ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 →
      ¬ ∃ T0, ((chainOf B l (Hof (coeffsOf q)) CT).run T0
        ((chainOf B l (Hof (coeffsOf q)) CT).init x)).state
          = (chainOf B l (Hof (coeffsOf q)) CT).accept) :
    ∀ (q : ℕ[X]) (x : List Bool),
      (x ∈ sliceOf W q ↔
        OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x
          ((sliceMachineForAll B l Hof CT d q).S x.length)
          ((sliceMachineForAll B l Hof CT d q).T x.length)) :=
  sliceFamilyCorrect_all_pigeon B l Hof CT d A hH hCTs hblank hne hsA hsR hl hbr b hclean
    hspace
    (fun q x h0 => ⟨not_mem_sliceOf_of_nil_not_mem hnil h0, hchain0 q x h0⟩)

end Fill

end SliceFamilyZero
end PvsNP

#print axioms PvsNP.SliceFamilyZero.mem_sliceOf_eval_zero
#print axioms PvsNP.SliceFamilyZero.evalZero_lang_iff
#print axioms PvsNP.SliceFamilyZero.hzero_shape
#print axioms PvsNP.SliceFamilyZero.hzero_fst_forces_nil_not_mem
#print axioms PvsNP.SliceFamilyZero.hzero_language_half_fails
#print axioms PvsNP.SliceFamilyZero.rejAllTM_meets_hypotheses
#print axioms PvsNP.SliceFamilyZero.hzero_not_derivable
#print axioms PvsNP.SliceFamilyZero.sliceFamilyCorrect_all_pigeon_zero
