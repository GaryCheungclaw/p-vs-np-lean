/-
# L119 · `hNP` 合龙：v5 语言半 + `hspace_normE_closed` 空间半 + `selW` 装配成一条定理

## 0. 这条定理到底证了什么（不许夸大）

**证了**（本文件机检，零 sorry）：

* 语言半正分支：`1 ≤ q.eval |x|` 时 `x ∈ sliceOf W q ↔ 链在 `T` 步内接受`
  —— 逐 `q` 版（原 `sliceMachineForAll_accepts_iff` 要 `hH : ∀ coeffs`，
  本文件降到**只对 `coeffsOf q`**，因为钉死前端只对那一个系数表有 `Station`）。
* 语言半零分支：`q.eval |x| = 0` 时语言半由 `hbrW` 白送（L103 v5 `SliceZeroSlot`）。
* 空间半：钉死前端 `HofPin 0 c1` 下 `hspace` **零槽** —— `hspace_normE_closed`
  逐 `(q,x)` 直接给 `≤ |x|^d + d`；`coeffsOf q = [0,c1]` ⇒ `normE` 与 `q` 无关
  ⇒ `d` 是**常数**，故 `selW` 的全局 `d` 够用。
* 装配：`SliceFamilyCorrectOn A {q | coeffsOf q = [0,c1]} (selW …)`。

**没证 / 仍是前提**（诚实清单，见 `NOTES_L119_HNP.md`）：

* `hzeroM`（机器义务）：零预算下链的实际接受 ⟺ `RejB (Bof W) []`。
  v5 只白送了**语言半**；机器半没造。这条是本文件唯一剩下的机器槽。
* 一般多项式 `q` 的 `hH`（`∀ coeffs` 形）**不可得**：钉死前端只对 `coeffsOf q = [0,c1]`
  有 `Station`；一般 `q` 需要「泛 `q` Horner 机族」（L73 缺口 A）。
  故结论**只覆盖** `q ∈ {coeffsOf · = [0,c1]}`（即 `q = c1·X` 一族），
  **不是** `SliceFamilyCorrect` 的全量 `∀ q`。
* 全局 `d` + `∀ q` 的 `hspace` 形状**已机检不可满足**（`SliceFamilyNorm` §6 反例），
  所以把 `q` 收到 `normE` 不变的族上不是偷懒，是唯一可行的常数 `d` 造法。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`；公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/

import PvsNP.SliceFamilyV5
import PvsNP.SliceFamilySelW
import PvsNP.SliceFamilyPinFront
import PvsNP.SliceFamilyPigeon
import PvsNP.SliceFamilyV4

namespace PvsNP
namespace SliceFamilyV6

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 2000000
set_option linter.unusedVariables false

open PvsNP (OAcceptsInSpace SliceFamilyCorrect sliceOf)
open PvsNP.SliceFamilyFront (Station oneEntry frontTM FrontState)
open PvsNP.EnumChainFull (entryTape)
open PvsNP.SliceFamilyCoeffs
  (coeffsOf polyEval_coeffsOf sliceMachineForAll sliceMachineForAll_S sliceMachineForAll_T
   sliceMachineForAll_OAccepts_iff mem_rejectedCandLang_eval_iff)
open PvsNP.EvalPolyTM (polyEval)
open PvsNP.EnumLoop (CleanHaltsPTB)

/-! ## §1 `SliceFamilyCorrectOn`：`q` 收到一个子族上的正确性 -/

/-- **子族版 `SliceFamilyCorrect`**：`∀ q ∈ Qfam`（`W ∈ OracleP A` 不缩）。
这是诚实形状 —— 本文件的定理只能给 `Qfam = {q | coeffsOf q = [0,c1]}`。 -/
def SliceFamilyCorrectOn (A : List Bool → Bool) (Qfam : Set ℕ[X])
    (sel : (W : Language) → ℕ[X] → SliceMachine) : Prop :=
  ∀ (W : Language) (q : ℕ[X]), W ∈ OracleP A → q ∈ Qfam → ∀ x : List Bool,
    x ∈ sliceOf W q ↔
      OAcceptsInSpace (sel W q).M A x ((sel W q).S x.length) ((sel W q).T x.length)

/-- `SliceFamilyCorrect` ⇒ `SliceFamilyCorrectOn`（只缩 `q`，纯弱化）。 -/
theorem correctOn_of_correct {A : List Bool → Bool} {Qfam : Set ℕ[X]}
    {sel : (W : Language) → ℕ[X] → SliceMachine}
    (h : SliceFamilyCorrect A sel) : SliceFamilyCorrectOn A Qfam sel :=
  fun W q hW _ x => h W q hW x

/-! ## §2 逐 `q` 语言桥（`hH` 只要 `coeffsOf q` 那一个系数表）

`SliceFamilyCoeffs.sliceMachineForAll_accepts_iff` 要 `hH : ∀ coeffs`；钉死前端
`HofPin c0 c1` 只对 `coeffsOf q = [c0,c1]` 满足 `Station`。这里把 `hH` 降成参数
`hHq`（只对 `coeffsOf q`），证明逐字复制。 -/

theorem accepts_q {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) {hsteps ctsteps : ℕ → ℕ}
    (hHq : Station (Hof (coeffsOf q)) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval (coeffsOf q) n)) hsteps)
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    {W : Language}
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, CleanHaltsPTB B m (b m) 1)
    (x : List Bool) (hm : 1 ≤ q.eval x.length) :
    (∃ T : ℕ, (((frontTM (Hof (coeffsOf q)) CT).seq
          (PvsNP.EnumChain.chainTM B l.length)).run T
        (((frontTM (Hof (coeffsOf q)) CT).seq
          (PvsNP.EnumChain.chainTM B l.length)).init x)).state
      = ((frontTM (Hof (coeffsOf q)) CT).seq (PvsNP.EnumChain.chainTM B l.length)).accept)
      ↔ x ∈ sliceOf W q := by
  have hq : ∀ n : ℕ, q.eval n = polyEval (coeffsOf q) n :=
    fun n => (polyEval_coeffsOf q n).symm
  have hcl : CleanHaltsPTB B (polyEval (coeffsOf q) x.length) (b (q.eval x.length)) 1 := by
    rw [polyEval_coeffsOf]; exact hclean (q.eval x.length)
  have hm' : 1 ≤ polyEval (coeffsOf q) x.length := by rw [polyEval_coeffsOf]; exact hm
  have key := PvsNP.SliceFamilyFront.sliceChainFront_accepts_iff (QH := QH) (QCT := QCT)
    (hsteps := hsteps) (ctsteps := ctsteps)
    B l (coeffsOf q) (Hof (coeffsOf q)) CT
    hHq hCT hblank hne hsA hsR hl q hq x hcl hm'
  exact key.trans (mem_rejectedCandLang_eval_iff hbr q x)

/-! ## §3 正分支：`1 ≤ q.eval |x|` 时 `x ∈ sliceOf ↔ OAcceptsInSpace`

前提只剩**点态空间界** `hspaceT`（对当前 `(q,x)` 逐点，`t ≤ T`）——
它不是槽，由 §6 的 `hspace_normE_closed` 逐 `(W,q,x)` 供给。 -/

theorem correct_pos_v6 {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool)
    (q : ℕ[X]) {hsteps ctsteps : ℕ → ℕ}
    {W : Language}
    (hHq : Station (Hof (coeffsOf q)) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval (coeffsOf q) n)) hsteps)
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, CleanHaltsPTB B m (b m) 1)
    (x : List Bool) (hm : 1 ≤ q.eval x.length)
    (hspaceT : ∀ t ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
      (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).run t
          (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).init x)).space
        ≤ (sliceMachineForAll B l Hof CT d q).S x.length) :
    (x ∈ sliceOf W q ↔
      OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x
        ((sliceMachineForAll B l Hof CT d q).S x.length)
        ((sliceMachineForAll B l Hof CT d q).T x.length)) := by
  constructor
  · intro hx
    have hacc : ∃ t, (((frontTM (Hof (coeffsOf q)) CT).seq
          (PvsNP.EnumChain.chainTM B l.length)).run t
        (((frontTM (Hof (coeffsOf q)) CT).seq
          (PvsNP.EnumChain.chainTM B l.length)).init x)).state
        = ((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).accept :=
      (accepts_q B l Hof CT q hHq hCT hblank hne hsA hsR hl hbr b hclean x hm).2 hx
    obtain ⟨T0, hT0, hacc0⟩ :=
      PvsNP.chain_accept_within_configCount (d := d)
        B l Hof CT q x hspaceT hacc
    have hstab : (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).run
            ((sliceMachineForAll B l Hof CT d q).T x.length)
            (((frontTM (Hof (coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).init x))
          = (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).run T0
            (((frontTM (Hof (coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).init x)) :=
      TM.run_stable (M := ((frontTM (Hof (coeffsOf q)) CT).seq
        (PvsNP.EnumChain.chainTM B l.length))) (Or.inl hacc0) hT0
    refine (sliceMachineForAll_OAccepts_iff B l Hof CT d q A x
      ((sliceMachineForAll B l Hof CT d q).S x.length)
      ((sliceMachineForAll B l Hof CT d q).T x.length)).mpr ⟨?_, ?_⟩
    · rw [hstab]; exact hacc0
    · intro t ht
      rcases Nat.lt_or_ge T0 t with hlt | hle
      · obtain ⟨e, he⟩ : ∃ e, t = T0 + e := ⟨t - T0, by omega⟩
        subst he
        rw [TM.run_add, TM.run_of_halted
          (M := ((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length))) (Or.inl hacc0) e]
        exact hspaceT T0 hT0
      · exact hspaceT t (le_trans hle hT0)
  · intro hO
    have ha := ((sliceMachineForAll_OAccepts_iff B l Hof CT d q A x
      ((sliceMachineForAll B l Hof CT d q).S x.length)
      ((sliceMachineForAll B l Hof CT d q).T x.length)).mp hO).1
    exact (accepts_q B l Hof CT q hHq hCT hblank hne hsA hsR hl hbr b hclean x hm).mp ⟨_, ha⟩

/-! ## §4 零分支：`q.eval |x| = 0` 时语言半（`SliceZeroSlot`）× 机器半（`hzeroM`）

语言半 `x ∈ sliceOf W q ↔ RejB (Bof W) []` 由 `hbrW` 白送（v5）；
机器半 `OAcceptsInSpace ↔ RejB (Bof W) []` 是本文件唯一剩下的机器槽 `hzeroM`。
两者 trans 即得零分支的完整等价。 -/

theorem correct_zero_v6 {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool)) (d : ℕ)
    (A : List Bool → Bool) {W : Language}
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (q : ℕ[X]) (x : List Bool) (h0 : q.eval x.length = 0)
    (hzeroM : OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x
        ((sliceMachineForAll B l Hof CT d q).S x.length)
        ((sliceMachineForAll B l Hof CT d q).T x.length)
      ↔ SliceFamilyLang.RejB B []) :
    (x ∈ sliceOf W q ↔
      OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x
        ((sliceMachineForAll B l Hof CT d q).S x.length)
        ((sliceMachineForAll B l Hof CT d q).T x.length)) :=
  (PvsNP.SliceFamilyV5.zeroSlot_of_hbrW (fun _ => B) W hbr q x h0).trans hzeroM.symm

/-! ## §5 空间半：钉死前端 `HofPin 0 c1` 下 `hspace` 零槽（常数 `d`） -/

/-- **`d` 的取值**：`coeffsOf q = [0,c1]` ⇒ `normE` 与 `q` 无关，故这是**常数**。 -/
noncomputable def dV6 (c1 csp ksp : ℕ) (tab : List Bool) : ℕ :=
  PvsNP.SliceFamilyNorm.normE [0, c1] tab
    + PvsNP.SliceFamilyPsp.PspE 0 c1 csp ksp + 1

/-- **`hspace` 逐点封口（钉死前端 + `coeffsOf q = [0,c1]`）**：
由 `hspace_normE_closed` 直接给出 `≤ |x|^d + d`，`d := dV6`。

`hn : 1 ≤ x.length` 与 `hm : 1 ≤ q.eval |x|` 是它的输入；装配时
`coeffsOf q = [0,c1]` 使 `q.eval 0 = 0`，于是 `hm` 自动推出 `hn`（见 §7）。 -/
theorem hspace_v6_pin {Qb QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (CT : TM QCT (Option Bool))
    (q : ℕ[X]) (x : List Bool) {c1 csp ksp : ℕ}
    (hcoeffs : coeffsOf q = [0, c1])
    {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hCTblank : CT.blank = none)
    (hCTsp : ∀ (m j : ℕ), j ≤ ctsteps m →
      ((CT.run j (PvsNP.EnumChainFull.ofTap CT.start (oneEntry m))).space) ≤ csp * m + ksp)
    (a : Bool) (as : List Bool) (htab : l.flatMap PvsNP.CodeBits.unary = a :: as) (hl : l ≠ [])
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    {b C E0 : ℕ}
    (hb : b + 2 * q.eval x.length + 7 ≤ C * (q.eval x.length) ^ E0)
    (W : PvsNP.SliceFamilyBC2.Witness B b (q.eval x.length))
    (hm : 1 ≤ q.eval x.length) (hn : 1 ≤ x.length) :
    ∀ t ≤ (sliceMachineForAll B l (PvsNP.SliceFamilyPinFront.HofPin 0 c1) CT
            (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) q).T x.length,
      (((frontTM (PvsNP.SliceFamilyPinFront.HofPin 0 c1 (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).run t
          (((frontTM (PvsNP.SliceFamilyPinFront.HofPin 0 c1 (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).init x)).space
        ≤ (sliceMachineForAll B l (PvsNP.SliceFamilyPinFront.HofPin 0 c1) CT
            (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) q).S x.length := by
  intro t ht
  -- `hspace_normE_closed`：`∀ t ≤ T, space ≤ |x|^d' + d'`，`d' = normE + PspE + 1 = dV6`
  have hcl := PvsNP.SliceFamilyPinFront.hspace_normE_closed B l CT q x hcoeffs
    hCT hCTblank hCTsp a as htab hl hblank hne hb W hm hn
    ((sliceMachineForAll B l (PvsNP.SliceFamilyPinFront.HofPin 0 c1) CT
        (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) q).T x.length)
  have hS : (sliceMachineForAll B l (PvsNP.SliceFamilyPinFront.HofPin 0 c1) CT
        (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) q).S x.length
      = x.length ^ (PvsNP.SliceFamilyNorm.normE [0, c1] (l.flatMap PvsNP.CodeBits.unary)
            + PvsNP.SliceFamilyPsp.PspE 0 c1 csp ksp + 1)
          + (PvsNP.SliceFamilyNorm.normE [0, c1] (l.flatMap PvsNP.CodeBits.unary)
            + PvsNP.SliceFamilyPsp.PspE 0 c1 csp ksp + 1) := by
    rw [sliceMachineForAll_S, dV6]
  simpa only [PvsNP.SliceFamilyPerQ.fullTM, hS, hcoeffs] using hcl t ht


/-! ## §6 合龙：`SliceFamilyCorrectOn`（`q ∈ {coeffsOf · = [0,c1]}`）

三块合成：语言半走 §2–§4（`hbrW` + 逐 `q` 接受桥），空间半走 §5（`hspace_normE_closed`
零槽，`d := dV6` 常数），`sel` 用 `SliceFamilySelW.selW`。`CT` 取 `SliceFamilyV4.ctTMOf`
（`hCT` 由 `hCT_auto` 逐 `W` 自动供给）。

**剩下的唯一机器槽**：`hzeroM`（零预算链的实际接受 ⟺ `RejB (Bof W) []`）。 -/
theorem sliceFamilyCorrectOn_v6
    {Qb QCT : Type} [DecidableEq Qb] [Fintype Qb] [DecidableEq QCT] [Fintype QCT]
    (Bof : Language → TM Qb (Option Bool)) (l : List ℕ) (hl : l ≠ [])
    (A : List Bool → Bool) {c1 csp ksp : ℕ}
    (hCTsp : ∀ (m j : ℕ),
      j ≤ PvsNP.SliceFamilyCT.ctSteps (PvsNP.SliceFamilyCT.tabOf l).length m →
      (((SliceFamilyV4.ctTMOf l hl).run j
        (PvsNP.EnumChainFull.ofTap (SliceFamilyV4.ctTMOf l hl).start
          (oneEntry m))).space) ≤ csp * m + ksp)
    (a : Bool) (as : List Bool)
    (htab : l.flatMap PvsNP.CodeBits.unary = a :: as)
    (hblank : ∀ W : Language, W ∈ OracleP A → (Bof W).blank = none)
    (hne : ∀ W : Language, W ∈ OracleP A → (Bof W).reject ≠ (Bof W).accept)
    (hsA : ∀ W : Language, W ∈ OracleP A → (Bof W).start ≠ (Bof W).accept)
    (hsR : ∀ W : Language, W ∈ OracleP A → (Bof W).start ≠ (Bof W).reject)
    (hbrW : ∀ W : Language, W ∈ OracleP A → ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W))
    (b : ℕ → ℕ)
    (hclean : ∀ W : Language, W ∈ OracleP A → ∀ m : ℕ,
      CleanHaltsPTB (Bof W) m (b m) 1)
    (hb : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]) (x : List Bool),
      coeffsOf q = [0, c1] → 1 ≤ q.eval x.length → ∃ (C E0 : ℕ),
        b (q.eval x.length) + 2 * q.eval x.length + 7
          ≤ C * (q.eval x.length) ^ E0)
    (hWit : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]) (x : List Bool),
      coeffsOf q = [0, c1] → 1 ≤ q.eval x.length →
      PvsNP.SliceFamilyBC2.Witness (Bof W) (b (q.eval x.length)) (q.eval x.length))
    (hzeroM : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]) (x : List Bool),
      coeffsOf q = [0, c1] → q.eval x.length = 0 →
      (OAcceptsInSpace
          (sliceMachineForAll (Bof W) l (PvsNP.SliceFamilyPinFront.HofPin 0 c1)
            (SliceFamilyV4.ctTMOf l hl)
            (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) q).M A x
          ((sliceMachineForAll (Bof W) l (PvsNP.SliceFamilyPinFront.HofPin 0 c1)
            (SliceFamilyV4.ctTMOf l hl)
            (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) q).S x.length)
          ((sliceMachineForAll (Bof W) l (PvsNP.SliceFamilyPinFront.HofPin 0 c1)
            (SliceFamilyV4.ctTMOf l hl)
            (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) q).T x.length)
        ↔ SliceFamilyLang.RejB (Bof W) [])) :
    SliceFamilyCorrectOn A {q : ℕ[X] | coeffsOf q = [0, c1]}
      (PvsNP.SliceFamilySelW.selW Bof l (PvsNP.SliceFamilyPinFront.HofPin 0 c1)
        (SliceFamilyV4.ctTMOf l hl) (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary))) := by
  rintro W q hW hqfam x
  have hcoeffs : coeffsOf q = [0, c1] := hqfam
  simp only [PvsNP.SliceFamilySelW.selW_eq]
  set d : ℕ := dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) with hd
  by_cases hm : 1 ≤ q.eval x.length
  · -- 正分支：`1 ≤ |x|` 由 `q.eval 0 = 0` 自动推出
    have hn : 1 ≤ x.length := by
      rcases Nat.eq_zero_or_pos x.length with h0 | hpos
      · exfalso
        have hq0 : q.eval 0 = 0 := by
          rw [← polyEval_coeffsOf q 0, hcoeffs]
          simp [PvsNP.EvalPolyTM.polyEval]
        rw [h0] at hm
        omega
      · exact hpos
    obtain ⟨C, E0, hbq⟩ := hb W hW q x hcoeffs hm
    have hwit := hWit W hW q x hcoeffs hm
    exact correct_pos_v6 (B := Bof W) l (PvsNP.SliceFamilyPinFront.HofPin 0 c1)
      (SliceFamilyV4.ctTMOf l hl) d A q
      (hHq := PvsNP.SliceFamilyPinFront.station_pin 0 c1 q hcoeffs)
      (hCT := SliceFamilyV4.hCT_auto (Bof W) l hl)
      (hblank W hW) (hne W hW) (hsA W hW) (hsR W hW) hl (hbrW W hW) b
      (hclean W hW) x hm
      (hspace_v6_pin (B := Bof W) l (SliceFamilyV4.ctTMOf l hl) q x hcoeffs
        (SliceFamilyV4.hCT_auto (Bof W) l hl) (by rfl) hCTsp a as htab hl
        (hblank W hW) (hne W hW) hbq hwit hm hn)
  · -- 零分支
    have h0 : q.eval x.length = 0 := by omega
    exact correct_zero_v6 (B := Bof W) l (PvsNP.SliceFamilyPinFront.HofPin 0 c1)
      (SliceFamilyV4.ctTMOf l hl) d A (hbrW W hW) q x h0
      (hzeroM W hW q x hcoeffs h0)

/-! ## §7 族非空：`c1 ≠ 0` 时 `q = c1·X` 就在 `{coeffsOf · = [0,c1]}` 里

`Qfam := {q | coeffsOf q = [0,c1]}` 不是空族（否则整条定理真空）。 -/
theorem coeffsOf_C_mul_X (c1 : ℕ) (hc1 : c1 ≠ 0) :
    coeffsOf (Polynomial.C c1 * Polynomial.X : ℕ[X]) = [0, c1] := by
  have hdeg : (Polynomial.C c1 * Polynomial.X : ℕ[X]).natDegree = 1 := by
    rw [Polynomial.natDegree_mul_X]
    · simp
    · intro h; exact hc1 (by simpa using h)
  unfold coeffsOf
  rw [hdeg]
  simp only [Nat.reduceAdd, List.range_succ, List.range_one, List.map_cons, List.map_nil]
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X]

/-- 族非空（`c1 ≠ 0`）。 -/
theorem qfam_nonempty (c1 : ℕ) (hc1 : c1 ≠ 0) :
    (Polynomial.C c1 * Polynomial.X : ℕ[X]) ∈ {q : ℕ[X] | coeffsOf q = [0, c1]} :=
  coeffsOf_C_mul_X c1 hc1

end SliceFamilyV6
end PvsNP

/-! 公理审计：只应出现 `propext` / `Classical.choice` / `Quot.sound`。 -/
#print axioms PvsNP.SliceFamilyV6.correctOn_of_correct
#print axioms PvsNP.SliceFamilyV6.accepts_q
#print axioms PvsNP.SliceFamilyV6.correct_pos_v6
#print axioms PvsNP.SliceFamilyV6.correct_zero_v6
#print axioms PvsNP.SliceFamilyV6.hspace_v6_pin
#print axioms PvsNP.SliceFamilyV6.sliceFamilyCorrectOn_v6
#print axioms PvsNP.SliceFamilyV6.coeffsOf_C_mul_X
#print axioms PvsNP.SliceFamilyV6.qfam_nonempty
