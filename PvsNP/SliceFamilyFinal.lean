/-
# L69 · 切片线总装：`SliceFamilyCorrect`（第 4 条前提）的最终形态

## 结论（先说答案）

`SliceFamilyCorrect`（`FinalBGS.lean:135`）逐字是

```lean
∀ (W : Language) (q : ℕ[X]), W ∈ OracleP A → ∀ x,
  x ∈ sliceOf W q ↔ OAcceptsInSpace (sel W q).M A x ((sel W q).S x.length) ((sel W q).T x.length)
```

本文件用 `sel := fun _ q => sliceMachineForAll B l Hof CT d q`（**不依赖 `W`**）把它拼出来：

| 名字 | 结论形状 | 前提 |
|---|---|---|
| `sliceFamilyCorrect_pointwise` | 固定 `W`，逐 `q x` | 鸽笼零版前提集 + `hspace` |
| **`sliceFamilyCorrect_final`** | **`SliceFamilyCorrect A sel`（逐字）** | 同上，但 `hbr`/`hnil` 对**每个** `W ∈ OracleP A` |
| **`sliceFamilyCorrect_final_of_slots`** | **`SliceFamilyCorrect A sel`（逐字）** | `hspace` 换成 4 个机器级 slot（`hPsp`/`hCsp`/算术/`hhalt`） |
| `hnil_of_not_rejB` | `¬ RejB B [] ⇒ [] ∉ W` | 只需 `hbr` |

⚠️ **一个必须说清的点**：`SliceFamilyCorrect` 的 `W` 是**结论里绑定的**，所以
`hbr : (RejB B y ↔ y ∈ W)` / `hnil : [] ∉ W` 这类「关于 `W` 的前提」必须对
**每个** `W ∈ OracleP A` 成立（`∀ W, W ∈ OracleP A → …`），否则定理只是
「对一个 `W` 成立、却声称对所有 `W` 成立」——那是假的。
`sliceFamilyCorrect_pointwise` 保留单 `W` 形状，给只需要单切片的地方用。

## 诚实清单

已填（前提里**不再出现**）：

* `hT0`（接受见证压进 `configCount`）——`SliceFamilyPigeon.lean:294`（鸽笼）；
* `hzero` 的**语言半**——`SliceFamilyZero.lean` §1，换成 `hnil : [] ∉ W`。

仍是**显式前提**（本文件没有偷填）：

1. `hH` / `hCT` / `hblank` / `hne` / `hsA` / `hsR` / `hl` / `hbr` / `hclean`：语言半的已知件；
2. `hspace`（`…_final`）或 `hPsp`+`hCsp`+`he,hD`+`hhalt`（`…_of_slots`）：空间半；
3. `hchain0`：零预算链不接受（机器半，`SliceFamilyChain0.lean` 那条线在做）；
4. `hnil : [] ∉ W`：可由 `¬ RejB B []` 供给（`hnil_of_not_rejB`）。

**没做**：`hPsp`/`hCsp`/`hhalt`/`hchain0`/`hspace` 的证明。仓里各自的填充定理
（`SliceFamilyPsp.hPsp`、`EnumChainTM.chainTM_space_le`、链停机账、`SliceFamilyChain0`）
都还带自己的前提（「`Hof` 具体取 `HTM c₀ c₁`」「`1 ≤ m`」「`|x| ≥ 2`」等），
合体要另写一层。本文件只做**槽的精确切分**，不造假接口。

零 sorry / 零 admit。
-/

import PvsNP.SliceFamilyZero
import PvsNP.SliceFamilySpace
import PvsNP.FinalBGS

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyFinal

open Polynomial
open PvsNP.SliceFamilyFront (Station oneEntry frontTM FrontState frontSteps)
open PvsNP.SliceFamilyCoeffs (coeffsOf sliceMachineForAll sliceMachineForAll_S
  sliceMachineForAll_T)
open PvsNP.EnumChainFull (entryTape)
open PvsNP (OAcceptsInSpace SliceFamilyCorrect sliceOf)

variable {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
  [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]

/-- `sliceMachineForAll B l Hof CT d` 的 `sel` 形状（显式 `W` 占位）。 -/
noncomputable abbrev selOf (B : TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool)) (d : ℕ) :
    (W : Language) → ℕ[X] → SliceMachine :=
  fun _ q => sliceMachineForAll B l Hof CT d q

/-! ## 1. 单切片形状（`W` 固定）：鸽笼零版的直接打包 -/

/-- **逐点版**：固定 `W`，`x ∈ sliceOf W q ↔ 机接受`（对每个 `q x`）。
即 `sliceFamilyCorrect_all_pigeon_zero` 原样打包成 `sel` 的形状。 -/
theorem sliceFamilyCorrect_pointwise
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool) {W : Language}
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps coeffs))
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, PvsNP.EnumLoop.CleanHaltsPTB B m (b m) 1)
    (hspace : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ∀ t ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
        (((frontTM (Hof (coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).run t
            (((frontTM (Hof (coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).init x)).space
          ≤ (sliceMachineForAll B l Hof CT d q).S x.length)
    (hnil : ([] : List Bool) ∉ W)
    (hchain0 : ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 →
      ¬ ∃ T0, (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).run T0
          (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).init x)).state
            = ((frontTM (Hof (coeffsOf q)) CT).seq
                (PvsNP.EnumChain.chainTM B l.length)).accept) :
    ∀ (q : ℕ[X]) (x : List Bool),
      (x ∈ sliceOf W q ↔
        OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x
          ((sliceMachineForAll B l Hof CT d q).S x.length)
          ((sliceMachineForAll B l Hof CT d q).T x.length)) := by
  intro q x
  exact @PvsNP.SliceFamilyZero.sliceFamilyCorrect_all_pigeon_zero _ _ _ _ _ _ _ _ _
    B l Hof CT d A W hsteps ctsteps hH hCT hblank hne hsA hsR hl hbr b hclean
    hspace hnil hchain0 q x

/-! ## 2. `SliceFamilyCorrect` 逐字（`W` 在结论里绑定 ⇒ 前提须逐 `W`） -/

/-- **最终版（`hspace` 显式）**：`sel := sliceMachineForAll B l Hof CT d` 的
`SliceFamilyCorrect`。

前提里 `hbr`/`hnil` 写成 `∀ W ∈ OracleP A`：它们是**关于 `W` 的**前提，
而 `W` 在结论里才被绑定。`hspace`/`hchain0` 与 `W` 无关（`sel` 不依赖 `W`）。 -/
theorem sliceFamilyCorrect_final
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool)
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps coeffs))
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (hbr : ∀ (W : Language), W ∈ OracleP A →
      ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, PvsNP.EnumLoop.CleanHaltsPTB B m (b m) 1)
    (hspace : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ∀ t ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
        (((frontTM (Hof (coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).run t
            (((frontTM (Hof (coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).init x)).space
          ≤ (sliceMachineForAll B l Hof CT d q).S x.length)
    (hnil : ∀ (W : Language), W ∈ OracleP A → ([] : List Bool) ∉ W)
    (hchain0 : ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 →
      ¬ ∃ T0, (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).run T0
          (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).init x)).state
            = ((frontTM (Hof (coeffsOf q)) CT).seq
                (PvsNP.EnumChain.chainTM B l.length)).accept) :
    SliceFamilyCorrect A (selOf B l Hof CT d) := by
  intro W q hW x
  exact sliceFamilyCorrect_pointwise (W := W) B l Hof CT d A hH hCT hblank hne
    hsA hsR hl (hbr W hW) b hclean hspace (hnil W hW) hchain0 q x

/-! ## 3. `hspace` 换成机器级 slot（`sliceMachineForAll_space_all` 自动封）

`SliceFamilySpace.sliceMachineForAll_space_all`：

```lean
hPsp : 前端跑完 frontSteps 步时 ≤ |x|^e
hCsp : 链从交接带跑 s 步时 ≤ |x|^e
he : 1 ≤ e        hD : e + 2 ≤ d
hhalt : 前端+链在 frontSteps + 1 + s 步时已停机
——————————————————————————————————————————————
∀ t ≤ T, 整链空间 ≤ |x|^d + d   （= S x.length）
```

于是 `hspace`（`∀ t ≤ T` 那条）被这 6 个 slot 逐字封上。 -/

/-- **最终版（`hspace` 已消）**：`hspace` 换成 `hPsp`/`hCsp`/`he,hD`/`hhalt`。
结论与 `sliceFamilyCorrect_final` 完全相同。 -/
theorem sliceFamilyCorrect_final_of_slots
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool)
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps coeffs))
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (hbr : ∀ (W : Language), W ∈ OracleP A →
      ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, PvsNP.EnumLoop.CleanHaltsPTB B m (b m) 1)
    {s e : ℕ}
    (hPsp : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ((frontTM (Hof (coeffsOf q)) CT).run
        (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps x)
        ((frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ e)
    (hCsp : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length → ∀ j ≤ s,
      ((PvsNP.EnumChain.chainTM B l.length).run j
        ⟨(PvsNP.EnumChain.chainTM B l.length).start,
          ((frontTM (Hof (coeffsOf q)) CT).run
            (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps x)
            ((frontTM (Hof (coeffsOf q)) CT).init x)).left,
          ((frontTM (Hof (coeffsOf q)) CT).run
            (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps x)
            ((frontTM (Hof (coeffsOf q)) CT).init x)).head,
          ((frontTM (Hof (coeffsOf q)) CT).run
            (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps x)
            ((frontTM (Hof (coeffsOf q)) CT).init x)).right⟩).space ≤ x.length ^ e)
    (he : 1 ≤ e) (hD : e + 2 ≤ d)
    (hhalt : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      (((frontTM (Hof (coeffsOf q)) CT).seq
          (PvsNP.EnumChain.chainTM B l.length)).halted
        (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).run
          (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps x + 1 + s)
          (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).init x))))
    (hnil : ∀ (W : Language), W ∈ OracleP A → ([] : List Bool) ∉ W)
    (hchain0 : ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 →
      ¬ ∃ T0, (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).run T0
          (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).init x)).state
            = ((frontTM (Hof (coeffsOf q)) CT).seq
                (PvsNP.EnumChain.chainTM B l.length)).accept) :
    SliceFamilyCorrect A (selOf B l Hof CT d) := by
  refine sliceFamilyCorrect_final B l Hof CT d A hH hCT hblank hne hsA hsR hl hbr
    b hclean ?_ hnil hchain0
  intro q x hm t ht
  have h := PvsNP.SliceFamilySpace.sliceMachineForAll_space_all
    (B := B) (l := l) (Hof := Hof) (CT := CT) (q := q) (x := x)
    (s := s) (e := e) (D := d) (hsteps := hsteps (coeffsOf q)) (ctsteps := ctsteps)
    (hH (coeffsOf q)) hCT (hPsp q x hm) (hCsp q x hm) he hD (hhalt q x hm)
    ((sliceMachineForAll B l Hof CT d q).T x.length) t ht
  simpa [sliceMachineForAll_S] using h

/-! ## 4. `hnil` 换成 `B` 侧判据 -/

/-- `¬ RejB B [] ⇒ [] ∉ W`（用 `hbr` 在 `m = 0` 那一条）。 -/
theorem hnil_of_not_rejB {W : Language}
    {B : TM Qb (Option Bool)}
    (hbr : ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (h : ¬ SliceFamilyLang.RejB B []) : ([] : List Bool) ∉ W :=
  fun hmem => h ((PvsNP.SliceFamilyZero.rejB_nil_iff B hbr).mpr hmem)

/-- 逐 `W` 版本：`hbr` + 每个 `W ∈ OracleP A` 都 `¬ RejB B []` ⇒ `hnil` 前提。 -/
theorem hnil_of_not_rejB_all
    {B : TM Qb (Option Bool)} {A : List Bool → Bool}
    (hbr : ∀ (W : Language), W ∈ OracleP A →
      ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (h : ¬ SliceFamilyLang.RejB B []) :
    ∀ (W : Language), W ∈ OracleP A → ([] : List Bool) ∉ W :=
  fun W hW => hnil_of_not_rejB (hbr W hW) h

/-- 同 `sliceFamilyCorrect_final`，但 `hnil` 前提换成 `¬ RejB B []`。 -/
theorem sliceFamilyCorrect_final_of_notRejB
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool)
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps coeffs))
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (hbr : ∀ (W : Language), W ∈ OracleP A →
      ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, PvsNP.EnumLoop.CleanHaltsPTB B m (b m) 1)
    (hspace : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ∀ t ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
        (((frontTM (Hof (coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).run t
            (((frontTM (Hof (coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).init x)).space
          ≤ (sliceMachineForAll B l Hof CT d q).S x.length)
    (hnotRejB : ¬ SliceFamilyLang.RejB B [])
    (hchain0 : ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 →
      ¬ ∃ T0, (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).run T0
          (((frontTM (Hof (coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).init x)).state
            = ((frontTM (Hof (coeffsOf q)) CT).seq
                (PvsNP.EnumChain.chainTM B l.length)).accept) :
    SliceFamilyCorrect A (selOf B l Hof CT d) :=
  sliceFamilyCorrect_final B l Hof CT d A hH hCT hblank hne hsA hsR hl hbr b hclean
    hspace (hnil_of_not_rejB_all hbr hnotRejB) hchain0

end SliceFamilyFinal
end PvsNP

#print axioms PvsNP.SliceFamilyFinal.sliceFamilyCorrect_pointwise
#print axioms PvsNP.SliceFamilyFinal.sliceFamilyCorrect_final
#print axioms PvsNP.SliceFamilyFinal.sliceFamilyCorrect_final_of_slots
#print axioms PvsNP.SliceFamilyFinal.hnil_of_not_rejB
#print axioms PvsNP.SliceFamilyFinal.hnil_of_not_rejB_all
#print axioms PvsNP.SliceFamilyFinal.sliceFamilyCorrect_final_of_notRejB
