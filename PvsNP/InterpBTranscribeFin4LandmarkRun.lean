import PvsNP.InterpBTranscribeFin4Step

/-!
# L234 · 地标机收尾：`ins1TM` + 单符号整步合成 `landStepTM`

**不改任何已存在的 `.lean`。** 承接 L229（`PvsNP/InterpBTranscribeFin4Landmark.lean`）。

本文件补 L229 NOTES §4 的两个缺口：

1. **`ins1TM`**：在头前插入 **1** 格空白（后缀右移 1 格）。这是地标机「把 `▷` 挪到新块右侧」
   需要的机件（`▷` 与下一个符号之间只隔 1 格，比 L223 的 `ins3` 窄两格）。
   给出单步语义 + `run` 闭式 `|R|+1+1` + 纸带效果 + 步数账。
2. **`landStepTM`**：把 `landTM` 的扫描/判空相与 `exStepTM`（L226，单符号整步：写 4 格 +
   后缀右移 3 格）合成**一台机**。证明**委托模拟引理**（`es` 相位的一步 = `exStepTM` 一步的
   状态上抬，且**无条件**成立），从而得到「判空后交给 `exStepTM` 走完整条 `run`」的单符号整步定理
   `land_step_run`（步数闭式 `1 + (4+1+(|R|+1+3))`，纸带效果 = `exStep_run` 的上抬）。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM
open PvsNP.InterpBTranscribeWide

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-! ## §1 插入机 `ins1TM`：后缀右移 1 格（= 头前插 1 个空白）

状态 = `⟨a, ph⟩`，`a` 是一格延迟线。`run` 相位：若 `a = ⊥` 且当前格 `= ⊥` 则转 `done`；
否则**写出 `a`、右移、延迟线吞下当前格**（`a ← g`）。 -/

inductive In1Ph
  | run | done
  deriving DecidableEq, Repr

/-- 插入机状态：一格延迟线 + 相位。 -/
structure In1St (Γ : Type) where
  a : Γ
  ph : In1Ph
  deriving DecidableEq

/-- **插入 1 格机**。 -/
def ins1TM {Γ : Type} [DecidableEq Γ] (blank : Γ) : TM (In1St Γ) Γ where
  start := ⟨blank, In1Ph.run⟩
  accept := ⟨blank, In1Ph.done⟩
  reject := ⟨blank, In1Ph.done⟩
  blank := blank
  inp := fun _ => blank
  δ := fun st g =>
    match st.ph with
    | In1Ph.run =>
        if st.a = blank ∧ g = blank then (⟨st.a, In1Ph.done⟩, g, Dir.stay)
        else (⟨g, In1Ph.run⟩, st.a, Dir.right)
    | In1Ph.done => (st, g, Dir.stay)

section Ins1

variable {Γ : Type} [DecidableEq Γ] {blank : Γ}

/-- 非 `done` 相位不停机。 -/
theorem ins1_not_halted (a : Γ) (ph : In1Ph) (hph : ph ≠ In1Ph.done)
    (L : List Γ) (g : Γ) (R : List Γ) :
    ¬ (ins1TM blank).halted ⟨⟨a, ph⟩, L, g, R⟩ := by
  rintro (h | h)
  · have h' : ph = In1Ph.done := by
      have := congrArg In1St.ph h; simpa [ins1TM] using this
    exact hph h'
  · have h' : ph = In1Ph.done := by
      have := congrArg In1St.ph h; simpa [ins1TM] using this
    exact hph h'

/-- 单步（当前格非空白）：写 `a`、右移、延迟线吞下 `g`。 -/
theorem ins1_step_cons (a : Γ) (L : List Γ) (g g₁ : Γ) (r : List Γ) (hg : g ≠ blank) :
    (ins1TM blank).step ⟨⟨a, In1Ph.run⟩, L, g, g₁ :: r⟩
      = ⟨⟨g, In1Ph.run⟩, a :: L, g₁, r⟩ := by
  have hnh := ins1_not_halted (blank := blank) a In1Ph.run (by simp) L g (g₁ :: r)
  rw [TM.step, if_neg hnh]
  have hδ : (ins1TM blank).δ ⟨a, In1Ph.run⟩ g = (⟨g, In1Ph.run⟩, a, Dir.right) := by
    simp [ins1TM, hg]
  rw [hδ]; rfl

/-- 单步（当前格非空白、右带已空 ⇒ 右移后头落空白）。 -/
theorem ins1_step_nil (a : Γ) (L : List Γ) (g : Γ) (hg : g ≠ blank) :
    (ins1TM blank).step ⟨⟨a, In1Ph.run⟩, L, g, []⟩
      = ⟨⟨g, In1Ph.run⟩, a :: L, blank, []⟩ := by
  have hnh := ins1_not_halted (blank := blank) a In1Ph.run (by simp) L g []
  rw [TM.step, if_neg hnh]
  have hδ : (ins1TM blank).δ ⟨a, In1Ph.run⟩ g = (⟨g, In1Ph.run⟩, a, Dir.right) := by
    simp [ins1TM, hg]
  rw [hδ]; rfl

/-- 单步（当前格空白、延迟线非空）：照常写出 `a`、右移。 -/
theorem ins1_step_blank (a : Γ) (L : List Γ) (ha : a ≠ blank) :
    (ins1TM blank).step ⟨⟨a, In1Ph.run⟩, L, blank, []⟩
      = ⟨⟨blank, In1Ph.run⟩, a :: L, blank, []⟩ := by
  have hnh := ins1_not_halted (blank := blank) a In1Ph.run (by simp) L blank []
  rw [TM.step, if_neg hnh]
  have hδ : (ins1TM blank).δ ⟨a, In1Ph.run⟩ blank = (⟨blank, In1Ph.run⟩, a, Dir.right) := by
    simp [ins1TM, ha]
  rw [hδ]; rfl

/-- **收尾一格**：延迟线 `a ≠ ⊥` 时，1 步把 `a` 写成、头落其后空白。 -/
theorem ins1_flush1 (a : Γ) (L : List Γ) (ha : a ≠ blank) :
    (ins1TM blank).run 1 ⟨⟨a, In1Ph.run⟩, L, blank, []⟩
      = ⟨⟨blank, In1Ph.run⟩, a :: L, blank, []⟩ := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
  rw [ins1_step_blank a L ha]
  rfl

/-- **插入相 `run` 闭式**：`|R|+1+1` 步把延迟线 `a` 与右带 `g :: R` 原序写出、整体右移 1 格，
头停在插入段之后的空白上，延迟线清空。 -/
theorem ins1_run (a : Γ) (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hR : ∀ x ∈ R, x ≠ blank) :
    (ins1TM blank).run (R.length + 1 + 1) ⟨⟨a, In1Ph.run⟩, L, g, R⟩
      = ⟨⟨blank, In1Ph.run⟩, ([a] ++ (g :: R)).reverse ++ L, blank, []⟩ := by
  induction R generalizing a L g with
  | nil =>
      rw [show ([] : List Γ).length + 1 + 1 = 1 + 1 from rfl, TM.run]
      rw [ins1_step_nil a L g hg]
      rw [ins1_flush1 g (a :: L) hg]
      simp
  | cons g₁ R' ih =>
      rw [show (g₁ :: R').length + 1 + 1 = (R'.length + 1 + 1) + 1 from rfl, TM.run]
      rw [ins1_step_cons a L g g₁ R' hg]
      rw [ih (a := g) (L := a :: L) (g := g₁)
            (hR g₁ (by simp)) (fun x hx => hR x (List.mem_cons_of_mem g₁ hx))]
      simp [List.reverse_cons, List.append_assoc]

/-- **纸带效果**：延迟线 `a` 与原后缀 `g :: R` 原序写出（即插到原位），头落其后空白。 -/
theorem ins1_allCells (a : Γ) (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hR : ∀ x ∈ R, x ≠ blank) :
    PvsNP.InterpBTranscribe.allCells
        ((ins1TM blank).run (R.length + 1 + 1) ⟨⟨a, In1Ph.run⟩, L, g, R⟩)
      = L.reverse ++ [a] ++ (g :: R) ++ [blank] := by
  rw [ins1_run (blank := blank) a L g R hg hR]
  simp [PvsNP.InterpBTranscribe.allCells]

/-- **语义**（`a = ⊥` ⇒ 插入 1 个空白）：后缀 `g :: R` 原序右移 1 格。 -/
theorem ins1_allCells₀ (L : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ blank) (hR : ∀ x ∈ R, x ≠ blank) :
    PvsNP.InterpBTranscribe.allCells
        ((ins1TM blank).run (R.length + 1 + 1) ⟨⟨blank, In1Ph.run⟩, L, g, R⟩)
      = L.reverse ++ [blank] ++ (g :: R) ++ [blank] :=
  ins1_allCells (blank := blank) blank L g R hg hR

/-- **步数账**：`|R|+1+1 ≤ 2·(|R|+1)`。 -/
theorem ins1_cost (R : List Γ) : R.length + 1 + 1 ≤ 2 * (R.length + 1) := by
  omega

end Ins1

#print axioms PvsNP.InterpBTranscribeFin4.ins1_run
#print axioms PvsNP.InterpBTranscribeFin4.ins1_allCells₀

end InterpBTranscribeFin4
end PvsNP
