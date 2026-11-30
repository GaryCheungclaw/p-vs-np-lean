import PvsNP.InterpBTranscribeFin4Step
import PvsNP.InterpBTranscribeFin4Landmark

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

/-! ## §2 合成机 `landStepTM`：扫描/判空 + `exStepTM` 单符号整步

状态 = `⟨ph, es⟩`：`ph` 是地标机的相位（`sc → ad → ck → es / ht`），`es` 是 `exStepTM` 的子状态。
`ck` 判空：空白 ⇒ `ht`（停机）；否则**一步**把 `es` 重置到 `exStepTM` 的起始子状态并进 `es` 相位。
`es` 相位**无条件**把一步委托给 `exStepTM`（`exStepTM` 停机时其 `δ` 是恒等，故委托永远一致）。
这样「判空后交棒，走完整条 `exStep_run`」就是一次 `run` 的直接拼接。 -/

inductive LxPh
  | sc | ad | ck | es | ht
  deriving DecidableEq, Repr

/-- 合成机状态：地标相位 + `exStepTM` 子状态。 -/
structure LxSt (Γ : Type) where
  ph : LxPh
  es : ESSt Γ
  deriving DecidableEq

section LandStep

variable {Γ : Type} [DecidableEq Γ] {mark pad : Γ} {blk : Γ → BlockSim.Blk4}
  {ι : Option Bool → Γ}

/-- `exStepTM` 的起始子状态（`a0 = ⊥`）。 -/
def lxStart (pad : Γ) : ESSt Γ := ⟨⟨pad, EPh.rd⟩, ⟨pad, pad, pad, ShPh.run⟩, StPh.ex⟩

/-- **合成机**：`sc/ad/ck` 与 `landTM` 同相；`es` 无条件委托 `exStepTM`；`ht` 停机。 -/
def landStepTM (mark pad : Γ) (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ) :
    TM (LxSt Γ) Γ where
  start := ⟨LxPh.sc, lxStart pad⟩
  accept := ⟨LxPh.ht, lxStart pad⟩
  reject := ⟨LxPh.ht, lxStart pad⟩
  blank := pad
  inp := fun _ => pad
  δ := fun st g =>
    match st.ph with
    | LxPh.sc => if g = mark then (⟨LxPh.ad, st.es⟩, g, Dir.stay)
                 else (⟨LxPh.sc, st.es⟩, g, Dir.left)
    | LxPh.ad => (⟨LxPh.ck, st.es⟩, g, Dir.right)
    | LxPh.ck => if g = pad then (⟨LxPh.ht, st.es⟩, g, Dir.stay)
                 else (⟨LxPh.es, lxStart pad⟩, g, Dir.stay)
    | LxPh.es =>
        let ⟨es', a', d⟩ := (exStepTM blk ι pad).δ st.es g
        (⟨LxPh.es, es'⟩, a', d)
    | LxPh.ht => (st, g, Dir.stay)

/-- 非 `ht` 相位不停机。 -/
theorem lx_not_halted (ph : LxPh) (hph : ph ≠ LxPh.ht) (es : ESSt Γ)
    (L : List Γ) (g : Γ) (R : List Γ) :
    ¬ (landStepTM mark pad blk ι).halted ⟨⟨ph, es⟩, L, g, R⟩ := by
  rintro (h | h) <;> (have := congrArg LxSt.ph h; simp [landStepTM] at this; exact hph this)

/-- `exStepTM` 停在停机态 ⇒ 其子状态相位是 `done`。 -/
theorem exStep_halt_ph {es : ESSt Γ} {L : List Γ} {g : Γ} {R : List Γ}
    (h : (exStepTM blk ι pad).halted ⟨es, L, g, R⟩) : es.ph = StPh.done := by
  rcases h with h | h
  · have h' := congrArg ESSt.ph h; simpa [exStepTM] using h'
  · have h' := congrArg ESSt.ph h; simpa [exStepTM] using h'

/-- `TM.move` 只改头位置、状态原样带出；两台机 `blank` 相同时纸带部分完全一致。 -/
theorem move_lx (es : ESSt Γ) (L : List Γ) (a : Γ) (R : List Γ) (d : Dir) :
    TM.move (M := landStepTM mark pad blk ι) ⟨LxPh.es, es⟩ L a R d
      = ⟨⟨LxPh.es, (TM.move (M := exStepTM blk ι pad) es L a R d).state⟩,
          (TM.move (M := exStepTM blk ι pad) es L a R d).left,
          (TM.move (M := exStepTM blk ι pad) es L a R d).head,
          (TM.move (M := exStepTM blk ι pad) es L a R d).right⟩ := by
  cases d <;> cases L <;> cases R <;> rfl

/-- **委托模拟（单步、无条件）**：`es` 相位一步 = `exStepTM` 一步的状态上抬。
`exStepTM` 停机时其 `δ` 是恒等，故无需任何前提。 -/
theorem lx_step_es (es : ESSt Γ) (L : List Γ) (g : Γ) (R : List Γ) :
    (landStepTM mark pad blk ι).step ⟨⟨LxPh.es, es⟩, L, g, R⟩
      = ⟨⟨LxPh.es, ((exStepTM blk ι pad).step ⟨es, L, g, R⟩).state⟩,
          ((exStepTM blk ι pad).step ⟨es, L, g, R⟩).left,
          ((exStepTM blk ι pad).step ⟨es, L, g, R⟩).head,
          ((exStepTM blk ι pad).step ⟨es, L, g, R⟩).right⟩ := by
  by_cases h : (exStepTM blk ι pad).halted ⟨es, L, g, R⟩
  · have hph := exStep_halt_ph (blk := blk) (ι := ι) (pad := pad) h
    have hL : (landStepTM mark pad blk ι).step ⟨⟨LxPh.es, es⟩, L, g, R⟩
        = ⟨⟨LxPh.es, es⟩, L, g, R⟩ := by
      rw [TM.step, if_neg (lx_not_halted (blk := blk) (ι := ι) LxPh.es (by simp) es L g R)]
      have hδ : (landStepTM mark pad blk ι).δ ⟨LxPh.es, es⟩ g
          = (⟨LxPh.es, es⟩, g, Dir.stay) := by
        simp [landStepTM, exStepTM, hph]
      rw [hδ]
      rfl
    rw [hL, TM.step, if_pos h]
  · rw [TM.step, if_neg (lx_not_halted (blk := blk) (ι := ι) LxPh.es (by simp) es L g R)]
    rw [TM.step, if_neg h]
    cases hd : (exStepTM blk ι pad).δ es g with
    | mk es' ad =>
      cases ad with
      | mk a' d =>
        have hδ : (landStepTM mark pad blk ι).δ ⟨LxPh.es, es⟩ g
            = (⟨LxPh.es, es'⟩, a', d) := by
          simp [landStepTM, hd]
        rw [hδ]
        dsimp only []
        exact move_lx es' L a' R d

/-- **委托模拟（`n` 步、无条件）**：`es` 相位的整条 `run` = `exStepTM` 整条 `run` 的状态上抬。 -/
theorem lx_sim (n : ℕ) (es : ESSt Γ) (L : List Γ) (g : Γ) (R : List Γ) :
    (landStepTM mark pad blk ι).run n ⟨⟨LxPh.es, es⟩, L, g, R⟩
      = ⟨⟨LxPh.es, ((exStepTM blk ι pad).run n ⟨es, L, g, R⟩).state⟩,
          ((exStepTM blk ι pad).run n ⟨es, L, g, R⟩).left,
          ((exStepTM blk ι pad).run n ⟨es, L, g, R⟩).head,
          ((exStepTM blk ι pad).run n ⟨es, L, g, R⟩).right⟩ := by
  induction n generalizing es L g R with
  | zero => rfl
  | succ n ih =>
      have hstep : (landStepTM mark pad blk ι).run (n + 1) ⟨⟨LxPh.es, es⟩, L, g, R⟩
          = (landStepTM mark pad blk ι).run n
              ((landStepTM mark pad blk ι).step ⟨⟨LxPh.es, es⟩, L, g, R⟩) := rfl
      rw [hstep, lx_step_es (blk := blk) (ι := ι) es L g R]
      rw [ih]
      rfl

/-- 判空：遇非空白 ⇒ 一步进 `es` 相位、`exStepTM` 子状态重置到起点。 -/
theorem lx_step_ck_go (es : ESSt Γ) (L : List Γ) (g : Γ) (R : List Γ) (hg : g ≠ pad) :
    (landStepTM mark pad blk ι).step ⟨⟨LxPh.ck, es⟩, L, g, R⟩
      = ⟨⟨LxPh.es, lxStart pad⟩, L, g, R⟩ := by
  rw [TM.step, if_neg (lx_not_halted (blk := blk) (ι := ι) LxPh.ck (by simp) es L g R)]
  have hδ : (landStepTM mark pad blk ι).δ ⟨LxPh.ck, es⟩ g
      = (⟨LxPh.es, lxStart pad⟩, g, Dir.stay) := by
    simp [landStepTM, hg]
  rw [hδ]
  rfl

/-- **单符号整步**：判空（1 步）+ `exStep_run`（`4+1+(|R|+1+3)` 步），
纸带效果 = `exStep_run` 的上抬：写出 `(blk c)` 的 4 格、后缀 `g :: R` 右移 3 格，头落其后空白。 -/
theorem land_step_run (es : ESSt Γ) (L : List Γ) (c b1 b2 b3 g : Γ) (R : List Γ)
    (hc : c ≠ pad) (hg : g ≠ pad) (hR : ∀ x ∈ R, x ≠ pad) :
    (landStepTM mark pad blk ι).run (1 + (4 + 1 + (R.length + 1 + 3)))
        ⟨⟨LxPh.ck, es⟩, L, c, b1 :: b2 :: b3 :: (g :: R)⟩
      = ⟨⟨LxPh.es, ⟨⟨c, EPh.done⟩, ⟨pad, pad, pad, ShPh.run⟩, StPh.ins⟩⟩,
          ([pad, pad, pad] ++ (g :: R)).reverse ++
            (ι (blk c).c3 :: ι (blk c).c2 :: ι (blk c).c1 :: ι (blk c).c0 :: L),
          pad, []⟩ := by
  rw [TM.run_add (M := landStepTM mark pad blk ι) 1 (4 + 1 + (R.length + 1 + 3))]
  rw [show (landStepTM mark pad blk ι).run 1 ⟨⟨LxPh.ck, es⟩, L, c, b1 :: b2 :: b3 :: (g :: R)⟩
        = (landStepTM mark pad blk ι).step ⟨⟨LxPh.ck, es⟩, L, c, b1 :: b2 :: b3 :: (g :: R)⟩
        from rfl]
  rw [lx_step_ck_go (blk := blk) (ι := ι) es L c (b1 :: b2 :: b3 :: (g :: R)) hc]
  rw [lx_sim (blk := blk) (ι := ι) (4 + 1 + (R.length + 1 + 3)) (lxStart pad) L c
        (b1 :: b2 :: b3 :: (g :: R))]
  rw [show lxStart pad
        = (⟨⟨pad, EPh.rd⟩, ⟨pad, pad, pad, ShPh.run⟩, StPh.ex⟩ : ESSt Γ) from rfl]
  rw [exStep_run (blk := blk) (ι := ι) (blank := pad) pad L c b1 b2 b3 g R hg hR]

end LandStep

/-! ## §3 步数总账：每符号 `2s+8` 沿后缀长度 `L, L-1, …, 1` 求和

每符号一整轮的步数 `≤ 2s+8`（`s` = 该轮未展开尾长度）。`s` 从 `L` 递减到 `1`，
故总步数 `≤ Σ_{i<L} (2(L-i)+8) = Σ_{s=1..L}(2s+8)`。本段把该和压到 `L(2L+8)`，
再交 L229 的 `land_total_cost` 闭到 `transcribeCost L`。 -/

/-- 每符号 `2s+8` 沿 `s = L, L-1, …, 1` 求和 ≤ `L(2L+8)`（每项都 ≤ `2L+8`）。 -/
theorem land_suffix_sum_le (L : ℕ) :
    Finset.sum (Finset.range L) (fun i => 2 * (L - i) + 8) ≤ L * (2 * L + 8) := by
  calc Finset.sum (Finset.range L) (fun i => 2 * (L - i) + 8)
      ≤ Finset.sum (Finset.range L) (fun _ => 2 * L + 8) := by
        refine Finset.sum_le_sum ?_
        intro i _
        omega
    _ = L * (2 * L + 8) := by simp

/-- **二次总账（逐轮版）**：`Σ_{s≤L}(2s+8) ≤ transcribeCost L`，与 L229 的 `land_total_cost` 一致。 -/
theorem land_multi_cost (L : ℕ) :
    Finset.sum (Finset.range L) (fun i => 2 * (L - i) + 8) ≤
      PvsNP.InterpBTranscribe.transcribeCost L :=
  le_trans (land_suffix_sum_le L) (land_total_cost L)

#print axioms PvsNP.InterpBTranscribeFin4.ins1_run
#print axioms PvsNP.InterpBTranscribeFin4.ins1_allCells₀
#print axioms PvsNP.InterpBTranscribeFin4.ins1_cost
#print axioms PvsNP.InterpBTranscribeFin4.lx_step_es
#print axioms PvsNP.InterpBTranscribeFin4.lx_sim
#print axioms PvsNP.InterpBTranscribeFin4.land_step_run
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_cost

end InterpBTranscribeFin4
end PvsNP
