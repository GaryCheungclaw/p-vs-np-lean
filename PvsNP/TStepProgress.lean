/-
# L7cz · T 步进度口径：d=0 / d=2 的进度量在哪（答案：带面上没有）

1. **三条腿的入口带面是同一条**：三个入口构造子（`entryV2 / entryE / entryL`）都是
   `⟨·, [], some start, R0 v s'⟩`，`tapeΓ` 逐字同形 `start · hd · …`（`entryTape_*_form`）。
2. **d=0 / d=2 的出口带面 = 入口带面**（`exitTape_zero_eq_entry` / `exitTape_two_eq_entry`）：
   49 步、75 步跑完，带面**一字不改**，hd 仍在 `start` 右边第一格。⇒ 这两条腿在带面上
   没有进度量，s' 也不变（`step2Real_entry_s'`）。它们是「一步到底」的腿。
3. **d=1 是唯一带面真动的腿**：hd 索引 1 → 3（`hdIdx_one_progress`，Δ=+2），与
   `exitHeadPos_one = 2` 互校。`exitHeadPos` 在 d=0/d=2 恒 0 **不是坐标坏，是真没动**。
4. **迭代层**：d=0/d=2 的 `recover` 一轮后原封不动（`step2Real_recover_zero/two`），故
   `TStepReal n` 停在第一轮；n 轮后带面 hd 索引恒 1（`TStepReal_*_hdIdx_stuck`）。
5. **成因**：入口按 `(v,s')` 闭式重建，出口带面从不喂回入口 ⇒ 带面反馈被切断。
   要真进度，必须加一条带面通道或独立计数器；本模型内这两条腿无进度可言。
-/
import PvsNP.TStepReal

namespace PvsNP

open PvsNP.TapeV3 (V3Sym encodeV3 encodeV3_length cells cell)
open PvsNP.StepV2DecideEmbed (embCfg)
open PvsNP.StepV2DecideShift (entryE)
open PvsNP.StepV2DecideLeft (entryL)
open PvsNP.StepV2Compose (entryV2)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 600000

/-! ## 1. 可测进度量：带面里 `hd` 标记的相对索引（不是 headPos） -/

/-- 带面上第一个 `hd` 标记之前的格数（带面相对坐标，纯带面内容，不碰视图字段）。 -/
def hdIdx : List G → ℕ
  | [] => 0
  | x :: xs => if x = some V3Sym.hd then 0 else 1 + hdIdx xs

theorem start_ne_hd : V3Sym.start ≠ V3Sym.hd := by intro h; cases h

theorem sep_ne_hd : V3Sym.sep ≠ V3Sym.hd := by intro h; cases h

theorem b_ne_hd (v : ℕ) : V3Sym.b v ≠ V3Sym.hd := by intro h; cases h

theorem hdIdx_hd_cons (xs : List G) : hdIdx (some V3Sym.hd :: xs) = 0 := by
  simp [hdIdx]

theorem hdIdx_start_cons (xs : List G) :
    hdIdx (some V3Sym.start :: xs) = 1 + hdIdx xs := by
  simp [hdIdx, start_ne_hd]

theorem hdIdx_b_cons (v : ℕ) (xs : List G) :
    hdIdx (some (V3Sym.b v) :: xs) = 1 + hdIdx xs := by
  simp [hdIdx, b_ne_hd]

theorem hdIdx_sep_cons (xs : List G) :
    hdIdx (some V3Sym.sep :: xs) = 1 + hdIdx xs := by
  simp [hdIdx, sep_ne_hd]

theorem hdIdx_start_hd (xs : List G) :
    hdIdx (some V3Sym.start :: some V3Sym.hd :: xs) = 1 := by
  simp [hdIdx, start_ne_hd]

/-! ## 2. 入口带面：三条腿都是 `⟨·, [], some start, R0⟩`（逐字同形） -/

/-- 三条腿的共同入口带面（取自真实入口构型的 `tapeΓ`，不是新编的）。 -/
def entryTape (d : Fin 3) (v s' : ℕ) : List G :=
  if d.val = 0 then ShiftRightV3TM.tapeΓ (embCfg v s' (entryV2 v s'))
  else if d.val = 1 then ShiftRightV3TM.tapeΓ (entryE v s')
  else ShiftLeftV3TM.tapeΓ (entryL v s')

theorem entryTape_zero_form (v s' : ℕ) :
    entryTape 0 v s' = some V3Sym.start :: PvsNP.StepFinal.R0 v s' := rfl

theorem entryTape_one_form (v s' : ℕ) :
    entryTape 1 v s' = some V3Sym.start :: PvsNP.StepFinal.R0 v s' := rfl

theorem entryTape_two_form (v s' : ℕ) :
    entryTape 2 v s' = some V3Sym.start :: PvsNP.StepFinal.R0 v s' := rfl

/-- 三条腿的入口带面**逐字相同**（只看 `d.val` 分派，三个入口构造子同形）。 -/
theorem entryTape_same (v s' : ℕ) :
    entryTape 0 v s' = entryTape 1 v s' ∧ entryTape 1 v s' = entryTape 2 v s' :=
  ⟨by rw [entryTape_zero_form, entryTape_one_form],
   by rw [entryTape_one_form, entryTape_two_form]⟩

/-- `R0` 是 `encodeV3 1 ⟨[],v,[],s'⟩` 的尾：头正是 `hd`（编码桩，与 `v,s'` 无关）。 -/
theorem hdIdx_entry_zero (v s' : ℕ) : hdIdx (entryTape 0 v s') = 1 := by
  rw [entryTape_zero_form, PvsNP.StepFinal.R0]
  simp [hdIdx, start_ne_hd, TapeV3.cells]

theorem hdIdx_entry_one (v s' : ℕ) : hdIdx (entryTape 1 v s') = 1 := by
  rw [entryTape_one_form, PvsNP.StepFinal.R0]
  simp [hdIdx, start_ne_hd, TapeV3.cells]

theorem hdIdx_entry_two (v s' : ℕ) : hdIdx (entryTape 2 v s') = 1 := by
  rw [entryTape_two_form, PvsNP.StepFinal.R0]
  simp [hdIdx, start_ne_hd, TapeV3.cells]

/-- 入口带面 hd 索引 = 1（三腿统一）。 -/
theorem hdIdx_entry (d : Fin 3) (v s' : ℕ) : hdIdx (entryTape d v s') = 1 := by
  unfold entryTape
  split
  · exact hdIdx_entry_zero v s'
  · split
    · exact hdIdx_entry_one v s'
    · exact hdIdx_entry_two v s'

/-! ## 3. 出口带面的 hd 索引（三条腿并列） -/

theorem hdIdx_exit_zero (v s' : ℕ) : hdIdx (exitTape 0 v s') = 1 := by
  rw [exitTape_zero_form]
  exact hdIdx_start_hd _

theorem hdIdx_exit_two (v s' : ℕ) : hdIdx (exitTape 2 v s') = 1 := by
  rw [exitTape_two_form]
  exact hdIdx_start_hd _

/-- d=1：`start · b v · sep · hd · E`，hd 索引 3（比入口多 2）。 -/
theorem hdIdx_exit_one (v s' : ℕ) : hdIdx (exitTape 1 v s') = 3 := by
  rw [exitTape_one_form]
  show hdIdx (some V3Sym.start :: some (V3Sym.b v) :: some V3Sym.sep ::
    (some V3Sym.hd :: PvsNP.StepV2Shift.exitTail s')) = 3
  simp [hdIdx, start_ne_hd, b_ne_hd, sep_ne_hd]

/-! ## 4. 三条腿的进度判定（核心） -/

/-- **d=0：带面 hd 索引 1 → 1，零位移**（不是「测不到」，是真没动）。 -/
theorem hdIdx_zero_no_progress (v s' : ℕ) :
    hdIdx (exitTape 0 v s') = hdIdx (entryTape 0 v s') := by
  rw [hdIdx_exit_zero, hdIdx_entry_zero]

/-- **d=2：带面 hd 索引 1 → 1，零位移**。 -/
theorem hdIdx_two_no_progress (v s' : ℕ) :
    hdIdx (exitTape 2 v s') = hdIdx (entryTape 2 v s') := by
  rw [hdIdx_exit_two, hdIdx_entry_two]

/-- **d=1：hd 索引 1 → 3，真位移 +2**（与 `exitHeadPos_one = 2` 互校）。 -/
theorem hdIdx_one_progress (v s' : ℕ) :
    hdIdx (exitTape 1 v s') = hdIdx (entryTape 1 v s') + 2 := by
  rw [hdIdx_exit_one, hdIdx_entry_one]

/-! ## 5. 加强：d=0 / d=2 出口带面 = 入口带面（逐字，不只是 hd 索引） -/

/-- **d=0 的 49 步跑完带面一字不改**（真·不动点）。 -/
theorem exitTape_zero_eq_entry (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    exitTape 0 v s' = entryTape 0 v s' := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-- **d=2 的 75 步跑完带面一字不改**（同一不动点）。 -/
theorem exitTape_two_eq_entry (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    exitTape 2 v s' = entryTape 2 v s' := by
  have hv' : v = 0 ∨ v = 1 := by omega
  have hs' : s' = 0 ∨ s' = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hs' with rfl | rfl <;> decide

/-- d=1 的出口带面**不等于**入口带面（唯一真动的腿）。 -/
theorem exitTape_one_ne_entry (v s' : ℕ) :
    exitTape 1 v s' ≠ entryTape 1 v s' := by
  intro h
  have h1 : hdIdx (exitTape 1 v s') = 3 := hdIdx_exit_one v s'
  have h2 : hdIdx (entryTape 1 v s') = 1 := hdIdx_entry_one v s'
  rw [h] at h1
  omega

/-! ## 6. 候选量体检：带面长度对所有三条腿都恒 8 —— 长度不是进度 -/

theorem R0_length (v s' : ℕ) : (PvsNP.StepFinal.R0 v s').length = 7 := by
  rw [PvsNP.StepFinal.R0, List.length_map, List.length_tail, encodeV3_length]
  rfl

theorem entryTape_zero_length (v s' : ℕ) : (entryTape 0 v s').length = 8 := by
  rw [entryTape_zero_form]
  simp [R0_length]

theorem entryTape_one_length (v s' : ℕ) : (entryTape 1 v s').length = 8 := by
  rw [entryTape_one_form]
  simp [R0_length]

theorem entryTape_two_length (v s' : ℕ) : (entryTape 2 v s').length = 8 := by
  rw [entryTape_two_form]
  simp [R0_length]

theorem entryTape_length (d : Fin 3) (v s' : ℕ) : (entryTape d v s').length = 8 := by
  unfold entryTape
  split
  · exact entryTape_zero_length v s'
  · split
    · exact entryTape_one_length v s'
    · exact entryTape_two_length v s'

theorem exitTape_zero_length (v s' : ℕ) : (exitTape 0 v s').length = 8 := by
  rw [exitTape_zero_form]
  simp [PvsNP.StepV2Shift.exitTail, ShiftRightV3TM.emb]

theorem exitTape_one_length (v s' : ℕ) : (exitTape 1 v s').length = 8 := by
  rw [exitTape_one_form]
  simp [PvsNP.StepV2Shift.exitTail, ShiftRightV3TM.emb]

theorem exitTape_two_length (v s' : ℕ) : (exitTape 2 v s').length = 8 := by
  rw [exitTape_two_form]
  simp [PvsNP.StepV2ShiftL.exitTailL, ShiftLeftV3TM.emb]

/-- **长度是废坐标**：三条腿入口/出口都是 8 格，长度差恒 0。 -/
theorem length_no_discriminate (d : Fin 3) (v s' : ℕ) :
    (entryTape d v s').length = (exitTape d v s').length := by
  rw [entryTape_length]
  unfold exitTape
  split
  · exact (exitTape_zero_length v s').symm
  · split
    · exact (exitTape_one_length v s').symm
    · exact (exitTape_two_length v s').symm

/-! ## 7. d=2 的中间态确实动过（但出口复原）——诚实标注 -/

/-- 左向腿的**中间**构型（翻带腿入口）：hd 在索引 3。整腿内 1 → 3 → 1，出口复原。 -/
theorem hdIdx_flipHomeL (v s' : ℕ) :
    hdIdx (ShiftLeftV3TM.tapeΓ (PvsNP.StepV2ShiftL.shiftHomeL v s')) = 3 := by
  rw [PvsNP.StepV2ShiftL.shiftHomeL_tape]
  show hdIdx (some V3Sym.start :: (ShiftLeftV3TM.emb [V3Sym.b v, V3Sym.sep] ++
    some V3Sym.hd :: PvsNP.StepV2ShiftL.exitTailL s')) = 3
  simp [hdIdx, start_ne_hd, b_ne_hd, sep_ne_hd, ShiftLeftV3TM.emb]

/-! ## 8. 迭代层：d=0 / d=2 一轮后 `recover` 原封不动 ⇒ n 轮停在第一轮 -/

theorem step2Real_recover_zero (w : ExitViewFull) {V S : ℕ}
    (h : recover w = ⟨0, V, S⟩) : recover (step2Real w) = ⟨0, V, S⟩ := by
  have hd : w.dir = 0 := congrArg EntryPoint.dir h
  have hv : w.entryShape.v = V := congrArg EntryPoint.v h
  have hs : w.entryShape.s' = S := congrArg EntryPoint.s' h
  show (⟨w.dir, w.entryShape.v + exitHeadPos w.dir w.entryShape.v w.entryShape.s',
      w.entryShape.s'⟩ : EntryPoint) = ⟨0, V, S⟩
  rw [hd, hv, hs, exitHeadPos_zero]
  simp

theorem step2Real_recover_two (w : ExitViewFull) {V S : ℕ}
    (h : recover w = ⟨2, V, S⟩) : recover (step2Real w) = ⟨2, V, S⟩ := by
  have hd : w.dir = 2 := congrArg EntryPoint.dir h
  have hv : w.entryShape.v = V := congrArg EntryPoint.v h
  have hs : w.entryShape.s' = S := congrArg EntryPoint.s' h
  show (⟨w.dir, w.entryShape.v + exitHeadPos w.dir w.entryShape.v w.entryShape.s',
      w.entryShape.s'⟩ : EntryPoint) = ⟨2, V, S⟩
  rw [hd, hv, hs, exitHeadPos_two]
  simp

theorem TStepReal_recover_zero (n : ℕ) (w : ExitViewFull) {V S : ℕ}
    (h : recover w = ⟨0, V, S⟩) : recover (TStepReal n w) = ⟨0, V, S⟩ := by
  induction n generalizing V S w with
  | zero => simpa [TStepReal] using h
  | succ n ih =>
    show recover (TStepReal n (step2Real w)) = ⟨0, V, S⟩
    exact ih (step2Real w) (step2Real_recover_zero w h)

theorem TStepReal_recover_two (n : ℕ) (w : ExitViewFull) {V S : ℕ}
    (h : recover w = ⟨2, V, S⟩) : recover (TStepReal n w) = ⟨2, V, S⟩ := by
  induction n generalizing V S w with
  | zero => simpa [TStepReal] using h
  | succ n ih =>
    show recover (TStepReal n (step2Real w)) = ⟨2, V, S⟩
    exact ih (step2Real w) (step2Real_recover_two w h)

/-- `s'` 在任意一条腿的一轮里都不动（进度不可能记在 `s'` 上）。 -/
theorem step2Real_recover_s' (w : ExitViewFull) :
    (recover (step2Real w)).s' = (recover w).s' := rfl

theorem TStepReal_recover_s' (n : ℕ) (w : ExitViewFull) :
    (recover (TStepReal n w)).s' = (recover w).s' := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    show (recover (TStepReal n (step2Real w))).s' = (recover w).s'
    rw [ih, step2Real_recover_s']

/-! ## 9. `TStepReal` 等价于「反复作用 `step2Real`」（便于在像上归纳） -/

theorem TStepReal_succ' (n : ℕ) (w : ExitViewFull) :
    TStepReal (n + 1) w = step2Real (TStepReal n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    show TStepReal (n + 1) (step2Real w) = step2Real (TStepReal (n + 1) w)
    rw [ih (w := step2Real w)]
    rfl

/-- n ≥ 1 轮后 d=0 的视图恒为出口视图（第一轮就到位，之后不再变）。 -/
theorem TStepReal_zero_view_stuck (n : ℕ) (v s' : ℕ) :
    (TStepReal (n + 1) (viewFull 0 v s')).view = exitViewReal 0 v s' := by
  rw [TStepReal_succ']
  have hr : recover (TStepReal n (viewFull 0 v s')) = ⟨0, v, s'⟩ :=
    TStepReal_recover_zero n _ rfl
  show (step2Real (TStepReal n (viewFull 0 v s'))).view = exitViewReal 0 v s'
  rw [step2Real_view, hr]

theorem TStepReal_two_view_stuck (n : ℕ) (v s' : ℕ) :
    (TStepReal (n + 1) (viewFull 2 v s')).view = exitViewReal 2 v s' := by
  rw [TStepReal_succ']
  have hr : recover (TStepReal n (viewFull 2 v s')) = ⟨2, v, s'⟩ :=
    TStepReal_recover_two n _ rfl
  show (step2Real (TStepReal n (viewFull 2 v s'))).view = exitViewReal 2 v s'
  rw [step2Real_view, hr]

/-- **核心结论**：d=0 无论跑多少轮，带面 hd 索引恒 1（零进度）。 -/
theorem TStepReal_zero_hdIdx_stuck (n : ℕ) (v s' : ℕ) :
    hdIdx (TStepReal (n + 1) (viewFull 0 v s')).view.tape = 1 := by
  rw [TStepReal_zero_view_stuck, exitViewReal_tape]
  exact hdIdx_exit_zero v s'

/-- **核心结论**：d=2 无论跑多少轮，带面 hd 索引恒 1（零进度）。 -/
theorem TStepReal_two_hdIdx_stuck (n : ℕ) (v s' : ℕ) :
    hdIdx (TStepReal (n + 1) (viewFull 2 v s')).view.tape = 1 := by
  rw [TStepReal_two_view_stuck, exitViewReal_tape]
  exact hdIdx_exit_two v s'

/-! ## 10. `decide` 小测 -/

example : hdIdx [some V3Sym.start, some V3Sym.hd] = 1 := by decide

example : hdIdx (exitTape 0 0 0) = 1 := by decide

example : hdIdx (exitTape 1 1 1) = 3 := by decide

example : exitTape 0 1 1 = entryTape 0 1 1 := by decide

example : (exitTape 1 1 1).length = 8 := by decide

/-! ## 11. 公理表 -/

#print axioms hdIdx_entry
#print axioms hdIdx_zero_no_progress
#print axioms hdIdx_two_no_progress
#print axioms hdIdx_one_progress
#print axioms exitTape_zero_eq_entry
#print axioms exitTape_two_eq_entry
#print axioms exitTape_one_ne_entry
#print axioms length_no_discriminate
#print axioms step2Real_recover_zero
#print axioms step2Real_recover_two
#print axioms TStepReal_recover_zero
#print axioms TStepReal_recover_two
#print axioms TStepReal_recover_s'
#print axioms TStepReal_zero_view_stuck
#print axioms TStepReal_two_view_stuck
#print axioms TStepReal_zero_hdIdx_stuck
#print axioms TStepReal_two_hdIdx_stuck

end PvsNP
