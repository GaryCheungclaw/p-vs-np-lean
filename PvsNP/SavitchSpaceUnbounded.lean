/-
  Savitch 空间无界（真机层）：把 L9e 的模型层反例焊到 `realTM11` 的真实 δ 表上。

  结论：`realTM11` 的 `back` 相**无条件右移**，右带空时一步把空间从 1 格涨到 2 格。
  所以「空间 ≤ spaceBudget n」不能无条件成立，必须带深度/时间纪律。
-/
import PvsNP.SavitchPushExit
import PvsNP.SavitchGapBridge2

namespace PvsNP

open TM
open SavitchStackTM SavitchRealTM SavitchPushExit SavitchGapBridge2 SavitchFinalLoop

abbrev AlphS := SavitchRealTM.Alph

/-- `back` 相的方向：**恒右移**（与进位、符号都无关）。 -/
theorem delta11_back_dir (c : SG) (x : AlphS) :
    (delta11 (st11 (.p10 .back) c) x).2.2 = Dir.right := by
  simp [delta11, phOf11_st, carryOf11_st, delta10, phOf10_st, lift3, liftQ]

/-- 真机上确有这么一步：右带空时，`back` 相一步把空间从 1 涨到 2。 -/
theorem realTM11_back_grows :
    (realTM11.step (⟨st11 (.p10 .back) .bl, [], blankA, []⟩ : Cfg (Fin 100) AlphS)).space = 2 ∧
    (⟨st11 (.p10 .back) .bl, [], blankA, []⟩ : Cfg (Fin 100) AlphS).space = 1 := by
  constructor
  · have hnh : ¬ realTM11.halted (⟨st11 (.p10 .back) .bl, [], blankA, []⟩ : Cfg (Fin 100) AlphS) :=
      not_halted11 (p := .p10 .back) (by decide) _ _ _ _
    unfold TM.step
    split
    · rename_i hhalted
      exact absurd hhalted hnh
    · dsimp only
      have hdir : (delta11 (st11 (.p10 .back) .bl) blankA).2.2 = Dir.right :=
        delta11_back_dir (.bl) blankA
      simp only [realTM11, hdir]
      rfl
  · rfl

/-- 真机上空间**确实会涨**：存在一步让空间严格增加（不是模型层的假设）。 -/
theorem realTM11_step_can_grow :
    ∃ c : Cfg (Fin 100) AlphS, c.space < (realTM11.step c).space := by
  refine ⟨⟨st11 (.p10 .back) .bl, [], blankA, []⟩, ?_⟩
  have h := realTM11_back_grows.1
  have h1 := realTM11_back_grows.2
  omega

/-- 推论：不存在与运行长度、起点无关的空间常数上界（back 相会一路右移）。 -/
theorem no_space_bound_independent_of_run :
    ¬ ∃ B : ℕ, ∀ c : Cfg (Fin 100) AlphS, (realTM11.step c).space ≤ B := by
  intro ⟨B, hB⟩
  have h := hB ⟨st11 (.p10 .back) SG.bl, List.replicate (B + 1) blankA, blankA, []⟩
  have : (realTM11.step ⟨st11 (.p10 .back) SG.bl, List.replicate (B + 1) blankA, blankA, []⟩).space
      = B + 3 := by
    have hnh : ¬ realTM11.halted
        (⟨st11 (.p10 .back) SG.bl, List.replicate (B + 1) blankA, blankA, []⟩ : Cfg (Fin 100) AlphS) :=
      not_halted11 (p := .p10 .back) (by decide) _ _ _ _
    unfold TM.step
    split
    · exact absurd ‹_› hnh
    · dsimp only
      have hdir : (delta11 (st11 (.p10 .back) .bl) blankA).2.2 = Dir.right :=
        delta11_back_dir (.bl) blankA
      simp [TM.move, Cfg.space, realTM11, hdir, List.length_replicate]
  rw [this] at h
  omega

end PvsNP
