import PvsNP.StepBridge
import PvsNP.StepOneStep

/-!
# E4 · `bridge_hlink` 的前置：两条带形等式

`NOTES_E2_BRIDGE.md` §3.1 定的口径：`STEP := oneStep.seq bridge`，`hs := oneStepSteps + 1 + brT`。
缺的两块砖

* **(A)** `oneStepOut … .right = brRin …`
* **(B)** `oneStepIn W m m k a k A L R6 .right = brRout …`

都是纯列表代数（没有 `sorry`、没有新公理）。
-/

namespace PvsNP
namespace BridgeHlink

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepBridge
open PvsNP.StepB (oneStep oneStepIn oneStepOut oneStepSteps oneStep_run_aux)
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2000

/-! ## 1. 列表小工具 -/

theorem replicate_shift_o (k : ℕ) (X : List ΓL) :
    List.replicate (k + 1) o ++ X = List.replicate k o ++ (o :: X) := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    have hstep : List.replicate (k + 2) o ++ X
        = o :: (List.replicate (k + 1) o ++ X) := rfl
    rw [hstep, ih]
    rfl

theorem encCellW_ne_nil (W v : ℕ) : encCellW W v ≠ [] := by
  simp [encCellW]

theorem encCellW_tail (W v : ℕ) :
    (encCellW W v).tail = List.replicate v o ++ (z :: List.replicate (W - (v + 2)) w) := by
  simp only [encCellW, List.replicate_succ, List.cons_append, List.tail_cons]

theorem encCellsW_head (W m : ℕ) (A : List (ℕ × Bool)) :
    encCellsW W ((m, false) :: A) = encCellW W m ++ encCellsW W A := by
  simp [encCellsW]

/-- 格区尾部接两格（带标记位的）：`… ++ (a,false) :: (k,true)`。 -/
theorem encCellsW_snoc_f (W a k : ℕ) (A : List (ℕ × Bool)) :
    encCellsW W (A ++ (a, false) :: (k, true) :: [])
      = encCellsW W A ++ (encCellW W a ++ (encHeadW W k ++ [])) := by
  induction A with
  | nil => simp [encCellsW]
  | cons p t ih =>
    obtain ⟨v, h⟩ := p
    simp only [List.cons_append, encCellsW, ih, List.append_assoc]

/-- 格区尾部接两格（`(a,true)` 头格 + `(k,false)` 普通格）。 -/
theorem encCellsW_snoc_t (W a k : ℕ) (A : List (ℕ × Bool)) :
    encCellsW W (A ++ (a, true) :: (k, false) :: [])
      = encCellsW W A ++ (encHeadW W a ++ (encCellW W k ++ [])) := by
  induction A with
  | nil => simp [encCellsW]
  | cons p t ih =>
    obtain ⟨v, h⟩ := p
    simp only [List.cons_append, encCellsW, ih, List.append_assoc]

/-! ## 2. 两条带形等式 -/

/-- **(B)** 下一趟 `oneStepIn` 的右文 = 桥出口右文。 -/
theorem oneStepIn_right_brRout (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (oneStepIn W m m k a k A L R6).right = brRout W m k a A R6 := by
  simp only [oneStepIn, brRout, encCfgW, encCellsW_head, encCellsW_snoc_t, encCellW_tail,
    List.tail_append_of_ne_nil (encCellW_ne_nil W m), List.nil_append, List.append_nil,
    List.cons_append, List.append_assoc]

/-- **(A)** `oneStepOut` 的右文 = 桥入口右文。 -/
theorem oneStepOut_right_brRin (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (oneStepOut W q m k a v A L R6).right = brRin W m k a A R6 := by
  simp only [oneStepOut, brRin, brY1, brR1, encCfgW, encCellsW_head, encCellsW_snoc_f,
    encHeadW, encCellW_tail, replicate_shift_o, List.tail_append_of_ne_nil (encCellW_ne_nil W m),
    List.nil_append, List.append_nil, List.cons_append, List.append_assoc]

/-! ## 3. `bridge_hlink`：`LoopSpec.step_run` 的形状 -/

/-- **`bridge_hlink`**：`oneStep ▸ bridge` 从第 `i` 趟入口走到第 `i+1` 趟入口
（`LoopSpec.step_run` 的逐字形状：`STEP := oneStep.seq bridge`、`hs := oneStepSteps + 1 + brT`）。 -/
theorem bridge_hlink (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) (y : ΓL)
    (Ys₃ : List ΓL) (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W)
    (hk : k + 2 ≤ W - 1) (hm : m + 2 ≤ W - 1)
    (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W)
    (hy : (encCellW W m).tail.reverse = y :: Ys₃) (hYs : ∀ c ∈ Ys₃, c ≠ s) (hyne : y ≠ s) :
    (oneStep.seq bridge).run (oneStepSteps W q m k a v A + 1 + brT W m k a A Ys₃)
        ⟨Sum.inl (oneStepIn W q m k a v A L R6).state, (oneStepIn W q m k a v A L R6).left,
          (oneStepIn W q m k a v A L R6).head, (oneStepIn W q m k a v A L R6).right⟩
      = ⟨(oneStep.seq bridge).accept, (oneStepIn W m m k a k A L R6).left,
          (oneStepIn W m m k a k A L R6).head, (oneStepIn W m m k a k A L R6).right⟩ := by
  have hstep := oneStep_run_aux W q m k a v A L R6 hq haW hv hk hm hA
  have hbr : bridge.run (brT W m k a A Ys₃)
      ⟨bridge.start, (oneStepOut W q m k a v A L R6).left, (oneStepOut W q m k a v A L R6).head,
        (oneStepOut W q m k a v A L R6).right⟩ = bridgeOut W m k a A L R6 := by
    rw [oneStepOut_right_brRin]
    exact bridge_run W m k a A L R6 y Ys₃ (fun p hp => (hA p hp).1) hy hYs hyne
  have hbrSafe : ∀ i < brT W m k a A Ys₃,
      (bridge.run i ⟨bridge.start, (oneStepOut W q m k a v A L R6).left,
        (oneStepOut W q m k a v A L R6).head,
        (oneStepOut W q m k a v A L R6).right⟩).state ≠ bridge.accept ∧
      (bridge.run i ⟨bridge.start, (oneStepOut W q m k a v A L R6).left,
        (oneStepOut W q m k a v A L R6).head,
        (oneStepOut W q m k a v A L R6).right⟩).state ≠ bridge.reject := by
    rw [oneStepOut_right_brRin]
    exact bridge_noHalt W m k a A L R6 y Ys₃ (fun p hp => (hA p hp).1) hy hYs hyne
  have hres := seq_round oneStep bridge rfl (oneStepIn W q m k a v A L R6)
    (oneStepSteps W q m k a v A) (oneStepOut W q m k a v A L R6) hstep.1 hstep.2 rfl
    (brT W m k a A Ys₃) (bridgeOut W m k a A L R6) hbr hbrSafe
  refine hres.1.trans ?_
  simp only [bridgeOut, bridge, oneStepIn]
  rw [← oneStepIn_right_brRout W m k a A L R6]
  rfl

end BridgeHlink
end PvsNP
