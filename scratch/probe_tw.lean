import PvsNP.ChainJoin
namespace PvsNP
namespace ProbeTw
open PvsNP Lookup Lookup.CfgCodec StepB
set_option autoImplicit false
set_option synthInstance.maxSize 2000
theorem g_o_ne_s : (o : ΓL) ≠ s := by decide
theorem g_o_ne_z : (o : ΓL) ≠ z := by decide
theorem g_w_ne_s : (w : ΓL) ≠ s := by decide
theorem g_w_ne_z : (w : ΓL) ≠ z := by decide
theorem g_x_ne_s : (x : ΓL) ≠ s := by decide
theorem g_x_ne_z : (x : ΓL) ≠ z := by decide

/-- `s` 之前的那一段。 -/
def preS : List ΓL → List ΓL
  | [] => []
  | c :: l => if c = s then [] else c :: preS l

theorem preS_append_ns {A : List ΓL} (hA : ∀ c ∈ A, c ≠ s) (B : List ΓL) :
    preS (A ++ s :: B) = A := by
  induction A with
  | nil => simp [preS]
  | cons c t ih =>
    have hc : c ≠ s := hA c (by simp)
    have ht : ∀ d ∈ t, d ≠ s := fun d hd => hA d (by simp [hd])
    have hcons : (c :: t) ++ s :: B = c :: (t ++ s :: B) := rfl
    rw [hcons, preS, if_neg hc, ih ht]

theorem encCellW_tail_form (W q : ℕ) :
    (encCellW W q).tail = List.replicate q o ++ (z :: List.replicate (W - (q + 2)) w) := by
  have h : encCellW W q = o :: (List.replicate q o ++ (z :: List.replicate (W - (q + 2)) w)) := by
    simp [encCellW, List.replicate_succ, List.cons_append, List.append_assoc]
  rw [h, List.tail_cons]

theorem encCellW_tail_no_s (W q : ℕ) : ∀ c ∈ (encCellW W q).tail, c ≠ s := by
  rw [encCellW_tail_form]
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact rep_o_ne_s c h
  rcases List.mem_cons.mp h with rfl | h
  · exact g_z_ne_s
  exact rep_w_ne_s c h

theorem encHeadW_no_s (W v : ℕ) : ∀ c ∈ encHeadW W v, c ≠ s := by
  intro c hc
  simp only [encHeadW, List.mem_append, List.mem_replicate] at hc
  rcases hc with ⟨-, rfl⟩ | h
  · exact g_o_ne_s
  rcases List.mem_cons.mp h with rfl | h
  · exact g_x_ne_s
  exact rep_w_ne_s c h

/-- 每格**至多**一个 `z`（普通格 1 个、头格 0 个）。 -/
theorem cntZ_encCellsW_le (W : ℕ) :
    ∀ (vs : List (ℕ × Bool)), (encCellsW W vs).count (z : ΓL) ≤ vs.length
  | [] => by simp [encCellsW]
  | (v, false) :: t => by
    have hunf : encCellsW W ((v, false) :: t) = encCellW W v ++ encCellsW W t := by simp [encCellsW]
    rw [hunf, List.count_append, List.length_cons]
    have h1 : (encCellW W v).count (z : ΓL) = 1 := by
      simp [encCellW, List.count_append, List.count_replicate, g_o_ne_z, g_w_ne_z]
    have h2 := cntZ_encCellsW_le W t
    omega
  | (v, true) :: t => by
    have hunf : encCellsW W ((v, true) :: t) = encHeadW W v ++ encCellsW W t := by simp [encCellsW]
    rw [hunf, List.count_append, List.length_cons]
    have h1 : (encHeadW W v).count (z : ΓL) = 0 := by
      simp [encHeadW, List.count_append, List.count_replicate, g_o_ne_z, g_w_ne_z, g_x_ne_z]
    have h2 := cntZ_encCellsW_le W t
    omega

end ProbeTw
end PvsNP
