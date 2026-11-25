import PvsNP.StepMove

set_option autoImplicit false

/-!
# T3 阶段 3.5：三台阶段机的「中途不停机」不变式

`PvsNP.Seq` 的 `seq_run_accept` 要把多台机器串起来，前提是每一台在**到达接受态之前
每一步都没有停机**（`state ≠ accept ∧ state ≠ reject`）。本文件为三台阶段机证明这类
不变式：

* `StepPhase.phaseFindHead`（= `Scan.scanTM x`）：扫描阶段状态恒为 `0`（起点）；
* `StepPhase.readState`：前 `W` 步状态只会是 `0` 或 `1`（接受态 `2` 在第 `W+1` 步才出现）；
* `StepMove.moveRight`：前 `npad + u + 2` 步状态只会是 `0` 或 `1`（接受态 `2` 只在最后一步）。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace PhaseSafe

open PvsNP Lookup Lookup.CfgCodec

/-! ## 0. 状态编号的小事实 -/

theorem fin3_of_zero {s : Fin 3} (h : s = 0) : s ≠ 1 ∧ s ≠ 2 := by
  subst h
  exact ⟨by decide, by decide⟩

theorem fin4_of_zero_or_one {s : Fin 4} (h : s = 0 ∨ s = 1) : s ≠ 2 ∧ s ≠ 3 := by
  rcases h with h | h <;> subst h <;> exact ⟨by decide, by decide⟩

/-! ## 1. `scanTM`：扫描期间状态恒为 `0` -/

theorem scanTM_run_state (a : ΓL) :
    ∀ (pre : List ΓL) (L : List ΓL) (g : ΓL) (rest : List ΓL) (i : ℕ),
      g ≠ a → a ∉ pre → i ≤ pre.length + 1 →
      ((Scan.scanTM a).run i ⟨0, L, g, pre ++ a :: rest⟩).state = 0
  | [], L, g, rest, i, hg, _, hi => by
    have hi' : i ≤ 1 := hi
    have h1 : i = 0 ∨ i = 1 := by omega
    rcases h1 with rfl | rfl
    · rfl
    · rw [show ([] : List ΓL) ++ a :: rest = a :: rest from rfl,
        Scan.step_right a g a L rest hg]
  | b :: bs, L, g, rest, i, hg, hmem, hi => by
    have hb : b ≠ a := fun hb => hmem (by simp [hb])
    have hbs : a ∉ bs := fun h => hmem (by simp [h])
    rcases i with _ | j
    · rfl
    · have hj : j ≤ bs.length + 1 := by
        simp only [List.length_cons] at hi
        omega
      have hstep := Scan.step_right a g b L (bs ++ a :: rest) hg
      have hmain : (Scan.scanTM a).run (j + 1) ⟨0, L, g, (b :: bs) ++ a :: rest⟩
          = (Scan.scanTM a).run j ⟨0, g :: L, b, bs ++ a :: rest⟩ := by
        rw [show (b :: bs) ++ a :: rest = b :: (bs ++ a :: rest) from rfl,
          show j + 1 = 1 + j by omega, TM.run_add, hstep]
      rw [hmain]
      exact scanTM_run_state a bs (g :: L) b rest j hb hbs hj

/-! ## 2. `readState`：前 `W` 步状态只会是 `0` 或 `1` -/

/-- 涂记循环期间状态恒为 `0`。 -/
theorem readState_mark_loop_state : ∀ (n i : ℕ) (L T : List ΓL), i ≤ n →
    ((StepPhase.readState).run i ⟨0, L, o, List.replicate n o ++ z :: T⟩).state = 0
  | 0, i, L, T, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | n + 1, i, L, T, hi => by
    rcases i with _ | j
    · rfl
    · have hj : j ≤ n := by omega
      have hstep : (StepPhase.readState).run 1
          ⟨0, L, o, List.replicate (n + 1) o ++ z :: T⟩
          = ⟨0, x :: L, o, List.replicate n o ++ z :: T⟩ := by
        rw [show List.replicate (n + 1) o ++ z :: T = o :: (List.replicate n o ++ z :: T) from by
          rw [List.replicate_succ, List.cons_append]]
        exact StepPhase.readState_step_mark L o (List.replicate n o ++ z :: T)
      have hmain : (StepPhase.readState).run (j + 1)
          ⟨0, L, o, List.replicate (n + 1) o ++ z :: T⟩
          = (StepPhase.readState).run j ⟨0, x :: L, o, List.replicate n o ++ z :: T⟩ := by
        rw [show j + 1 = 1 + j by omega, TM.run_add, hstep]
      rw [hmain]
      exact readState_mark_loop_state n j (x :: L) T hj

/-- 涂记阶段（含跨到 `z` 的那一步）状态恒为 `0`。 -/
theorem readState_mark_state (n i : ℕ) (L T : List ΓL) (hi : i ≤ n + 1) :
    ((StepPhase.readState).run i ⟨0, L, o, List.replicate n o ++ z :: T⟩).state = 0 := by
  rcases Nat.lt_or_ge i (n + 1) with h | h
  · exact readState_mark_loop_state n i L T (by omega)
  · have hi' : i = n + 1 := by omega
    subst hi'
    rw [StepPhase.readState_mark_all n L T]

/-- 跳过填充期间状态恒为 `1`。 -/
theorem readState_skip_state : ∀ (k i : ℕ) (L T : List ΓL), i ≤ k + 1 →
    ((StepPhase.readState).run i ⟨1, L, w, List.replicate k w ++ s :: T⟩).state = 1
  | 0, i, L, T, hi => by
    have hi' : i ≤ 1 := hi
    have h1 : i = 0 ∨ i = 1 := by omega
    rcases h1 with rfl | rfl
    · rfl
    · rw [show List.replicate 0 w ++ s :: T = s :: T from by
          rw [List.replicate_zero, List.nil_append]]
      rw [StepPhase.readState_step_w L s T]
  | k + 1, i, L, T, hi => by
    rcases i with _ | j
    · rfl
    · have hj : j ≤ k + 1 := by omega
      have hstep : (StepPhase.readState).run 1
          ⟨1, L, w, List.replicate (k + 1) w ++ s :: T⟩
          = ⟨1, w :: L, w, List.replicate k w ++ s :: T⟩ := by
        rw [show List.replicate (k + 1) w ++ s :: T = w :: (List.replicate k w ++ s :: T) from by
          rw [List.replicate_succ, List.cons_append]]
        exact StepPhase.readState_step_w L w (List.replicate k w ++ s :: T)
      have hmain : (StepPhase.readState).run (j + 1)
          ⟨1, L, w, List.replicate (k + 1) w ++ s :: T⟩
          = (StepPhase.readState).run j ⟨1, w :: L, w, List.replicate k w ++ s :: T⟩ := by
        rw [show j + 1 = 1 + j by omega, TM.run_add, hstep]
      rw [hmain]
      exact readState_skip_state k j (w :: L) T hj

/-- 从 `z` 开始（先换到状态 `1`，再跳过填充）的前 `k+1` 步，状态只会是 `0` 或 `1`。 -/
theorem readState_zw_state : ∀ (k i : ℕ) (L T : List ΓL), i ≤ k + 1 →
    ((StepPhase.readState).run i ⟨0, L, z, List.replicate k w ++ s :: T⟩).state = 0 ∨
    ((StepPhase.readState).run i ⟨0, L, z, List.replicate k w ++ s :: T⟩).state = 1
  | 0, i, L, T, hi => by
    have hi' : i ≤ 1 := hi
    have h1 : i = 0 ∨ i = 1 := by omega
    rcases h1 with rfl | rfl
    · exact Or.inl rfl
    · rw [show List.replicate 0 w ++ s :: T = s :: T from by
          rw [List.replicate_zero, List.nil_append]]
      exact Or.inr (by rw [StepPhase.readState_step_z L s T])
  | k + 1, i, L, T, hi => by
    rcases i with _ | j
    · exact Or.inl rfl
    · have hj : j ≤ k + 1 := by omega
      have hstep : (StepPhase.readState).run 1
          ⟨0, L, z, List.replicate (k + 1) w ++ s :: T⟩
          = ⟨1, z :: L, w, List.replicate k w ++ s :: T⟩ := by
        rw [show List.replicate (k + 1) w ++ s :: T = w :: (List.replicate k w ++ s :: T) from by
          rw [List.replicate_succ, List.cons_append]]
        exact StepPhase.readState_step_z L w (List.replicate k w ++ s :: T)
      have hmain : (StepPhase.readState).run (j + 1)
          ⟨0, L, z, List.replicate (k + 1) w ++ s :: T⟩
          = (StepPhase.readState).run j ⟨1, z :: L, w, List.replicate k w ++ s :: T⟩ := by
        rw [show j + 1 = 1 + j by omega, TM.run_add, hstep]
      rw [hmain]
      exact Or.inr (readState_skip_state k j (z :: L) T hj)

/-- **阶段 2 的不停机不变式**：状态号为 `q` 时，前 `W` 步（也就是到达接受态之前的每一步）
状态都不是接受态 `2`、也不是拒绝态 `3`。 -/
theorem readState_run_state (W q : ℕ) (hq : q + 2 ≤ W) (L rest : List ΓL) (i : ℕ)
    (hi : i ≤ W) :
    ((StepPhase.readState).run i ⟨0, L, o, List.replicate q o
        ++ (z :: List.replicate (W - (q + 2)) w) ++ s :: rest⟩).state ≠ 2 ∧
    ((StepPhase.readState).run i ⟨0, L, o, List.replicate q o
        ++ (z :: List.replicate (W - (q + 2)) w) ++ s :: rest⟩).state ≠ 3 := by
  by_cases h : i ≤ q + 1
  · have hmark := readState_mark_state q i L
      (List.replicate (W - (q + 2)) w ++ s :: rest) h
    simpa only [List.append_assoc, List.cons_append] using
      fin4_of_zero_or_one (Or.inl hmark)
  · push Not at h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show q + 1 ≤ i by omega)
    have hm : m ≤ (W - (q + 2)) + 1 := by omega
    rw [TM.run_add]
    simp only [List.append_assoc, List.cons_append]
    rw [StepPhase.readState_mark_all q L (List.replicate (W - (q + 2)) w ++ s :: rest)]
    exact fin4_of_zero_or_one
      (readState_zw_state (W - (q + 2)) m (List.replicate (q + 1) x ++ L) rest hm)

/-! ## 3. `moveRight`：前 `npad + u + 2` 步状态只会是 `0` 或 `1` -/

/-- 跳过一段（只含 `w` / `o`）期间状态恒为 `1`。 -/
theorem mr_skip_state : ∀ (A : List ΓL) (L R : List ΓL) (g : ΓL) (i : ℕ),
    (g = w ∨ g = o) → (∀ c ∈ A, c = w ∨ c = o) → i ≤ A.length + 1 →
    ((StepMove.moveRight).run i ⟨1, L, g, A ++ z :: R⟩).state = 1
  | [], L, R, g, i, hg, _, hi => by
    have hi' : i ≤ 1 := hi
    have h1 : i = 0 ∨ i = 1 := by omega
    rcases h1 with rfl | rfl
    · rfl
    · rw [show ([] : List ΓL) ++ z :: R = z :: R from rfl]
      rcases hg with h | h
      · subst h
        rw [StepMove.mr_step_w L z R]
      · subst h
        rw [StepMove.mr_step_o L z R]
  | c :: A, L, R, g, i, hg, hA, hi => by
    have hc : c = w ∨ c = o := hA c (by simp)
    have hA' : ∀ d ∈ A, d = w ∨ d = o := fun d hd => hA d (by simp [hd])
    rcases i with _ | j
    · rfl
    · have hj : j ≤ A.length + 1 := by
        simp only [List.length_cons] at hi
        omega
      have h1 : (StepMove.moveRight).run 1 ⟨1, L, g, (c :: A) ++ z :: R⟩
          = ⟨1, g :: L, c, A ++ z :: R⟩ := by
        rw [show (c :: A) ++ z :: R = c :: (A ++ z :: R) from rfl]
        rcases hg with h | h
        · subst h
          exact StepMove.mr_step_w L c (A ++ z :: R)
        · subst h
          exact StepMove.mr_step_o L c (A ++ z :: R)
      have hmain : (StepMove.moveRight).run (j + 1) ⟨1, L, g, (c :: A) ++ z :: R⟩
          = (StepMove.moveRight).run j ⟨1, g :: L, c, A ++ z :: R⟩ := by
        rw [show j + 1 = 1 + j by omega, TM.run_add, h1]
      rw [hmain]
      exact mr_skip_state A (g :: L) R c j hc hA' hj

/-- **阶段 3 的不停机不变式**：前 `npad + u + 2` 步（到达接受态之前）状态不是 `2` 也不是 `3`。 -/
theorem moveRight_run_state (npad u : ℕ) (L R : List ΓL) (i : ℕ)
    (hi : i ≤ npad + u + 2) :
    ((StepMove.moveRight).run i ⟨0, L, x,
        List.replicate npad w ++ List.replicate (u + 1) o ++ z :: R⟩).state ≠ 2 ∧
    ((StepMove.moveRight).run i ⟨0, L, x,
        List.replicate npad w ++ List.replicate (u + 1) o ++ z :: R⟩).state ≠ 3 := by
  rcases i with _ | j
  · exact fin4_of_zero_or_one (Or.inl rfl)
  · have hj : j ≤ npad + u + 1 := by omega
    cases npad with
    | zero =>
      rw [List.replicate_zero, List.nil_append, List.replicate_succ]
      simp only [List.cons_append]
      have hO : ∀ c ∈ List.replicate u o, c = w ∨ c = o :=
        fun c hc => Or.inr (List.eq_of_mem_replicate hc)
      rw [show j + 1 = 1 + j by omega, TM.run_add,
        StepMove.mr_step0 L o (List.replicate u o ++ z :: R)]
      exact fin4_of_zero_or_one
        (Or.inr (mr_skip_state (List.replicate u o) (z :: L) R o j (Or.inr rfl) hO
          (by simp only [List.length_replicate]; omega)))
    | succ p =>
      rw [show List.replicate (p + 1) w = w :: List.replicate p w from List.replicate_succ]
      simp only [List.cons_append]
      have hmemA : ∀ c ∈ List.replicate p w ++ List.replicate (u + 1) o, c = w ∨ c = o := by
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · left
          exact List.eq_of_mem_replicate h
        · right
          exact List.eq_of_mem_replicate h
      rw [show j + 1 = 1 + j by omega, TM.run_add,
        StepMove.mr_step0 L w (List.replicate p w ++ List.replicate (u + 1) o ++ z :: R)]
      exact fin4_of_zero_or_one
        (Or.inr (mr_skip_state (List.replicate p w ++ List.replicate (u + 1) o)
          (z :: L) R w j (Or.inl rfl) hmemA
          (by simp only [List.length_append, List.length_replicate]; omega)))

/-! ## 4. 给 `seq` 用的三台机器的陈述 -/

/-- 阶段 1（`phaseFindHead`）在到达接受态之前不停机。 -/
theorem phaseFindHead_run_state (pre rest L : List ΓL) (g : ΓL) (i : ℕ)
    (hg : g ≠ x) (hpre : x ∉ pre) (hi : i ≤ pre.length + 1) :
    (StepPhase.phaseFindHead.run i ⟨0, L, g, pre ++ x :: rest⟩).state ≠ 1 ∧
    (StepPhase.phaseFindHead.run i ⟨0, L, g, pre ++ x :: rest⟩).state ≠ 2 := by
  have h : ((Scan.scanTM x).run i ⟨0, L, g, pre ++ x :: rest⟩).state = 0 :=
    scanTM_run_state x pre L g rest i hg hpre hi
  show ((Scan.scanTM x).run i ⟨0, L, g, pre ++ x :: rest⟩).state ≠ 1 ∧
    ((Scan.scanTM x).run i ⟨0, L, g, pre ++ x :: rest⟩).state ≠ 2
  exact fin3_of_zero h

/-- 阶段 1（配置段形状版）：输入就是 `encCfgW` 的尾巴时同样不停机。 -/
theorem phaseFindHead_run_state_cfg (W q v : ℕ) (A B : List (ℕ × Bool))
    (hq : q + 2 ≤ W) (_hv : v + 2 ≤ W)
    (hA : ∀ p ∈ A, p.2 = false) (hAv : ∀ p ∈ A, p.1 + 2 ≤ W)
    (L R : List ΓL) (i : ℕ) (hi : i ≤ A.length * W + (W + v + 2)) :
    (StepPhase.phaseFindHead.run i
        ⟨0, L, o, (Lookup.CfgCodec.encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩).state ≠ 1 ∧
    (StepPhase.phaseFindHead.run i
        ⟨0, L, o, (Lookup.CfgCodec.encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩).state ≠ 2 := by
  have hhead : Lookup.CfgCodec.encCellsW W ((v, true) :: B)
      = Lookup.CfgCodec.encHeadW W v ++ Lookup.CfgCodec.encCellsW W B := by
    simp [Lookup.CfgCodec.encCellsW]
  have hcfg : Lookup.CfgCodec.encCfgW W q (A ++ (v, true) :: B)
      = o :: (StepPhase.findPre W q v A
          ++ x :: (List.replicate (W - (v + 2)) w ++ Lookup.CfgCodec.encCellsW W B)) := by
    simp only [Lookup.CfgCodec.encCfgW, StepPhase.findPre, StepPhase.encCellsW_append, hhead,
      Lookup.CfgCodec.encHeadW, Lookup.CfgCodec.encCellW, List.replicate_succ, List.cons_append,
      List.append_assoc]
  have hlen := StepPhase.findPre_length W q v A hq hAv
  have hi' : i ≤ (StepPhase.findPre W q v A).length + 1 := by
    rw [hlen]
    omega
  rw [hcfg, List.tail_cons]
  simpa only [List.append_assoc, List.cons_append] using
    phaseFindHead_run_state (StepPhase.findPre W q v A)
      (List.replicate (W - (v + 2)) w ++ Lookup.CfgCodec.encCellsW W B ++ R) L o i
      (by decide) (StepPhase.not_mem_x_findPre W q v A hA) hi'

#print axioms PvsNP.PhaseSafe.phaseFindHead_run_state
#print axioms PvsNP.PhaseSafe.phaseFindHead_run_state_cfg
#print axioms PvsNP.PhaseSafe.readState_run_state
#print axioms PvsNP.PhaseSafe.moveRight_run_state

end PhaseSafe
end PvsNP
