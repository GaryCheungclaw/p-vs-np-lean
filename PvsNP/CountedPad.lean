import PvsNP.Counted
import PvsNP.CountedLog
import PvsNP.CountedRen
import PvsNP.CountedPow
import PvsNP.PadTM
import PvsNP.SeqLift
import PvsNP.PadChain

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option linter.dupNamespace false
set_option linter.unusedVariables false

/-!
# pad 机（brick 7）：显式步数

三段都换成带计数的 `RunWithin` 之后，这里把 `pad_run` 的拼装重做一遍，
把 `∃ K` 换成**显式预算** `padBudget d n`：

* 对数段：`2·(log₂n+1)·n + d·(log₂n+1)² + (2d+6)·(log₂n+1) + (2n+3)`
* 改写段：`2n + 2m + 6`
* 幂打印段：`(m+2)·(2B² + 11B + 6) + (2B² + 5B + 3)`，`B = blk (m+2) (n+1)`

外加两次交接各 1 步。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

namespace TM

/-- `RunWithin` 版的最小步数：步数不超过预算，且此前每步都没停机。 -/
theorem exists_run_within_of_runWithin {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) {c c' : Cfg Q Γ} {P : ℕ} (h : M.RunWithin P c c') :
    ∃ k ≤ P, M.run k c = c' ∧ ∀ j, j < k → ¬ M.halted (M.run j c) := by
  obtain ⟨k0, hk0le, hk0⟩ := h
  have hex : ∃ k, M.run k c = c' := ⟨k0, hk0⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · exact le_trans (Nat.find_min' hex hk0) hk0le
  · intro j hj hhalt
    have hkj : M.run (Nat.find hex) c = M.run j c := by
      have h1 : M.run (j + (Nat.find hex - j)) c = M.run (Nat.find hex - j) (M.run j c) :=
        M.run_add j (Nat.find hex - j) c
      rw [Nat.add_sub_of_le (le_of_lt hj)] at h1
      rw [M.run_of_halted hhalt] at h1
      exact h1
    have hcontra : M.run j c = c' := by
      rw [← hkj]
      exact Nat.find_spec hex
    exact Nat.find_min hex hj hcontra

end TM

namespace PadCounted

/-- pad 段的显式预算。 -/
def padBudget (d n : ℕ) : ℕ :=
  let m := d * (Nat.log 2 n + 1)
  let B := PowProof.blk (m + 2) (n + 1)
  (2 * (Nat.log 2 n + 1) * n + d * ((Nat.log 2 n + 1) * (Nat.log 2 n + 1))
      + (2 * d + 6) * (Nat.log 2 n + 1) + (2 * n + 3))
    + 1 + ((2 * n + 2 * m + 6) + 1
      + ((m + 2) * (2 * B * B + 11 * B + 6) + (2 * B * B + 5 * B + 3)))

/-- **主定理（带显式步数）**：`1^n` 跑完接受，步数 ≤ `padBudget d n`，一元计数 `≥ n^d`。 -/
theorem pad_run_within (n d : ℕ) (hn : 1 ≤ n) (hd1 : 1 ≤ d) :
    ∃ c : Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅,
      (padChainTM d).RunWithin (padBudget d n)
        (⟨Sum.inl (⟨0, by omega⟩ : LogQd d),
          List.replicate n c1 ++ cH :: ([] : List Γ₅), (0 : Γ₅), ([] : List Γ₅)⟩ :
          Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅) c ∧
      c.state = Sum.inr (Sum.inr ⟨6, by decide⟩) ∧ n ^ d ≤ PadProof.cnt c := by
  set m := d * (Nat.log 2 n + 1) with hm_def
  have hm1 : 1 ≤ m := by
    rw [hm_def]
    exact Nat.mul_pos (by omega) (by omega)
  -- 三段：带计数的可达 + 最小步数（此前不停机）
  obtain ⟨k1, hk1le, h1run, h1nh⟩ := TM.exists_run_within_of_runWithin (logTMd d)
    (LogProofD.logTM_halt_shape_within (d := d) n hn hd1)
  obtain ⟨k2, hk2le, h2run, h2nh⟩ := TM.exists_run_within_of_runWithin renTM
    (RenCounted.ren_full_within n m hm1)
  obtain ⟨c3, h3w, h3acc, h3cnt⟩ := PowCounted.powTM_budget_within (m + 2) (n + 1)
  obtain ⟨k3, hk3le, h3run, h3nh⟩ := TM.exists_run_within_of_runWithin powTM h3w
  -- 幂打印的起点形状
  have hstart : PowProof.Pcfg (m + 2) (n + 1) 0
      = Cfg.mk (Q := PowQ) ⟨0, by decide⟩
          (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) 0 [] := by
    simp [PowProof.Pcfg, PowProof.marks]
  have h3run' : powTM.run k3 (Cfg.mk (Q := PowQ) ⟨0, by decide⟩
      (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) 0 []) = c3 := by
    rw [← hstart]
    exact h3run
  -- 拼接
  set cRen : Cfg RenQ Γ₅ := Cfg.mk (Q := RenQ) ⟨0, by decide⟩
    (List.replicate n 0 ++ cH :: List.replicate m c1) 0 [] with hcRen
  have h2run' : renTM.run k2 cRen = Cfg.mk (Q := RenQ) ⟨3, by decide⟩
      (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) 0 [] := h2run
  have hrenacc : (renTM.run k2 cRen).state = renTM.accept := by
    rw [h2run']; rfl
  have hinner := TM.seq_run_append_cfg_free renTM powTM rfl cRen k2 k3 h2nh hrenacc
  have hlogacc : ((logTMd d).run k1 (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
      (List.replicate n c1 ++ cH :: ([] : List Γ₅)) 0 [])).state = (logTMd d).accept := by
    rw [h1run]; rfl
  have houter := TM.seq_run_append_cfg_free (logTMd d) (renTM.seq powTM) rfl
    (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
      (List.replicate n c1 ++ cH :: ([] : List Γ₅)) 0 []) k1 (k2 + 1 + k3) h1nh hlogacc
  dsimp only at houter hinner
  have hfinal : (padChainTM d).run (k1 + 1 + (k2 + 1 + k3))
      (⟨Sum.inl (⟨0, by omega⟩ : LogQd d),
        List.replicate n c1 ++ cH :: ([] : List Γ₅), (0 : Γ₅), ([] : List Γ₅)⟩ :
        Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅) =
      ⟨Sum.inr (Sum.inr c3.state), c3.left, c3.head, c3.right⟩ := by
    dsimp only [padChainTM]
    rw [houter, h1run]
    rw [← hm_def]
    dsimp only
    rw [show (renTM.seq powTM).start = Sum.inl (⟨0, by decide⟩ : RenQ) from rfl]
    rw [hinner]
    rw [show powTM.start = (⟨0, by decide⟩ : PowQ) from rfl]
    rw [h2run']
    dsimp only
    rw [h3run']
  refine ⟨_, ⟨k1 + 1 + (k2 + 1 + k3), ?_, hfinal⟩, ?_, ?_⟩
  · -- 预算
    simp only [padBudget]
    rw [← hm_def]
    omega
  · dsimp only
    rw [h3acc]
  · show n ^ d ≤ PadProof.cnt c3
    have hstep1 : n ^ d ≤ 2 ^ m := by
      rw [hm_def]; exact pow_le_two_pow n d
    have hstep2 : 2 ^ m ≤ (n + 1) * 2 ^ (m + 2) := by
      have hpow : 2 ^ m ≤ 2 ^ (m + 2) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have hpos : 0 < 2 ^ (m + 2) := Nat.two_pow_pos (m + 2)
      nlinarith
    have hb : PowProof.blk (m + 2) (n + 1) = 2 ^ (m + 2) * (n + 1 + 1) - 1 := rfl
    have hge : (n + 1) * 2 ^ (m + 2) ≤ 2 * PowProof.blk (m + 2) (n + 1) := by
      rw [hb]
      have hpos : 1 ≤ 2 ^ (m + 2) := Nat.two_pow_pos (m + 2)
      have key : (n + 1) * 2 ^ (m + 2) + 2 ≤ 2 * (2 ^ (m + 2) * (n + 1 + 1)) := by
        nlinarith [hpos]
      have hYsub : 2 * (2 ^ (m + 2) * (n + 1 + 1) - 1) = 2 * (2 ^ (m + 2) * (n + 1 + 1)) - 2 := by
        rw [Nat.mul_sub_left_distrib]
      rw [hYsub]
      omega
    have hcnt : PadProof.cnt c3 = 2 * PowProof.blk (m + 2) (n + 1) := h3cnt
    rw [hcnt]
    exact le_trans hstep1 (le_trans hstep2 hge)

end PadCounted

end PvsNP

#print axioms PvsNP.TM.exists_run_within_of_runWithin
#print axioms PvsNP.PadCounted.pad_run_within
