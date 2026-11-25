import PvsNP.PowerBudget
import PvsNP.LogShape
import PvsNP.RenameCycle
import PvsNP.SeqLift
import PvsNP.PowCycle

/-!
# pad 机（brick 7）：`1^n` → `1^{≥ n^d}`

把三台已绿的机器串起来：

1. `logTMd d`：数出 `m = d·(⌊log₂n⌋+1)`，带子变成 `1^m # 0^{n+1}`
2. `renTM`：三阶段改写 → `H^{m+2} 1^{n+1}`（读头紧贴末端，正好是 `powTM` 的起点）
3. `powTM`：跑 `m+2` 轮幂打印 → 一元计数 `≥ (n+1)·2^{m+2}`

于是 `n^d ≤ 2^m ≤ (n+1)·2^{m+2} ≤ 计数` —— pad 永远够。

拼装用 `TM.seq`（`PvsNP/Seq.lean` 那套），搬运引理是 `PvsNP/SeqLift.lean` 的
`seq_run_append_cfg_free`（后段不需要「不停机」前提）。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- pad 机：对数 → 改写 → 幂打印。 -/
def padChainTM (d : ℕ) : TM (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅ :=
  (logTMd d).seq (renTM.seq powTM)

namespace PadProof

/-- 带子上一元计数（`1`、`X`、`C` 都算一格，与 `powTM` 的账一致）。 -/
def cnt {Q : Type} (c : Cfg Q Γ₅) : ℕ :=
  PowProof.uc (c.left.reverse ++ c.head :: c.right)

/-- 第一段：`1^n`（已写好分隔符）→ `0^n # 1^m`，并给出步数。 -/
theorem log_seg (n d : ℕ) (hn : 1 ≤ n) (hd1 : 1 ≤ d) :
    ∃ k, (logTMd d).run k (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
          (List.replicate n c1 ++ cH :: ([] : List Γ₅)) 0 []) =
        Cfg.mk (Q := LogQd d) ⟨7, by omega⟩
          (List.replicate n 0 ++ cH :: List.replicate (d * (Nat.log 2 n + 1)) c1) 0 [] ∧
      ∀ j, j < k → ¬ (logTMd d).halted
        ((logTMd d).run j (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
          (List.replicate n c1 ++ cH :: ([] : List Γ₅)) 0 [])) :=
  TM.exists_run_of_reaches (logTMd d) (LogProofD.logTM_halt_shape (d := d) n hn hd1)

/-- 第二段：`0^n # 1^m` → `1^{n+1} H^{m+2}`。 -/
theorem ren_seg (n m : ℕ) (hm : 1 ≤ m) :
    ∃ k, renTM.run k (Cfg.mk (Q := RenQ) ⟨0, by decide⟩
          (List.replicate n 0 ++ cH :: List.replicate m c1) 0 []) =
        Cfg.mk (Q := RenQ) ⟨3, by decide⟩
          (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) 0 [] ∧
      ∀ j, j < k → ¬ renTM.halted
        (renTM.run j (Cfg.mk (Q := RenQ) ⟨0, by decide⟩
          (List.replicate n 0 ++ cH :: List.replicate m c1) 0 [])) :=
  TM.exists_run_of_reaches renTM (RenProof.ren_full n m hm)

/-- 第三段：`1^b H^m` → 接受，一元计数 `≥ b · 2^m`。 -/
theorem pow_seg (m b : ℕ) :
    ∃ k : ℕ, ∃ c : Cfg PowQ Γ₅,
      powTM.run k (Cfg.mk (Q := PowQ) ⟨0, by decide⟩
        (List.replicate b c1 ++ List.replicate m cH) 0 []) = c ∧
      c.state = ⟨6, by decide⟩ ∧ b * 2 ^ m ≤ cnt c := by
  obtain ⟨c, hreach, hacc, hge⟩ := PowProof.powTM_budget_ge m b
  have hreach' : Relation.ReflTransGen (fun x y => powTM.step x = y)
      (Cfg.mk (Q := PowQ) ⟨0, by decide⟩
        (List.replicate b c1 ++ List.replicate m cH) 0 []) c := hreach
  obtain ⟨k, hrun, _⟩ := TM.exists_run_of_reaches powTM hreach'
  refine ⟨k, c, hrun, hacc, ?_⟩
  exact hge

/-- **主定理**：`1^n` 跑完接受，带上一元计数 `≥ n^d`。 -/
theorem pad_run (n d : ℕ) (hn : 1 ≤ n) (hd1 : 1 ≤ d) :
    ∃ K : ℕ, ∃ c : Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅,
      (padChainTM d).run K
        (⟨Sum.inl (⟨0, by omega⟩ : LogQd d),
          List.replicate n c1 ++ cH :: ([] : List Γ₅), (0 : Γ₅), ([] : List Γ₅)⟩ :
          Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅) = c ∧
      c.state = Sum.inr (Sum.inr ⟨6, by decide⟩) ∧ n ^ d ≤ cnt c := by
  set m := d * (Nat.log 2 n + 1) with hm_def
  have hm1 : 1 ≤ m := by
    rw [hm_def]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨k1, h1run, h1nh⟩ := log_seg n d hn hd1
  obtain ⟨k2, h2run, h2nh⟩ := ren_seg n m hm1
  obtain ⟨k3, c3, h3run, h3acc, h3ge⟩ := pow_seg (m + 2) (n + 1)
  -- log 的终点 = 改写段的起点
  set cRen : Cfg RenQ Γ₅ := Cfg.mk (Q := RenQ) ⟨0, by decide⟩
    (List.replicate n 0 ++ cH :: List.replicate m c1) 0 [] with hcRen
  have h2run' : renTM.run k2 cRen = Cfg.mk (Q := RenQ) ⟨3, by decide⟩
      (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) 0 [] := h2run
  have hrenacc : (renTM.run k2 cRen).state = renTM.accept := by
    rw [h2run']; rfl
  -- 内层：改写 ▸ 幂打印
  have hinner := TM.seq_run_append_cfg_free renTM powTM rfl cRen k2 k3 h2nh hrenacc
  -- 外层：对数 ▸ (改写 ▸ 幂打印)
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
    rw [h3run]
  refine ⟨k1 + 1 + (k2 + 1 + k3), _, hfinal, ?_, ?_⟩
  · dsimp only
    rw [h3acc]
  · show n ^ d ≤ cnt c3
    have hstep1 : n ^ d ≤ 2 ^ m := by
      rw [hm_def]; exact pow_le_two_pow n d
    have hstep2 : 2 ^ m ≤ (n + 1) * 2 ^ (m + 2) := by
      have hpow : 2 ^ m ≤ 2 ^ (m + 2) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have hpos : 0 < 2 ^ (m + 2) := Nat.two_pow_pos (m + 2)
      nlinarith
    exact le_trans hstep1 (le_trans hstep2 h3ge)

end PadProof

end PvsNP
