import PvsNP.LogCycled

/-!
# 对数机的停机形状（brick 7d）

`logTM_halt` 只说「存在某个终点格局」+「一元计数 = d(log₂n+1)」。
接拼装需要**确定的带子形状**：`1^n` → `0^n # 1^{d(log₂n+1)}`（读头在 0、右侧空），
因为下一台 `renTM` 要求读头紧贴空白串的最右端。

这里把同一份证明重跑一遍，只把结论换成立体形状。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

namespace LogProofD

/-- `logTMd` 停机形状：`1^n` → `0^n # 1^{d(⌊log₂n⌋+1)}`。 -/
theorem logTM_halt_shape (n : ℕ) (hn : 1 ≤ n) (hd1 : 1 ≤ d) :
    ReachesLogD (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
        (List.replicate n c1 ++ cH :: ([] : List Γ₅)) 0 [])
      (Cfg.mk (Q := LogQd d) ⟨7, by omega⟩
        (List.replicate n 0 ++ cH :: List.replicate (d * (Nat.log 2 n + 1)) c1) 0 []) := by
  set j := Nat.log 2 n + 1 with hj
  have hU : ∀ x ∈ List.replicate n c1, x = c1 ∨ x = cX := by
    intro x hx
    exact Or.inl (List.eq_of_mem_replicate hx)
  have hcnt0 : (List.replicate n c1).count c1 = n := by simp
  have hlen0 : (List.replicate n c1).length = n := List.length_replicate
  have hK0 : ∀ x ∈ ([] : List Γ₅), x = c1 := by intro x hx; simp at hx
  have hKrep : ∀ x ∈ List.replicate (j * d) c1, x = c1 := by
    intro x hx
    exact List.eq_of_mem_replicate hx
  have hne : ∀ i, i < j → halveIte d i (List.replicate n c1) ≠ [] := by
    intro i hi hnil
    have hlen := halveIte_length (d := d) i (List.replicate n c1)
    rw [hnil, hlen0] at hlen
    simp at hlen
    omega
  have hlive : ∀ i, i < j → 0 < (halveIte d i (List.replicate n c1)).count c1 := by
    intro i hi
    have hc := halveIte_count (d := d) i (List.replicate n c1) hU
    rw [hc, hcnt0]
    have hi' : i ≤ Nat.log 2 n := by omega
    have h1 : 2 ^ i ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hi'
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    exact Nat.div_pos (by omega) (Nat.two_pow_pos i)
  have hrun := rounds (d := d) hd1 j [] (List.replicate n c1) hK0 hU hne hlive
  have hdead : (halveIte d j (List.replicate n c1)).count c1 = 0 := by
    have hc := halveIte_count (d := d) j (List.replicate n c1) hU
    rw [hc, hcnt0, Nat.div_eq_of_lt]
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    simpa [hj, Nat.succ_eq_add_one] using hlt
  have hUj : ∀ x ∈ halveIte d j (List.replicate n c1), x = c1 ∨ x = cX :=
    halveIte_clean (d := d) j (List.replicate n c1) hU
  have hneU : halveIte d j (List.replicate n c1) ≠ [] := by
    intro hnil
    have hlen := halveIte_length (d := d) j (List.replicate n c1)
    rw [hnil, hlen0] at hlen
    simp at hlen
    omega
  have hfin := round_dead (d := d) (List.replicate (j * d) c1) (halveIte d j (List.replicate n c1))
    hKrep hUj hneU hdead
  have hrun' := hrun
  rw [show (List.replicate (j * d) c1 ++ ([] : List Γ₅)).reverse
      = (List.replicate (j * d) c1).reverse from by simp] at hrun'
  have hlenU : (halveIte d j (List.replicate n c1)).length = n := by
    rw [halveIte_length (d := d), hlen0]
  have hjd : j * d = d * (Nat.log 2 n + 1) := by rw [hj, Nat.mul_comm]
  refine ReachesLogD_trans hrun' ?_
  simpa [hlenU, List.reverse_replicate, hjd] using hfin

end LogProofD

end PvsNP
