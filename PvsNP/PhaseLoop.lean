import PvsNP.LoopClosed

/-!
# S2 阶段机（第一层）：把 S1b 循环复制机包成可反复进入的阶段

S1b 的主定理 `LoopS1b.s1b_spec` 只从**空副本区**出发。阶段机要能一层层往上接，
就必须能从「已经有副本」的带上再跑一遍。本文件把 S1b 的入口参数化成任意**已可穿越**的
副本区 `reg0`，于是得到「阶段」语言：

```
阶段入口  InvR n Q 0 reg0   （计数器 hw^Q，源段 hw^n，副本区 reg0）
阶段出口  EndR n Q reg0     （计数器打平成 ctxA^Q，副本区 reg0 ++ (hw^n ctxB)^Q）
```

* `iter_run_R` / `last_run_R` / `loop_run_R`：`q` 回合的逐段版本；
* `phase_run`（主定理）：一阶段 `Q` 回合，步数闭式 `T n Q 0 + Q·(2n+2)·|reg0|`；
* `phase_bound`：把同一件事写成 `C_表 + O(S)` 的形状——
  `T n Q 0 ≤ Q(2n²+10n+20) + (2n²+4n+4)·Q²`（`n` = 表宽、`Q` = 表行数，对被仿真机是常数），
  再线性加上副本区长度那一项 `(2n+2)·Q·|reg0|`。

判据：零 sorry、零 admit、无新 axiom。
-/

namespace PvsNP
namespace PhaseLoop

open PvsNP HeadTM3 HoldCfgH RoundCtx RoundCopy DecCtr LoopS1b

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- 循环机的状态类型（与 `LoopS1b.loopTM` 一致）。 -/
abbrev LoopQ : Type := (((Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 10) ⊕ Fin 4)

/-! ## 1. 副本区可拼接 -/

/-- 可穿越符号对拼接封闭。 -/
theorem pass_append {a b : List ΓH} (ha : ∀ x ∈ a, PassThru x)
    (hb : ∀ x ∈ b, PassThru x) : ∀ x ∈ a ++ b, PassThru x := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

/-- 一块 `hw^n ctxB` 全可穿越。 -/
theorem pass_blk (n : ℕ) : ∀ x ∈ (List.replicate n hw ++ [ctxB]), PassThru x := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · rw [List.eq_of_mem_replicate h]; exact pass_hw
  · simp only [List.mem_singleton] at h
    rw [h]; exact pass_ctxB

theorem regOf_succ_pass (n i : ℕ) :
    ∀ x ∈ regOf n (i + 1), PassThru x := fun x hx =>
  pass_append (regOf_pass n i) (pass_blk n) x hx

/-! ## 2. 阶段不变式 -/

/-- **阶段入口**：计数器 `hw^Q`、源段 `hw^n`、副本区 `reg0 ++ (hw^n ctxB)^i`。 -/
def InvR (n Q i : ℕ) (reg0 : List ΓH) : Cfg LoopQ ΓH :=
  ⟨Sum.inl (Sum.inl (Sum.inl (3 : Fin 6))),
    List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)),
    hs, reg0 ++ regOf n i⟩

/-- **阶段出口**：计数器全 `ctxA`，副本区多了 `Q` 块。 -/
def EndR (n Q : ℕ) (reg0 : List ΓH) : Cfg LoopQ ΓH :=
  ⟨Sum.inr 0, List.replicate n hw ++ (hs :: (List.replicate Q ctxA ++ [hz])), hs,
    reg0 ++ regOf n Q⟩

/-- 空副本期退化成 S1b 的 `Inv`。 -/
theorem invR_nil (n Q i : ℕ) : InvR n Q i [] = LoopS1b.Inv n Q i := by
  simp [InvR, LoopS1b.Inv]

/-! ## 3. 逐段版本：继续回合 -/

/-- **继续回合（任意已有副本区）**：`InvR i → InvR (i+1)`，成本多 `(2n+2)·|reg0|`。 -/
theorem iter_run_R (n Q i : ℕ) (hn : 1 ≤ n) (hi : i + 1 < Q) (reg0 : List ΓH)
    (hpass0 : ∀ x ∈ reg0, PassThru x) :
    loopTM.run (pCost n i + (2 * n + 2) * reg0.length) (InvR n Q i reg0)
      = InvR n Q (i + 1) reg0 := by
  have hpass : ∀ x ∈ reg0 ++ regOf n i, PassThru x := pass_append hpass0 (regOf_pass n i)
  obtain ⟨hrun, hsafe⟩ :=
    round_run_gen (List.replicate (Q - i) hw ++ List.replicate i ctxA) n hn (reg0 ++ regOf n i)
      hpass
  have hleft : ((List.replicate (Q - i) hw ++ List.replicate i ctxA) ++
        hs :: List.replicate n hw).reverse
      = List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)) := by
    simp [List.reverse_append, List.append_assoc]
  have hL : (reg0 ++ regOf n i).length = reg0.length + i * (n + 1) := by
    rw [List.length_append, regOf_length]
  rw [hleft, hL] at hrun hsafe
  have hregS : reg0 ++ regOf n i ++ List.replicate n hw ++ [ctxB] = reg0 ++ regOf n (i + 1) := by
    simp [regOf, List.append_assoc]
  rw [hregS] at hrun
  have hdec := decCtr_spec n Q i hn hi (reg0 ++ regOf n (i + 1))
  have hdecs := decCtr_spec_safe n Q i hn hi (reg0 ++ regOf n (i + 1))
  have h := seq_round_gen roundTM2 decCtr (rfl : roundTM2.blank = decCtr.blank)
    ⟨Sum.inl (3 : Fin 6),
      List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)), hs,
      reg0 ++ regOf n i⟩
    _ ⟨Sum.inr (Sum.inr (0 : Fin 3)),
      List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)), hs,
      reg0 ++ regOf n (i + 1)⟩ hrun hsafe rfl
    (2 * i + 2 * n + 8)
    ⟨(0 : Fin 10),
      List.replicate n hw ++
        (hs :: (List.replicate (i + 1) ctxA ++ List.replicate (Q - i - 1) hw)), hs,
      reg0 ++ regOf n (i + 1)⟩ hdec hdecs
  obtain ⟨hunit, hunitsafe⟩ := h
  have hshell := shell_run_from_unit unit
    ⟨Sum.inl (Sum.inl (3 : Fin 6)),
      List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)), hs,
      reg0 ++ regOf n i⟩
    ⟨Sum.inr (0 : Fin 10),
      List.replicate n hw ++
        (hs :: (List.replicate (i + 1) ctxA ++ List.replicate (Q - i - 1) hw)), hs,
      reg0 ++ regOf n (i + 1)⟩ _ hunit hunitsafe
  have hcInv : (⟨Sum.inl (Sum.inl (Sum.inl (3 : Fin 6))),
      List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (Q - i) hw)), hs,
      reg0 ++ regOf n i⟩ : Cfg LoopQ ΓH) = InvR n Q i reg0 := rfl
  have hpC : pCost n i + (2 * n + 2) * reg0.length
      = ((2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * (reg0.length + i * (n + 1))) + 1
          + (1 + 1 + ((reg0.length + i * (n + 1) + n) + 2))) + 1 + (2 * i + 2 * n + 8) + 2 := by
    simp only [pCost]
    ring
  rw [hpC]
  simp only [loopTM]
  rw [TM.run_add, ← hcInv, hshell]
  exact shell_restart2 unit _ hs (reg0 ++ regOf n (i + 1))

/-! ## 4. 逐段版本：最后一回合 -/

/-- **最后一回合（任意已有副本区）**：消费完最后一个 `hw`，拒 → 外壳接受。 -/
theorem last_run_R (n Q : ℕ) (hn : 1 ≤ n) (hQ : 1 ≤ Q) (reg0 : List ΓH)
    (hpass0 : ∀ x ∈ reg0, PassThru x) :
    loopTM.run (pLast n (Q - 1) + (2 * n + 2) * reg0.length) (InvR n Q (Q - 1) reg0)
      = EndR n Q reg0 := by
  have hQ0 : Q - (Q - 1) = 1 := by omega
  have hI : InvR n Q (Q - 1) reg0
      = ⟨Sum.inl (Sum.inl (Sum.inl (3 : Fin 6))),
          List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs,
          reg0 ++ regOf n (Q - 1)⟩ := by
    simp [InvR, hQ0]
  rw [hI]
  have hpass : ∀ x ∈ reg0 ++ regOf n (Q - 1), PassThru x :=
    pass_append hpass0 (regOf_pass n (Q - 1))
  obtain ⟨hrun, hsafe⟩ :=
    round_run_gen (List.replicate 1 hw ++ List.replicate (Q - 1) ctxA) n hn
      (reg0 ++ regOf n (Q - 1)) hpass
  have hleft : ((List.replicate 1 hw ++ List.replicate (Q - 1) ctxA) ++
        hs :: List.replicate n hw).reverse
      = List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])) := by
    simp [List.reverse_append, List.append_assoc]
  have hL : (reg0 ++ regOf n (Q - 1)).length = reg0.length + (Q - 1) * (n + 1) := by
    rw [List.length_append, regOf_length]
  rw [hleft, hL] at hrun hsafe
  have hregS : reg0 ++ regOf n (Q - 1) ++ List.replicate n hw ++ [ctxB]
      = reg0 ++ regOf n (Q - 1 + 1) := by
    simp [regOf, List.append_assoc]
  rw [hregS] at hrun
  have hdec := decCtr_last n Q hn hQ (reg0 ++ regOf n (Q - 1 + 1))
  have hdecs := decCtr_last_safe n Q hn hQ (reg0 ++ regOf n (Q - 1 + 1))
  have h := seq_round_gen roundTM2 decCtr (rfl : roundTM2.blank = decCtr.blank)
    ⟨Sum.inl (3 : Fin 6),
      List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs,
      reg0 ++ regOf n (Q - 1)⟩
    _ ⟨Sum.inr (Sum.inr (0 : Fin 3)),
      List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs,
      reg0 ++ regOf n (Q - 1 + 1)⟩ hrun hsafe rfl
    (2 * (Q - 1) + 2 * n + 8)
    ⟨(1 : Fin 10),
      List.replicate n hw ++ (hs :: (List.replicate Q ctxA ++ [hz])), hs,
      reg0 ++ regOf n (Q - 1 + 1)⟩ hdec hdecs
  obtain ⟨hunit, hunitsafe⟩ := h
  have hshell := shell_run_from_unit unit
    ⟨Sum.inl (Sum.inl (3 : Fin 6)),
      List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs,
      reg0 ++ regOf n (Q - 1)⟩
    ⟨Sum.inr (1 : Fin 10),
      List.replicate n hw ++ (hs :: (List.replicate Q ctxA ++ [hz])), hs,
      reg0 ++ regOf n (Q - 1 + 1)⟩ _ hunit hunitsafe
  have hpL : pLast n (Q - 1) + (2 * n + 2) * reg0.length
      = (((2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * (reg0.length + (Q - 1) * (n + 1))) + 1
          + (1 + 1 + ((reg0.length + (Q - 1) * (n + 1) + n) + 2))) + 1
          + (2 * (Q - 1) + 2 * n + 8)) + 1 := by
    simp only [pLast]
    ring
  have hmain : loopTM.run (((2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * (reg0.length + (Q - 1) * (n + 1)))
        + 1 + (1 + 1 + ((reg0.length + (Q - 1) * (n + 1) + n) + 2))) + 1
        + (2 * (Q - 1) + 2 * n + 8))
      ⟨Sum.inl (Sum.inl (Sum.inl (3 : Fin 6))),
        List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs,
        reg0 ++ regOf n (Q - 1)⟩
      = ⟨Sum.inl (Sum.inr (1 : Fin 10)),
        List.replicate n hw ++ (hs :: (List.replicate Q ctxA ++ [hz])), hs,
        reg0 ++ regOf n (Q - 1 + 1)⟩ := by
    simp only [loopTM]
    exact hshell
  rw [hpL, TM.run_add, hmain]
  simp only [loopTM]
  rw [show Q - 1 + 1 = Q from by omega]
  exact shell_accept_run1 unit unit_accept_ne_reject _ hs (reg0 ++ regOf n Q)

/-! ## 5. 一阶段 = `Q` 回合 -/

/-- 阶段总步数：`T` 加上「已有副本区」的线性项。 -/
def TR (n r i L0 : ℕ) : ℕ := T n r i + r * (2 * n + 2) * L0

/-- **阶段机跑 `r` 回合（任意已有副本区）**。 -/
theorem loop_run_R (n Q : ℕ) (hn : 1 ≤ n) (reg0 : List ΓH)
    (hpass0 : ∀ x ∈ reg0, PassThru x) :
    ∀ r i, i + r = Q → 1 ≤ r →
      loopTM.run (TR n r i reg0.length) (InvR n Q i reg0) = EndR n Q reg0
  | 1, i, hi, _ => by
    have hiQ : i = Q - 1 := by omega
    subst hiQ
    have hT1 : TR n 1 (Q - 1) reg0.length
        = pLast n (Q - 1) + (2 * n + 2) * reg0.length := by
      simp only [TR]
      rw [show T n 1 (Q - 1) = pLast n (Q - 1) from rfl]
      ring
    rw [hT1]
    exact last_run_R n Q hn (by omega) reg0 hpass0
  | r + 2, i, hi, _ => by
    have hir : i + 1 < Q := by omega
    have hstep : TR n (r + 2) i reg0.length
        = (pCost n i + (2 * n + 2) * reg0.length) + TR n (r + 1) (i + 1) reg0.length := by
      simp only [TR]
      rw [show T n (r + 2) i = pCost n i + T n (r + 1) (i + 1) from rfl]
      ring
    rw [hstep, TM.run_add, iter_run_R n Q i hn hir reg0 hpass0]
    exact loop_run_R n Q hn reg0 hpass0 (r + 1) (i + 1) (by omega) (by omega)

/-- **S2 阶段主定理**：从「计数器 `hw^Q`、源段 `hw^n`、任意已有副本区 `reg0`」出发，
跑完一阶段（`Q` 回合）后计数器打平、副本区多出 `Q` 块 `hw^n ctxB`。

步数 = `T n Q 0 + Q·(2n+2)·|reg0|`。 -/
theorem phase_run (n Q : ℕ) (hn : 1 ≤ n) (hQ : 1 ≤ Q) (reg0 : List ΓH)
    (hpass0 : ∀ x ∈ reg0, PassThru x) :
    loopTM.run (TR n Q 0 reg0.length) (InvR n Q 0 reg0) = EndR n Q reg0 :=
  loop_run_R n Q hn reg0 hpass0 Q 0 (by omega) hQ

/-- **步数界（`C_表 + O(S)` 形状）**：`T n Q 0` 是被仿真机的表常数（`n` = 表宽、
`Q` = 表行数），副本区长度那一项是斜率为 `(2n+2)·Q` 的线性项。 -/
theorem phase_bound (n Q L0 : ℕ) (hQ : 1 ≤ Q) :
    TR n Q 0 L0
      ≤ (Q * (2 * n ^ 2 + 10 * n + 20) + (2 * n ^ 2 + 4 * n + 4) * (Q * Q))
        + Q * (2 * n + 2) * L0 := by
  have hT := T_closed n Q hQ
  have hdiv : Q * (Q - 1) / 2 ≤ Q * Q := by
    refine le_trans (Nat.div_le_self _ _) ?_
    exact Nat.mul_le_mul_left Q (Nat.sub_le Q 1)
  have hmul : (2 * n ^ 2 + 4 * n + 4) * (Q * (Q - 1) / 2)
      ≤ (2 * n ^ 2 + 4 * n + 4) * (Q * Q) := Nat.mul_le_mul_left _ hdiv
  have hTle : T n Q 0 ≤ Q * (2 * n ^ 2 + 10 * n + 20)
      + (2 * n ^ 2 + 4 * n + 4) * (Q * Q) := by
    rw [hT]
    omega
  simp only [TR]
  exact Nat.add_le_add_right hTle _

end PhaseLoop
end PvsNP
