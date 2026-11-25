import PvsNP.OCat
import PvsNP.Chain1

/-!
# 复合机的「前缀无害」证书（`Good`）

串多台机器时，`run_oseq` 每次都要交出「`M` 到自己询问态之前都不停机、不询问」这个前提。
手写一遍就够累了，串五段要写五遍。这里把它打包成一个谓词，并证明**复合之后它还成立**：

* `OTM.Good O M c n`：`c` 跑 `n` 步为止，每一步都不停机、也不在 `M.ask`；
* `run_oseq_good`：`M` 有 `t` 步的证书、交接到 `N`、`N` 有 `jn` 步证书
  → 复合机有 `t + 1 + jn` 步的证书。

这样每加一段砖只需要证明「这一段自己跑的时候不出事」，不用管前面若干段。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

variable {Q₁ Q₂ Q₃ Γ : Type}

/-- 「跑 `n` 步为止都无害」：不停机、且不在询问态（= 交接点）。 -/
def OTM.Good [DecidableEq Q] (O : List Bool → Bool) (M : OTM Q Γ) (c : OCfg Q Γ) (n : ℕ) : Prop :=
  ∀ i < n, ¬ M.toTM.halted (M.orun O i c).cfg ∧ (M.orun O i c).cfg.state ≠ M.ask

/-- 交接后的落点（`run_oseq` 右半边用的那个配置）。 -/
def OSeq.handover (N : OTM Q₂ Γ) (c : OCfg Q₁ Γ) : OCfg Q₂ Γ :=
  ⟨⟨N.start, c.cfg.left, c.cfg.head, c.cfg.right⟩, c.buf⟩

namespace OSeqProof

variable [DecidableEq Q₁] [DecidableEq Q₂] (M : OTM Q₁ Γ) (N : OTM Q₂ Γ)

/-- 复合机在 `embR` 上的停机 ⟺ `N` 停机。 -/
theorem halted_embR_iff (c : OCfg Q₂ Γ) :
    (M.oseq N).toTM.halted (OSeq.embR (Q₁ := Q₁) c).cfg ↔ N.toTM.halted c.cfg := by
  constructor
  · rintro (h | h)
    · exact Or.inl (Sum.inr.inj h)
    · exact Or.inr (Sum.inr.inj h)
  · rintro (h | h)
    · exact Or.inl (congrArg Sum.inr h)
    · exact Or.inr (congrArg Sum.inr h)

/-- **证书拼接**：`M` 的 `t` 步证书 + 交接 + `N` 的 `jn` 步证书 → 复合机的证书。 -/
theorem run_oseq_good (hbl : M.blank = N.blank) (O : List Bool → Bool) (c : OCfg Q₁ Γ)
    (t : ℕ)
    (hpre : ∀ i < t, ¬ M.toTM.halted (M.orun O i c).cfg ∧
      (M.orun O i c).cfg.state ≠ M.ask)
    (hc : (M.orun O t c).cfg.state = M.ask)
    (jn : ℕ) (hR : OTM.Good O N (OSeq.handover N (M.orun O t c)) jn)
    (hstart : ¬ N.toTM.halted (OSeq.handover N (M.orun O t c)).cfg ∧
      (OSeq.handover N (M.orun O t c)).cfg.state ≠ N.ask) :
    OTM.Good O (M.oseq N) (OSeq.embL (Q₂ := Q₂) c) (t + 1 + jn) := by
  intro i hi
  by_cases hle : i ≤ t
  · rw [run_embL M N O c i (fun k hk => hpre k (by omega))]
    exact ⟨not_halted_inl M N _ _ _ _, not_ask_inl M N _⟩
  · have hi' : ∃ j, i = t + 1 + j ∧ j < jn := by
      refine ⟨i - (t + 1), by omega, by omega⟩
    obtain ⟨j, rfl, hj⟩ := hi'
    rw [run_oseq M N hbl O c t hpre hc j]
    refine ⟨?_, ?_⟩
    · intro h
      exact (hR j hj).1 ((halted_embR_iff M N _).1 h)
    · intro h
      exact (hR j hj).2 (Sum.inr.inj h)

/-- 复合机跑到第 `t+1+j` 步时的状态（`inr` 半边）。 -/
theorem run_oseq_state (hbl : M.blank = N.blank) (O : List Bool → Bool) (c : OCfg Q₁ Γ)
    (t : ℕ)
    (hpre : ∀ i < t, ¬ M.toTM.halted (M.orun O i c).cfg ∧
      (M.orun O i c).cfg.state ≠ M.ask)
    (hc : (M.orun O t c).cfg.state = M.ask) (j : ℕ) :
    ((M.oseq N).orun O (t + 1 + j) (OSeq.embL (Q₂ := Q₂) c)).cfg.state
      = Sum.inr ((N.orun O j (OSeq.handover N (M.orun O t c))).cfg.state) := by
  rw [run_oseq M N hbl O c t hpre hc j]
  rfl

end OSeqProof

end PvsNP

#print axioms PvsNP.OSeqProof.run_oseq_good
#print axioms PvsNP.OSeqProof.run_oseq_state
