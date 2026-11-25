import PvsNP.CountedChainOracle
import PvsNP.Reindex

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option linter.dupNamespace false
set_option linter.unusedVariables false

/-!
# 状态集重标定（OTM 版）+ `OracleP` 形状

`OracleP` 要求 `OTM (Fin k) (Fin m)`，而守卫机的状态集是 `QGuard d i = QsD d i ⊕ Unit`
（`Fin` 的和）。这里把 `Reindex.lean` 里 `TM.reindex` 的结论抬到 OTM 层：

* `OTM.reindex e`：`δ` 换回原名跑、`wr` 同理，`ask`/`yes`/`no` 跟着换名；
* `ostep` / `orun` / `oinit` 全部与重标定交换；
* 于是 `ODecidesInTime` 也跟着搬过去。

最后 `Fintype.equivFin` 给出 `QGuard d i ≃ Fin k`，得到 `OracleP` 要的形状。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial

variable {Q Q' Γ : Type}

/-- 带缓冲的配置换状态名。 -/
def OCfg.reindex (e : Q ≃ Q') (c : OCfg Q Γ) : OCfg Q' Γ := ⟨c.cfg.reindex e, c.buf⟩

@[simp]
theorem OCfg.reindex_buf (e : Q ≃ Q') (c : OCfg Q Γ) : (c.reindex e).buf = c.buf := rfl

@[simp]
theorem OCfg.reindex_state (e : Q ≃ Q') (c : OCfg Q Γ) :
    (c.reindex e).cfg.state = e c.cfg.state := rfl

/-- OTM 换状态名。 -/
def OTM.reindex [DecidableEq Q] [DecidableEq Q'] (e : Q ≃ Q') (M : OTM Q Γ) : OTM Q' Γ where
  toTM := M.toTM.reindex e
  ask := e M.ask
  yes := e M.yes
  no := e M.no
  wr := fun q' g => M.wr (e.symm q') g

namespace OTMProof

variable [DecidableEq Q] [DecidableEq Q'] (e : Q ≃ Q') (M : OTM Q Γ)

theorem reindex_halted_iff (c : OCfg Q Γ) :
    (M.reindex e).toTM.halted (c.reindex e).cfg ↔ M.toTM.halted c.cfg :=
  TM.reindex_halted_iff e M.toTM c.cfg

theorem reindex_ask (c : OCfg Q Γ) :
    (c.reindex e).cfg.state = (M.reindex e).ask ↔ c.cfg.state = M.ask := by
  show e c.cfg.state = e M.ask ↔ c.cfg.state = M.ask
  exact ⟨fun h => e.injective h, fun h => congrArg e h⟩

theorem reindex_answer (c : OCfg Q Γ) (b : Bool) :
    (M.reindex e).answer (c.reindex e) b = OCfg.reindex e (M.answer c b) := by
  cases b <;> rfl

theorem reindex_plain (c : OCfg Q Γ) :
    (M.reindex e).plain (c.reindex e) = OCfg.reindex e (M.plain c) := by
  obtain ⟨⟨s, l, a, r⟩, buf⟩ := c
  show (⟨(M.reindex e).toTM.step (⟨e s, l, a, r⟩ : Cfg Q' Γ),
      buf ++ ((M.reindex e).wr (e s) a).toList⟩ : OCfg Q' Γ) = _
  rw [show (M.reindex e).wr (e s) a = M.wr s a from by
    show M.wr (e.symm (e s)) a = M.wr s a
    rw [Equiv.symm_apply_apply]]
  rw [show (M.reindex e).toTM.step (⟨e s, l, a, r⟩ : Cfg Q' Γ)
      = (M.toTM.step ⟨s, l, a, r⟩).reindex e from
    TM.reindex_step e M.toTM ⟨s, l, a, r⟩]
  rfl

/-- `ostep` 交换图。 -/
theorem reindex_ostep (O : List Bool → Bool) (c : OCfg Q Γ) :
    (M.reindex e).ostep O (c.reindex e) = OCfg.reindex e (M.ostep O c) := by
  rw [OTM.ostep, OTM.ostep]
  by_cases h : M.toTM.halted c.cfg
  · rw [if_pos h, if_pos ((reindex_halted_iff e M c).2 h)]
  · rw [if_neg h, if_neg (fun hh => h ((reindex_halted_iff e M c).1 hh))]
    by_cases ha : c.cfg.state = M.ask
    · have hbuf : (c.reindex e).buf = c.buf := rfl
      rw [if_pos ha, if_pos ((reindex_ask e M c).2 ha), hbuf, reindex_answer]
    · rw [if_neg ha, if_neg (fun hh => ha ((reindex_ask e M c).1 hh)), reindex_plain]

/-- `orun` 交换图。 -/
theorem reindex_orun (O : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg Q Γ),
      (M.reindex e).orun O t (c.reindex e) = OCfg.reindex e (M.orun O t c)
  | 0, _ => rfl
  | t + 1, c => by
    show (M.reindex e).orun O t ((M.reindex e).ostep O (c.reindex e)) = _
    rw [reindex_ostep]
    exact reindex_orun O t _

theorem reindex_oinit (x : List Bool) :
    (M.reindex e).oinit x = OCfg.reindex e (M.oinit x) := by
  show (⟨(M.reindex e).toTM.init x, []⟩ : OCfg Q' Γ) = ⟨(M.toTM.init x).reindex e, []⟩
  rw [show (M.reindex e).toTM.init x = (M.toTM.init x).reindex e from
    TM.reindex_init e M.toTM x]

end OTMProof

/-- `ODecidesInTime` 沿状态重标定搬运。 -/
theorem ODecidesInTime.reindex [DecidableEq Q] [DecidableEq Q'] (e : Q ≃ Q') (M : OTM Q Γ)
    (A : List Bool → Bool) (L : Language) (T : ℕ → ℕ) (h : ODecidesInTime M A L T) :
    ODecidesInTime (M.reindex e) A L T := by
  intro x
  obtain ⟨hhalt, hiff⟩ := h x
  have hhalt' : (M.reindex e).toTM.halted
      ((M.reindex e).orun A (T x.length) ((M.reindex e).oinit x)).cfg := by
    rw [OTMProof.reindex_oinit, OTMProof.reindex_orun]
    exact (OTMProof.reindex_halted_iff e M _).2 hhalt
  refine ⟨hhalt', ?_⟩
  rw [OTMProof.reindex_oinit, OTMProof.reindex_orun]
  show (OCfg.reindex e ((M.orun A (T x.length) (M.oinit x)))).cfg.state = e M.accept ↔ x ∈ L
  exact ⟨fun hh => hiff.mp (e.injective hh), fun hh => congrArg e (hiff.mpr hh)⟩

/-- **`OracleP` 形状、真全称、状态集是 `Fin k`**：守卫机重标定到 `Fin k × Fin 5` 之后
就是一个正的 `OracleP` 成员（带多项式时间界）。 -/
theorem satTagGuard_oracleP_fin (d i : ℕ) (hd1 : 1 ≤ d) :
    ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (p : ℕ[X]),
      ODecidesInTime M tableOracle2 (tagLangGuard d i) (fun n => p.eval n) := by
  obtain ⟨p, hp⟩ := satTagGuard_ODecidesInTime d i hd1
  let e : QGuard d i ≃ Fin (Fintype.card (QGuard d i)) := Fintype.equivFin (QGuard d i)
  refine ⟨Fintype.card (QGuard d i), 5, OTM.reindex e (satTagGuard d i), p, ?_⟩
  have h5 : Γ₅ = Fin 5 := rfl
  rw [← h5] at *
  exact ODecidesInTime.reindex e (satTagGuard d i) tableOracle2 (tagLangGuard d i)
    (fun n => p.eval n) hp

/-- **接线完成**：`tagLangGuard d i`（空输入排除版 SAT 带标记语言）属于 `P^tableOracle2`。 -/
theorem tagLangGuard_mem_oracleP (d i : ℕ) (hd1 : 1 ≤ d) :
    tagLangGuard d i ∈ OracleP tableOracle2 := by
  obtain ⟨k, m, M, p, h⟩ := satTagGuard_oracleP_fin d i hd1
  exact ⟨k, m, M, p, h⟩

#print axioms PvsNP.tagLangGuard_mem_oracleP
#print axioms PvsNP.OTMProof.reindex_orun
#print axioms PvsNP.satTagGuard_oracleP_fin

end PvsNP
