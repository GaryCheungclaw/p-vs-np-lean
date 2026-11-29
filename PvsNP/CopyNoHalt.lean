/-
E9 · `copyRun` / `writeBack` 的不停机（把 E8 剩下的 `hSafe` 一格补上）

E8（`PvsNP/CopyFinish.lean`）把 `cleanUp` 接在 `writeBack` 后面，唯一没自动化的是
`writeBackClean_run` 的 `hSafe`：`writeBack`（`navL ▸ copyRun`）在自己那
`writeBackSteps W k` 步里不停机。

本文件补两件事：

* `copyRun_noHalt`：`copyRun` 整趟（`k+2 ≤ pad`）的每一个严格前缀都不在 `8`/`9`。
  这一格**不必重证** —— `PvsNP/StepA.lean` §3 已经为同一台机、同一个入口证过
  `StepA.copyRun_run_state`（`cr_toSep`/`cr_skipY`/`cr_skipToZ`/`cr_backToX`/
  `cr_fold_safe`/`cr_finish_safe`/`cr_restore` 拼出来的）。这里只是把它搬到
  `copySteps` 这个口径下（`copySteps = writeValueSteps`，`rfl` 级）。
* `writeBack_noHalt`：`writeBack = navL.seq copyRun` 整段的停机账。
  三段：`navL` 段（`(W-1)+3` 步，`WriteBack.writeBack_safe`）、`1` 步交接
  （`Sum.inl 2 → Sum.inr 0`）、`copyRun` 段（交给 `copyRun_noHalt`）。
  复合机状态是 `Sum.inl _` 的段用 `TM.seq_run_inl_from` 同步；`Sum.inr _` 的段
  用 `EnumLoop.seq_run_inr_any` 同步；两种情况的 `≠ Sum.inr 8/9` 分别靠
  `Sum.noConfusion` 和 `Sum.inr.injEq`。
* `writeBackClean_run'`：E8 `writeBackClean_run` 的**无条件版**（`hSafe` 自动了）。

判据：零抱歉、无新 axiom（只 propext / Quot.sound / Classical.choice）。
-/
import PvsNP.CopyFinish
import PvsNP.WriteBack
import PvsNP.StepA

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false

namespace PvsNP
namespace CopyNoHalt

open PvsNP Lookup Lookup.CfgCodec

/-! ## 1. `copyRun`：步数口径 -/

/-- `copyRun` 的闭式步数（= `WriteBack.writeValueSteps`）。 -/
def copySteps (k pad : ℕ) : ℕ := (k + 1) * (2 * pad + 8) + (pad + 2 * k + 8)

theorem copySteps_eq_writeValueSteps (k pad : ℕ) :
    copySteps k pad = WriteBack.writeValueSteps k pad := rfl

/-- **`copyRun_noHalt`**：整趟（`k+2 ≤ pad`）的每一个严格前缀都不在 `8`（接受）/ `9`（拒绝）。
入口 = `writeBack` 里 `copyRun` 那段的入口（头在 `x` 上）。 -/
theorem copyRun_noHalt (k pad : ℕ) (L R : List ΓL) (hpad : k + 2 ≤ pad) :
    ∀ t < copySteps k pad,
      (StepWrite.copyRun.run t
        ⟨(0 : Fin 10), L, x,
          List.replicate pad w ++ (s :: (List.replicate (k + 1) o ++ (z :: R)))⟩).state
        ≠ (8 : Fin 10)
      ∧ (StepWrite.copyRun.run t
        ⟨(0 : Fin 10), L, x,
          List.replicate pad w ++ (s :: (List.replicate (k + 1) o ++ (z :: R)))⟩).state
        ≠ (9 : Fin 10) := by
  intro t ht
  have ht' : t ≤ (k + 1) * (2 * pad + 8) + (pad + 2 * k + 8) - 1 := by
    rw [copySteps] at ht
    omega
  exact StepA.copyRun_run_state k pad L R hpad t ht'

#print axioms PvsNP.CopyNoHalt.copyRun_noHalt

/-! ## 2. `writeBack = navL ▸ copyRun`：整段不停机 -/

open PvsNP.WriteBack

/-- **`writeBack_noHalt`**：`writeBack` 在自己那 `writeBackSteps W k` 步里不停机
（即 `≠ writeBack.accept`、`≠ writeBack.reject`）。E8 `writeBackClean_run` 的 `hSafe`。 -/
theorem writeBack_noHalt (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL) :
    ∀ i < writeBackSteps W k,
      (writeBack.run i ⟨writeBack.start,
        s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩).state ≠ writeBack.accept
      ∧ (writeBack.run i ⟨writeBack.start,
        s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩).state ≠ writeBack.reject := by
  -- 把 `writeBack.start` 换成字面 `Sum.inl 0`、两个出口换成 `Sum.inr 8/9`
  have hc0 : (⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
      List.replicate k o ++ (z :: R)⟩ : Cfg (Fin 4 ⊕ Fin 10) ΓL)
      = ⟨Sum.inl (0 : Fin 4), s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩ := rfl
  have hacc : writeBack.accept = (Sum.inr (8 : Fin 10) : Fin 4 ⊕ Fin 10) := rfl
  have hrej : writeBack.reject = (Sum.inr (9 : Fin 10) : Fin 4 ⊕ Fin 10) := rfl
  intro i hi
  rw [hc0, hacc, hrej]
  rw [show writeBack = navL.seq writeValue from rfl]
  rcases Nat.lt_or_ge i ((W - 1) + 3 + 1) with hlt | hge
  · -- 还在 `navL` 段（含交接前一刻）：状态是 `Sum.inl _`
    have hinl := TM.seq_run_inl_from navL writeValue
      (⟨(0 : Fin 4), s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩ : Cfg (Fin 4) ΓL) i
      (fun j hj => writeBack_safe W k hW L R j (by omega))
    rw [hinl]
    refine ⟨?_, ?_⟩ <;> simp
  · -- 已经进了 `copyRun` 段
    obtain ⟨j, rfl⟩ : ∃ j, i = ((W - 1) + 3 + 1) + j :=
      ⟨i - ((W - 1) + 3 + 1), by omega⟩
    have hi' : j < copySteps k (W - 1) := by
      have h2 : writeBackSteps W k = (W - 1) + 3 + 1 + copySteps k (W - 1) := rfl
      rw [h2] at hi
      omega
    -- `navL` 段的落点（`Sum.inl 2`，头在 `x`）
    have hU : ∀ c ∈ List.replicate (W - 1) w, c ≠ s ∧ c ≠ x := by
      intro c hc
      rw [List.mem_replicate] at hc
      obtain ⟨-, rfl⟩ := hc
      exact ⟨by decide, by decide⟩
    have hnavL := navL_run (List.replicate (W - 1) w) hU L o (by decide) (by decide)
      (List.replicate k o ++ (z :: R))
    rw [List.reverse_replicate, List.length_replicate, List.cons_append] at hnavL
    have hmid : (navL.seq writeValue).run ((W - 1) + 3)
        ⟨Sum.inl (0 : Fin 4), s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩
        = ⟨Sum.inl (2 : Fin 4), s :: L, x,
            List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩ :=
      (TM.seq_run_inl_from navL writeValue
        (⟨(0 : Fin 4), s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩ : Cfg (Fin 4) ΓL) ((W - 1) + 3)
        (writeBack_safe W k hW L R)).trans (by rw [hnavL])
    -- 1 步交接：`Sum.inl 2 → Sum.inr 0`
    have hstep : (navL.seq writeValue).run ((W - 1) + 3 + 1)
        ⟨Sum.inl (0 : Fin 4), s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩
        = ⟨Sum.inr (0 : Fin 10), s :: L, x,
            List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩ := by
      rw [show (W - 1) + 3 + 1 = ((W - 1) + 3) + 1 from rfl, TM.run_succ, hmid]
      exact TM.seq_step_accept (M := navL) (N := writeValue) (l := s :: L) (a := x)
        (r := List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R)))
    -- `copyRun` 段跑 `j` 步
    have hrun : (navL.seq writeValue).run (((W - 1) + 3 + 1) + j)
        ⟨Sum.inl (0 : Fin 4), s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩
        = ⟨Sum.inr (StepWrite.copyRun.run j
            ⟨(0 : Fin 10), s :: L, x,
              List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩).state,
            (StepWrite.copyRun.run j
              ⟨(0 : Fin 10), s :: L, x,
                List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩).left,
            (StepWrite.copyRun.run j
              ⟨(0 : Fin 10), s :: L, x,
                List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩).head,
            (StepWrite.copyRun.run j
              ⟨(0 : Fin 10), s :: L, x,
                List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩).right⟩ := by
      rw [TM.run_add, hstep]
      exact EnumLoop.seq_run_inr_any (M := navL) (N := writeValue) (by rfl)
        (⟨(0 : Fin 10), s :: L, x,
          List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩ : Cfg (Fin 10) ΓL) j
    -- 入口 `o :: o^k` 归一成 `o^(k+1)`
    have hcc : (⟨(0 : Fin 10), s :: L, x,
        List.replicate (W - 1) w ++ s :: o :: (List.replicate k o ++ (z :: R))⟩
        : Cfg (Fin 10) ΓL)
        = ⟨(0 : Fin 10), s :: L, x,
            List.replicate (W - 1) w ++ (s :: (List.replicate (k + 1) o ++ (z :: R)))⟩ := by
      rw [List.replicate_succ, List.cons_append]
    rw [hcc] at hrun
    rw [hrun]
    obtain ⟨h8, h9⟩ := copyRun_noHalt k (W - 1) (s :: L) R hW j hi'
    refine ⟨?_, ?_⟩
    · intro hh; exact h8 (by simpa using hh)
    · intro hh; exact h9 (by simpa using hh)

#print axioms PvsNP.CopyNoHalt.writeBack_noHalt

/-! ## 3. 回填：`writeBackClean_run` 的无条件版 -/

open PvsNP.CopyFinish

/-- **`writeBackClean_run'`**：E8 `writeBackClean_run` 去掉 `hSafe`
（`navL ▸ copyRun ▸ cleanUp` 整趟，入口 = E7 `writeBack_run` 的入口）。 -/
theorem writeBackClean_run' (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL) :
    writeBackClean.run (writeBackSteps W k + 1 + (W + 2))
      ⟨writeBackClean.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩
      = ⟨Sum.inr (2 : Fin 4), List.replicate (k + 1) o ++ (s :: L), z,
          List.replicate (W - k - 2) w ++ List.replicate (k + 3) z ++ R⟩ :=
  writeBackClean_run W k hW L R (writeBack_noHalt W k hW L R)

#print axioms PvsNP.CopyNoHalt.writeBackClean_run'

end CopyNoHalt
end PvsNP
