/-
# D31：`singleTM2` 拼装地基（switch 步 + 有界 hsafe 版 run）

本文件（新增，不改任何已有 `.lean`）：

1. **`switch_step`**：一个通用引理——若 `singleδ2` 在状态 `q` 上给的是
   `(q', g, Dir.stay)` 且 `q` 不是停机态，则 `singleTM2` 一步 = 只换状态、带子不动。
   8 条相间接接（mulU→rm1、rm1→addU、addU→rm2、rm2→cross 及两条 reject）
   都从 `SingleFix` 的 `switch_*` 直接实例化，不再各写一遍 `TM.step` 展开。
2. **`run_shift2_upto`**：D30 的 `run_shift2` 要求 `hsafe : ∀ j`（无条件），
   但那只在「机器永不进 accept」时才能满足。本文件给**有界版**
   `hsafe : ∀ j, j ≤ k → …`，并证 `hsafe_all_false`：D30 那种无条件的 `hsafe`
   在 `j = mulSteps` 处**必假**（`mulU_run` 的出口状态就是 `accept = 9`）。
   ⇒ 下一棒接相必须用有界版，`k = mulSteps a b` 为止。

零 sorry / 零 admit。
-/
import PvsNP.SingleFix

namespace PvsNP
namespace SingleChain

open PvsNP.HeadTM3
open PvsNP.SingleFix

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

/-! ## 1. 通用 switch 步（`Dir.stay` ⇒ 带子不动，只换状态） -/

theorem switch_step (n c q q' : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (hq : q ≠ 70 + c + n)
    (hδ : singleδ2 n c q a = (q', a, Dir.stay)) :
    (singleTM2 n c).step ⟨q, l, a, r⟩ = ⟨q', l, a, r⟩ := by
  have hh : ¬ (singleTM2 n c).halted ⟨q, l, a, r⟩ := by
    intro h
    rw [TM.halted] at h
    exact h.elim (fun he => hq he) (fun he => hq he)
  simp only [TM.step, hh, if_false]
  show (singleTM2 n c).move (singleδ2 n c q a).1 l (singleδ2 n c q a).2.1 r
    (singleδ2 n c q a).2.2 = ⟨q', l, a, r⟩
  rw [hδ]
  rfl

/-! ## 2. 六条相接实例（两条 reject 也走同一条 `switch_step`） -/

theorem switch_step_mulU (n c : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (singleTM2 n c).step ⟨9, l, a, r⟩ = ⟨40, l, a, r⟩ :=
  switch_step n c 9 40 l a r (by omega) (switch_mulU2 n c a)

theorem switch_step_rm1 (n c : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (singleTM2 n c).step ⟨32, l, a, r⟩ = ⟨43 + c, l, a, r⟩ :=
  switch_step n c 32 (43 + c) l a r (by omega) (switch_rm1_2 n c a)

theorem switch_step_rm1_rej (n c : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (singleTM2 n c).step ⟨33, l, a, r⟩ = ⟨70 + c + n, l, a, r⟩ :=
  switch_step n c 33 (70 + c + n) l a r (by omega) (switch_rm1_rej2 n c a)

theorem switch_step_addU (n c : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (singleTM2 n c).step ⟨52 + c, l, a, r⟩ = ⟨62 + c, l, a, r⟩ :=
  switch_step n c (52 + c) (62 + c) l a r (by omega) (switch_addU2 n c a)

theorem switch_step_rm2 (n c : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (singleTM2 n c).step ⟨54 + c, l, a, r⟩ = ⟨65 + c + n, l, a, r⟩ :=
  switch_step n c (54 + c) (65 + c + n) l a r (by omega) (switch_rm2_2 n c hc hn a)

theorem switch_step_rm2_rej (n c : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (singleTM2 n c).step ⟨55 + c, l, a, r⟩ = ⟨70 + c + n, l, a, r⟩ :=
  switch_step n c (55 + c) (70 + c + n) l a r (by omega) (switch_rm2_rej2 n c a)

/-! ## 3. D30 的无条件 `hsafe` 必假（`j = mulSteps` 处状态就是 `accept`） -/

theorem hsafe_all_false :
    ¬ (∀ j, (MulU.mulU.run j (cfH 0 [] [hx, hz])).state < 31
        ∧ (MulU.mulU.run j (cfH 0 [] [hx, hz])).state ≠ MulU.mulU.accept
        ∧ (MulU.mulU.run j (cfH 0 [] [hx, hz])).state ≠ MulU.mulU.reject) := by
  intro h
  have hstate : (MulU.mulU.run (MulU.mulSteps 0 0) (cfH 0 [] [hx, hz])).state
      = MulU.mulU.accept := by
    rw [MulU.mulU_run_0_0]
    simp [MulU.mulU, cfH]
  exact (h (MulU.mulSteps 0 0)).2.1 hstate

/-! ## 4. 有界 `hsafe` 版相间 run（`run_shift2` 的 `∀ j ≤ k` 版） -/

theorem run_shift2_upto (M : TM ℕ ΓH) (hbl : M.blank = hz) (n c o bnd : ℕ)
    (hbnd : bnd ≤ 70 + c + n)
    (hδ : ∀ (q : ℕ) (g : ΓH), o + q < bnd → o + (M.δ q g).1 < bnd →
      q ≠ M.accept → q ≠ M.reject →
      singleδ2 n c (o + q) g = (o + (M.δ q g).1, (M.δ q g).2.1, (M.δ q g).2.2))
    (hbd : ∀ (q : ℕ) (g : ΓH), o + q < bnd → q ≠ M.accept → q ≠ M.reject →
      o + (M.δ q g).1 < bnd)
    (k : ℕ) (q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (hb : o + q < bnd)
    (hsafe : ∀ j, j ≤ k → o + (M.run j ⟨q, l, a, r⟩).state < bnd
      ∧ (M.run j ⟨q, l, a, r⟩).state ≠ M.accept
      ∧ (M.run j ⟨q, l, a, r⟩).state ≠ M.reject) :
    (singleTM2 n c).run k ⟨o + q, l, a, r⟩
      = ⟨o + (M.run k ⟨q, l, a, r⟩).state, (M.run k ⟨q, l, a, r⟩).left,
         (M.run k ⟨q, l, a, r⟩).head, (M.run k ⟨q, l, a, r⟩).right⟩ := by
  induction k generalizing q l a r with
  | zero => rfl
  | succ k ih =>
    have h0 := hsafe 0 (by omega)
    have hstem : (singleTM2 n c).step ⟨o + q, l, a, r⟩
        = ⟨o + (M.step ⟨q, l, a, r⟩).state, (M.step ⟨q, l, a, r⟩).left,
           (M.step ⟨q, l, a, r⟩).head, (M.step ⟨q, l, a, r⟩).right⟩ :=
      step_shift2 M hbl n c o bnd hbnd hδ q l a r hb
        (hbd q a hb h0.2.1 h0.2.2) h0.2.1 h0.2.2
    rw [show k + 1 = 1 + k from by omega, TM.run_add (m := 1),
      show (singleTM2 n c).run 1 ⟨o + q, l, a, r⟩ = (singleTM2 n c).step ⟨o + q, l, a, r⟩
        from rfl, hstem]
    have hstep_run : ∀ j, M.run j (M.step ⟨q, l, a, r⟩) = M.run (j + 1) ⟨q, l, a, r⟩ := by
      intro j
      have hh := TM.run_add (M := M) 1 j ⟨q, l, a, r⟩
      rw [show 1 + j = j + 1 from by omega] at hh
      exact hh.symm
    have hb' : o + (M.step ⟨q, l, a, r⟩).state < bnd := (hsafe 1 (by omega)).1
    have hsafe' : ∀ j, j ≤ k → o + (M.run j (M.step ⟨q, l, a, r⟩)).state < bnd
        ∧ (M.run j (M.step ⟨q, l, a, r⟩)).state ≠ M.accept
        ∧ (M.run j (M.step ⟨q, l, a, r⟩)).state ≠ M.reject := by
      intro j hj
      rw [hstep_run j]
      exact hsafe (j + 1) (by omega)
    have key := ih (M.step ⟨q, l, a, r⟩).state (M.step ⟨q, l, a, r⟩).left
      (M.step ⟨q, l, a, r⟩).head (M.step ⟨q, l, a, r⟩).right hb' hsafe'
    rw [key, hstep_run k, show 1 + k = k + 1 from by omega]

/-- 有界版 `mulU` 实例（模板：其余三相同形）。 -/
theorem run_upto_mulU (n c k q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (hq : q < 31)
    (hsafe : ∀ j, j ≤ k → (MulU.mulU.run j ⟨q, l, a, r⟩).state < 31
      ∧ (MulU.mulU.run j ⟨q, l, a, r⟩).state ≠ MulU.mulU.accept
      ∧ (MulU.mulU.run j ⟨q, l, a, r⟩).state ≠ MulU.mulU.reject) :
    (singleTM2 n c).run k ⟨q, l, a, r⟩
      = ⟨(MulU.mulU.run k ⟨q, l, a, r⟩).state, (MulU.mulU.run k ⟨q, l, a, r⟩).left,
         (MulU.mulU.run k ⟨q, l, a, r⟩).head, (MulU.mulU.run k ⟨q, l, a, r⟩).right⟩ := by
  have h := run_shift2_upto MulU.mulU rfl n c 0 31 (by omega)
    (fun q g hb hr h1 h2 => by
      have hs := step_mulU2 n c q (by omega) (fun h => h1 h) g (by omega)
      simpa using hs)
    (fun q g hb h1 h2 => by
      have := mulUδ_lt q g (by omega)
      omega)
    k q l a r (by omega)
    (fun j hj => by
      have hj' := hsafe j hj
      exact ⟨by omega, hj'.2.1, hj'.2.2⟩)
  simpa using h

end SingleChain
end PvsNP
