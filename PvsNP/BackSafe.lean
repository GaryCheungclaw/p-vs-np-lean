import PvsNP.StepBack

/-!
# T3 阶段 4c 的「中途不停机」不变式（回锚点 `backToSep`）

`PvsNP.Seq` 的 `seq_run_accept` 要把多台机器串起来，前提是每一台在**到达接受态之前
每一步都没有停机**（`state ≠ accept ∧ state ≠ reject`）。本文件为回锚点机
`StepBack.backToSep` 证明这类不变式：

* `backToSep` 只有 3 个状态：`0` 搜索 `s`、`1` 接受、`2` 拒绝；
* 从 `⟨0, A'' ++ b :: s :: L, g, R⟩` 出发（`A''`、`b`、`g` 里都没有 `s`），
  前 `|A''| + 2` 步状态恒为 `0`；
* 于是 `|A''| + 2` 步之内既不是 `1` 也不是 `2`。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace BackSafe

open PvsNP Lookup

/-! ## 0. 状态编号的小事实 -/

theorem fin3_zero_ne_one : ((0 : Fin 3)) ≠ 1 := by decide
theorem fin3_zero_ne_two : ((0 : Fin 3)) ≠ 2 := by decide

/-! ## 1. 搜索态：前 `|A''| + 2` 步状态恒为 `0` -/

/-- **核心不变式**：从 `⟨0, A'' ++ b :: s :: L, g, R⟩` 出发，走 `|A''| + 2` 步之内
状态一直是 `0`（还没碰到 `s`）。 -/
theorem backToSep_run_zero : ∀ (A'' : List ΓL) (b : ΓL) (L R : List ΓL) (g : ΓL) (i : ℕ),
    (∀ c ∈ A'', c ≠ s) → g ≠ s → b ≠ s → i ≤ A''.length + 2 →
    (StepBack.backToSep.run i ⟨0, A'' ++ b :: s :: L, g, R⟩).state = (0 : Fin 3)
  | [], b, L, R, g, i, _, hg, hb, hi => by
    simp only [List.nil_append]
    have hi' : i ≤ 2 := by simpa using hi
    have h1 : StepBack.backToSep.run 1 ⟨0, b :: s :: L, g, R⟩ = ⟨0, s :: L, b, g :: R⟩ :=
      StepBack.back_step b (s :: L) g R hg
    have h2 : StepBack.backToSep.run 1 ⟨0, s :: L, b, g :: R⟩ = ⟨0, L, s, b :: g :: R⟩ :=
      StepBack.back_step s L b (g :: R) hb
    have htwo : StepBack.backToSep.run 2 ⟨0, b :: s :: L, g, R⟩ =
        ⟨0, L, s, b :: g :: R⟩ := by
      show StepBack.backToSep.run (1 + 1) ⟨0, b :: s :: L, g, R⟩ =
        ⟨0, L, s, b :: g :: R⟩
      rw [TM.run_add, h1, h2]
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · rfl
    · rw [h1]
    · rw [htwo]
  | c :: A'', b, L, R, g, i, hA, hg, hb, hi => by
    have hc : c ≠ s := hA c (by simp)
    have hA' : ∀ d ∈ A'', d ≠ s := fun d hd => hA d (by simp [hd])
    have hstep : StepBack.backToSep.run 1 ⟨0, (c :: A'') ++ b :: s :: L, g, R⟩
        = ⟨0, A'' ++ b :: s :: L, c, g :: R⟩ :=
      StepBack.back_step c (A'' ++ b :: s :: L) g R hg
    rcases i with _ | j
    · rfl
    · have hj : j ≤ A''.length + 2 := by
        simp only [List.length_cons] at hi
        omega
      rw [show j + 1 = 1 + j by omega, TM.run_add, hstep]
      exact backToSep_run_zero A'' b L (g :: R) c j hA' hc hb hj

/-! ## 2. 给 `seq` 用的陈述 -/

/-- **阶段 4c（回锚点）的不停机不变式**：到接受态之前不停机。
`backToSep` 的 `start = 0`、`accept = 1`、`reject = 2`，前 `|A''| + 2` 步状态恒为 `0`。 -/
theorem backToSep_run_state (A'' : List ΓL) (b : ΓL) (L R : List ΓL) (g : ΓL)
    (hA : ∀ c ∈ A'', c ≠ s) (hg : g ≠ s) (hb : b ≠ s) (i : Nat)
    (hi : i ≤ A''.length + 2) :
    (StepBack.backToSep.run i ⟨0, A'' ++ b :: s :: L, g, R⟩).state ≠ 1 ∧
    (StepBack.backToSep.run i ⟨0, A'' ++ b :: s :: L, g, R⟩).state ≠ 2 := by
  have h : (StepBack.backToSep.run i ⟨0, A'' ++ b :: s :: L, g, R⟩).state = (0 : Fin 3) :=
    backToSep_run_zero A'' b L R g i hA hg hb hi
  constructor
  · rw [h]; exact fin3_zero_ne_one
  · rw [h]; exact fin3_zero_ne_two

#print axioms PvsNP.BackSafe.backToSep_run_zero
#print axioms PvsNP.BackSafe.backToSep_run_state

end BackSafe
end PvsNP
