import PvsNP.OCatGood
import PvsNP.TuringMachine

/-!
# 从「终点没停机」反推「前面都没停机」

砖们的运行定理大多只给**终点**（`∃ k, run k c = ...`），可是抬成 OTM 交接时
`TM.toOTM_run` 需要的是**每一步**都没停机。这一节把这个缺口补成通用引理：

* `TM.not_halted_run_le`：`run k` 没停机 → 所有 `i ≤ k` 的 `run i` 都没停机。
  靠 `TM.step_of_halted`（停机后一步是恒等）反证；
* `TM.toOTM_good`：于是纯 TM 的终点定理直接给出 `OTM.Good`（`ask = accept`，
  所以「状态 = ask」本身就是停机，自动排除）。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

variable {Q Γ : Type} [DecidableEq Q]

namespace TM

/-- 停机后永不再变：`run k` 不停机 ⇒ 任何 `i ≤ k` 的 `run i` 也不停机。 -/
theorem not_halted_run_le (K : TM Q Γ) {c : Cfg Q Γ} {k i : ℕ} (hi : i ≤ k)
    (hk : ¬ K.halted (K.run k c)) : ¬ K.halted (K.run i c) := by
  intro hh
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [TM.run_add, TM.run_of_halted K hh] at hk
  exact hk hh

/-- 纯 TM 抬成 OTM 后的「前缀无害」证书：终点没停机就够了。 -/
theorem toOTM_good (K : TM Q Γ) (O : List Bool → Bool) (c : OCfg Q Γ) {k : ℕ}
    (hk : ¬ K.halted (K.run k c.cfg)) : OTM.Good O K.toOTM c k := by
  intro i hi
  have hnh : ∀ j < i, ¬ K.halted (K.run j c.cfg) :=
    fun j hj => TM.not_halted_run_le K (by omega) hk
  rw [TM.toOTM_run K O c i hnh]
  refine ⟨TM.not_halted_run_le K (by omega) hk, ?_⟩
  intro h
  exact TM.not_halted_run_le K (by omega) hk (Or.inl h)

end TM

/-! ## 第一次到达询问态的那一步

串砖时 `run_oseq` 要的是「`t` 是**第一次**到达 `M.ask` 的那一步，之前既不停机也不询问」。
这件事不需要任何轨迹细节：只要已知**终点**的状态是 `M.ask`，取「状态首次等于 `ask`」的
最小步数就自动满足两条 —— 因为 OTM 在停机格局上一步是恒等（`orun_of_halted`），
提前停机就再也到不了 `ask`。 -/

/-- **首次询问态**：已知某步 `K` 的状态是 `M.ask`，就存在 `k ≤ K`：
第 `k` 步状态是 `ask`，且 `k` 之前每一步都不停机、不在 `ask`。 -/
theorem OTM.exists_first_ask {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (O : List Bool → Bool) {c : OCfg Q Γ} {K : ℕ}
    (hK : (M.orun O K c).cfg.state = M.ask) :
    ∃ k ≤ K, OTM.Good O M c k ∧ (M.orun O k c).cfg.state = M.ask := by
  have hex : ∃ k, (M.orun O k c).cfg.state = M.ask := ⟨K, hK⟩
  refine ⟨Nat.find hex, Nat.find_le hK, ?_, Nat.find_spec hex⟩
  intro i hi
  have hle : i ≤ K := le_trans (le_of_lt hi) (Nat.find_le hK)
  -- 若第 `i` 步已停机，则此后格局不再变，于是第 `K` 步的格局与第 `i` 步相同
  have hfreeze : ∀ hhalt : M.toTM.halted (M.orun O i c).cfg,
      (M.orun O K c).cfg = (M.orun O i c).cfg := by
    intro hhalt
    have h1 : M.orun O (i + (K - i)) c = M.orun O (K - i) (M.orun O i c) :=
      OTM.orun_add M O i (K - i) c
    rw [Nat.add_sub_of_le hle, M.orun_of_halted O hhalt (K - i)] at h1
    exact congrArg OCfg.cfg h1
  refine ⟨?_, ?_⟩
  · intro hhalt
    have hst : (M.orun O i c).cfg.state = M.ask := by
      rw [← (congrArg Cfg.state (hfreeze hhalt))]; exact hK
    exact Nat.find_min hex hi hst
  · exact Nat.find_min hex hi


/-! ## 终点在询问态时，把「首次询问」换回具体步数

两种情形覆盖全部砖：

* **询问态与停机态不同**（`emit` / `bitsEmit` / `padQuery` / `tagEmit`：`ask ≠ accept, reject`，
  `yes = accept`，`no = reject`）：第 `k` 步一旦进 `ask`，下一步必被 oracle 回答成
  `yes`/`no` = 停机态，之后冻结 → 所以「首次询问」只能是第 `K` 步本身；
* **询问态就是停机态**（`stepL` / `rwToStart`：`ask = accept = reject`）：第 `k` 步直接停机，
  冻结之后格局与第 `K` 步相同 —— 所以拿第 `k` 步的格局当终点用就行。
-/

/-- **情形一**：`ask` 与停机态不同 → 终点的步数就是首次询问的步数。 -/
theorem OTM.good_of_endpoint_ask {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (O : List Bool → Bool) {c : OCfg Q Γ} {K : ℕ}
    (hask : M.ask ≠ M.accept) (hask' : M.ask ≠ M.reject)
    (hyes : M.yes = M.accept) (hno : M.no = M.reject)
    (hK : (M.orun O K c).cfg.state = M.ask) :
    OTM.Good O M c K := by
  obtain ⟨k, hkK, hG, hAk⟩ := OTM.exists_first_ask M O hK
  have hk : k = K := by
    by_contra hne
    have hlt : k < K := lt_of_le_of_ne hkK hne
    have hnh : ¬ M.toTM.halted (M.orun O k c).cfg := by
      rintro (h | h)
      · exact hask (hAk.symm.trans h)
      · exact hask' (hAk.symm.trans h)
    have hstep : M.ostep O (M.orun O k c) = M.answer (M.orun O k c) (O (M.orun O k c).buf) := by
      rw [OTM.ostep, if_neg hnh, if_pos hAk]
    have hhalt1 : M.toTM.halted (M.orun O (k + 1) c).cfg := by
      rw [OTM.orun_succ, hstep]
      by_cases hb : O (M.orun O k c).buf = true
      · left; show (if (O (M.orun O k c).buf) then M.yes else M.no) = M.accept
        rw [if_pos hb, hyes]
      · right; show (if (O (M.orun O k c).buf) then M.yes else M.no) = M.reject
        rw [if_neg hb, hno]
    have hfr : M.orun O K c = M.orun O (k + 1) c := by
      have h1 : M.orun O ((k + 1) + (K - (k + 1))) c
          = M.orun O (K - (k + 1)) (M.orun O (k + 1) c) :=
        OTM.orun_add M O (k + 1) (K - (k + 1)) c
      rw [Nat.add_sub_of_le (by omega), M.orun_of_halted O hhalt1 (K - (k + 1))] at h1
      exact h1
    have hst : (M.orun O (k + 1) c).cfg.state = M.ask := by
      rw [← hfr]; exact hK
    rw [OTM.orun_succ, hstep] at hst
    by_cases hb : O (M.orun O k c).buf = true
    · refine hask ?_
      have h1 : (M.answer (M.orun O k c) (O (M.orun O k c).buf)).cfg.state = M.accept := by
        show (if (O (M.orun O k c).buf) then M.yes else M.no) = M.accept
        rw [if_pos hb, hyes]
      exact hst.symm.trans h1
    · refine hask' ?_
      have h1 : (M.answer (M.orun O k c) (O (M.orun O k c).buf)).cfg.state = M.reject := by
        show (if (O (M.orun O k c).buf) then M.yes else M.no) = M.reject
        rw [if_neg hb, hno]
      exact hst.symm.trans h1
  rw [hk] at hG
  exact hG

/-- **情形二**：`ask = accept`（进 `ask` 即停机）→ 首次询问那一步的格局就是终点。 -/
theorem OTM.eq_of_first_ask_halt {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (O : List Bool → Bool) {c c' : OCfg Q Γ} {K : ℕ}
    (hacc : M.ask = M.accept) (hE : M.orun O K c = c')
    (hK : c'.cfg.state = M.ask) :
    ∃ k ≤ K, OTM.Good O M c k ∧ M.orun O k c = c' := by
  have hK' : (M.orun O K c).cfg.state = M.ask := by rw [hE]; exact hK
  obtain ⟨k, hkK, hG, hAk⟩ := OTM.exists_first_ask M O hK'
  refine ⟨k, hkK, hG, ?_⟩
  have hhalt : M.toTM.halted (M.orun O k c).cfg := Or.inl (hAk.trans hacc)
  have h1 : M.orun O (k + (K - k)) c = M.orun O (K - k) (M.orun O k c) :=
    OTM.orun_add M O k (K - k) c
  rw [Nat.add_sub_of_le hkK, M.orun_of_halted O hhalt (K - k)] at h1
  rw [← h1]; exact hE

/-- **TM 版**：终点在 `accept`（且 `reject = accept`）→ 取首次到达的那一步，之前都未停机。 -/
theorem TM.exists_run_first_accept {Q Γ : Type} [DecidableEq Q] (K : TM Q Γ)
    {c c' : Cfg Q Γ} {N : ℕ} (hrej : K.reject = K.accept)
    (hN : K.run N c = c') (hacc : c'.state = K.accept) :
    ∃ k ≤ N, K.run k c = c' ∧ ∀ i < k, ¬ K.halted (K.run i c) := by
  have hex : ∃ k, (K.run k c).state = K.accept := ⟨N, by rw [hN]; exact hacc⟩
  have hkst : (K.run (Nat.find hex) c).state = K.accept := Nat.find_spec hex
  have hNacc : (K.run N c).state = K.accept := by rw [hN]; exact hacc
  have hhalt : K.halted (K.run (Nat.find hex) c) := Or.inl hkst
  have hfr : K.run N c = K.run (Nat.find hex) c := by
    have h1 : K.run (Nat.find hex + (N - Nat.find hex)) c
        = K.run (N - Nat.find hex) (K.run (Nat.find hex) c) :=
      TM.run_add (M := K) (Nat.find hex) (N - Nat.find hex) c
    rw [Nat.add_sub_of_le (Nat.find_le hNacc), TM.run_of_halted K hhalt] at h1
    exact h1
  refine ⟨Nat.find hex, Nat.find_le hNacc, by rw [← hfr]; exact hN, ?_⟩
  intro i hi hh
  have hst : (K.run i c).state = K.accept := by
    rcases hh with h | h
    · exact h
    · rw [hrej] at h; exact h
  exact Nat.find_min hex hi hst

end PvsNP

#print axioms PvsNP.TM.not_halted_run_le
#print axioms PvsNP.OTM.exists_first_ask
#print axioms PvsNP.TM.toOTM_good
#print axioms PvsNP.OTM.good_of_endpoint_ask
#print axioms PvsNP.OTM.eq_of_first_ask_halt
#print axioms PvsNP.TM.exists_run_first_accept
