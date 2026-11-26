import PvsNP.EnumLoop

set_option maxRecDepth 100000

namespace PvsNP
namespace EnumLoop

open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 有界内层机接口 + 假设束 -/

/-- 有步数上界的内层机接口：每个长度 `m` 的候选，在 `b` 步以内、某个首次时刻
停在接受/拒绝态，且带子逐字回原位。 -/
def CleanHaltsB (B : TM Qb (Option Bool)) (m b : ℕ) : Prop :=
  ∀ (bs : List Bool), bs.length = m →
    ∃ t, t ≤ b ∧ (B.run t (homeAt B.start bs) = homeAt B.accept bs ∨
          B.run t (homeAt B.start bs) = homeAt B.reject bs) ∧
      ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
               (B.run i (homeAt B.start bs)).state ≠ B.reject

theorem CleanHalts_of_bound {B : TM Qb (Option Bool)} {m b : ℕ} (h : CleanHaltsB B m b) :
    CleanHalts B m := by
  intro bs hlen
  obtain ⟨t, -, h1, h2⟩ := h bs hlen
  exact ⟨t, h1, h2⟩

/-- **内层机的完整假设束**（都是真机器才有的性质，逐条写明，不许默认成立）。 -/
structure InnerOK (B : TM Qb (Option Bool)) (m b : ℕ) : Prop where
  /-- 空白符号必须是 `none`（本机的空白约定，`loopTM.blank = none`）。 -/
  blank : B.blank = none
  /-- 接受态与拒绝态不同。 -/
  ne : B.accept ≠ B.reject
  /-- 起点不是停机态（否则「干净停机」在 `t = 0` 就成立，与「首次」冲突）。 -/
  start_acc : B.start ≠ B.accept
  /-- 起点不是停机态。 -/
  start_rej : B.start ≠ B.reject
  /-- 每个候选 `b` 步以内干净停机。 -/
  clean : CleanHaltsB B m b

theorem InnerOK.ne' {B : TM Qb (Option Bool)} {m b : ℕ} (h : InnerOK B m b) :
    B.reject ≠ B.accept := h.ne.symm

theorem InnerOK.cleanHalts {B : TM Qb (Option Bool)} {m b : ℕ} (h : InnerOK B m b) :
    CleanHalts B m := CleanHalts_of_bound h.clean

/-! ## 内层机拒绝 ⇒ 干净停机那一次就是拒绝 -/

/-- 「首次停机」唯一：若干净停机落在接受态，而另有某时刻停在拒绝态，矛盾。 -/
theorem clean_reject_of_run_reject {B : TM Qb (Option Bool)} {m b : ℕ} (h : InnerOK B m b)
    {s : List Bool} (hlen : s.length = m) {t : ℕ}
    (hbody : B.run t (homeAt B.start s) = homeAt B.reject s) :
    ∃ t', t' ≤ b ∧ B.run t' (homeAt B.start s) = homeAt B.reject s ∧
      ∀ i < t', (B.run i (homeAt B.start s)).state ≠ B.accept ∧
                 (B.run i (homeAt B.start s)).state ≠ B.reject := by
  obtain ⟨t', ht', hdisj, hsafe⟩ := h.clean s hlen
  rcases hdisj with hacc | hrej
  · exfalso
    -- 终点状态：`t'` 是接受，`t` 是拒绝；比较两个时刻的先后
    have hst' : (B.run t' (homeAt B.start s)).state = B.accept := by
      rw [hacc, homeAt_state_self]
    have hst : (B.run t (homeAt B.start s)).state = B.reject := by
      rw [hbody, homeAt_state_self]
    rcases le_total t' t with hle | hle
    · -- `t' ≤ t`：接受态是永驻点，`t` 时仍是接受态
      have hf : B.run t (homeAt B.start s) = B.run t' (homeAt B.start s) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, TM.run_add]
        exact TM.run_of_halted B (Or.inl hst') d
      rw [hf, hst'] at hst
      exact h.ne hst
    · -- `t ≤ t'`：拒绝态是永驻点
      have hf : B.run t' (homeAt B.start s) = B.run t (homeAt B.start s) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, TM.run_add]
        exact TM.run_of_halted B (Or.inr hst) d
      rw [hf, hst] at hst'
      exact h.ne hst'.symm
  · exact ⟨t', ht', hrej, hsafe⟩

/-! ## 走 `k` 轮（每轮要么继续、要么已接受） -/

/-- **走 `k` 轮：要么回到第 `k` 个候选的起点，要么早就接受了**（带步数上界）。 -/
theorem loop_walk (B : TM Qb (Option Bool)) {m b : ℕ} (h : InnerOK B m b) :
    ∀ (k : ℕ) (s : List Bool), incN k (List.replicate m false) = some s →
      ∃ (K : ℕ) (s' : List Bool), K ≤ k * (b + 2 * m + 7) ∧
        (((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
            = homeAt (Sum.inl B.start) s' ∧ s' = s) ∨
         ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
            = homeAt (Sum.inr 4) s'))
  | 0, s, hinc => by
    simp only [incN, Option.some.injEq] at hinc
    subst hinc
    exact ⟨0, List.replicate m false, by simp, Or.inl ⟨rfl, rfl⟩⟩
  | k + 1, s, hinc => by
    simp only [incN, Option.bind_eq_bind] at hinc
    cases hprev : incN k (List.replicate m false) with
    | none => simp [hprev] at hinc
    | some mid =>
      simp only [hprev, Option.bind_some] at hinc
      obtain ⟨K₁, s', hK₁, hres⟩ := loop_walk B h k mid hprev
      rcases hres with ⟨hrun, hs'⟩ | hacc
      · -- 走到第 `k` 个候选起点：再跑一轮
        have hrun' : (loopTM B).run K₁ (homeAt (Sum.inl B.start) (List.replicate m false))
            = homeAt (Sum.inl B.start) mid := by rw [hrun, hs']
        have hlen : mid.length = m := by
          have := incN_length k (List.replicate m false) mid hprev
          simpa using this
        obtain ⟨t, ht, hdisj, hsafe⟩ := h.clean mid hlen
        rcases hdisj with haccmid | hrejmid
        · -- 内层机接受：自增到下一轮
          obtain ⟨k₁, hk₁, hround⟩ := loop_round B mid s hinc
          have hk₁' : k₁ ≤ 2 * m + 6 := by rw [hlen] at hk₁; exact hk₁
          refine ⟨K₁ + (t + 1 + k₁), s, ?_, Or.inl ⟨?_, rfl⟩⟩
          · have h2 : k * (b + 2 * m + 7) + (b + 2 * m + 7) = (k + 1) * (b + 2 * m + 7) := by
              ring
            omega
          · rw [TM.run_add, hrun']
            exact loop_round_full B h.blank mid s t k₁ haccmid hsafe hround
        · -- 内层机拒绝：本机接受
          refine ⟨K₁ + (t + 1), mid, ?_, Or.inr ?_⟩
          · have h2 : k * (b + 2 * m + 7) + (b + 2 * m + 7) = (k + 1) * (b + 2 * m + 7) := by
              ring
            omega
          · rw [TM.run_add, hrun']
            exact loop_round_full_reject B h.blank h.ne' mid t hrejmid hsafe
      · -- 早就接受了
        refine ⟨K₁, s', ?_, Or.inr hacc⟩
        have h2 : k * (b + 2 * m + 7) + (b + 2 * m + 7) = (k + 1) * (b + 2 * m + 7) := by
          ring
        omega

/-- **存在被拒候选 ⇒ 本机接受**（带步数上界）。 -/
theorem loop_some_reject_accepts (B : TM Qb (Option Bool)) {m b : ℕ} (h : InnerOK B m b)
    {k₀ : ℕ} {s : List Bool} (hinc : incN k₀ (List.replicate m false) = some s)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s) = homeAt B.reject s)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s)).state ≠ B.accept ∧
                       (B.run i (homeAt B.start s)).state ≠ B.reject) :
    ∃ (K : ℕ) (s' : List Bool), K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
        = homeAt (Sum.inr 4) s' := by
  obtain ⟨K₁, s', hK₁, hres⟩ := loop_walk B h k₀ s hinc
  rcases hres with ⟨hrun, hs'⟩ | hacc
  · have hrun' : (loopTM B).run K₁ (homeAt (Sum.inl B.start) (List.replicate m false))
        = homeAt (Sum.inl B.start) s := by rw [hrun, hs']
    refine ⟨K₁ + (t + 1), s, by omega, ?_⟩
    rw [TM.run_add, hrun']
    exact loop_round_full_reject B h.blank h.ne' s t hbody hsafe
  · exact ⟨K₁, s', by omega, hacc⟩

/-- **判定定理**：在内层机接口下，本机接受 ⟺ 存在某个候选（`k < 2^m`）被内层机拒绝。 -/
theorem loop_decides (B : TM Qb (Option Bool)) {m b : ℕ} (h : InnerOK B m b) :
    (∃ (K : ℕ) (s : List Bool), (loopTM B).run K
        (homeAt (Sum.inl B.start) (List.replicate m false)) = homeAt (Sum.inr 4) s)
    ↔ (∃ (k t : ℕ) (s : List Bool), k < 2 ^ m ∧
        incN k (List.replicate m false) = some s ∧
        B.run t (homeAt B.start s) = homeAt B.reject s) := by
  constructor
  · -- 正：反向定理
    rintro ⟨K, s, hK⟩
    obtain ⟨k, t, hk, hinc, hbody⟩ := loop_accepts_only_on_reject B h.blank h.ne'
      h.start_acc h.start_rej m (InnerOK.cleanHalts h) hK
    exact ⟨k, t, s, hk, hinc, hbody⟩
  · -- 反：走到那一轮，交接即接受
    rintro ⟨k₀, t, s, hk₀, hinc, hbody⟩
    have hlen : s.length = m := by
      have := incN_length k₀ (List.replicate m false) s hinc
      simpa using this
    obtain ⟨t', ht', hrej, hsafe⟩ := clean_reject_of_run_reject h hlen hbody
    obtain ⟨K, s', -, hK⟩ := loop_some_reject_accepts B h hinc ht' hrej hsafe
    exact ⟨K, s', hK⟩

end EnumLoop
end PvsNP
