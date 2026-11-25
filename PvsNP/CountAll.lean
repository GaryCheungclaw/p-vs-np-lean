import PvsNP.CountBits

/-!
# T5 第三轮：整台机器走满 `2^m` 个候选

`CountRun.lean` 证了「一轮 ≤ `2m+6` 步」，`CountBits.lean` 证了「`k` 轮后数值 = `k`」。
本文件补上机器层面的三件事：

* `b2n_inj`：等长位串 → 数值相同则位串相同（唯一性）
* `b2n_true` / `inc_none_iff`：全 1 ↔ 溢出
* `count_at`：**第 `k` 个候选一定能走到**（`k < 2^m`，步数 ≤ `k(2m+6)`）

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace Count

theorem b2n_inj : ∀ (bs cs : List Bool), bs.length = cs.length → b2n bs = b2n cs → bs = cs
  | [], [], _, _ => rfl
  | [], c :: cs, h, _ => by simp at h
  | b :: bs, [], h, _ => by simp at h
  | b :: bs, c :: cs, hlen, hval => by
    have hlen' : bs.length = cs.length := by simpa using hlen
    have hval' : (if b then 1 else 0) + 2 * b2n bs = (if c then 1 else 0) + 2 * b2n cs := hval
    have hb : b = c := by
      cases b with
      | false =>
        cases c with
        | false => rfl
        | true => simp at hval'; omega
      | true =>
        cases c with
        | false => simp at hval'; omega
        | true => rfl
    rw [hb] at hval'
    have hrest : b2n bs = b2n cs := by omega
    rw [hb, b2n_inj bs cs hlen' hrest]


theorem b2n_true : ∀ (n : ℕ), b2n (List.replicate n true) = 2 ^ n - 1
  | 0 => by simp [b2n]
  | n + 1 => by
    rw [List.replicate_succ, show b2n (true :: List.replicate n true)
      = 1 + 2 * b2n (List.replicate n true) from by simp [b2n]]
    rw [b2n_true n]
    have hpos : 0 < 2 ^ n := pow_pos (by decide) n
    simp only [List.length_replicate, pow_succ]
    omega

theorem inc_none_iff : ∀ (bs : List Bool), inc bs = none ↔ b2n bs = 2 ^ bs.length - 1
  | [] => by simp [inc, b2n]
  | b :: bs => by
    rw [show (b :: bs).length = bs.length + 1 from rfl, pow_succ]
    cases b with
    | false =>
      constructor
      · intro h; simp [inc] at h
      · intro h
        have h2 : b2n (false :: bs) = 2 * b2n bs := by simp [b2n]
        rw [h2] at h
        have hlt := b2n_lt bs
        omega
    | true =>
      constructor
      · intro h
        have h2 : b2n (true :: bs) = 1 + 2 * b2n bs := by simp [b2n]
        rw [h2]
        cases hb : inc bs with
        | none =>
          rw [inc_none_iff bs] at hb
          have hpos : 0 < 2 ^ bs.length := pow_pos (by decide) bs.length
          omega
        | some s => simp [inc, hb] at h
      · intro h
        have h2 : b2n (true :: bs) = 1 + 2 * b2n bs := by simp [b2n]
        rw [h2] at h
        have hpos : 0 < 2 ^ bs.length := pow_pos (by decide) bs.length
        have h3 : b2n bs = 2 ^ bs.length - 1 := by omega
        have hnone := (inc_none_iff bs).mpr h3
        simp [inc, hnone]


/-- **走到第 k 个候选**（`k < 2^m`）：存在长度 m 的位串，值为 k，机器走 `k(2m+6)` 步以内到位。 -/
theorem count_at (m : ℕ) :
    ∀ (k : ℕ), k < 2 ^ m →
      ∃ (s : List Bool) (K : ℕ), b2n s = k ∧ s.length = m ∧ K ≤ k * (2 * m + 6) ∧
        countTM.run K (st1 (pack (List.replicate m false))) = st1 (pack s)
  | 0, _ => ⟨List.replicate m false, 0, b2n_replicate_false m, by simp, by simp, rfl⟩
  | k + 1, hk => by
    have hk' : k < 2 ^ m := by omega
    obtain ⟨s, K, hval, hlen, hK, hrun⟩ := count_at m k hk'
    -- 用枚举器拿到第 k+1 个值
    obtain ⟨t, hinc, hvalt, hlent⟩ := enum_candidates m (k + 1) hk
    -- 中间值唯一 → inc s = some t
    have hu : incN k (List.replicate m false) = some s := by
      obtain ⟨u, hu1, hvalu, hlenu⟩ := enum_candidates m k hk'
      have : u = s := b2n_inj u s (by rw [hlenu, hlen]) (by rw [hvalu, hval])
      rw [← this]
      exact hu1
    have hstep : inc s = some t := by
      have hb : incN (k + 1) (List.replicate m false)
          = (incN k (List.replicate m false)).bind inc := rfl
      rw [hb, hu] at hinc
      simpa using hinc
    obtain ⟨k1, hk1, hrun1⟩ := run_inc s t hstep
    refine ⟨t, K + k1, hvalt, hlent, by nlinarith, ?_⟩
    rw [TM.run_add, hrun, hrun1]



/-- **走满 `2^m` 个候选**：`m` 位计数器从全 0 出发，不超过 `2^m(2m+6)` 步就溢出接受。 -/
theorem count_all (m : ℕ) :
    ∃ K, K ≤ 2 ^ m * (2 * m + 6) ∧
      countTM.run K (st1 (pack (List.replicate m false)))
        = ⟨4, List.replicate m (some false) ++ [none], none, []⟩ := by
  cases m with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    simp [st1, pack, TM.run, TM.step, TM.halted, countTM, TM.move]
  | succ k =>
    have hlt : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) := by
      have : 0 < 2 ^ (k + 1) := pow_pos (by decide) (k + 1)
      omega
    obtain ⟨s, K, hval, hlen, hK, hrun⟩ := count_at (k + 1) (2 ^ (k + 1) - 1) hlt
    have hs : s = List.replicate (k + 1) true := by
      apply b2n_inj s (List.replicate (k + 1) true)
      · rw [hlen]; simp
      · rw [hval, b2n_true]
    subst hs
    have hovf := step_overflow (k + 1)
    refine ⟨K + (k + 1 + 1), ?_, ?_⟩
    · have hpos : 0 < 2 ^ (k + 1) := pow_pos (by decide) (k + 1)
      nlinarith [hK]
    · rw [TM.run_add, hrun, hovf]

#print axioms count_all

end Count
end PvsNP
