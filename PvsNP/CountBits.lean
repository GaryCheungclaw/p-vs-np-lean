import PvsNP.CountRun

/-!
# T5 收尾：位串 ↔ 自然数桥，`2^m` 枚举的完整性

`CountRun.lean` 只证了「一轮自增 ≤ `2m+6` 步」。本文件补上「数到哪儿了」这一半：

* `b2n`：位串（最低位在头）读成自然数；`b2n_lt` 保证不越界。
* `b2n_inc` / `b2n_of_inc_none`：不溢出时数值 +1，溢出时正好是全 1。
* `b2n_incN` / `incN_none_ge`：`k` 轮后数值 = 原值 + `k`；溢出则已到顶。
* `incN_zero_overflow`：**走满 `2^m` 轮一定溢出**（之前只是 `m=2,3` 的验算，现在是定理）。
* `enum_candidates` / `run_enum`：第 `k` 个候选（`k < 2^m`）一定存在、就是 `k` 的二进制、
  机器能走到那儿，而且步数 ≤ `k(2m+6)`。

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace Count


/-- 位串（最低位在头）读成自然数。 -/
def b2n : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * b2n bs

theorem b2n_lt : ∀ (bs : List Bool), b2n bs < 2 ^ bs.length
  | [] => by simp [b2n]
  | b :: bs => by
    have ih := b2n_lt bs
    simp only [List.length_cons, pow_succ]
    cases b <;> simp [b2n] <;> omega

/-- 加一：不溢出时数值加一。 -/
theorem b2n_inc : ∀ (bs s : List Bool), inc bs = some s → b2n s = b2n bs + 1
  | [], s, h => by simp [inc] at h
  | false :: r, s, h => by
    simp only [inc, Option.some.injEq] at h
    subst h
    simp [b2n]
    omega
  | true :: r, s, h => by
    cases h' : inc r with
    | none => simp [inc, h'] at h
    | some s0 =>
      simp only [inc, h', Option.map_some, Option.some.injEq] at h
      subst h
      have ih := b2n_inc r s0 h'
      simp [b2n]
      omega

/-- 溢出：全 1。 -/
theorem b2n_of_inc_none : ∀ (bs : List Bool), inc bs = none → b2n bs = 2 ^ bs.length - 1
  | [], _ => by simp [b2n]
  | false :: r, h => by simp [inc] at h
  | true :: r, h => by
    cases h' : inc r with
    | none =>
      have ih := b2n_of_inc_none r h'
      simp only [b2n, if_true, List.length_cons, pow_succ]
      rw [ih]
      have := pow_pos (show (0:ℕ) < 2 from by decide) r.length
      omega
    | some s0 => simp [inc, h'] at h

theorem b2n_incN : ∀ (k : ℕ) (bs s : List Bool), incN k bs = some s → b2n s = b2n bs + k
  | 0, bs, s, h => by simp [incN] at h; subst h; simp
  | k + 1, bs, s, h => by
    simp only [incN, Option.bind_eq_bind] at h
    cases h' : incN k bs with
    | none => simp [h'] at h
    | some mid =>
      simp only [h', Option.bind_some] at h
      rw [b2n_inc mid s h, b2n_incN k bs mid h']
      omega

theorem b2n_replicate_false (m : ℕ) : b2n (List.replicate m false) = 0 := by
  induction m with
  | zero => simp [b2n]
  | succ k ih => simp [List.replicate_succ, b2n, ih]

/-- **走满 `2^m` 轮一定溢出**（这才是 T7 要的完整性）。 -/
theorem incN_zero_overflow (m : ℕ) : incN (2 ^ m) (List.replicate m false) = none := by
  cases h : incN (2 ^ m) (List.replicate m false) with
  | none => rfl
  | some s =>
    have h1 : b2n s = 2 ^ m := by
      rw [b2n_incN _ _ _ h, b2n_replicate_false]
      simp
    have h2 := b2n_lt s
    have h3 : s.length = m := by
      have := incN_length (2 ^ m) (List.replicate m false) s h
      simpa using this
    rw [h3] at h2
    omega


theorem incN_none_ge : ∀ (k : ℕ) (bs : List Bool), incN k bs = none → 2 ^ bs.length ≤ b2n bs + k
  | 0, bs, h => by simp [incN] at h
  | k + 1, bs, h => by
    simp only [incN, Option.bind_eq_bind] at h
    cases h' : incN k bs with
    | none => have := incN_none_ge k bs h'; omega
    | some mid =>
      simp only [h', Option.bind_some] at h
      have hval := b2n_incN k bs mid h'
      have hovf := b2n_of_inc_none mid h
      have hlen : mid.length = bs.length := incN_length k bs mid h'
      rw [hlen] at hovf
      have hpos : 2 ^ bs.length = 2 ^ bs.length - 1 + 1 := by
        have := pow_pos (show (0:ℕ) < 2 from by decide) bs.length
        omega
      omega

/-- **第 k 个候选**（`k < 2^m` 时一定存在、数值就是 k、长度是 m）。 -/
theorem enum_candidates (m k : ℕ) (hk : k < 2 ^ m) :
    ∃ s : List Bool, incN k (List.replicate m false) = some s ∧ b2n s = k ∧ s.length = m := by
  cases h : incN k (List.replicate m false) with
  | none =>
    have := incN_none_ge k (List.replicate m false) h
    rw [b2n_replicate_false] at this
    simp at this
    omega
  | some s =>
    exact ⟨s, rfl, by rw [b2n_incN _ _ _ h, b2n_replicate_false]; simp,
      by have := incN_length k (List.replicate m false) s h; simpa using this⟩


/-- **T5 最终交付**：`m` 位计数机在 `2^m` 个候选上逐个走，第 `k` 个候选就是自然数 `k` 的二进制，
步数不超过 `k(2m+6)`；走满 `2^m` 即溢出。 -/
theorem run_enum (m k : ℕ) (hk : k < 2 ^ m) :
    ∃ (s : List Bool) (K : ℕ), b2n s = k ∧ s.length = m ∧ K ≤ k * (2 * m + 6) ∧
      countTM.run K (st1 (pack (List.replicate m false))) = st1 (pack s) := by
  obtain ⟨s, hinc, hval, hlen⟩ := enum_candidates m k hk
  obtain ⟨K, hK, hrun⟩ := run_incN (List.replicate m false) k s hinc
  refine ⟨s, K, hval, hlen, ?_, hrun⟩
  have : (List.replicate m false).length = m := by simp
  rw [this] at hK
  calc K ≤ k * (2 * m + 6) := hK

end Count
end PvsNP
