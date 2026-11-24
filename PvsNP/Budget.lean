import PvsNP.SpaceSim
import PvsNP.Growth

/-!
# 步数预算与「跑到停机就不用再管步数」

`acceptsInSpace M x S` 把步数上限固定成 `configCount k m S`（空间 `S` 的机器能走到的
配置总数）。要把它当「判定器」用，必须回答两个问题，本文件就是这两条的答案：

1. **够不够**：枚举所有候选证书要 `2 ^ (q.eval n)` 次模拟，这个数不能超过步数预算。
   → `enum_counter_budget`
2. **多了会不会变**：机器一旦在预算内停机，再给更多步数结果不变（否则没法把
   「我算到某一步就停了」升级成「`acceptsInSpace` 也这么判」）。
   → `runInSpace_mono_time` / `acceptsInSpaceBound_mono_time`

判据：`lake env lean PvsNP/Budget.lean` 零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial

/-! ## 一、`configCount` 的基本形状 -/

theorem configCount_pos (k m S : ℕ) : 0 < configCount k m S := by
  unfold configCount
  omega

/-- 空间 `S` 的机器至少有 `(m+1)^S` 个「带子内容」组合，这是 `configCount` 的主项。 -/
theorem pow_le_configCount {k m S : ℕ} (hk : 1 ≤ k) :
    (m + 1) ^ S ≤ configCount k m S := by
  unfold configCount
  have h1 : (m + 1) ^ S ≤ (S + 1) * (m + 1) ^ S :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h2 : (S + 1) * (m + 1) ^ S ≤ k * ((S + 1) * (m + 1) ^ S) :=
    Nat.le_mul_of_pos_left _ hk
  have h3 : k * ((S + 1) * (m + 1) ^ S) = k * (S + 1) * (m + 1) ^ S := by ring
  omega

/-- 二进制字母表时，`2^S` 也被 `configCount` 压住（`m ≥ 1`）。 -/
theorem two_pow_le_configCount {k m S : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    2 ^ S ≤ configCount k m S := by
  have h : 2 ^ S ≤ (m + 1) ^ S := Nat.pow_le_pow_left (by omega) S
  exact le_trans h (pow_le_configCount hk)

/-- 空间变大，可达配置数不会变小。 -/
theorem configCount_mono {k m S S' : ℕ} (h : S ≤ S') :
    configCount k m S ≤ configCount k m S' := by
  unfold configCount
  have h1 : S + 1 ≤ S' + 1 := by omega
  have h2 : (m + 1) ^ S ≤ (m + 1) ^ S' := Nat.pow_le_pow_right (by omega) h
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) 1

/-! ## 二、`runInSpace` 对步数的单调性

`runInSpace` 只有两种结局：中途超空间 → `none`；否则停在某个配置。这两种结局在步数
变多时都不会翻转，所以「步数预算」一旦够用就不会再改变判定结果。 -/

theorem runInSpace_zero {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (S : ℕ) (c : Cfg Q Γ) :
    M.runInSpace S 0 c = (if c.space ≤ S then some c else none) := rfl

theorem runInSpace_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (S t : ℕ)
    (c : Cfg Q Γ) :
    M.runInSpace S (t + 1) c =
      (if c.space ≤ S then (if M.halted c then some c else M.runInSpace S t (M.step c))
        else none) := rfl

theorem runInSpace_none_mono {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ {S t : ℕ} {c : Cfg Q Γ}, M.runInSpace S t c = none →
      ∀ {t' : ℕ}, t ≤ t' → M.runInSpace S t' c = none
  | S, 0, c, h, t', _ => by
    have h0 : ¬c.space ≤ S := by
      by_contra hc
      rw [runInSpace_zero, if_pos hc] at h
      exact absurd h (by simp)
    cases t' with
    | zero => simpa [runInSpace_zero] using h
    | succ t'' => rw [runInSpace_succ, if_neg h0]
  | S, t + 1, c, h, t', ht => by
    obtain ⟨k, hk⟩ : ∃ k, t' = (t + 1) + k := ⟨t' - (t + 1), by omega⟩
    subst hk
    rw [show (t + 1) + k = (t + k) + 1 by omega]
    by_cases hc : c.space ≤ S
    · rw [runInSpace_succ, if_pos hc] at h
      by_cases hh : M.halted c
      · rw [if_pos hh] at h
        exact absurd h (by simp)
      · rw [if_neg hh] at h
        rw [runInSpace_succ, if_pos hc, if_neg hh]
        exact runInSpace_none_mono M h (by omega)
    · rw [runInSpace_succ, if_neg hc]

theorem runInSpace_some_mono {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ {S t : ℕ} {c c' : Cfg Q Γ}, M.runInSpace S t c = some c' → M.halted c' →
      ∀ {t' : ℕ}, t ≤ t' → M.runInSpace S t' c = some c'
  | S, 0, c, c', h, hh, t', _ => by
    have hc : c.space ≤ S := by
      by_contra hc
      rw [runInSpace_zero, if_neg hc] at h
      exact absurd h (by simp)
    rw [runInSpace_zero, if_pos hc] at h
    obtain rfl : c = c' := Option.some.inj h
    cases t' with
    | zero => simpa [runInSpace_zero, if_pos hc]
    | succ t'' => rw [runInSpace_succ, if_pos hc, if_pos hh]
  | S, t + 1, c, c', h, hh, t', ht => by
    obtain ⟨k, hk⟩ : ∃ k, t' = (t + 1) + k := ⟨t' - (t + 1), by omega⟩
    subst hk
    rw [show (t + 1) + k = (t + k) + 1 by omega]
    by_cases hc : c.space ≤ S
    · rw [runInSpace_succ, if_pos hc] at h
      by_cases hhalt : M.halted c
      · rw [if_pos hhalt] at h
        simp only [Option.some.injEq] at h
        subst h
        rw [runInSpace_succ, if_pos hc, if_pos hh]
      · rw [if_neg hhalt] at h
        rw [runInSpace_succ, if_pos hc, if_neg hhalt]
        exact runInSpace_some_mono M h hh (by omega)
    · rw [runInSpace_succ, if_neg hc] at h
      exact absurd h (by simp)

/-- 汇总：`acceptsInSpaceBound` 的答案一旦「定下来」（空间没爆、步数够到停机），
再给更多步数也一样。 -/
theorem acceptsInSpaceBound_mono_time {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (x : List Bool) {S t : ℕ} {c' : Cfg Q Γ}
    (h : M.runInSpace S t (M.init x) = some c') (hh : M.halted c')
    {t' : ℕ} (ht : t ≤ t') :
    M.acceptsInSpaceBound x S t' = M.acceptsInSpaceBound x S t := by
  unfold TM.acceptsInSpaceBound
  rw [runInSpace_some_mono M h hh ht, h]

/-! ## 三、候选枚举的步数够不够 -/

/-- **计数器部分的真实成本**：`2^b` 个候选，每个最坏 `b+3` 步（`b` 位进位 + 1 步回环），
合计 `2^b * (b + 3)`，仍然塞得进步数预算 `configCount k m S`。

注：这里**只算计数器**，不含内层模拟（那部分要靠 verifier 自己的步数界，另行给出）。
`k ≥ 2` 是状态数要求：`SpaceDecider` 的状态集可以随时用 `TM.reindex` 补到够。 -/
theorem enum_counter_budget {k m n D : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (q : ℕ[X])
    (hn : 2 ≤ n) (hD : 1 ≤ D) (hq : q.eval n ≤ n ^ D + D) :
    2 ^ (q.eval n) * (q.eval n + 3) ≤ configCount k m (n ^ D + D) := by
  set S : ℕ := n ^ D + D with hS
  have hS2 : 2 ≤ S := by
    have hpos : 0 < n ^ D := pow_pos (by omega) D
    rw [hS]; omega
  have hb : q.eval n ≤ S := by rw [hS]; exact hq
  have hcand : 2 ^ (q.eval n) ≤ (m + 1) ^ S := by
    refine le_trans (Nat.pow_le_pow_right (by omega) hb) ?_
    exact Nat.pow_le_pow_left (by omega) _
  have hfac : q.eval n + 3 ≤ k * (S + 1) := by
    have h1 : q.eval n + 3 ≤ S + 3 := by omega
    have h2 : S + 3 ≤ 2 * (S + 1) := by omega
    have h3 : 2 * (S + 1) ≤ k * (S + 1) := Nat.mul_le_mul_right _ hk
    exact le_trans h1 (le_trans h2 h3)
  calc 2 ^ (q.eval n) * (q.eval n + 3)
      ≤ (m + 1) ^ S * (k * (S + 1)) := Nat.mul_le_mul hcand hfac
    _ = k * (S + 1) * (m + 1) ^ S := by ring
    _ ≤ configCount k m S := by
        unfold configCount
        exact Nat.le_add_right _ 1

/-- **整机总成本（每候选含内层模拟）**：`2^b` 个候选，每个 `b+3+p` 步
（`b` 位进位 + 1 步回环 + 内层验证 `p` 步），仍塞得进步数预算。

`k ≥ 3` 是状态数要求（`2S+3 ≤ 3(S+1)`）。 -/
theorem enum_total_budget {k m n D : ℕ} (hk : 3 ≤ k) (hm : 2 ≤ m) (p q : ℕ[X])
    (hn : 2 ≤ n) (hD : 1 ≤ D) (hq : q.eval n ≤ n ^ D + D) (hp : p.eval n ≤ n ^ D + D) :
    2 ^ (q.eval n) * (q.eval n + 3 + p.eval n) ≤ configCount k m (n ^ D + D) := by
  set S : ℕ := n ^ D + D with hS
  have hS2 : 2 ≤ S := by
    have hpos : 0 < n ^ D := pow_pos (by omega) D
    rw [hS]; omega
  have hb : q.eval n ≤ S := by rw [hS]; exact hq
  have hpp : p.eval n ≤ S := by rw [hS]; exact hp
  have hcand : 2 ^ (q.eval n) ≤ (m + 1) ^ S := by
    refine le_trans (Nat.pow_le_pow_right (by omega) hb) ?_
    exact Nat.pow_le_pow_left (by omega) _
  have hfac : q.eval n + 3 + p.eval n ≤ k * (S + 1) := by
    have h1 : q.eval n + 3 + p.eval n ≤ 2 * S + 3 := by omega
    have h2 : 2 * S + 3 ≤ 3 * (S + 1) := by omega
    have h3 : 3 * (S + 1) ≤ k * (S + 1) := Nat.mul_le_mul_right _ hk
    exact le_trans h1 (le_trans h2 h3)
  calc 2 ^ (q.eval n) * (q.eval n + 3 + p.eval n)
      ≤ (m + 1) ^ S * (k * (S + 1)) := Nat.mul_le_mul hcand hfac
    _ = k * (S + 1) * (m + 1) ^ S := by ring
    _ ≤ configCount k m S := by
        unfold configCount
        exact Nat.le_add_right _ 1

end PvsNP

#print axioms PvsNP.configCount_mono
#print axioms PvsNP.runInSpace_none_mono
#print axioms PvsNP.runInSpace_some_mono
#print axioms PvsNP.acceptsInSpaceBound_mono_time
#print axioms PvsNP.enum_counter_budget
#print axioms PvsNP.enum_total_budget
