import PvsNP.Budget
import PvsNP.Instantiate

/-!
# 预算换算术：状态数 / 字母表变大，步数预算跟着变大

组装最终机器时：内层机器装进 `Fin m`（`m ≥ 3`）、状态数和外层不同，
`configCount k m S` 这三个数都会变。本文件证明「预算变大不会毁掉已经成立的接受」。

* `configCount_mono_k` / `configCount_mono_m`：`configCount` 对状态数、字母表大小单调
* `acceptsInSpaceBound_true_of_le`：**步数变多不会把 `true` 变回 `false`**（只要还没停机就不受影响，
  而 `true` 本身就意味着已经停机接受，所以这条不需要鸽笼引理）
* `acceptsInSpaceBound_budget_mono`：把上面两条拼起来，直接给组装用

判据：`lake env lean PvsNP/BudgetMono.lean` 零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial

/-- 状态数变大，配置总数不会变小。 -/
theorem configCount_mono_k {k k' m S : ℕ} (h : k ≤ k') :
    configCount k m S ≤ configCount k' m S := by
  unfold configCount
  have : k * (S + 1) * (m + 1) ^ S ≤ k' * (S + 1) * (m + 1) ^ S :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
  omega

/-- 字母表变大，配置总数不会变小。 -/
theorem configCount_mono_m {k m m' S : ℕ} (h : m ≤ m') :
    configCount k m S ≤ configCount k m' S := by
  unfold configCount
  have hp : (m + 1) ^ S ≤ (m' + 1) ^ S := Nat.pow_le_pow_left (by omega) S
  have := Nat.mul_le_mul_left (k * (S + 1)) hp
  omega

/-- **步数变多不会把接受变回拒绝**。

理由：`acceptsInSpaceBound = true` 本身就说明预算内已经停机在接受态，之后是停机不动，
所以再多给步数也还是接受 —— 这条不需要鸽笼引理（反过来「拒绝是否永远拒绝」才需要）。 -/
theorem acceptsInSpaceBound_true_of_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (x : List Bool) {S t t' : ℕ} (ht : t ≤ t')
    (h : M.acceptsInSpaceBound x S t = true) :
    M.acceptsInSpaceBound x S t' = true := by
  unfold TM.acceptsInSpaceBound at h
  cases hr : M.runInSpace S t (M.init x) with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some c =>
    rw [hr] at h
    have hacc : c.state = M.accept := of_decide_eq_true h
    rw [acceptsInSpaceBound_mono_time M x hr (Or.inl hacc) ht]
    show TM.acceptsInSpaceBound M x S t = true
    rw [TM.acceptsInSpaceBound, hr]
    simp [hacc]

/-- 组装用：状态数、字母表都变大（或不变）时，原来在 `configCount k m S` 内接受，
在更大的预算下仍然接受。 -/
theorem acceptsInSpaceBound_budget_mono {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (x : List Bool) (S : ℕ) {k m k' m' : ℕ} (hk : k ≤ k') (hm : m ≤ m')
    (h : M.acceptsInSpaceBound x S (configCount k m S) = true) :
    M.acceptsInSpaceBound x S (configCount k' m' S) = true := by
  refine acceptsInSpaceBound_true_of_le M x ?_ h
  exact le_trans (configCount_mono_k hk) (configCount_mono_m hm)

end PvsNP

#print axioms PvsNP.configCount_mono_k
#print axioms PvsNP.configCount_mono_m
#print axioms PvsNP.acceptsInSpaceBound_true_of_le
#print axioms PvsNP.acceptsInSpaceBound_budget_mono
