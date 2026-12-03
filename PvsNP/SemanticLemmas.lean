import PvsNP.Budget

/-!
# 语义小引理（AUDIT_REVIEW §9 第 2、3 条）

三条，全部零 `sorry` / 零 `admit` / 零新增 axiom：

1. `configCount_ge`：真实可达格局数 `k · Σ_{ℓ=1}^{S} ℓ·m^ℓ` 被 `configCount k m S` 压住。
   证明思路（比 AUDIT §7 的二项式版本更粗但足够）：
   `Σ_{ℓ=1}^{S} ℓ m^ℓ ≤ (S+1)·Σ_{ℓ=1}^{S} m^ℓ ≤ (S+1)·(m+1)^S`，
   其中后一步是初等的几何和归纳（不需要二项式系数）。

2. `acceptsInSpace_mono_of_halts`：机器若在「空间 `S` + 步数 `configCount k m S`」的
   预算内已经停机，则任何更大的空间预算 `S' ≥ S` 给出**相同**的 `acceptsInSpace` 结果。
   两个要素：`runInSpace` 对空间预算单调（本文件新证）+ `acceptsInSpaceBound_mono_time`
   （`Budget.lean` 已有）。

3. `acceptsInSpace_not_mono_example`：**没有**停机假设时单调性不成立的具体反例
   —— 弱口径下 `S = 1` 给 `false`、`S = 2` 给 `true`。见文件末尾的 `flipTM`。

判据：`lake env lean PvsNP/SemanticLemmas.lean` 零报错、无 `sorryAx`。
-/

namespace PvsNP

open Finset

/-! ## 一、`configCount_ge` -/

/-- 几何和：`Σ_{i<S} m^{i+1} ≤ (m+1)^S`。初等归纳，`m = 0` 单独处理。 -/
theorem geom_shift_le (m S : ℕ) :
    (∑ i ∈ Finset.range S, m ^ (i + 1)) ≤ (m + 1) ^ S := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    simp
  · induction S with
    | zero => simp
    | succ S ih =>
      rw [Finset.sum_range_succ]
      have h2 : m ^ (S + 1) ≤ m * (m + 1) ^ S := by
        calc m ^ (S + 1) = m ^ S * m := by rw [pow_succ]
          _ = m * m ^ S := Nat.mul_comm _ _
          _ ≤ m * (m + 1) ^ S := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) S)
      calc (∑ i ∈ Finset.range S, m ^ (i + 1)) + m ^ (S + 1)
          ≤ (m + 1) ^ S + m * (m + 1) ^ S := Nat.add_le_add ih h2
        _ = (m + 1) ^ (S + 1) := by rw [pow_succ]; ring

/-- 主项：`Σ_{ℓ=1}^{S} ℓ·m^ℓ ≤ (S+1)·(m+1)^S`。 -/
theorem sum_ell_mul_pow_le (m S : ℕ) :
    (∑ i ∈ Finset.range S, (i + 1) * m ^ (i + 1)) ≤ (S + 1) * (m + 1) ^ S := by
  have hterm : ∀ i ∈ Finset.range S,
      (i + 1) * m ^ (i + 1) ≤ (S + 1) * m ^ (i + 1) := by
    intro i hi
    have hi' : i + 1 ≤ S + 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact Nat.mul_le_mul_right _ hi'
  calc (∑ i ∈ Finset.range S, (i + 1) * m ^ (i + 1))
      ≤ ∑ i ∈ Finset.range S, (S + 1) * m ^ (i + 1) := Finset.sum_le_sum hterm
    _ = (S + 1) * ∑ i ∈ Finset.range S, m ^ (i + 1) := by rw [Finset.mul_sum]
    _ ≤ (S + 1) * (m + 1) ^ S := Nat.mul_le_mul_left _ (geom_shift_le m S)

/-- **`configCount_ge`**：真实可达格局数（`k` 个状态 × 长度 `ℓ` 的位置 × 内容 `m^ℓ`）
被 `configCount` 压住。`+1` 只多给一步，不碍事。 -/
theorem configCount_ge (k m S : ℕ) :
    k * (∑ i ∈ Finset.range S, (i + 1) * m ^ (i + 1)) ≤ configCount k m S := by
  unfold configCount
  calc k * (∑ i ∈ Finset.range S, (i + 1) * m ^ (i + 1))
      ≤ k * ((S + 1) * (m + 1) ^ S) := Nat.mul_le_mul_left _ (sum_ell_mul_pow_le m S)
    _ = k * (S + 1) * (m + 1) ^ S := by rw [Nat.mul_assoc]
    _ ≤ k * (S + 1) * (m + 1) ^ S + 1 := Nat.le_add_right _ 1

/-! ## 二、`acceptsInSpace_mono_of_halts` -/

/-- `runInSpace` 对空间预算单调：预算变大，同样的步数仍走到同一格局。
（`some` 结局意味着途经的每个格局空间都装得下 `S`，于是也装得下 `S' ≥ S`。） -/
theorem runInSpace_space_mono {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    {S S' : ℕ} (hSS : S ≤ S') (t : ℕ) (c c' : Cfg Q Γ)
    (h : M.runInSpace S t c = some c') :
    M.runInSpace S' t c = some c' := by
  induction t generalizing c c' with
  | zero =>
    have hc : c.space ≤ S := by
      by_contra hc
      rw [runInSpace_zero, if_neg hc] at h
      exact absurd h (by simp)
    have hcc : c = c' := by
      rw [runInSpace_zero, if_pos hc] at h
      exact Option.some.inj h
    subst hcc
    rw [runInSpace_zero, if_pos (le_trans hc hSS)]
  | succ t ih =>
    by_cases hc : c.space ≤ S
    · rw [runInSpace_succ, if_pos hc] at h
      by_cases hh : M.halted c
      · rw [if_pos hh] at h
        rw [runInSpace_succ, if_pos (le_trans hc hSS), if_pos hh]
        exact h
      · rw [if_neg hh] at h
        rw [runInSpace_succ, if_pos (le_trans hc hSS), if_neg hh]
        exact ih (M.step c) c' h
    · rw [runInSpace_succ, if_neg hc] at h
      exact absurd h (by simp)

/-- **`acceptsInSpace_mono_of_halts`**：若在空间 `S`、步数 `configCount k m S` 内
已经停机（`runInSpace` 给出一个停机格局），则对任何 `S' ≥ S`，判定结果不变。
这正是「`acceptsInSpace` 一旦定下来就不再翻转」的语义基础。 -/
theorem acceptsInSpace_mono_of_halts {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {S S' : ℕ} (hSS : S ≤ S') {c : Cfg (Fin k) (Fin m)}
    (h : M.runInSpace S (configCount k m S) (M.init x) = some c)
    (hh : M.halted c) :
    acceptsInSpace M x S' = acceptsInSpace M x S := by
  have hT : configCount k m S ≤ configCount k m S' := configCount_mono hSS
  have hS' : M.runInSpace S' (configCount k m S) (M.init x) = some c :=
    runInSpace_space_mono M hSS _ _ _ h
  simp only [acceptsInSpace]
  rw [acceptsInSpaceBound_mono_time M x hS' hh hT]
  unfold TM.acceptsInSpaceBound
  rw [hS', h]

/-! ## 三、反例：没有停机假设时单调性不成立

`flipTM`（`k = 3, m = 2`，状态 `0` 起始 / `1` 接受 / `2` 拒绝，字母 `0` 空白 / `1` 输入 `true`）：

* `δ 0 a = (0, a, right)`（`a ≠ 0`）：先向右走一格，把带子撑到 2 格；
* `δ 0 0 = (1, 0, stay)`：看到空白就接受；
* 其它状态：原地停住。

`S = 1` 时，`init [true]` 空间恰为 1，但第一步向右走就把空间变成 2 > 1，
`runInSpace` 立刻返回 `none` ⇒ `false`（`configCount 3 2 1 = 19` 步里始终 none）。
`S = 2` 时预算 `configCount 3 2 2 = 82` 步，第 1 步到空白、第 2 步接受 ⇒ `true`。
即：**放开一点空间预算，判定从 `false` 翻到 `true`** —— 弱口径的边界，必须在用
`acceptsInSpace` 时显式说明「已停机」或用 `mono_of_halts` 兜底。 -/

/-- 反例机器：向右一格后接受（3 状态 / 2 字母）。 -/
def flipTM : TM (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun _ => 1
  δ := fun q a =>
    if q = 0 ∧ a ≠ 0 then (0, a, Dir.right)
    else if q = 0 then (1, a, Dir.stay)
    else (q, a, Dir.stay)

/-- **`acceptsInSpace_not_mono_example`**：`S = 1` 判 `false`、`S = 2` 判 `true`。
（`decide` 直接算：19 步 vs 82 步，均可展开。） -/
theorem acceptsInSpace_not_mono_example :
    acceptsInSpace flipTM [true] 1 = false ∧ acceptsInSpace flipTM [true] 2 = true := by
  decide

/-! ### axiom 审计 -/

#print axioms configCount_ge
#print axioms acceptsInSpace_mono_of_halts
#print axioms acceptsInSpace_not_mono_example

end PvsNP
