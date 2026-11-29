import PvsNP.RoundStepsMono

/-!
# D43：`MulU.mulSteps` 对首参数的单调性 + 无条件闭式

## 关键观察（破循环）

`MulU.roundSteps a b k = preSteps a b k + (innerChain a b k (a-1) + resetSteps a k)`，
其中**没有 `mulSteps`**。`mulSteps` 只出现在 `IterPhysical.singleSteps` 里。
所以 D42 里「`roundSteps` 单调 ⟸ `mulSteps` 单调」这条边不能反着用，
但 `MulU.roundSteps` 的单调性可以**自底向上**直接证：

1. 显式等式：`preSteps_eq / innerSteps_eq / resetSteps_eq / zeroBSteps_eq`（全 `omega`）。
2. `preSteps / innerSteps / innerChain / resetSteps / MulU.roundSteps` 对首参单调。
3. `loopChain_mono`：逐轮用 `MulU.roundSteps` 单调。
4. `mulSteps_mono_left`：三分支（`a=0` / `b=0` / 一般）。
5. 回填：`roundSteps_mono_uncond` + `iterStepsKP_closed_form'`（去假设）+ `wholeRun_closed_form'`。

零 sorry / admit；公理只用 `propext / Quot.sound / Classical.choice`；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulStepsMono

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1000000

/-! ## 1. 显式等式 -/

/-- `preTail` 的长度（`1 ≤ a`、`k+1 ≤ b`）。 -/
theorem preTail_len (a b k : ℕ) (ha : 1 ≤ a) (hk : k + 1 ≤ b) :
    (PvsNP.MulU.preTail a b k).length = k*a + b + a := by
  simp only [PvsNP.MulU.preTail, List.length_append, List.length_replicate,
    List.length_cons]
  omega

/-- **`preSteps_eq`**（`1 ≤ a`、`k+1 ≤ b`）。 -/
theorem preSteps_eq (a b k : ℕ) (ha : 1 ≤ a) (hk : k + 1 ≤ b) :
    PvsNP.MulU.preSteps a b k = 2*(k*a) + (b-k-1) + b + a + 5 := by
  simp only [PvsNP.MulU.preSteps, preTail_len a b k ha hk]
  omega

/-- **`innerSteps_eq`**（`j+2 ≤ a`、`k+1 ≤ b`）。 -/
theorem innerSteps_eq (a b k j : ℕ) (hj : j + 2 ≤ a) (hk : k + 1 ≤ b) :
    PvsNP.MulU.innerSteps a b k j = 2*(k*a) + 2*j + 2*b + 2*a + 7 := by
  have hin : (PvsNP.MulU.inTail a b k j).length = k*a + j + b + a + 1 := by
    simp only [PvsNP.MulU.inTail, List.length_append, List.length_replicate,
      List.length_cons]
    omega
  simp only [PvsNP.MulU.innerSteps, hin]
  omega

/-- **`resetSteps_eq`**（`1 ≤ a`）。 -/
theorem resetSteps_eq (a k : ℕ) (ha : 1 ≤ a) :
    PvsNP.MulU.resetSteps a k = 3*(a-1) + k + 6 := by
  simp only [PvsNP.MulU.resetSteps]
  omega

/-- **`zeroBSteps_eq`**（`1 ≤ a`）。 -/
theorem zeroBSteps_eq (a : ℕ) (ha : 1 ≤ a) :
    PvsNP.MulU.zeroBSteps a = 2*a + 3 := by
  simp only [PvsNP.MulU.zeroBSteps, List.length_replicate]
  omega

/-! ## 2. 逐段单调（对首参） -/

theorem preSteps_mono {a a' b k : ℕ} (h : a ≤ a') (ha : 1 ≤ a) (hk : k + 1 ≤ b) :
    PvsNP.MulU.preSteps a b k ≤ PvsNP.MulU.preSteps a' b k := by
  rw [preSteps_eq a b k ha hk, preSteps_eq a' b k (by omega) hk]
  have hka : k*a ≤ k*a' := Nat.mul_le_mul_left k h
  omega

theorem innerSteps_mono {a a' b k j : ℕ} (h : a ≤ a') (hj : j + 2 ≤ a) (hk : k + 1 ≤ b) :
    PvsNP.MulU.innerSteps a b k j ≤ PvsNP.MulU.innerSteps a' b k j := by
  rw [innerSteps_eq a b k j hj hk, innerSteps_eq a' b k j (by omega) hk]
  have hka : k*a ≤ k*a' := Nat.mul_le_mul_left k h
  omega

theorem resetSteps_mono {a a' k : ℕ} (h : a ≤ a') :
    PvsNP.MulU.resetSteps a k ≤ PvsNP.MulU.resetSteps a' k := by
  simp only [PvsNP.MulU.resetSteps]
  omega

/-- **`innerChain_mono`**：`n+1 ≤ a ≤ a'`。 -/
theorem innerChain_mono (a a' b k n : ℕ) (h : a ≤ a') (hn : n + 1 ≤ a) (hk : k + 1 ≤ b) :
    PvsNP.MulU.innerChain a b k n ≤ PvsNP.MulU.innerChain a' b k n := by
  induction n with
  | zero => simp [PvsNP.MulU.innerChain]
  | succ m ih =>
    have hm1 : m + 1 ≤ a := by omega
    have hm2 : m + 2 ≤ a := by omega
    have e1 : PvsNP.MulU.innerChain a b k (m+1)
        = PvsNP.MulU.innerChain a b k m + PvsNP.MulU.innerSteps a b k m := rfl
    have e2 : PvsNP.MulU.innerChain a' b k (m+1)
        = PvsNP.MulU.innerChain a' b k m + PvsNP.MulU.innerSteps a' b k m := rfl
    rw [e1, e2]
    exact Nat.add_le_add (ih hm1) (innerSteps_mono h hm2 hk)

/-- **`innerChain_le_add`**：`innerChain` 对计数单调（纯 `ℕ` 和，无条件）。 -/
theorem innerChain_le_add (a b k n : ℕ) :
    ∀ t : ℕ, PvsNP.MulU.innerChain a b k n ≤ PvsNP.MulU.innerChain a b k (n + t)
  | 0 => le_refl _
  | (t+1) => by
    have e : PvsNP.MulU.innerChain a b k (n + (t+1))
        = PvsNP.MulU.innerChain a b k (n+t) + PvsNP.MulU.innerSteps a b k (n+t) := by
      rw [show n + (t+1) = (n+t) + 1 from by omega]
      rfl
    rw [e]
    exact le_trans (innerChain_le_add a b k n t) (Nat.le_add_right _ _)

/-- **`innerChain_le`**：`innerChain` 对计数单调（`n ≤ m`）。 -/
theorem innerChain_le {a b k n m : ℕ} (h : n ≤ m) :
    PvsNP.MulU.innerChain a b k n ≤ PvsNP.MulU.innerChain a b k m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  exact innerChain_le_add a b k n t

/-- **`roundSteps_mono_mul`**：`MulU.roundSteps` 对首参单调（`1 ≤ a`、`k+1 ≤ b`）。 -/
theorem roundSteps_mono_mul {a a' b k : ℕ} (h : a ≤ a') (ha : 1 ≤ a) (hk : k + 1 ≤ b) :
    PvsNP.MulU.roundSteps a b k ≤ PvsNP.MulU.roundSteps a' b k := by
  have e1 : PvsNP.MulU.roundSteps a b k
      = PvsNP.MulU.preSteps a b k
        + (PvsNP.MulU.innerChain a b k (a-1) + PvsNP.MulU.resetSteps a k) := rfl
  have e2 : PvsNP.MulU.roundSteps a' b k
      = PvsNP.MulU.preSteps a' b k
        + (PvsNP.MulU.innerChain a' b k (a'-1) + PvsNP.MulU.resetSteps a' k) := rfl
  rw [e1, e2]
  have hp := preSteps_mono h ha hk
  have hi : PvsNP.MulU.innerChain a b k (a-1) ≤ PvsNP.MulU.innerChain a' b k (a'-1) := by
    refine le_trans (innerChain_mono a a' b k (a-1) h (by omega) hk)
      (innerChain_le (by omega))
  have hr := resetSteps_mono (k := k) h
  omega

/-- **`loopChain_mono`**：`k + j ≤ b` 内的 `j` 轮链单调。 -/
theorem loopChain_mono (a a' b k : ℕ) (h : a ≤ a') (ha : 1 ≤ a) :
    ∀ j : ℕ, k + j ≤ b →
      PvsNP.MulU.loopChain a b k j ≤ PvsNP.MulU.loopChain a' b k j
  | 0, _ => by simp [PvsNP.MulU.loopChain]
  | (i+1), hj => by
    have hi : k + i ≤ b := by omega
    have hki : k + i + 1 ≤ b := by omega
    have e1 : PvsNP.MulU.loopChain a b k (i+1)
        = PvsNP.MulU.loopChain a b k i + PvsNP.MulU.roundSteps a b (k+i) := rfl
    have e2 : PvsNP.MulU.loopChain a' b k (i+1)
        = PvsNP.MulU.loopChain a' b k i + PvsNP.MulU.roundSteps a' b (k+i) := rfl
    rw [e1, e2]
    exact Nat.add_le_add (loopChain_mono a a' b k h ha i hi)
      (roundSteps_mono_mul h ha hki)

theorem finSteps_mono {a a' b : ℕ} (h : a ≤ a') (ha : 1 ≤ a) (hb : 1 ≤ b) :
    PvsNP.MulU.finSteps a b ≤ PvsNP.MulU.finSteps a' b := by
  rw [PvsNP.MulU.finSteps_eq a b ha hb, PvsNP.MulU.finSteps_eq a' b (by omega) hb]
  have hab : a*b ≤ a'*b := Nat.mul_le_mul_right b h
  omega

/-! ## 3. `mulSteps` 三分支显式形 -/

theorem mulSteps_zero_b (b : ℕ) : PvsNP.MulU.mulSteps 0 b = b + 2 := by
  rw [PvsNP.MulU.mulSteps, if_pos rfl]

theorem mulSteps_zero_a (a : ℕ) (ha : 1 ≤ a) :
    PvsNP.MulU.mulSteps a 0 = 3*a + 5 := by
  rw [PvsNP.MulU.mulSteps, if_neg (by omega : ¬ a = 0), if_pos rfl, zeroBSteps_eq a ha]
  omega

theorem mulSteps_gen (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    PvsNP.MulU.mulSteps a b
      = (a + 2) + (PvsNP.MulU.loopChain a b 0 b + PvsNP.MulU.finSteps a b) := by
  rw [PvsNP.MulU.mulSteps, if_neg (by omega : ¬ a = 0), if_neg (by omega : ¬ b = 0)]

/-! ## 4. 主定理 -/

/-- **`mulSteps_mono_left`**：`mulSteps` 对首参数单调。 -/
theorem mulSteps_mono_left {a a' b : ℕ} (h : a ≤ a') :
    PvsNP.MulU.mulSteps a b ≤ PvsNP.MulU.mulSteps a' b := by
  rcases Nat.eq_zero_or_pos a with ha0 | ha
  · -- `a = 0`
    subst ha0
    rw [mulSteps_zero_b]
    rcases Nat.eq_zero_or_pos a' with ha'0 | ha'
    · subst ha'0; simp [PvsNP.MulU.mulSteps]
    · rcases Nat.eq_zero_or_pos b with hb0 | hb
      · subst hb0
        rw [mulSteps_zero_a a' ha']
        omega
      · rw [mulSteps_gen a' b ha' hb, PvsNP.MulU.finSteps_eq a' b ha' hb]
        omega
  · -- `a ≥ 1` ⇒ `a' ≥ 1`
    have ha' : 1 ≤ a' := le_trans ha h
    rcases Nat.eq_zero_or_pos b with hb0 | hb
    · subst hb0
      rw [mulSteps_zero_a a ha, mulSteps_zero_a a' ha']
      omega
    · rw [mulSteps_gen a b ha hb, mulSteps_gen a' b ha' hb]
      have hl := loopChain_mono a a' b 0 h ha b (by omega)
      have hf := finSteps_mono h ha hb
      omega

/-! ## 5. 回填：无条件（去单调性假设） -/

/-- **`roundSteps_mono_uncond`**：`IterPhysical.roundSteps` 对首参**无条件**单调。 -/
theorem roundSteps_mono_uncond {x y n c : ℕ} (h : x ≤ y) :
    PvsNP.IterPhysical.roundSteps x n c ≤ PvsNP.IterPhysical.roundSteps y n c :=
  PvsNP.RoundStepsMono.roundSteps_mono h (mulSteps_mono_left h)

/-- **`singleSteps_mono_uncond`**：`IterPhysical.singleSteps` 对首参**无条件**单调。 -/
theorem singleSteps_mono_uncond {x y n c : ℕ} (h : x ≤ y) :
    PvsNP.IterPhysical.singleSteps x n c ≤ PvsNP.IterPhysical.singleSteps y n c :=
  PvsNP.RoundStepsMono.singleSteps_mono h (mulSteps_mono_left h)

/-- **`iterStepsKP_closed_form'`**：D42 闭式，**去掉单调性假设**（`1 ≤ n`）。 -/
theorem iterStepsKP_closed_form' (n c K a : ℕ) (hn : 1 ≤ n) :
    PvsNP.IterPhysical.iterStepsKP n c K a
      ≤ K * PvsNP.IterPhysical.roundSteps ((a + c) * (n + 1) ^ K) n c :=
  PvsNP.RoundStepsMono.iterStepsKP_closed_form n c K a hn
    (fun x y h => roundSteps_mono_uncond h)

/-- 同一闭式的整趟口径（去假设）。 -/
theorem wholeRun_closed_form' (n c K a : ℕ) (hn : 1 ≤ n) :
    PvsNP.IterPhysical.iterStepsKP n c K a
      ≤ K * PvsNP.IterPhysical.roundSteps ((a + c) * (n + 1) ^ K) n c :=
  iterStepsKP_closed_form' n c K a hn

end MulStepsMono
end PvsNP
