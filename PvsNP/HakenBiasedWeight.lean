/-
  PvsNP/HakenBiasedWeight.lean — 偏置测度的**整数化**地基（不碰概率实数）

  动机（接 `HakenBipolar`）：双极限制下的宽度论证需要一个「偏向未定」的测度：
  给每个变元三种状态 —— `true` / `false` / 未定 —— 让未定变元的权重远大于已定变元，
  这样「每个限制的权重」是一个**整数**，所有计数都是 `ℕ` 上的精确等式，
  不引入任何概率、实数、极限。

  本文件只做测度的**分母**（总权重）与两个**子集权重**，全部是纯 `Nat`：

    §1  `Restr v := Fin v → Option Bool` 是一个限制（`none` = 未定）。
        权重 `wt m ρ = m ^ #{i | ρ i = none}`：`true`/`false` 各算 1，未定算 `m`。
        并证明它等于逐坐标乘积 `∏ i, (if ρ i = none then m else 1)`（`wt_eq_prod`）。
    §2  逐坐标允许集 `t : Fin v → Finset (Option Bool)` 下，所有满足 `ρ i ∈ t i`
        的限制的权重和 = 各坐标「允许集内权重和」的乘积（`sum_weight_piFinset`）。
    §3  取全体（`t ≡ univ`）：`Σ_ρ wt m ρ = (m + 2)^v`（`totalWeight_eq`）——
        `1 + 1 + m` 的乘积归纳。再取 `m = 4n+1`、`v = (n+1)^2`（`biasedTotal_square`），
        `m` 恒为奇数，总权重 `= (4n+3)^((n+1)^2)`。
    §4  两个子集权重（`S` 是固定住的 `w` 个变元，`w = #S`）：
          * `S` 上**全部被赋值**（真/假任意）⇒ `2^w · (m+2)^(v-w)`；
          * `S` 上**全部未定**                ⇒ `m^w · (m+2)^(v-w)`。
    §5  `n = 2` 读数：`v = 9`、`m = 9`、总权重 `11^9 = 2357947691`，另给 `#eval` 与 `decide` 两种机检。

  口径：`Restr v` 的 `v` 就是变元个数；`v = (n+1)^2` 时对应 (鸽, 洞) 的整个方阵。
  纯 `Nat`；零 `sorry` / `admit` / 新 `axiom`；只读 import `HakenBipolar` 与所需 Mathlib 大算子模块。
-/
import PvsNP.HakenBipolar
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace PvsNP.HakenBiasedWeight

open Finset

/-! ## §1 限制与整数权重 -/

/-- 一个限制：给 `v` 个变元各指派 真 / 假 / 未定（`none`）。 -/
abbrev Restr (v : ℕ) := Fin v → Option Bool

/-- 未定的变元个数。 -/
def unsetCount {v : ℕ} (ρ : Restr v) : ℕ :=
  (univ.filter (fun i => ρ i = none)).card

/-- **偏置权重**：`true` / `false` 各算 1，未定算 `m`。
    `m ≥ 2` 时「未定」严格比「已定」重，这就是「偏置」的全部内容。 -/
def wt {v : ℕ} (m : ℕ) (ρ : Restr v) : ℕ := m ^ unsetCount ρ

/-- 权重 = 逐坐标因子 `(if ρ i = none then m else 1)` 的乘积。
    这是 §2 乘积恒等式的桥：`m^(未定数)` 变成 `∏`。 -/
lemma wt_eq_prod {v : ℕ} (m : ℕ) (ρ : Restr v) :
    wt m ρ = ∏ i, (if ρ i = none then m else 1) := by
  rw [wt, unsetCount, ← Finset.prod_const, Finset.prod_filter]

/-- `m > 0` 时每个限制的权重都是正的（`m = 0` 时未定的限制权重会是 0）。 -/
lemma wt_pos {v : ℕ} {m : ℕ} (hm : 0 < m) (ρ : Restr v) : 0 < wt m ρ :=
  pow_pos hm _

/-- 已定的限制（一个未定都没有）权重恰为 1。 -/
lemma wt_of_unsetCount_zero {v : ℕ} (m : ℕ) (ρ : Restr v) (h : unsetCount ρ = 0) :
    wt m ρ = 1 := by
  rw [wt, h, pow_zero]

/-! ## §2 逐坐标允许集的乘积恒等式 -/

/-- **主乘积恒等式**：逐坐标允许集 `t` 下，所有限制的权重和
    = 每个坐标「允许集内权重和」的乘积。
    证明就是把 `wt` 拆成 `∏`（`wt_eq_prod`），再用 `Finset.prod_univ_sum` 交换乘积与和。 -/
theorem sum_weight_piFinset {v : ℕ} (m : ℕ) (t : Fin v → Finset (Option Bool)) :
    (∑ ρ ∈ Fintype.piFinset t, wt m ρ)
      = ∏ i, ∑ o ∈ t i, (if o = none then m else 1) := by
  rw [Finset.prod_univ_sum (t := t)
    (f := fun (_ : Fin v) (o : Option Bool) => if o = none then m else 1)]
  exact Finset.sum_congr rfl fun ρ _ => wt_eq_prod m ρ

/-- 单坐标、允许集为全体时的权重和：`1 + 1 + m`。 -/
lemma sum_univ_option (m : ℕ) :
    (∑ o ∈ (univ : Finset (Option Bool)), (if o = none then m else 1)) = m + 2 := by
  have h : (univ : Finset (Option Bool)) = ({none, some true, some false} :
      Finset (Option Bool)) := by
    ext o
    rcases o with _ | (_ | _) <;> simp
  rw [h]
  simp

/-- 单坐标、允许集为 `{some true, some false}` 时的权重和：`1 + 1`。 -/
lemma sum_bools_option (m : ℕ) :
    (∑ o ∈ ({some true, some false} : Finset (Option Bool)),
        (if o = none then m else 1)) = 2 := by
  simp

/-- 单坐标、允许集为 `{none}` 时的权重和：`m`。 -/
lemma sum_none_option (m : ℕ) :
    (∑ o ∈ ({none} : Finset (Option Bool)), (if o = none then m else 1)) = m := by
  simp

/-! ## §3 总权重 `(m+2)^v` -/

/-- 所有限制的权重和：偏置测度的「分母」。 -/
def totalWeight (m v : ℕ) : ℕ := ∑ ρ : Restr v, wt m ρ

/-- **总权重恒等式**：`Σ_ρ m^#{未定} = (1+1+m)^v = (m+2)^v`。
    直观：每个坐标有 3 种选择，权重分别是 1、1、m；逐坐标相乘再全展开。 -/
theorem totalWeight_eq (m v : ℕ) : totalWeight m v = (m + 2) ^ v := by
  have h : (∑ ρ : Restr v, wt m ρ)
      = ∑ ρ ∈ Fintype.piFinset (fun _ : Fin v => (univ : Finset (Option Bool))),
          wt m ρ := by
    rw [Fintype.piFinset_univ]
  unfold totalWeight
  rw [h, sum_weight_piFinset]
  simp only [sum_univ_option]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `m = 4n+1`、`v = (n+1)^2`：`m` 恒奇数，总权重 `= (4n+3)^((n+1)^2)`。 -/
theorem biasedTotal_square (n : ℕ) :
    totalWeight (4 * n + 1) ((n + 1) ^ 2) = (4 * n + 3) ^ ((n + 1) ^ 2) := by
  rw [totalWeight_eq]

/-- 取 `n = 0`：`v = 1`、`m = 1`，总权重 `= 3^1`（退化但非空）。 -/
example : totalWeight 1 1 = 3 := by
  rw [totalWeight_eq]
  norm_num

/-! ## §4 两个子集权重 -/

/-- `S` 上的变元一律「已赋值」（真或假），其余坐标不设限。 -/
def specAssigned {v : ℕ} (S : Finset (Fin v)) : Fin v → Finset (Option Bool) :=
  fun i => if i ∈ S then {some true, some false} else univ

/-- `S` 上的变元一律「未定」，其余坐标不设限。 -/
def specUnset {v : ℕ} (S : Finset (Fin v)) : Fin v → Finset (Option Bool) :=
  fun i => if i ∈ S then {none} else univ

/-- `specAssigned` 的逐坐标权重和。 -/
lemma sum_specAssigned_coord {v : ℕ} (m : ℕ) (S : Finset (Fin v)) (i : Fin v) :
    (∑ o ∈ specAssigned S i, (if o = none then m else 1))
      = if i ∈ S then 2 else m + 2 := by
  unfold specAssigned
  split_ifs with hi
  · exact sum_bools_option m
  · exact sum_univ_option m

/-- `specUnset` 的逐坐标权重和。 -/
lemma sum_specUnset_coord {v : ℕ} (m : ℕ) (S : Finset (Fin v)) (i : Fin v) :
    (∑ o ∈ specUnset S i, (if o = none then m else 1))
      = if i ∈ S then m else m + 2 := by
  unfold specUnset
  split_ifs with hi
  · exact sum_none_option m
  · exact sum_univ_option m

/-- 逐坐标「`S` 内取 `a`、`S` 外取 `b`」的乘积 = `a^#S · b^(v-#S)`。 -/
lemma prod_ite_mem {v : ℕ} (S : Finset (Fin v)) (a b : ℕ) :
    (∏ i : Fin v, (if i ∈ S then a else b)) = a ^ S.card * b ^ (v - S.card) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin v)))
    (p := fun i => i ∈ S) (f := fun i => if i ∈ S then a else b)]
  have h₁ : (univ.filter (fun i : Fin v => i ∈ S)) = S := by
    ext i
    simp
  have h₂ : (univ.filter (fun i : Fin v => ¬ i ∈ S)).card = v - S.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin v))) (p := fun i => i ∈ S)
    rw [h₁] at h
    simp at h
    omega
  have hp : (∏ x ∈ S, (if x ∈ S then a else b)) = a ^ S.card := by
    rw [Finset.prod_congr (g := fun _ => a) rfl (fun x hx => by simp [hx]),
      Finset.prod_const]
  have hq : (∏ x ∈ univ.filter (fun i : Fin v => ¬ i ∈ S),
      (if x ∈ S then a else b)) = b ^ (v - S.card) := by
    rw [Finset.prod_congr (g := fun _ => b) rfl (fun x hx => by
      simp only [Finset.mem_filter] at hx
      simp [hx.2]), Finset.prod_const, h₂]
  rw [h₁, hp, hq]

/-- `S` 上的变元被「赋值」这件事，就是它落在 `specAssigned S` 里。 -/
lemma mem_specAssigned_iff {v : ℕ} (S : Finset (Fin v)) (ρ : Restr v) :
    (∀ i, ρ i ∈ specAssigned S i) ↔ ∀ i ∈ S, ρ i ≠ none := by
  unfold specAssigned
  constructor
  · intro h i hi
    have hi' := h i
    simp only [hi, ite_true, Finset.mem_insert, Finset.mem_singleton] at hi'
    rcases hi' with h1 | h1 <;> simp [h1]
  · intro h i
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, Finset.mem_insert, Finset.mem_singleton]
      cases hρ : ρ i with
      | none => exact absurd hρ (h i hi)
      | some b => cases b <;> simp
    · simp only [hi, ite_false]
      exact Finset.mem_univ _

/-- `S` 上的变元「未定」这件事，就是它落在 `specUnset S` 里。 -/
lemma mem_specUnset_iff {v : ℕ} (S : Finset (Fin v)) (ρ : Restr v) :
    (∀ i, ρ i ∈ specUnset S i) ↔ ∀ i ∈ S, ρ i = none := by
  unfold specUnset
  constructor
  · intro h i hi
    have hi' := h i
    simpa [hi] using hi'
  · intro h i
    by_cases hi : i ∈ S
    · simp [hi, h i hi]
    · simp [hi]

/-- **子集权重（全赋值版）**：固定 `S` 上的 `w = #S` 个变元「已被赋值」（真假任意），
    其余变元任意，则权重和 `= 2^w · (m+2)^(v-w)`。
    直观：`S` 内每个坐标只有 `true`/`false` 两选，各重 1，共 `2^w`；
    外面每个坐标仍三选，共 `(m+2)^(v-w)`。 -/
theorem sum_weight_assignedOn {v : ℕ} (m : ℕ) (S : Finset (Fin v)) :
    (∑ ρ : Restr v, if (∀ i ∈ S, ρ i ≠ none) then wt m ρ else 0)
      = 2 ^ S.card * (m + 2) ^ (v - S.card) := by
  have hfilter : (univ.filter (fun ρ : Restr v => ∀ i ∈ S, ρ i ≠ none))
      = Fintype.piFinset (specAssigned S) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact (mem_specAssigned_iff S ρ).symm
  rw [← Finset.sum_filter, hfilter, sum_weight_piFinset]
  simp only [sum_specAssigned_coord]
  exact prod_ite_mem S 2 (m + 2)

/-- **子集权重（全未定版）**：固定 `S` 上的 `w = #S` 个变元「全部未定」，
    其余变元任意，则权重和 `= m^w · (m+2)^(v-w)`。 -/
theorem sum_weight_unsetOn {v : ℕ} (m : ℕ) (S : Finset (Fin v)) :
    (∑ ρ : Restr v, if (∀ i ∈ S, ρ i = none) then wt m ρ else 0)
      = m ^ S.card * (m + 2) ^ (v - S.card) := by
  have hfilter : (univ.filter (fun ρ : Restr v => ∀ i ∈ S, ρ i = none))
      = Fintype.piFinset (specUnset S) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact (mem_specUnset_iff S ρ).symm
  rw [← Finset.sum_filter, hfilter, sum_weight_piFinset]
  simp only [sum_specUnset_coord]
  exact prod_ite_mem S m (m + 2)

/-- 一致性：`S = ∅` 时两条子集公式都退回总权重 `(m+2)^v`。 -/
example (m v : ℕ) :
    (∑ ρ : Restr v, if (∀ i ∈ (∅ : Finset (Fin v)), ρ i ≠ none) then wt m ρ else 0)
      = (m + 2) ^ v := by
  rw [sum_weight_assignedOn]
  simp

/-- 一致性（未定版）：`S = ∅` 同样退回总权重。 -/
example (m v : ℕ) :
    (∑ ρ : Restr v, if (∀ i ∈ (∅ : Finset (Fin v)), ρ i = none) then wt m ρ else 0)
      = (m + 2) ^ v := by
  rw [sum_weight_unsetOn]
  simp

/-! ## §5 `n = 2` 读数：`v = 9`、`m = 9`、总权重 `11^9` -/

-- `n = 2` 的变元数：`(2+1)^2 = 9`。
#eval ((2 + 1) ^ 2 : ℕ)
-- `n = 2` 的权重基数：`4·2+1 = 9`（奇数）。
#eval (4 * 2 + 1 : ℕ)
-- 总权重：`11^9`。
#eval totalWeight 9 9
-- 对读：`11^9` 的字面值。
#eval ((11 : ℕ) ^ 9)

/-- 固定前两个变元（`w = 2`）为「已赋值」。 -/
def S2 : Finset (Fin 9) := {0, 1}

-- 全赋值版的和。
#eval (∑ ρ : Restr 9, if (∀ i ∈ S2, ρ i ≠ none) then wt 9 ρ else 0)
-- 公式预测：`2^2 · 11^7`。
#eval ((2 : ℕ) ^ 2 * 11 ^ 7)

-- 全未定版的和。
#eval (∑ ρ : Restr 9, if (∀ i ∈ S2, ρ i = none) then wt 9 ρ else 0)
-- 公式预测：`9^2 · 11^7`。
#eval ((9 : ℕ) ^ 2 * 11 ^ 7)

/-- 机检（小端到端，`v = 4`、`m = 5`）：定义直接算出的总权重 `= 7^4 = 2401`。 -/
example : totalWeight 5 4 = 2401 := by decide

/-- 机检：`n = 2` 的总权重是具体数 `11^9 = 2357947691`（不是空真等式）。 -/
example : totalWeight 9 9 = 2357947691 := by
  rw [totalWeight_eq]
  norm_num

/-- 机检：`n = 2`、`w = 2` 的全赋值权重和 `= 2^2 · 11^7 = 77948684`。 -/
example : (∑ ρ : Restr 9, if (∀ i ∈ S2, ρ i ≠ none) then wt 9 ρ else 0)
    = 77948684 := by
  rw [sum_weight_assignedOn]
  norm_num [S2]

/-- 机检：`n = 2`、`w = 2` 的全未定权重和 `= 9^2 · 11^7 = 1578460851`。 -/
example : (∑ ρ : Restr 9, if (∀ i ∈ S2, ρ i = none) then wt 9 ρ else 0)
    = 1578460851 := by
  rw [sum_weight_unsetOn]
  norm_num [S2]

/-- 机检：恒等式在 `n = 2` 的方阵口径上生效（`biasedTotal_square` 的 `n = 2` 实例）。 -/
example : totalWeight 9 9 = 11 ^ 9 :=
  biasedTotal_square 2

end PvsNP.HakenBiasedWeight
