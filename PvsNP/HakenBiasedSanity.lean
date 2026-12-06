/-
  PvsNP/HakenBiasedSanity.lean — `m = 4n+1` 偏置测度的**权重体检表**（只算数）

  在 `HakenBiasedWeight` 的整数测度 `wtB m ρ = m ^ #{未定}` 上取
  `m = 4n+1`、`v = (n+1)^2`、`W = n/2`、`k = n/4`，算四个事件的权重和，
  并与总权重 `(m+2)^v` 交叉相乘比较大小：

    ① noDrop（`v` 个变元全 unset）               : `m^v`
    ② 某鸽子句（`n` 个变元）全 unset              : `m^n·(m+2)^(v-n)`
    ③ 该句里 `≥ W` 个 unset                      : `Σ_{j≥W} C(n,j)·m^j·2^(n-j)·(m+2)^(v-n)`
    ④ 该句里 `≥ k` 个 unset（⇔ 赋值 ≤ n-k）       : `Σ_{j≥k} C(n,j)·m^j·2^(n-j)·(m+2)^(v-n)`

  边界：本文件只给**测度数值**，不涉及反驳树 / width / 下界，不是 Haken 定理的
  一部分；③④ 是精确等式（`sum_weight_unsetAtLeast`，任意阈值 `t` 都成立）；
  「典型/稀有」只用两种硬证据：`② ≤ ③`（`block_le_tail`）与 `n = 4/8` 的整数读数。
  零 `sorry` / 零 `admit` / 零新 `axiom`；只写本文件，项目内只 import `HakenBiasedWeight`。
-/
import PvsNP.HakenBiasedWeight
import Mathlib.Tactic

namespace PvsNP.HakenBiasedSanity

open Finset
open PvsNP.HakenBiasedWeight
  (Restr unsetCount wt_eq_prod totalWeight totalWeight_eq
   sum_univ_option sum_bools_option sum_none_option sum_weight_unsetOn prod_ite_mem)

/-- 偏置权重 `wtB m ρ = m ^ #{未定}`。
    取个别名是因为根命名空间里另有 `PvsNP.wt : Option Bool → ℚ`（概率口径），
    在 `PvsNP.*` 里裸写 `wt` 会先解析到它。 -/
abbrev wtB {v : ℕ} (m : ℕ) (ρ : Restr v) : ℕ := PvsNP.HakenBiasedWeight.wt m ρ

/-! ## §1 参数 -/

/-- 权重基数 `m = 4n+1`（恒奇数）。 -/
def M (n : ℕ) : ℕ := 4 * n + 1

/-- 变元数 `v = (n+1)^2`。 -/
def V (n : ℕ) : ℕ := (n + 1) ^ 2

/-- ③ 的宽阈值 `W = n/2`。 -/
def W (n : ℕ) : ℕ := n / 2

/-- ④ 的每鸽未定下限 `k = n/4`。 -/
def K (n : ℕ) : ℕ := n / 4

/-! ## §2 事件①：noDrop（全 unset） -/

/-- 全 unset 的那**一个**限制，权重恰为 `m^v`。 -/
theorem noDrop_wt (m v : ℕ) : wtB m (fun _ : Fin v => none) = m ^ v := by
  simp [wtB, PvsNP.HakenBiasedWeight.wt, unsetCount]

/-- ① 的**权重和**（事件只有一个点）：`m^v`。 -/
theorem noDrop_sum (m v : ℕ) :
    (∑ ρ : Restr v, if (∀ i, ρ i = none) then wtB m ρ else 0) = m ^ v := by
  simpa using sum_weight_unsetOn m (univ : Finset (Fin v))

/-- ① 严格小于总权重（`m ≥ 1`、`v ≥ 1`）。 -/
theorem noDrop_lt_total {m v : ℕ} (hv : 0 < v) : m ^ v < (m + 2) ^ v :=
  Nat.pow_lt_pow_left (by omega) (by omega)

/-! ## §3 事件②：某鸽子句全 unset -/

/-- ②：固定 `S`（`|S| = n`）上全部 unset 的权重和 `= m^n · (m+2)^(v-n)`。 -/
theorem block_unset (m : ℕ) {v : ℕ} (S : Finset (Fin v)) (n : ℕ) (hS : S.card = n) :
    (∑ ρ : Restr v, if (∀ i ∈ S, ρ i = none) then wtB m ρ else 0)
      = m ^ n * (m + 2) ^ (v - n) := by
  rw [sum_weight_unsetOn, hS]

/-! ## §4 工具：逐坐标因子与「恰好 `A` 未定」的事件权重 -/

/-- 逐坐标因子：`A` 内必须读 `none`；`S \ A` 内必须已赋值；`S` 外不设限。 -/
def evF {v : ℕ} (m : ℕ) (S A : Finset (Fin v)) (i : Fin v) (o : Option Bool) : ℕ :=
  if i ∈ A then (if o = none then m else 0)
  else if i ∈ S then (if o ≠ none then 1 else 0)
  else (if o = none then m else 1)

/-- 因子之积 = 权重 × 「在 `S` 里恰好 `A` 这些坐标未定」的指示。 -/
theorem prod_evF {v m : ℕ} {S A : Finset (Fin v)} (hA : A ⊆ S) (ρ : Restr v) :
    (∏ i, evF m S A i (ρ i))
      = if (∀ i ∈ A, ρ i = none) ∧ (∀ i ∈ S, i ∉ A → ρ i ≠ none) then wtB m ρ else 0 := by
  by_cases h : (∀ i ∈ A, ρ i = none) ∧ (∀ i ∈ S, i ∉ A → ρ i ≠ none)
  · rw [if_pos h]
    rw [show wtB m ρ = ∏ i, (if ρ i = none then m else 1) from wt_eq_prod m ρ]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    unfold evF
    by_cases hiA : i ∈ A
    · rw [if_pos hiA, if_pos (h.1 i hiA), if_pos (h.1 i hiA)]
    · rw [if_neg hiA]
      by_cases hiS : i ∈ S
      · rw [if_pos hiS, if_neg (h.2 i hiS hiA), if_pos (h.2 i hiS hiA)]
      · rw [if_neg hiS]
  · rw [if_neg h]
    by_cases h1 : ∀ i ∈ A, ρ i = none
    · have h2 : ¬ ∀ i ∈ S, i ∉ A → ρ i ≠ none := fun hh => h ⟨h1, hh⟩
      push_neg at h2
      obtain ⟨i, hiS, hiA, hin⟩ := h2
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by unfold evF; rw [if_neg hiA, if_pos hiS, if_neg (by simpa using hin)])
    · push_neg at h1
      obtain ⟨i, hiA, hin⟩ := h1
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by unfold evF; rw [if_pos hiA, if_neg (by simpa using hin)])

/-- 单坐标因子之和：`A` 内 `m`，`S \ A` 内 `2`，`S` 外 `m+2`。 -/
theorem sum_evF {v m : ℕ} (S A : Finset (Fin v)) (i : Fin v) :
    (∑ o : Option Bool, evF m S A i o)
      = if i ∈ A then m else if i ∈ S then 2 else m + 2 := by
  by_cases hiA : i ∈ A
  · simp only [evF, if_pos hiA,
      show (univ : Finset (Option Bool)) = {none, some true, some false} from by decide]
    simp
  · simp only [evF, if_neg hiA]
    by_cases hiS : i ∈ S
    · simp only [if_pos hiS,
        show (univ : Finset (Option Bool)) = {none, some true, some false} from by decide]
      simp
    · simp only [if_neg hiS]
      exact sum_univ_option m

/-- 三档逐坐标乘积：`m^|A| · 2^(|S|-|A|) · (m+2)^(v-|S|)`。 -/
theorem prod_three {v : ℕ} {S A : Finset (Fin v)} (hA : A ⊆ S) (m : ℕ) :
    (∏ i, (if i ∈ A then m else if i ∈ S then 2 else m + 2))
      = m ^ A.card * 2 ^ (S.card - A.card) * (m + 2) ^ (v - S.card) := by
  -- 把三档 ite 拆成三个两档 ite 之积（逐坐标验证）
  have hfac : ∀ i : Fin v, (if i ∈ A then m else if i ∈ S then 2 else m + 2)
      = (if i ∈ A then m else 1) * (if i ∈ S \ A then 2 else 1)
        * (if i ∈ S then 1 else m + 2) := by
    intro i
    by_cases hiA : i ∈ A
    · have hiS : i ∈ S := hA hiA
      have hni : i ∉ S \ A := fun h => (Finset.mem_sdiff.mp h).2 hiA
      have e1 : (if i ∈ A then m else if i ∈ S then 2 else m + 2) = m := by simp [hiA]
      have e2 : (if i ∈ A then m else 1) = m := by simp [hiA]
      have e3 : (if i ∈ S \ A then 2 else 1) = 1 := by simp [hni]
      have e4 : (if i ∈ S then 1 else m + 2) = 1 := by simp [hiS]
      rw [e1, e2, e3, e4] <;> ring
    · by_cases hiS : i ∈ S
      · have his : i ∈ S \ A := Finset.mem_sdiff.mpr ⟨hiS, hiA⟩
        have e1 : (if i ∈ A then m else if i ∈ S then 2 else m + 2) = 2 := by simp [hiA, hiS]
        have e2 : (if i ∈ A then m else 1) = 1 := by simp [hiA]
        have e3 : (if i ∈ S \ A then 2 else 1) = 2 := by simp [his]
        have e4 : (if i ∈ S then 1 else m + 2) = 1 := by simp [hiS]
        rw [e1, e2, e3, e4] <;> ring
      · have hns : i ∉ S \ A := fun h => hiS (Finset.mem_sdiff.mp h).1
        have e1 : (if i ∈ A then m else if i ∈ S then 2 else m + 2) = m + 2 := by
          simp [hiA, hiS]
        have e2 : (if i ∈ A then m else 1) = 1 := by simp [hiA]
        have e3 : (if i ∈ S \ A then 2 else 1) = 1 := by simp [hns]
        have e4 : (if i ∈ S then 1 else m + 2) = m + 2 := by simp [hiS]
        rw [e1, e2, e3, e4] <;> ring
  rw [Finset.prod_congr rfl (fun i (_ : i ∈ (univ : Finset (Fin v))) => hfac i),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_ite_mem A m 1, prod_ite_mem (S \ A) 2 1, prod_ite_mem S 1 (m + 2),
    Finset.card_sdiff, Finset.inter_eq_left.mpr hA]
  simp only [one_pow, mul_one, one_mul, mul_assoc]

/-- 换和序：函数空间上的乘积和 = 逐坐标和之积。 -/
theorem sum_prod_eq {v : ℕ} (g : Fin v → Option Bool → ℕ) :
    (∑ ρ : Restr v, ∏ i, g i (ρ i)) = ∏ i, ∑ o, g i o := by
  simpa [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (s := (univ : Finset (Option Bool))) (g := g))

/-- **「恰好 `A` 未定」的精确权重**：`m^|A| · 2^(|S|-|A|) · (m+2)^(v-|S|)`。 -/
theorem sum_wt_event {v m : ℕ} {S A : Finset (Fin v)} (hA : A ⊆ S) :
    (∑ ρ : Restr v,
        if (∀ i ∈ A, ρ i = none) ∧ (∀ i ∈ S, i ∉ A → ρ i ≠ none) then wtB m ρ else 0)
      = m ^ A.card * 2 ^ (S.card - A.card) * (m + 2) ^ (v - S.card) := by
  rw [show (∑ ρ : Restr v,
        if (∀ i ∈ A, ρ i = none) ∧ (∀ i ∈ S, i ∉ A → ρ i ≠ none) then wtB m ρ else 0)
      = ∑ ρ : Restr v, ∏ i, evF m S A i (ρ i) from
    Finset.sum_congr rfl (fun ρ _ => (prod_evF hA ρ).symm)]
  rw [sum_prod_eq]
  simp_rw [sum_evF]
  exact prod_three hA m

/-! ## §5 尾和定理：`≥ t` 个未定的精确权重 -/

/-- **主定理**：`S` 里未定数 `≥ t` 的权重和
    `= Σ_{j} C(|S|,j) · m^j · 2^(|S|-j) · (m+2)^(v-|S|)`（只取 `t ≤ j` 项）。
    按「未定集 `A ⊆ S`」分类：每个 `A` 的精确权重是 §4 的 `sum_wt_event`。 -/
theorem sum_weight_unsetAtLeast {v : ℕ} (m t : ℕ) (S : Finset (Fin v)) :
    (∑ ρ : Restr v, if t ≤ (S.filter (fun i => ρ i = none)).card then wtB m ρ else 0)
      = ∑ j ∈ range (S.card + 1),
          S.card.choose j *
            (if t ≤ j then m ^ j * 2 ^ (S.card - j) * (m + 2) ^ (v - S.card) else 0) := by
  classical
  -- 唯一性：`A` 上的两条要求把 `A` 钉死成「未定集」
  have key : ∀ (ρ : Restr v) (A : Finset (Fin v)), A ⊆ S →
      (∀ i ∈ A, ρ i = none) → (∀ i ∈ S, i ∉ A → ρ i ≠ none) →
      A = S.filter (fun i => ρ i = none) := by
    intro ρ A hAsub h1 h2
    ext i
    constructor
    · intro hiA
      exact Finset.mem_filter.mpr ⟨hAsub hiA, h1 i hiA⟩
    · intro hiB
      obtain ⟨hiS, hin⟩ := Finset.mem_filter.mp hiB
      by_contra hiA
      exact (h2 i hiS hiA) hin
  -- 逐点：把「≥ t 个未定」写成「未定集恰为 A」的互斥和
  have hpt : ∀ ρ : Restr v,
      (if t ≤ (S.filter (fun i => ρ i = none)).card then wtB m ρ else 0)
        = ∑ A ∈ S.powerset,
            (if t ≤ A.card then
              (if (∀ i ∈ A, ρ i = none) ∧ (∀ i ∈ S, i ∉ A → ρ i ≠ none)
                then wtB m ρ else 0)
            else 0) := by
    intro ρ
    set B : Finset (Fin v) := S.filter (fun i => ρ i = none) with hB
    have hBp : B ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hevB : (∀ i ∈ B, ρ i = none) ∧ (∀ i ∈ S, i ∉ B → ρ i ≠ none) := by
      constructor
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i hiS hiB
        by_contra hne
        exact hiB (Finset.mem_filter.mpr ⟨hiS, by simpa using hne⟩)
    rw [Finset.sum_eq_single B]
    · by_cases hc : t ≤ B.card
      · simp only [if_pos hc, if_pos hevB]
      · simp [hc]
    · intro A hA hAB
      have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
      by_cases hcard : t ≤ A.card
      · simp only [if_pos hcard]
        by_cases hev : (∀ i ∈ A, ρ i = none) ∧ (∀ i ∈ S, i ∉ A → ρ i ≠ none)
        · exact absurd (key ρ A hAsub hev.1 hev.2) hAB
        · simp [hev]
      · simp [hcard]
    · intro hnot
      exact absurd hBp hnot
  rw [Finset.sum_congr rfl (fun ρ _ => hpt ρ), Finset.sum_comm]
  trans ∑ A ∈ S.powerset,
      (if t ≤ A.card then m ^ A.card * 2 ^ (S.card - A.card) * (m + 2) ^ (v - S.card) else 0)
  · refine Finset.sum_congr rfl (fun A hA => ?_)
    have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
    by_cases hc : t ≤ A.card
    · simp only [if_pos hc]
      exact sum_wt_event hAsub
    · simp [hc]
  · rw [Finset.sum_powerset_apply_card
      (fun j => if t ≤ j then m ^ j * 2 ^ (S.card - j) * (m + 2) ^ (v - S.card) else 0)]
    simp only [nsmul_eq_mul, Nat.cast_id]

/-! ## §6 ③④ 的读数与「赋值 ≤ n-k」的桥 -/

/-- ③：`S`（`|S| = n`）里 `≥ t` 个未定的精确权重和。 -/
theorem wide_unset (m : ℕ) {v : ℕ} (S : Finset (Fin v)) (n t : ℕ) (hS : S.card = n) :
    (∑ ρ : Restr v, if t ≤ (S.filter (fun i => ρ i = none)).card then wtB m ρ else 0)
      = ∑ j ∈ range (n + 1),
          n.choose j *
            (if t ≤ j then m ^ j * 2 ^ (n - j) * (m + 2) ^ (v - n) else 0) := by
  rw [sum_weight_unsetAtLeast, hS]

/-- ④ 的语义桥：`n` 个变元里未定 `u` 个 ⇒「赋值 `n-u ≤ n-k`」⇔「`k ≤ u`」。 -/
theorem assigned_le_iff {n k u : ℕ} (hkn : k ≤ n) (hun : u ≤ n) :
    n - u ≤ n - k ↔ k ≤ u := by
  omega

/-! ## §7 两个硬比较：归一化与 ② ≤ ③ -/

/-- 二项式闭式：`Σ_j C(w,j)·m^j·2^(w-j) = (m+2)^w`。 -/
theorem binomial_closed (m w : ℕ) :
    (∑ j ∈ range (w + 1), w.choose j * (m ^ j * 2 ^ (w - j))) = (m + 2) ^ w := by
  rw [add_pow]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  push_cast
  ring

/-- 归一化体检：`t = 0` 时尾和公式退回总权重 `(m+2)^v`（`|S| ≤ v`）。
    这条说明 §5 的闭式不是「随便写个式子」——它守恒。 -/
theorem tail_zero (m : ℕ) {v : ℕ} (S : Finset (Fin v)) (hw : S.card ≤ v) :
    (∑ j ∈ range (S.card + 1),
        S.card.choose j * (m ^ j * 2 ^ (S.card - j) * (m + 2) ^ (v - S.card)))
      = (m + 2) ^ v := by
  rw [show (∑ j ∈ range (S.card + 1),
        S.card.choose j * (m ^ j * 2 ^ (S.card - j) * (m + 2) ^ (v - S.card)))
      = ∑ j ∈ range (S.card + 1),
          (m + 2) ^ (v - S.card) * (S.card.choose j * (m ^ j * 2 ^ (S.card - j))) from
    Finset.sum_congr rfl (fun j _ => by ring)]
  rw [← Finset.mul_sum, binomial_closed, ← pow_add, Nat.sub_add_cancel hw]

/-- ② ≤ ③（`t ≤ n`）：`j = n` 那一项就是 ②。故 ③ 至少拿到 ② 的全部权重。 -/
theorem block_le_tail (m : ℕ) {v n t : ℕ} (ht : t ≤ n) :
    m ^ n * (m + 2) ^ (v - n)
      ≤ ∑ j ∈ range (n + 1),
          n.choose j *
            (if t ≤ j then m ^ j * 2 ^ (n - j) * (m + 2) ^ (v - n) else 0) := by
  have hmem : n ∈ range (n + 1) := by simp
  have hterm : n.choose n *
      (if t ≤ n then m ^ n * 2 ^ (n - n) * (m + 2) ^ (v - n) else 0)
      = m ^ n * (m + 2) ^ (v - n) := by
    rw [if_pos ht, Nat.choose_self]; simp
  have h := Finset.single_le_sum
    (f := fun j => n.choose j *
      (if t ≤ j then m ^ j * 2 ^ (n - j) * (m + 2) ^ (v - n) else 0))
    (fun j _ => Nat.zero_le _) hmem
  rwa [hterm] at h

/-! ## §8 读数：`n = 4` 与 `n = 8` -/

/-- ③④ 的闭式（方便 `#eval`）。 -/
def tailSum (m n v t : ℕ) : ℕ :=
  ∑ j ∈ range (n + 1),
    n.choose j * (if t ≤ j then m ^ j * 2 ^ (n - j) * (m + 2) ^ (v - n) else 0)

/-- 总权重 `(m+2)^v`；① 的权重 `m^v`；② 的权重 `m^n(m+2)^(v-n)`；
    ③④ 走 `tailSum`（阈值分别是 `W = n/2` 与 `K = n/4`）。 -/
def tot (n : ℕ) : ℕ := (M n + 2) ^ V n

def e1 (n : ℕ) : ℕ := M n ^ V n

def e2 (n : ℕ) : ℕ := M n ^ n * (M n + 2) ^ (V n - n)

def e3 (n : ℕ) : ℕ := tailSum (M n) n (V n) (W n)

def e4 (n : ℕ) : ℕ := tailSum (M n) n (V n) (K n)

/-- 交叉相乘：事件权重是否**超过**总权重的一半（`true` = 典型）。 -/
def overHalf (n w : ℕ) : Bool := decide (tot n < 2 * w)

/-- 权重占比（小数；只用来看数量级，精确比较在上面用 `decide` 做）。 -/
def ratio (w total : ℕ) : Float := w.toFloat / total.toFloat

/-- 非空实例：`Fin (V n)` 里确实有 `n` 元子集（`wide_unset` 的前提不空）。 -/
def blk (n : ℕ) : Finset (Fin (V n)) :=
  (univ : Finset (Fin n)).map
    ⟨fun i => ⟨i.1, by
        have h : n ≤ V n := by unfold V; nlinarith
        omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; simpa using this)⟩

theorem blk_card (n : ℕ) : (blk n).card = n := by simp [blk]

-- 参数：n = 4 ⇒ m=17, v=25, W=2, k=1 ；n = 8 ⇒ m=33, v=81, W=4, k=2
#eval ((M 4, V 4, W 4, K 4), (M 8, V 8, W 8, K 8))
-- 总权重与 ① 的分子（分母 / 分子）
#eval ((tot 4, e1 4), (tot 8, e1 8))
-- ②③④ 的分子（与同一行的总权重比）
#eval ((e2 4, e3 4), (e4 4, tot 4))
#eval ((e2 8, e3 8), (e4 8, tot 8))
-- 大/小判断：① 应 false（稀有），②③④ 应 true（典型）
#eval ((overHalf 4 (e1 4), overHalf 4 (e2 4), overHalf 4 (e3 4), overHalf 4 (e4 4)),
       (overHalf 8 (e1 8), overHalf 8 (e2 8), overHalf 8 (e3 8), overHalf 8 (e4 8)))
-- 严格性：四个事件都**严格**小于总权重（没有一个是「等于总权重」的退化物）
#eval ((decide (e1 4 < tot 4), decide (e2 4 < tot 4), decide (e3 4 < tot 4), decide (e4 4 < tot 4)),
       (decide (e1 8 < tot 8), decide (e2 8 < tot 8), decide (e3 8 < tot 8), decide (e4 8 < tot 8)))
-- 比值小数（① / ② / ③ / ④）
#eval ((ratio (e1 4) (tot 4), ratio (e2 4) (tot 4), ratio (e3 4) (tot 4), ratio (e4 4) (tot 4)),
       (ratio (e1 8) (tot 8), ratio (e2 8) (tot 8), ratio (e3 8) (tot 8), ratio (e4 8) (tot 8)))

/-! ## §9 小实例端到端机检（`v = 4`、`m = 5`、`t = 1`） -/

/-- 左边直接枚举 `3^4 = 81` 条限制，右边按闭式算，两边都是 `2385`。
    （`2385 = 7^4 - 2^4`：扣掉 16 条「全赋值」的限制。） -/
example :
    (∑ ρ : Restr 4,
        if 1 ≤ ((univ : Finset (Fin 4)).filter (fun i => ρ i = none)).card then wtB 5 ρ else 0)
      = 2385 := by decide

example :
    (∑ j ∈ range (4 + 1),
        Nat.choose 4 j * (if 1 ≤ j then 5 ^ j * 2 ^ (4 - j) * (5 + 2) ^ (4 - 4) else 0))
      = 2385 := by decide

/-- 同一实例由主定理给出（`decide` 两条独立数字 ⇒ 主定理没走偏）。 -/
example :
    (∑ ρ : Restr 4,
        if 1 ≤ ((univ : Finset (Fin 4)).filter (fun i => ρ i = none)).card then wtB 5 ρ else 0)
      = 2385 := by
  rw [sum_weight_unsetAtLeast]
  decide

end PvsNP.HakenBiasedSanity
