/-
  PvsNP/ModTwoDegreeLowerBound.lean  —  E20
  Williams / ACC⁰ 代数化：MOD_2（奇偶函数）在特征 ≠ 2 的域上的**精确次数下界**
  `n ≤ totalDegree p`。

  ## 数学内容

  设 `F` 是域、`(2 : F) ≠ 0`（即 char F ≠ 2），
  `p : MvPolynomial (Fin n) F` 在布尔立方体 `{0,1}^n` 上表示奇偶函数

  `parity x = if (x 中 true 的个数为奇数) then 1 else 0`，

  则 `n ≤ p.totalDegree`。

  ## 证明路线（Möbius / 交替和）

  定义交替和
  `altSum p = ∑_{T ⊆ Fin n} (-1)^{n-|T|} · p(1_T)`
  （`1_T` 是 `T` 的 0/1 指示向量）。两条引理：

  * **低次消灭**（`altSum_eq_zero_of_lt`）：若 `p.totalDegree < n`，则
    `altSum p = 0`。按 `p.support` 展开成单项式；次数 `< n` 的单项式必有某个变量
    `j` 不出现，于是对合 `T ↦ toggle j T` 把和逐项配成 `a + (-a) = 0`
    （`Finset.sum_ninvolution`）。
  * **奇偶的交替和非零**（`altSum_of_parity`）：奇偶函数在奇数 `|T|` 上的符号
    `(-1)^{n-|T|}` 恒等于 `(-1)^{n-1}`，故
    `altSum p = (-1)^{n-1} · (#{T | |T| 为奇数} : F) = (-1)^{n-1} · 2^{n-1}`
    （用 `∏ (1 + (-1)) = 0` / `Finset.prod_one_add` 得到偶奇子集数相等）。
    由于 `2 ≠ 0`，它非零。

  两者相撞即得 `¬ p.totalDegree < n`，即 `n ≤ p.totalDegree`。

  ## 硬约束

  * 零 `sorry` / 零 `admit` / 零新增 `axiom`；
  * 只依赖 `propext`, `Classical.choice`, `Quot.sound`。
-/
import PvsNP.ACC0ModExact
import PvsNP.MobiusInversion
import PvsNP.MultilinearExtension

set_option autoImplicit false

namespace PvsNP
namespace ModTwoDegree

open Finset
open MvPolynomial

variable {F : Type*} [Field F]

/-! ## §1 基本对象：奇偶函数、交替和、单项式在立方体上的取值 -/

/-- 立方体上的奇偶函数：`true` 的个数为奇数时取 `1`，否则取 `0`。 -/
def parityFn (n : Nat) (x : Fin n → Bool) : F :=
  if Odd ((Finset.univ.filter (fun i => x i)).card) then (1 : F) else 0

/-- 立方体顶点 `T` 的 0/1 指示向量。 -/
def indVec (n : Nat) (T : Finset (Fin n)) : Fin n → F :=
  fun i => if i ∈ T then (1 : F) else 0

/-- **交替和**：`∑_{T} (-1)^{n-|T|} p(1_T)`，也就是 `n` 阶有限差分在 `0` 处的值。 -/
noncomputable def altSum (n : Nat) (p : MvPolynomial (Fin n) F) : F :=
  ∑ T : Finset (Fin n), (-1 : F) ^ (n - T.card) * MvPolynomial.eval (indVec n T) p

/-- 单项式 `d` 在指示向量 `1_T` 上的取值，写成对全部变量的乘积。 -/
noncomputable def monVal {n : Nat} (d : Fin n →₀ ℕ) (T : Finset (Fin n)) : F :=
  ∏ i : Fin n, (if i ∈ T then (1 : F) else 0) ^ d i

/-- `eval` 按 `support` 展开成单项式之和（`MvPolynomial.eval_eq'` 的记法版）。 -/
theorem eval_eq_sum_monVal {n : Nat} (p : MvPolynomial (Fin n) F) (T : Finset (Fin n)) :
    MvPolynomial.eval (indVec n T) p
      = ∑ d ∈ p.support, p.coeff d * monVal (F := F) d T := by
  rw [MvPolynomial.eval_eq']
  rfl

/-! ## §2 翻转一个坐标：`toggle` -/

/-- 把 `j` 在 `T` 中的成员关系翻转。 -/
def toggle {n : Nat} (j : Fin n) (T : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ T then T.erase j else insert j T

/-- 其它坐标的成员关系不变。 -/
theorem mem_toggle_of_ne {n : Nat} {i j : Fin n} (hij : i ≠ j) (T : Finset (Fin n)) :
    (i ∈ toggle j T) ↔ (i ∈ T) := by
  unfold toggle
  by_cases hj : j ∈ T <;> simp [hj, hij]

/-- 坐标 `j` 的成员关系被翻转。 -/
theorem mem_toggle_self {n : Nat} (j : Fin n) (T : Finset (Fin n)) :
    (j ∈ toggle j T) ↔ (j ∉ T) := by
  unfold toggle
  by_cases hj : j ∈ T <;> simp [hj]

/-- `toggle` 是对合。 -/
theorem toggle_toggle {n : Nat} (j : Fin n) (T : Finset (Fin n)) :
    toggle j (toggle j T) = T := by
  unfold toggle
  by_cases hj : j ∈ T
  · have h1 : j ∉ T.erase j := Finset.notMem_erase j T
    simp [hj, h1, Finset.insert_erase hj]
  · have h1 : j ∈ insert j T := Finset.mem_insert_self j T
    simp [hj, h1, Finset.erase_insert hj]

/-- 不含 `j` 时翻转让基数加一。 -/
theorem card_toggle_of_notMem {n : Nat} {j : Fin n} {T : Finset (Fin n)} (hj : j ∉ T) :
    (toggle j T).card = T.card + 1 := by
  unfold toggle
  rw [if_neg hj, Finset.card_insert_of_notMem hj]

/-- 含 `j` 时翻转让基数减一。 -/
theorem card_toggle_of_mem {n : Nat} {j : Fin n} {T : Finset (Fin n)} (hj : j ∈ T) :
    (toggle j T).card = T.card - 1 := by
  unfold toggle
  rw [if_pos hj, Finset.card_erase_of_mem hj]

/-- 若单项式不含 `j`（指数为 0），翻转 `j` 不改变它在立方体上的取值。 -/
theorem monVal_toggle {n : Nat} {d : Fin n →₀ ℕ} {j : Fin n} (hj : d j = 0)
    (T : Finset (Fin n)) :
    monVal (F := F) d (toggle j T) = monVal (F := F) d T := by
  unfold monVal
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hij : i = j
  · subst hij
    simp [hj]
  · have hmem : (i ∈ toggle j T) ↔ (i ∈ T) := mem_toggle_of_ne hij T
    have hiff : (if i ∈ toggle j T then (1 : F) else 0)
        = (if i ∈ T then (1 : F) else 0) := by
      by_cases h : i ∈ T
      · rw [if_pos (hmem.mpr h), if_pos h]
      · rw [if_neg (fun hh => h (hmem.mp hh)), if_neg h]
    rw [hiff]

/-! ## §3 符号账：翻转一个坐标让 `(-1)^{n-|·|}` 变号 -/

/-- `(-1)^{k-1} = -(-1)^k`（`k ≥ 1`）。 -/
theorem neg_one_pow_pred {k : Nat} (hk : 1 ≤ k) :
    (-1 : F) ^ (k - 1) = -((-1 : F) ^ k) := by
  have hk' : k - 1 + 1 = k := Nat.sub_one_add_one (by omega : k ≠ 0)
  calc (-1 : F) ^ (k - 1) = -(((-1 : F) ^ (k - 1)) * (-1)) := by ring
    _ = -((-1 : F) ^ ((k - 1) + 1)) := by rw [pow_succ]
    _ = -((-1 : F) ^ k) := by rw [hk']

/-- `(-1)^{k+1} = -(-1)^k`。 -/
theorem neg_one_pow_succ {k : Nat} :
    (-1 : F) ^ (k + 1) = -((-1 : F) ^ k) := by
  rw [pow_succ]
  ring

/-- **翻转坐标让符号变号**：`(-1)^{n-|toggle j T|} = -(-1)^{n-|T|}`。 -/
theorem sign_toggle {n : Nat} (j : Fin n) (T : Finset (Fin n)) :
    (-1 : F) ^ (n - (toggle j T).card) = -((-1 : F) ^ (n - T.card)) := by
  by_cases hj : j ∈ T
  · rw [card_toggle_of_mem hj]
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨j, hj⟩
    have hle : T.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ T
    have harith : n - (T.card - 1) = (n - T.card) + 1 := by omega
    rw [harith, neg_one_pow_succ]
  · rw [card_toggle_of_notMem hj]
    have hn1 : 1 ≤ n := by
      have := j.isLt
      omega
    have hlt : T.card < n := by
      have hsub : T ⊆ (Finset.univ : Finset (Fin n)).erase j := by
        intro i hi
        rw [Finset.mem_erase]
        exact ⟨fun hij => hj (hij ▸ hi), Finset.mem_univ i⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin] at hcard
      omega
    have harith : n - (T.card + 1) = (n - T.card) - 1 := by omega
    rw [harith, neg_one_pow_pred (by omega)]

/-! ## §4 低次消灭：`totalDegree < n ⇒ altSum = 0` -/

/-- 若单项式总次数 `< n`，则所有变量指数里必有一个为 `0`。 -/
theorem exists_zero_coeff_of_sum_lt {n : Nat} (d : Fin n →₀ ℕ)
    (hd : d.sum (fun _ e => e) < n) : ∃ j : Fin n, d j = 0 := by
  by_contra h
  push_neg at h
  have hsupp : d.support = Finset.univ := by
    ext i
    rw [Finsupp.mem_support_iff]
    exact ⟨fun hne => Finset.mem_univ i, fun _ => h i⟩
  have hcard : d.support.card ≤ d.sum (fun _ e => e) := by
    rw [Finsupp.sum]
    calc d.support.card = ∑ i ∈ d.support, (1 : Nat) := by simp
      _ ≤ ∑ i ∈ d.support, d i := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  have hge : n ≤ d.sum (fun _ e => e) := by
    calc n = d.support.card := by rw [hsupp, Finset.card_univ, Fintype.card_fin]
      _ ≤ d.sum (fun _ e => e) := hcard
  omega

/-- 单项式的交替和：`d` 有零指数时为零。 -/
theorem sum_monVal_altSum_eq_zero {n : Nat} {d : Fin n →₀ ℕ}
    (hd : d.sum (fun _ e => e) < n) :
    (∑ T : Finset (Fin n), (-1 : F) ^ (n - T.card) * monVal (F := F) d T) = 0 := by
  obtain ⟨j, hj⟩ := exists_zero_coeff_of_sum_lt d hd
  exact Finset.sum_ninvolution (s := (Finset.univ : Finset (Finset (Fin n))))
    (g := fun T : Finset (Fin n) => toggle j T)
    (f := fun T : Finset (Fin n) => (-1 : F) ^ (n - T.card) * monVal (F := F) d T)
    (fun T => by
      rw [sign_toggle, monVal_toggle (F := F) hj]
      ring)
    (fun T _ hEq => by
      have hmem := mem_toggle_self (n := n) j T
      rw [hEq] at hmem
      by_cases hT : j ∈ T
      · exact (hmem.mp hT) hT
      · exact hT (hmem.mpr hT))
    (fun T => Finset.mem_univ _)
    (fun T => toggle_toggle j T)

/-- **低次消灭主引理**：`totalDegree < n ⇒ altSum p = 0`。 -/
theorem altSum_eq_zero_of_lt {n : Nat} {p : MvPolynomial (Fin n) F}
    (hp : p.totalDegree < n) : altSum n p = 0 := by
  classical
  unfold altSum
  simp_rw [eval_eq_sum_monVal]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun d hd => ?_)
  have hdeg : d.sum (fun _ e => e) < n :=
    lt_of_le_of_lt (MvPolynomial.le_totalDegree hd) hp
  have hzero := sum_monVal_altSum_eq_zero (F := F) hdeg
  calc (∑ T : Finset (Fin n), (-1 : F) ^ (n - T.card) * (p.coeff d * monVal (F := F) d T))
      = p.coeff d * (∑ T : Finset (Fin n), (-1 : F) ^ (n - T.card) * monVal (F := F) d T) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T _ => by ring)
    _ = 0 := by rw [hzero, mul_zero]

/-! ## §5 奇偶函数的交替和非零 -/

/-- 偶数基数子集个数。 -/
def evenCount (n : Nat) : Nat :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun T => Even T.card)).card

/-- 奇数基数子集个数。 -/
def oddCount (n : Nat) : Nat :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun T => Odd T.card)).card

/-- `∏_{i} (1 + (-1)) = 0` 的展开：全部子集的 `(-1)^{|T|}` 之和为零（`n ≥ 1`）。 -/
theorem sum_neg_one_pow_card_eq_zero {n : Nat} (hn : 1 ≤ n) :
    (∑ T : Finset (Fin n), (-1 : F) ^ T.card) = 0 := by
  have hprod := Finset.prod_one_add
    (s := (Finset.univ : Finset (Fin n))) (f := fun _ => (-1 : F))
  have hleft : (∏ i ∈ (Finset.univ : Finset (Fin n)), (1 + (-1 : F))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) ?_
    ring
  rw [hleft, Finset.powerset_univ] at hprod
  calc (∑ T : Finset (Fin n), (-1 : F) ^ T.card)
      = ∑ T : Finset (Fin n), ∏ i ∈ T, (-1 : F) := by
        refine Finset.sum_congr rfl (fun T _ => ?_)
        simp
    _ = 0 := hprod.symm

/-- 偶、奇子集个数在 `F` 中相加等于 `2^n`。 -/
theorem evenCount_add_oddCount (n : Nat) :
    (evenCount n : F) + (oddCount n : F) = (2 : F) ^ n := by
  have h := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Finset (Fin n))))
    (p := fun T : Finset (Fin n) => Even T.card)
    (f := fun _ => (1 : F))
  have hnot : (Finset.univ.filter (fun T : Finset (Fin n) => ¬ Even T.card))
      = (Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card)) := by
    ext T
    simp [Nat.not_even_iff_odd]
  rw [hnot] at h
  have hE : (Finset.univ.filter (fun T : Finset (Fin n) => Even T.card)).sum (fun _ => (1 : F))
      = (evenCount n : F) := by simp [evenCount]
  have hO : (Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card)).sum (fun _ => (1 : F))
      = (oddCount n : F) := by simp [oddCount]
  have hU : (∑ T : Finset (Fin n), (1 : F)) = (2 : F) ^ n := by
    simp [Fintype.card_finset, Nat.cast_pow]
  rw [hE, hO, hU] at h
  exact h

/-- 偶、奇子集个数在 `F` 中相等（由 `∑ (-1)^{|T|} = 0`）。 -/
theorem evenCount_sub_oddCount {n : Nat} (hn : 1 ≤ n) :
    (evenCount n : F) - (oddCount n : F) = 0 := by
  have h0 := sum_neg_one_pow_card_eq_zero (F := F) hn
  have h := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Finset (Fin n))))
    (p := fun T : Finset (Fin n) => Even T.card)
    (f := fun T => (-1 : F) ^ T.card)
  have hnot : (Finset.univ.filter (fun T : Finset (Fin n) => ¬ Even T.card))
      = (Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card)) := by
    ext T
    simp [Nat.not_even_iff_odd]
  rw [hnot] at h
  have hE :
      (Finset.univ.filter (fun T : Finset (Fin n) => Even T.card)).sum
        (fun T => (-1 : F) ^ T.card) = (evenCount n : F) := by
    calc
        (Finset.univ.filter (fun T : Finset (Fin n) => Even T.card)).sum
          (fun T => (-1 : F) ^ T.card)
        = (Finset.univ.filter (fun T : Finset (Fin n) => Even T.card)).sum
            (fun _ => (1 : F)) :=
          Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2.neg_one_pow)
      _ = (evenCount n : F) := by simp [evenCount]
  have hO :
      (Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card)).sum
        (fun T => (-1 : F) ^ T.card) = -(oddCount n : F) := by
    calc
        (Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card)).sum
          (fun T => (-1 : F) ^ T.card)
        = (Finset.univ.filter (fun T : Finset (Fin n) => Odd T.card)).sum
            (fun _ => (-1 : F)) :=
          Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2.neg_one_pow)
      _ = -(oddCount n : F) := by simp [oddCount]
  rw [hE, hO, h0] at h
  simpa [sub_eq_add_neg] using h

/-- **奇数子集个数在 `F` 中就是 `2^{n-1}`**（`n ≥ 1`，`2 ≠ 0`）。 -/
theorem oddCount_cast_eq {n : Nat} (hn : 1 ≤ n) (h2 : (2 : F) ≠ 0) :
    (oddCount n : F) = (2 : F) ^ (n - 1) := by
  have hadd := evenCount_add_oddCount (F := F) n
  have hsub := evenCount_sub_oddCount (F := F) hn
  have heven : (evenCount n : F) = (oddCount n : F) := sub_eq_zero.mp hsub
  have h2odd : (2 : F) * (oddCount n : F) = (2 : F) ^ n := by
    rw [← hadd, heven]
    ring
  have hpow : (2 : F) ^ n = (2 : F) * (2 : F) ^ (n - 1) := by
    calc (2 : F) ^ n = (2 : F) ^ ((n - 1) + 1) := by
          congr 1
          omega
      _ = (2 : F) ^ (n - 1) * 2 := by rw [pow_succ]
      _ = (2 : F) * (2 : F) ^ (n - 1) := by ring
  rw [hpow] at h2odd
  exact mul_left_cancel₀ h2 h2odd

/-- 奇数基数时，符号 `(-1)^{n-|T|}` 是常数 `(-1)^{n-1}`。 -/
theorem neg_one_pow_of_odd {n k : Nat} (hk : Odd k) (hkn : k ≤ n) :
    (-1 : F) ^ (n - k) = (-1 : F) ^ (n - 1) := by
  have hk1 : 1 ≤ k := hk.pos
  have harith : n - k = (n - 1) - (k - 1) := by omega
  rw [harith, neg_one_pow_sub (R := F) (a := n - 1) (b := k - 1) (by omega)]
  have he : Even (k - 1) := Nat.Odd.sub_odd hk odd_one
  rw [he.neg_one_pow, mul_one]

/-- 由假设 `p` 在布尔立方体上表示奇偶，得到它在每个指示向量上的取值。 -/
theorem eval_indVec_eq_parity {n : Nat} {p : MvPolynomial (Fin n) F}
    (hp : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) p = parityFn n x)
    (T : Finset (Fin n)) :
    MvPolynomial.eval (indVec n T) p = if Odd T.card then (1 : F) else 0 := by
  have hx := hp (fun i => decide (i ∈ T))
  have hfilter : (Finset.univ.filter (fun i : Fin n => decide (i ∈ T))) = T := by
    ext i
    simp
  have hcard : (Finset.univ.filter (fun i : Fin n => decide (i ∈ T))).card = T.card := by
    rw [hfilter]
  have hfun : (fun i : Fin n => ACC0Algebraize.bit (F := F) (decide (i ∈ T)))
      = fun i => if i ∈ T then (1 : F) else 0 := by
    funext i
    exact ACC0ModExact.bit_decide (F := F) (i ∈ T)
  rw [hfun] at hx
  simp only [parityFn] at hx
  rw [hcard] at hx
  unfold indVec
  exact hx

/-- **奇偶函数的交替和**：`altSum p = (-1)^{n-1} · 2^{n-1}`（`2 ≠ 0`）。 -/
theorem altSum_of_parity {n : Nat} (hn : 1 ≤ n) (h2 : (2 : F) ≠ 0)
    {p : MvPolynomial (Fin n) F}
    (hp : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) p = parityFn n x) :
    altSum n p = (-1 : F) ^ (n - 1) * (2 : F) ^ (n - 1) := by
  classical
  unfold altSum
  simp_rw [eval_indVec_eq_parity hp]
  calc (∑ T : Finset (Fin n), (-1 : F) ^ (n - T.card) * (if Odd T.card then (1 : F) else 0))
      = ∑ T : Finset (Fin n), (if Odd T.card then (-1 : F) ^ (n - 1) else 0) := by
        refine Finset.sum_congr rfl (fun T _ => ?_)
        by_cases hT : Odd T.card
        · rw [if_pos hT, if_pos hT, neg_one_pow_of_odd hT (by simpa [Fintype.card_fin] using Finset.card_le_univ T), mul_one]
        · rw [if_neg hT, if_neg hT, mul_zero]
    _ = (-1 : F) ^ (n - 1) * (oddCount n : F) := by
        have hboole : (oddCount n : F)
            = ∑ T : Finset (Fin n), (if Odd T.card then (1 : F) else 0) := by
          unfold oddCount
          simpa using (Finset.natCast_card_filter (R := F)
            (fun T : Finset (Fin n) => Odd T.card) Finset.univ)
        rw [hboole, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T _ => ?_)
        by_cases hT : Odd T.card <;> simp [hT]
    _ = (-1 : F) ^ (n - 1) * (2 : F) ^ (n - 1) := by rw [oddCount_cast_eq hn h2]

/-! ## §6 主定理：MOD_2 的精确次数下界 -/

/-- **MOD_2 / 奇偶函数的精确次数下界**（char ≠ 2）：

若 `p : MvPolynomial (Fin n) F` 在布尔立方体上表示奇偶函数，则 `n ≤ p.totalDegree`。 -/
theorem modTwo_degree_lower_bound (h2 : (2 : F) ≠ 0) (n : Nat)
    (p : MvPolynomial (Fin n) F)
    (hp : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) p = parityFn n x) :
    n ≤ p.totalDegree := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · by_contra hcon
    push_neg at hcon
    have hzero := altSum_eq_zero_of_lt hcon
    have hpar := altSum_of_parity hn h2 hp
    rw [hzero] at hpar
    have hne : (-1 : F) ^ (n - 1) * (2 : F) ^ (n - 1) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ h2)
      exact neg_ne_zero.mpr one_ne_zero
    exact hne hpar.symm

/-! ## §7 公理足迹自检 -/

#print axioms eval_eq_sum_monVal
#print axioms altSum_eq_zero_of_lt
#print axioms sum_neg_one_pow_card_eq_zero
#print axioms evenCount_add_oddCount
#print axioms evenCount_sub_oddCount
#print axioms oddCount_cast_eq
#print axioms altSum_of_parity
#print axioms modTwo_degree_lower_bound

end ModTwoDegree
end PvsNP
