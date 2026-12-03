/-
  PvsNP/LowDegreeTest.lean

  **低次测试的数学核心：Schwartz–Zippel（差形态）+ 均匀域上的定量界，
  并接到 `AlgOracle` 层的 `algOraclePoly`。**

  上游：`Mathlib.Algebra.MvPolynomial.SchwartzZippel`（v4.35.0）。
  Mathlib 给的是**概率形式**：对非零 `p : MvPolynomial (Fin n) R`（`R` 整环）和
  `S : Fin n → Finset R`，

      #{x ∈ piFinset S | eval x p = 0} / ∏ i, #(S i) ≤ ∑ i, degreeOf i p / #(S i)      （ℚ≥0 里）

  共三条：`schwartz_zippel_sup_sum` / `schwartz_zippel_sum_degreeOf` /
  `schwartz_zippel_totalDegree`。本文件用第二条（逐变量次数那版，最贴合我们的
  「每个变量次数 ≤ d」这一层），**不硬凑基数形式**——基数版本由 §3 从概率形式
  清分母得到。

  ## 本文件做了什么

  §1 `sz_agrees_prob_le`：把 Mathlib 的「零点个数」版改写成「两个多项式在随机点上
     取值相等」的版本（对差多项式 `P - Q` 用 Schwartz–Zippel）。
  §2 `sz_agrees_prob_uniform_le`：取均匀分布 `S = 常数 univ`、每个变量次数 ≤ d，
     得到 **P(=Q) ≤ n·d / |F|**（`n` 个变量、每变量次数 ≤ d、域大小 `q`）。
  §3 `sz_agrees_card_le`：同一件事的**基数形式** `#{相等点} ≤ n·d·q^(n-1)`，
     用引理 `card_le_of_div_pow_le` 从 §2 清分母。
  §4 接到 `AlgOracle`：
     * `algOraclePoly_sub_ne_zero`：两条布尔 oracle 在长度 `n` 查询上不同 ⇒
       它们的多线性扩展（作为多项式）不同；
     * `algOraclePoly_sub_degreeOf_le_one`：差多项式每个变量次数 ≤ 1（多线性差）；
     * `algOracle_agree_prob_le`：**随机域点上两个扩展相等的概率 ≤ n / p**；
     * `algOracle_agree_card_le`：上述的基数形式 `≤ n·p^(n-1)`；
     * `algOracle_exists_diff_point`：若 `n < p`，则两条不同的布尔 oracle 的扩展
       **必定存在一个域点能把它们区分开**（低次测试确实能区分）。

  ## 诚实边界（必须读）

  1. **这是低次测试的数学核心，不是 algebrization 定理。** 这里只有「两个不同的
     低次多项式/扩展在随机点相等的概率小」这一条定量事实，即低次测试的可靠性来源。
  2. **自校正（self-correction）没做。** 真正的代数化还需要：给定一个点 `y`（可能是
     坏点，`Ã(y)` 被污染），只用少数几个「可信」查询就能恢复 `Ã(y)` 的真值；那需要
     沿一条随机直线做单变量插值 + 单变量 Schwartz–Zippel，本文件不含这一步。
  3. 也没有「多项式时间归约 + 查询计数」的记账（查询次数 / 域大小 / 次数三者的
     权衡只到 §2/§4 这条上界，没有归约的代价核算）。
  4. `algOraclePoly` 这一层只把 oracle 限制到「长度恰为 `n` 的查询」（见
     `AlgOracle.lean` 文件头），所以 §4 说的是「这一层扩展」的概率界，
     不是「任意长度查询的低次扩展」的概率界。

  硬约束：零 `sorry` / 零 `admit` / 零新增 `axiom`。只新建本文件。
-/
import PvsNP.AlgOracle
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic

set_option autoImplicit false

namespace PvsNP

namespace LowDegreeTest

open MvPolynomial

open PvsNP.AlgOracleLayer

/-! ## §1 核心引理：Schwartz–Zippel 的「差多项式」形态

Mathlib 的原版（`schwartz_zippel_sum_degreeOf`）说的是**零点计数**：
`#{x | eval x p = 0} / ∏ #(S i) ≤ ∑ i, degreeOf i p / #(S i)`。
这里把它改成 `P` 与 `Q` 在随机点上**取值相等**的计数——把 `P - Q` 当非零多项式用。
-/

/-- **Schwartz–Zippel（两多项式相等形态，逐变量次数版）。**

若 `P ≠ Q : MvPolynomial (Fin n) R`（`R` 为整环），则从 `∏ i, S i` 里随机取点 `x`，
`eval x P = eval x Q` 的概率不超过 `∑ i, degreeOf i (P - Q) / #(S i)`。

这是 Mathlib `schwartz_zippel_sum_degreeOf` 的直接改写，不含新的数学。 -/
theorem sz_agrees_prob_le {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {P Q : MvPolynomial (Fin n) R} (hPQ : P ≠ Q) (S : Fin n → Finset R) :
    (((Fintype.piFinset S).filter (fun x => MvPolynomial.eval x P = MvPolynomial.eval x Q)).card
        : ℚ≥0) / (∏ i, ((S i).card : ℚ≥0))
      ≤ ∑ i, ((P - Q).degreeOf i / ((S i).card : ℚ≥0)) := by
  have hPQne : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  have hfilter :
      (Fintype.piFinset S).filter (fun x => MvPolynomial.eval x P = MvPolynomial.eval x Q)
        = (Fintype.piFinset S).filter (fun x => MvPolynomial.eval x (P - Q) = 0) := by
    refine Finset.filter_congr ?_
    intro x _
    rw [map_sub, sub_eq_zero]
  rw [hfilter]
  exact schwartz_zippel_sum_degreeOf hPQne S

/-! ## §2 均匀域版本：概率 ≤ `n·d / |F|` -/

/-- **均匀域上的定量界（概率形式）。**

设 `F` 是有限域，`P ≠ Q : MvPolynomial (Fin n) F`，且差多项式 `P - Q` 在每个变量上
次数 ≤ `d`。则在 `F^n` 上**均匀随机**取点 `x`，

    Pr[ eval x P = eval x Q ] ≤ n · d / |F|.

这就是低次测试能区分两个不同低次多项式的定量根据。 -/
theorem sz_agrees_prob_uniform_le {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {P Q : MvPolynomial (Fin n) F} (hPQ : P ≠ Q) {d : ℕ}
    (hd : ∀ i, (P - Q).degreeOf i ≤ d) :
    (((Finset.univ : Finset (Fin n → F)).filter
        (fun x => MvPolynomial.eval x P = MvPolynomial.eval x Q)).card : ℚ≥0)
        / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ (n * d : ℕ) / (Fintype.card F : ℚ≥0) := by
  have h1 := sz_agrees_prob_le (R := F) hPQ (fun _ : Fin n => (Finset.univ : Finset F))
  simp only [Fintype.piFinset_univ, Finset.card_univ] at h1
  -- `h1 : 点数 / ∏ i, ↑q ≤ Σ i, ↑(degreeOf i) / ↑q`
  have hprod : (∏ _i : Fin n, ((Fintype.card F : ℕ) : ℚ≥0))
      = (((Fintype.card F) ^ n : ℕ) : ℚ≥0) := by
    simp
  rw [hprod] at h1
  refine h1.trans ?_
  rw [← Finset.sum_div]
  gcongr
  calc (∑ i : Fin n, ((P - Q).degreeOf i : ℚ≥0))
      = (((∑ i : Fin n, (P - Q).degreeOf i) : ℕ) : ℚ≥0) := by simp
    _ ≤ ((n * d : ℕ) : ℚ≥0) := by
        gcongr
        calc (∑ i : Fin n, (P - Q).degreeOf i) ≤ ∑ _i : Fin n, d :=
              Finset.sum_le_sum (fun i _ => hd i)
          _ = n * d := by simp

/-! ## §3 基数形式：相等点个数 ≤ `n·d·q^(n-1)` -/

set_option maxHeartbeats 1200000 in
/-- 清分母：`N / q^n ≤ T / q`（`q > 0`）⇒ `N ≤ T · q^(n-1)`。
纯算术，域大小 `q = Fintype.card F`，不涉及多项式。 -/
lemma card_le_of_div_pow_le {N T q n : ℕ} (hq : 0 < q)
    (h : (N : ℚ≥0) / (((q ^ n : ℕ)) : ℚ≥0) ≤ (T : ℚ≥0) / (q : ℚ≥0)) :
    N ≤ T * q ^ (n - 1) := by
  have hqpos : (0 : ℚ≥0) < (q : ℚ≥0) := by exact_mod_cast hq
  have hcp : (((q ^ n : ℕ)) : ℚ≥0) = (q : ℚ≥0) ^ n := by push_cast; ring
  rw [hcp] at h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- `n = 0`：`N/1 ≤ T/q ≤ T`
    subst hn
    have hq1 : (1 : ℚ≥0) ≤ (q : ℚ≥0) := by exact_mod_cast hq
    have h' : (N : ℚ≥0) ≤ (T : ℚ≥0) := by
      calc (N : ℚ≥0) = (N : ℚ≥0) / 1 := by ring
        _ ≤ (T : ℚ≥0) / (q : ℚ≥0) := h
        _ ≤ (T : ℚ≥0) := div_le_self (by positivity) hq1
    have : N ≤ T := by exact_mod_cast h'
    simpa using this
  · -- `n ≥ 1`：两边乘 `q^n`，再用 `q^n = q^(n-1) * q`
    have hqn : (q : ℚ≥0) ^ n = (q : ℚ≥0) ^ (n - 1) * (q : ℚ≥0) := by
      rw [← pow_succ]
      congr 1
      omega
    have h' : (N : ℚ≥0) ≤ ((T : ℚ≥0) / (q : ℚ≥0)) * (q : ℚ≥0) ^ n := by
      refine (div_le_iff₀ (a := (T : ℚ≥0) / (q : ℚ≥0)) (b := (N : ℚ≥0))
        (c := (q : ℚ≥0) ^ n) (pow_pos hqpos n)).mp ?_
      exact h
    rw [hqn] at h'
    have h2 : ((T : ℚ≥0) / (q : ℚ≥0)) * ((q : ℚ≥0) ^ (n - 1) * (q : ℚ≥0))
        = (T : ℚ≥0) * (q : ℚ≥0) ^ (n - 1) := by
      have hq0 : (q : ℚ≥0) ≠ 0 := ne_of_gt hqpos
      field_simp
    rw [h2] at h'
    have hcast : ((T * q ^ (n - 1) : ℕ) : ℚ≥0) = (T : ℚ≥0) * (q : ℚ≥0) ^ (n - 1) := by
      push_cast
      ring
    rw [← hcast] at h'
    exact_mod_cast h'

/-- **均匀域上的定量界（基数形式）。**

`P ≠ Q`、每变量次数 ≤ `d` ⇒ 在 `F^n` 里使 `eval x P = eval x Q` 的点**至多**
`n · d · |F|^(n-1)` 个。这是「概率 ≤ n·d/|F|」清分母后的等价说法，
也是「低次测试抽查几个随机点就能以高概率区分」的计数基础。 -/
theorem sz_agrees_card_le {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {P Q : MvPolynomial (Fin n) F} (hPQ : P ≠ Q) {d : ℕ}
    (hd : ∀ i, (P - Q).degreeOf i ≤ d) :
    ((Finset.univ : Finset (Fin n → F)).filter
        (fun x => MvPolynomial.eval x P = MvPolynomial.eval x Q)).card
      ≤ n * d * (Fintype.card F) ^ (n - 1) :=
  card_le_of_div_pow_le (Fintype.card_pos) (sz_agrees_prob_uniform_le hPQ hd)

/-! ## §4 接到 `AlgOracle`：两条不同布尔 oracle 的扩展在随机点上几乎处处不同

`algOraclePoly A p : MvPolynomial (Fin n) (ZMod p)` 是 `A` 在长度 `n` 查询上的
多线性扩展（见 `PvsNP/AlgOracle.lean`）。下面把 §2/§3 套到 `P = algOraclePoly A p`、
`Q = algOraclePoly A' p`、`d = 1` 上，于是概率界变成 `n / p`。

⚠️ 注意：这里 `p` 既是 `ZMod p` 的模数，也是域 `ZMod p` 的大小（`|ZMod p| = p`）。
-/

/-- 两条布尔 oracle 只要在**某个**长度 `n` 查询上取值不同，它们的多线性扩展
    （作为多项式）就不同。证明用「在布尔立方体点求值能读回真值表」。 -/
theorem algOraclePoly_sub_ne_zero {n : ℕ} (p : ℕ) [Fact p.Prime] {A A' : Oracle}
    (hdiff : ∃ x : Fin n → Bool, A (encPt x) ≠ A' (encPt x)) :
    algOraclePoly (n := n) A p - algOraclePoly (n := n) A' p ≠ 0 := by
  rintro hzero
  obtain ⟨x, hx⟩ := hdiff
  have hEq : algOraclePoly (n := n) A p = algOraclePoly (n := n) A' p := sub_eq_zero.mp hzero
  have hval : AlgOracleLayer.algOracle A p (cubePt (R := ZMod p) x) = AlgOracleLayer.algOracle A' p (cubePt (R := ZMod p) x) := by
    simpa [AlgOracleLayer.algOracle] using
      congrArg (fun Q => MvPolynomial.eval (cubePt (R := ZMod p) x) Q) hEq
  rw [algOracle_cube, algOracle_cube] at hval
  cases hA : A (encPt x) <;> cases hA' : A' (encPt x)
  · exact hx (by rw [hA, hA'])
  · simp [hA, hA'] at hval
  · simp [hA, hA'] at hval
  · exact hx (by rw [hA, hA'])

/-- 两条 oracle 的扩展之差仍是多线性的，故每个变量次数 ≤ 1（取 `d = 1`）。 -/
theorem algOraclePoly_sub_degreeOf_le_one {n : ℕ} (p : ℕ) [Fact p.Prime]
    (A A' : Oracle) (i : Fin n) :
    (algOraclePoly (n := n) A p - algOraclePoly (n := n) A' p).degreeOf i ≤ 1 :=
  calc (algOraclePoly (n := n) A p - algOraclePoly (n := n) A' p).degreeOf i
      ≤ max ((algOraclePoly (n := n) A p).degreeOf i)
          ((algOraclePoly (n := n) A' p).degreeOf i) := degreeOf_sub_le i _ _
    _ ≤ 1 := max_le (algOraclePoly_degreeOf_le_one A p i) (algOraclePoly_degreeOf_le_one A' p i)

/-- **低次测试的「能区分」定量上界（概率形式）。**

两条布尔 oracle 在长度 `n` 查询上不同 ⇒ 在 `(ZMod p)^n` 上均匀随机取点 `y`，

    Pr[ AlgOracleLayer.algOracle A p y = AlgOracleLayer.algOracle A' p y ] ≤ n / p.

也就是说：域越大，随机点越可能把两条不同的 oracle 区分开。这是 algebrization 里
「低次测试能把两个不同扩展分开」的那一步的数学内容。 -/
theorem algOracle_agree_prob_le {n : ℕ} (p : ℕ) [Fact p.Prime] [NeZero p] {A A' : Oracle}
    (hdiff : ∃ x : Fin n → Bool, A (encPt x) ≠ A' (encPt x)) :
    ((((Finset.univ : Finset (Fin n → ZMod p)).filter
        (fun y => AlgOracleLayer.algOracle A p y = AlgOracleLayer.algOracle A' p y)).card : ℚ≥0)
        / (((p) ^ n : ℕ) : ℚ≥0))
      ≤ (n : ℚ≥0) / (p : ℚ≥0) := by
  have hPQ : algOraclePoly (n := n) A p ≠ algOraclePoly (n := n) A' p :=
    sub_ne_zero.mp (algOraclePoly_sub_ne_zero p hdiff)
  have hd : ∀ i, (algOraclePoly (n := n) A p - algOraclePoly (n := n) A' p).degreeOf i ≤ 1 :=
    fun i => algOraclePoly_sub_degreeOf_le_one p A A' i
  have h := sz_agrees_prob_uniform_le (F := ZMod p) hPQ (d := 1) hd
  rw [ZMod.card p] at h
  have hn1 : (((n * 1 : ℕ)) : ℚ≥0) = (n : ℚ≥0) := by simp
  rw [hn1] at h
  exact h

/-- **低次测试的「能区分」定量上界（基数形式）。**

不一致的布尔 oracle，其扩展在 `(ZMod p)^n` 上取值相等的点**至多** `n · p^(n-1)` 个。 -/
theorem algOracle_agree_card_le {n : ℕ} (p : ℕ) [Fact p.Prime] [NeZero p] {A A' : Oracle}
    (hdiff : ∃ x : Fin n → Bool, A (encPt x) ≠ A' (encPt x)) :
    ((Finset.univ : Finset (Fin n → ZMod p)).filter
        (fun y => AlgOracleLayer.algOracle A p y = AlgOracleLayer.algOracle A' p y)).card
      ≤ n * p ^ (n - 1) := by
  have hPQ : algOraclePoly (n := n) A p ≠ algOraclePoly (n := n) A' p :=
    sub_ne_zero.mp (algOraclePoly_sub_ne_zero p hdiff)
  have hd : ∀ i, (algOraclePoly (n := n) A p - algOraclePoly (n := n) A' p).degreeOf i ≤ 1 :=
    fun i => algOraclePoly_sub_degreeOf_le_one p A A' i
  have h := sz_agrees_card_le (F := ZMod p) hPQ (d := 1) hd
  rw [ZMod.card p] at h
  have hn1 : n * 1 * p ^ (n - 1) = n * p ^ (n - 1) := by rw [Nat.mul_one]
  rw [hn1] at h
  exact h

/-- **存在性：`n < p` 时，两条不同的布尔 oracle 的扩展必有区分点。**

因为相等的点至多 `n · p^(n-1) < p^n` 个，而总共有 `p^n` 个点，所以必有一个点上
两个扩展不相等。这是「低次测试确实能把它们分开」的定性结论。 -/
theorem algOracle_exists_diff_point {n : ℕ} (p : ℕ) [Fact p.Prime] [NeZero p]
    {A A' : Oracle} (hdiff : ∃ x : Fin n → Bool, A (encPt x) ≠ A' (encPt x)) (hn : n < p) :
    ∃ y : Fin n → ZMod p, AlgOracleLayer.algOracle A p y ≠ AlgOracleLayer.algOracle A' p y := by
  by_contra hall
  push Not at hall
  have hcard := algOracle_agree_card_le (n := n) p hdiff
  have hfull : ((Finset.univ : Finset (Fin n → ZMod p)).filter
      (fun y => AlgOracleLayer.algOracle A p y = AlgOracleLayer.algOracle A' p y)).card = p ^ n := by
    have huniv : (Finset.univ : Finset (Fin n → ZMod p)).filter
        (fun y => AlgOracleLayer.algOracle A p y = AlgOracleLayer.algOracle A' p y) = Finset.univ :=
      Finset.filter_true_of_mem (fun y _ => hall y)
    rw [huniv, Finset.card_univ, Fintype.card_fun]
    simp [ZMod.card p]
  rw [hfull] at hcard
  have hlt : n * p ^ (n - 1) < p ^ n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      simp
    · have hpn : p ^ n = p ^ (n - 1) * p := by
        rw [← pow_succ]
        congr 1
        omega
      have hpos : 0 < p ^ (n - 1) := pow_pos (by omega) _
      calc n * p ^ (n - 1) < p * p ^ (n - 1) := Nat.mul_lt_mul_of_pos_right hn hpos
        _ = p ^ n := by rw [hpn]; exact mul_comm p (p ^ (n - 1))
  omega

end LowDegreeTest

end PvsNP
