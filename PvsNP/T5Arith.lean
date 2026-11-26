import PvsNP.EnumCandLen
import Mathlib.Data.Nat.Bits

/-!
# T5 收尾：索引 ↔ 位串桥 + 显式步数预算 + 奇偶账落地

`EnumCandLen.lean` 里 `chainTM_space_le_accept_Bpar` 还剩一条**奇偶账**前提
（第 `j` 个候选是偶候 / 见证是奇候）。本文件把它变成定理，并把「`K ≤ 预算`」
换成**输入长度的显式多项式**。

三块：

1. **位串 ↔ 自然数 ↔ `testBit`**（§1）：`b2n` 是 `Nat.bit` 的 fold，所以
   `(b2n bs).testBit i = bs.getD i false`；第 `k` 个候选的数值就是 `k`。
2. **奇偶**（§2）：`Bpar` 读的奇偶 = `popPar (b2n s)`（数字和的奇偶 = 二进制位里
   `true` 的个数的奇偶）。于是 `parFrom false (候选 j) = popPar j`。
3. **算术 + 落地**（§3、§4）：`2^m · (4m+9) + (2m+3) ≤ n^d + d`，`d := routeBd 0 0 13 1`；
   奇偶账前提消掉后，`Bpar` 那条定理只剩「第 `k₀ = 1` 个候选被拒」这一步，而它由
   奇偶**推出来**（`popPar 0 = false`、`popPar 1 = true`）。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace T5

open PvsNP.Count
open PvsNP.EnumChain
open PvsNP.EnumLoop

/-! ## 1. 位串 ↔ 自然数：`b2n` 是 `Nat.bit` 的 fold -/

/-- `b2n` 的 cons 形式就是 `Nat.bit`（最低位在头 ⇒ 先读的位是**低位**）。 -/
theorem b2n_cons (b : Bool) (bs : List Bool) : b2n (b :: bs) = Nat.bit b (b2n bs) := by
  cases b with
  | false =>
    have hb : Nat.bit false (b2n bs) = 2 * b2n bs := rfl
    rw [hb]
    simp [b2n]
  | true =>
    have hb : Nat.bit true (b2n bs) = 2 * b2n bs + 1 := rfl
    rw [hb]
    simp [b2n]
    omega

/-- **`testBit` 桥**：位串第 `i` 位 = 数值的第 `i` 个二进制位。 -/
theorem b2n_testBit (bs : List Bool) (i : ℕ) :
    Nat.testBit (b2n bs) i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [b2n, Nat.zero_testBit]
  | cons b bs ih =>
    rw [b2n_cons]
    cases i with
    | zero => rw [Nat.testBit_bit_zero]; rfl
    | succ i => rw [Nat.testBit_bit_succ]; simpa using ih i

/-- 位串在数值里的「有效长度」内，`get` 与 `testBit` 一致。 -/
theorem b2n_testBit_get (bs : List Bool) (i : ℕ) (h : i < bs.length) :
    Nat.testBit (b2n bs) i = bs.get ⟨i, h⟩ := by
  rw [b2n_testBit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-! ## 2. 奇偶：`parFrom` = 数字和的奇偶 -/

/-- 数字和的奇偶：`n` 的二进制位里 `true` 的个数的奇偶（低位先读）。 -/
def popPar (n : ℕ) : Bool :=
  if _h : n = 0 then false else xor (popPar (Nat.div2 n)) (Nat.bodd n)
termination_by n
decreasing_by exact Nat.binaryRec_decreasing _h

theorem popPar_zero : popPar 0 = false := by
  rw [popPar]; simp

theorem popPar_of_ne {n : ℕ} (h : n ≠ 0) :
    popPar n = xor (popPar (Nat.div2 n)) (Nat.bodd n) := by
  rw [popPar]; simp [h]

/-- 加一个 `true` 翻转奇偶，加一个 `false` 不动。 -/
theorem popPar_bit (b : Bool) (r : ℕ) : popPar (Nat.bit b r) = xor b (popPar r) := by
  rcases eq_or_ne (Nat.bit b r) 0 with h0 | h0
  · cases b with
    | false =>
      have hr : r = 0 := by
        have h2 : 2 * r = 0 := by simpa [Nat.bit] using h0
        omega
      subst hr
      simp [popPar_zero, Nat.bit]
    | true =>
      have : 2 * r + 1 = 0 := by simp [Nat.bit] at h0
      omega
  · rw [popPar_of_ne h0, Nat.div2_bit, Nat.bodd_bit, Bool.xor_comm]

/-- `parFrom` 从任意起点：`parFrom p s = xor p (popPar (b2n s))`。 -/
theorem parFrom_eq_xor_popPar (p : Bool) (s : List Bool) :
    parFrom p s = xor p (popPar (b2n s)) := by
  induction s generalizing p with
  | nil => simp [b2n, popPar_zero]
  | cons b rest ih =>
    rw [parFrom_cons, ih, b2n_cons, popPar_bit, Bool.xor_assoc]

/-- **奇偶桥**：`Bpar` 从偶数起读的奇偶 = 候选数值的位和奇偶。 -/
theorem parFrom_false_eq_popPar (s : List Bool) :
    parFrom false s = popPar (b2n s) := by
  rw [parFrom_eq_xor_popPar]
  exact Bool.false_xor _

/-- **第 `k` 个候选**的数值就是 `k`（`b2n` 视角的索引一致性）。 -/
theorem b2n_incN_zero {m k : ℕ} {s : List Bool}
    (h : incN k (List.replicate m false) = some s) : b2n s = k := by
  rw [b2n_incN k _ _ h, b2n_replicate_false]
  omega

/-- **第 `k` 个候选**的位串 = `k` 的二进制（`testBit` 逐位一致）。 -/
theorem cand_testBit {m k : ℕ} {s : List Bool}
    (h : incN k (List.replicate m false) = some s) (i : ℕ) :
    Nat.testBit k i = s.getD i false := by
  rw [← b2n_incN_zero h]
  exact b2n_testBit s i

/-- **奇偶账**：第 `k` 个候选的奇偶 = `k` 的位和奇偶。 -/
theorem parFrom_cand {m k : ℕ} {s : List Bool}
    (h : incN k (List.replicate m false) = some s) :
    parFrom false s = popPar k := by
  rw [parFrom_false_eq_popPar, b2n_incN_zero h]

/-! ## 3. 奇偶账：`k₀ = 1`（奇偶前提的自动推导） -/

theorem popPar_one : popPar 1 = true := by
  rw [popPar_of_ne (by norm_num : (1 : ℕ) ≠ 0)]
  rw [show Nat.div2 1 = 0 from rfl, popPar_zero]
  rfl

theorem incN_one_eq_inc (bs : List Bool) : incN 1 bs = inc bs := by
  simp [incN]

/-- `1^...`：`0^m`（`m ≥ 1`）自增一次就是 `[true] ++ 0^(m-1)`。 -/
theorem inc_replicate_false {m : ℕ} (hm : 1 ≤ m) :
    inc (List.replicate m false) = some (true :: List.replicate (m - 1) false) := by
  rcases m with _ | k
  · omega
  · rw [List.replicate_succ]
    rfl

/-- `m ≥ 1` 时第 `1` 个候选存在（就是 `[true] ++ 0^(m-1)`）。 -/
theorem incN_one_replicate {m : ℕ} (hm : 1 ≤ m) :
    incN 1 (List.replicate m false) = some (true :: List.replicate (m - 1) false) := by
  rw [incN_one_eq_inc]
  exact inc_replicate_false hm

/-- **奇偶账本体**：`k₀` 是第一个奇候 ⇒ `k₀ = 1`。

`Bpar` 的「偶候接受 / 奇候拒绝」只跟**候选下标**的位和奇偶有关（§2 的 `parFrom_cand`），
而 `0` 的位和是偶数、`1` 的位和是奇数，所以「前面全是偶候、自己是奇候」只有 `k₀ = 1`。 -/
theorem parity_forces (m k₀ : ℕ) (hm : 1 ≤ m) {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    (hp₀ : parFrom false s₀ = true)
    (hprev : ∀ (j : ℕ), j < k₀ → ∀ sj, incN j (List.replicate m false) = some sj →
      parFrom false sj = false) :
    k₀ = 1 := by
  have h0 : popPar k₀ = true := by rw [← parFrom_cand hs₀]; exact hp₀
  by_cases hk : k₀ < 2
  · -- k₀ ≤ 1；k₀ = 0 时 popPar 0 = false，矛盾
    have hne : k₀ ≠ 0 := by
      intro h; rw [h, popPar_zero] at h0; exact Bool.noConfusion h0
    omega
  · -- k₀ ≥ 2：第 1 个候选是偶候，但 popPar 1 = true
    have h1 := incN_one_replicate (m := m) hm
    have := hprev 1 (by omega) _ h1
    rw [parFrom_cand h1, popPar_one] at this
    exact Bool.noConfusion this

/-! ## 4. 显式步数预算：`d := routeBd 0 0 13 1` -/

/-- **T5 用的显式指数**：每轮 `≤ 4m+9 ≤ 13(n+1)`，空间多项式取常数 `0`。 -/
def dT5 : ℕ := routeBd 0 0 13 1

theorem dT5_val : dT5 = 16417 := by decide

theorem two_le_dT5 : 2 ≤ dT5 := two_le_routeBd 0 0 13 1

theorem twentyeight_le_dT5 : 2 * (13 + 1) ≤ dT5 := by
  rw [dT5_val]; norm_num

theorem two_pow_fourteen_le_dT5 : 2 ^ (13 + 1) ≤ dT5 := by
  rw [dT5_val]; norm_num

/-- `13(n+1) ≤ n^dT5 + dT5`（`mul_pow_le_pow_add` 的实例）。 -/
theorem thirteen_le_pow (n : ℕ) : 13 * (n + 1) ^ 1 ≤ n ^ dT5 + dT5 :=
  mul_pow_le_pow_add (C := 13) (D := 1) (d := dT5) twentyeight_le_dT5 two_pow_fourteen_le_dT5 n

/-- **每轮代价的预算**：`4m+9 ≤ n^dT5 + dT5`（`m ≤ n`）。 -/
theorem four_m_add_nine_le_pow {m n : ℕ} (hmn : m ≤ n) :
    4 * m + 9 ≤ n ^ dT5 + dT5 := by
  have h1 : 4 * m + 9 ≤ 13 * (n + 1) := by
    have : 13 * (n + 1) = 13 * n + 13 := by ring
    omega
  calc 4 * m + 9 ≤ 13 * (n + 1) := h1
    _ = 13 * (n + 1) ^ 1 := by ring
    _ ≤ n ^ dT5 + dT5 := thirteen_le_pow n

/-- 尾部常数 `2m+3` 也进预算。 -/
theorem two_m_add_three_le_pow {m n : ℕ} (hmn : m ≤ n) :
    2 * m + 3 ≤ n ^ dT5 + dT5 := by
  have h := four_m_add_nine_le_pow hmn
  omega

/-- 趟数那一项 `2m` 也进预算。 -/
theorem two_m_le_pow {m n : ℕ} (hmn : m ≤ n) : 2 * m ≤ n ^ dT5 + dT5 := by
  have h := four_m_add_nine_le_pow hmn
  omega

/-- **`k₀ ≤ 2^m`**：`k₀` 个候选走得到 ⇒ `k₀` 在 `2^m` 以内。 -/
theorem incN_le_two_pow {m k : ℕ} {s : List Bool}
    (h : incN k (List.replicate m false) = some s) : k ≤ 2 ^ m := by
  have hval : b2n s = k := b2n_incN_zero h
  have hlt : b2n s < 2 ^ s.length := b2n_lt s
  have hlen : s.length = m := by
    have := incN_length k (List.replicate m false) s h
    simpa using this
  rw [hlen] at hlt
  omega

/-- **总预算塞进 `configCount`**：`k₀(4m+9) + (2m+3) ≤ configCount`，只要
`k₀ ≤ 2^m`、`2m ≤ S`、`4m+9 ≤ S`、`2m+3 ≤ S`（`k`、`m` 是字母表/状态数，均 `≥ 1`）。

这正是任务书里 `2^m · C · m^D` 那一步的**正确形状**：`2^n` 不能塞进 `n^d`（`n^d` 是
多项式、`2^n` 不是），能塞进的是**构型数** `configCount k K S`。 -/
theorem budget_le_configCount {k K m k₀ S : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hk0 : k₀ ≤ 2 ^ m) (hS : 2 * m ≤ S) (hP : 4 * m + 9 ≤ S) (hQ : 2 * m + 3 ≤ S) :
    k₀ * (4 * m + 9) + (2 * m + 3) ≤ configCount k K S := by
  have h2 : 2 ^ m ≤ (K + 1) ^ S := two_pow_le_pow_of_two_mul_le hK hS
  have hP' : 4 * m + 9 ≤ S := hP
  have hk0P : k₀ * (4 * m + 9) ≤ (K + 1) ^ S * S :=
    calc k₀ * (4 * m + 9) ≤ 2 ^ m * (4 * m + 9) := Nat.mul_le_mul_right _ hk0
      _ ≤ (K + 1) ^ S * S := Nat.mul_le_mul h2 hP'
  have hST : S ≤ (K + 1) ^ S := by
    have hS1 : S ≤ 2 ^ S := le_of_lt (show S < 2 ^ S from Nat.lt_two_pow_self)
    have h2K : 2 ≤ K + 1 := by omega
    calc S ≤ 2 ^ S := hS1
      _ ≤ (K + 1) ^ S := Nat.pow_le_pow_left h2K S
  have htot : k₀ * (4 * m + 9) + (2 * m + 3) ≤ S * ((K + 1) ^ S + 1) := by
    have : k₀ * (4 * m + 9) + (2 * m + 3) ≤ (K + 1) ^ S * S + S := by
      exact Nat.add_le_add hk0P hQ
    calc k₀ * (4 * m + 9) + (2 * m + 3) ≤ (K + 1) ^ S * S + S := this
      _ = S * ((K + 1) ^ S) + S * 1 := by ring
      _ = S * ((K + 1) ^ S + 1) := by ring
  have hfin : S * ((K + 1) ^ S + 1) ≤ k * (S + 1) * (K + 1) ^ S := by
    have h1 : S * ((K + 1) ^ S + 1) ≤ S * ((K + 1) ^ S) + (K + 1) ^ S := by
      have : S * ((K + 1) ^ S + 1) = S * ((K + 1) ^ S) + S := by ring
      rw [this]
      exact Nat.add_le_add_left hST _
    have h2 : S * ((K + 1) ^ S) + (K + 1) ^ S = (S + 1) * (K + 1) ^ S := by ring
    have h3 : (S + 1) * (K + 1) ^ S ≤ k * (S + 1) * (K + 1) ^ S := by
      have h4 : (S + 1) * (K + 1) ^ S = 1 * (S + 1) * (K + 1) ^ S := by ring
      rw [h4]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
    calc S * ((K + 1) ^ S + 1) ≤ S * ((K + 1) ^ S) + (K + 1) ^ S := h1
      _ = (S + 1) * (K + 1) ^ S := h2
      _ ≤ k * (S + 1) * (K + 1) ^ S := h3
  calc k₀ * (4 * m + 9) + (2 * m + 3) ≤ S * ((K + 1) ^ S + 1) := htot
    _ ≤ k * (S + 1) * (K + 1) ^ S := hfin
    _ ≤ configCount k K S := by unfold configCount; omega

/-- `6m+12 ≤ n^dT5 + dT5`（`m ≤ n`）：整趟步数预算的显式上界。 -/
theorem six_m_add_twelve_le_pow {m n : ℕ} (hmn : m ≤ n) :
    6 * m + 12 ≤ n ^ dT5 + dT5 := by
  have h1 : 6 * m + 12 ≤ 13 * (n + 1) := by
    have : 13 * (n + 1) = 13 * n + 13 := by ring
    omega
  calc 6 * m + 12 ≤ 13 * (n + 1) := h1
    _ = 13 * (n + 1) ^ 1 := by ring
    _ ≤ n ^ dT5 + dT5 := thirteen_le_pow n

/-! ## 5. 落地：`Bpar` 那条定理的奇偶前提全消 -/

/-- **整链接受侧，`Bpar` 落地，零奇偶前提**。

`Bpar` 的语义是「偶候接受 / 奇候拒绝」，而奇偶只跟候选下标的位和有关（§2）；
`popPar 0 = false`、`popPar 1 = true` ⇒ 第一轮接受、第二轮拒绝（`parity_forces`）。
于是 `EnumCandLen` 里那两条奇偶前提（`hp₀` / `hprev`）**全部自动成立**，`k₀` 只能是 `1`。

结论里的 `K` 是停机时刻，预算 `6m+12` 已与内层机无关。 -/
theorem chainTM_space_le_accept_Bpar_auto (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ∃ K, K ≤ 6 * m + 12 ∧
      ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + K),
        ((chainTM Bpar l.length).run i ((chainTM Bpar l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
          ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  obtain ⟨K, hK, hsp⟩ := chainTM_space_le_accept_Bpar (m := m) hm l hl a as htab
    (k₀ := 1) (s₀ := true :: List.replicate (m - 1) false)
    (incN_one_replicate hm)
    (by rw [parFrom_cand (incN_one_replicate hm), popPar_one])
    (by
      intro j hj sj hj'
      have hj0 : j = 0 := by omega
      subst hj0
      rw [parFrom_cand hj']
      exact popPar_zero)
  exact ⟨K, by omega, hsp⟩

/-- **显式多项式步数预算**：停机时刻 `K ≤ |x|^dT5 + dT5`，`dT5 = routeBd 0 0 13 1 = 16417`
是只由系数算出来的**具体数**，`|x|` 是输入长度（`m ≤ |x|` 由 `encInput_length` 给出）。 -/
theorem chainTM_space_le_accept_Bpar_poly (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ∃ K, K ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ dT5 + dT5 ∧
      ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + K),
        ((chainTM Bpar l.length).run i ((chainTM Bpar l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
          ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  obtain ⟨K, hK, hsp⟩ := chainTM_space_le_accept_Bpar_auto m hm l hl a as htab
  have hmlen : m ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length := by
    rw [encInput_length]; omega
  exact ⟨K, le_trans hK (six_m_add_twelve_le_pow hmlen), hsp⟩

/-- **一般情形的显式预算（`configCount` 版）**：`k₀` 不固定时，`2^m` 趟塞不进 `n^d`
（`2^n` 不是多项式），能塞进的是**构型数** `configCount k K (n^dT5 + dT5)`。
这条是任务书 `2^m · C · m^D` 那一步的正确形状，`k`、`K` 是链的状态数 / 字母表大小。 -/
theorem chainTM_space_le_accept_Bpar_configBudget (k K : ℕ) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    {k₀ : ℕ} {s₀ : List Bool}
    (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    (hp₀ : parFrom false s₀ = true)
    (hprev : ∀ (j : ℕ), j < k₀ → ∀ sj, incN j (List.replicate m false) = some sj →
      parFrom false sj = false) :
    ∃ K', K' ≤ configCount k K
        ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ dT5 + dT5) ∧
      ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + K'),
        ((chainTM Bpar l.length).run i ((chainTM Bpar l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
          ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  obtain ⟨K', hK', hsp⟩ := chainTM_space_le_accept_Bpar (m := m) hm l hl a as htab hs₀ hp₀ hprev
  have hmlen : m ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length := by
    rw [encInput_length]; omega
  have hK'' : K' ≤ k₀ * (4 * m + 9) + (2 * m + 3) := by
    have hh := hK'
    ring_nf at hh ⊢
    exact hh
  refine ⟨K', le_trans hK'' (budget_le_configCount hk hK (incN_le_two_pow hs₀)
    (two_m_le_pow hmlen) (four_m_add_nine_le_pow hmlen) (two_m_add_three_le_pow hmlen)), hsp⟩

/-! ## 6. 公理审计 -/

#print axioms b2n_cons
#print axioms b2n_testBit
#print axioms parFrom_eq_xor_popPar
#print axioms parFrom_cand
#print axioms parity_forces
#print axioms six_m_add_twelve_le_pow
#print axioms budget_le_configCount
#print axioms chainTM_space_le_accept_Bpar_auto
#print axioms chainTM_space_le_accept_Bpar_poly
#print axioms chainTM_space_le_accept_Bpar_configBudget

end T5
end PvsNP
