/-
  PvsNP/ParityDnfTight.lean — PARITY 的 DNF 下界**补成紧的**

  `PvsNP/ParityDnfLower.lean` 证明了：任何逐点等于 `parityN n`（`n ≥ 1`）的 DNF，
  项数 `≥ 2^(n-1)`、字面量数（`size`）`≥ 2^(n-1)`（`parity_term_lower` /
  `parity_size_lower`）。本文件把这两条下界**在同一台具体 DNF 上补成等号**：

    * `parityDNF n` 是「对每个奇输入各放一个完整 minterm」的显式 DNF
      （定义在 `ParityDnfLower` 里，`n = 1/2/3` 已用 `decide` 核对过它等于 PARITY）；
    * **项数精确值**：`(parityDNF n).length = 2^(n-1)`；
    * **字面量精确值**：`size (parityDNF n) = n * 2^(n-1)`。

  于是 `parity_term_lower` 的 `2^(n-1) ≤ d.length` 被 `parityDNF` 精确达到（等号），
  `parity_size_lower` 的 `2^(n-1) ≤ size d` 也被满足（实际还多一个因子 `n`）。

  ## 路线（全部展开证明，无黑箱定理、无 sorry、无新 axiom）

  §1  把下标 `k ∈ [0,2^n)` 的二进制低 `n` 位读成点 `bitsFun n k : Fin n → Bool`；
      证明 `parityN n (extend n (bitsFun n k)) = parityN n (bits n k)`。
  §2  用 `Nat.testBit` 证明 `bitsFun n` 在 `range (2^n)` 上**单射**
      （`k < 2^n` 时高位全 `false`，低位由 `k` 唯一决定）。
  §3  单射 + 基数相等 ⇒ `bitsFun` 把 `range (2^n)` **铺满** `Fin n → Bool`；
      再证明「奇下标」的像恰是 `oddSet n`，于是奇下标数 = `(oddSet n).card = 2^(n-1)`
      （复用 `ParityDnfLower.card_oddSet`）。
  §4  `parityDNF n` 的项数 = 奇下标数 = `2^(n-1)`；
      每项 `minterm` 恰 `n` 个字面量 ⇒ `size = n * 2^(n-1)`。
  §5  与 `parity_term_lower` / `parity_size_lower` 对齐（下界被达到 / 被满足）。
  §6  `n = 1/2/3` 的 `decide` 机检（项数 1/2/4，size 1/4/12）+ `#eval` 读数。
-/
import PvsNP.ParityDnfLower

open PvsNP.Dnf
open PvsNP.CircuitDnfBridge
open PvsNP.ParityDnfLower

namespace PvsNP.ParityDnfTight
open PvsNP.ParityDnfLower

/-! ## §1 `bitsFun`：把 `bits n k` 看成 `Fin n → Bool` 的点 -/

/-- `bits n k` 在 `i < n` 时就是 `k` 的第 `i` 位（`Nat.testBit`）。 -/
theorem bits_eq_testBit (n k i : ℕ) (h : i < n) : bits n k i = k.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold bits
  rw [decide_eq_decide]
  exact ⟨fun hh => hh.2, fun hh => ⟨h, hh⟩⟩

/-- 把 `k ∈ [0,2^n)` 的低 `n` 位读成 `Fin n → Bool` 的点。 -/
def bitsFun (n : ℕ) (k : ℕ) : Fin n → Bool := fun i => bits n k i.val

@[simp] theorem bitsFun_apply (n k : ℕ) (i : Fin n) : bitsFun n k i = bits n k i.val := rfl

theorem extend_bitsFun (n k i : ℕ) (h : i < n) : extend n (bitsFun n k) i = bits n k i := by
  rw [extend_lt _ h]; rfl

/-- `parityN` 只看 `range n`，故 `bitsFun` 与 `bits` 给出同一奇偶。 -/
theorem parityN_extend_bitsFun (n k : ℕ) :
    parityN n (extend n (bitsFun n k)) = parityN n (bits n k) := by
  unfold parityN
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact extend_bitsFun n k i hi

/-! ## §2 `bitsFun` 在 `range (2^n)` 上单射 -/

/-- 两个 `< 2^n` 的数若低 `n` 位逐位相同，则相等。 -/
theorem bitsFun_injOn (n : ℕ) : Set.InjOn (bitsFun n) ↑(Finset.range (2 ^ n)) := by
  intro a ha b hb hab
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · -- 低位：由 `testBit = bits` 与 `bitsFun` 相等给出
    have h1 : a.testBit i = bits n a i := (bits_eq_testBit n a i hi).symm
    have h2 : b.testBit i = bits n b i := (bits_eq_testBit n b i hi).symm
    rw [h1, h2]
    have : bitsFun n a ⟨i, hi⟩ = bitsFun n b ⟨i, hi⟩ := by rw [hab]
    simpa using this
  · -- 高位：两个数都 `< 2^n ≤ 2^i`，故该位为 false
    have hle : n ≤ i := Nat.le_of_not_lt hi
    have ha' : a < 2 ^ n := Finset.mem_range.mp ha
    have hb' : b < 2 ^ n := Finset.mem_range.mp hb
    have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hle
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha' hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb' hpow)]

/-! ## §3 双射：`range (2^n)` 铺满全体 `Fin n → Bool` -/

/-- 全体 `Fin n → Bool` 的基数 = `2^n`。 -/
theorem card_univ_fun (n : ℕ) : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- `bitsFun` 把 `range (2^n)` 恰好铺满全体 `Fin n → Bool`
（单射 + 两边基数都是 `2^n`）。 -/
theorem image_range_eq_univ (n : ℕ) :
    (Finset.range (2 ^ n)).image (bitsFun n) = (Finset.univ : Finset (Fin n → Bool)) := by
  apply Finset.eq_of_subset_of_card_le
  · intro b _; exact Finset.mem_univ b
  · rw [Finset.card_image_of_injOn (bitsFun_injOn n), Finset.card_range, card_univ_fun]

/-- 奇输入下标的像恰是 `oddSet n`。 -/
theorem filter_image_eq_oddSet (n : ℕ) :
    ((Finset.range (2 ^ n)).filter (fun k => parityN n (bits n k) = true)).image (bitsFun n)
      = oddSet n := by
  apply Finset.Subset.antisymm
  · -- 像 ⊆ oddSet：`k` 奇 ⇒ `bitsFun n k` 在 `oddSet`
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨k, hk, rfl⟩ := hb
    rw [Finset.mem_filter] at hk
    rw [mem_oddSet, parityN_extend_bitsFun]
    exact hk.2
  · -- oddSet ⊆ 像：任一点都是某个下标（铺满）的像，且该下标奇
    intro a ha
    have hmem : a ∈ (Finset.range (2 ^ n)).image (bitsFun n) := by
      rw [image_range_eq_univ]; exact Finset.mem_univ a
    rw [Finset.mem_image] at hmem ⊢
    obtain ⟨k, hk, hkeq⟩ := hmem
    refine ⟨k, ?_, hkeq⟩
    rw [Finset.mem_filter]
    refine ⟨hk, ?_⟩
    rw [← parityN_extend_bitsFun, hkeq]
    exact mem_oddSet.mp ha

/-- 奇输入下标恰有 `2^(n-1)` 个（`card_oddSet` 的列表版）。 -/
theorem filter_card (n : ℕ) (hn : 0 < n) :
    ((Finset.range (2 ^ n)).filter (fun k => parityN n (bits n k) = true)).card = 2 ^ (n - 1) := by
  have hS : ((Finset.range (2 ^ n)).filter (fun k => parityN n (bits n k) = true)) ⊆
      (Finset.range (2 ^ n)) := by
    intro x hx; rw [Finset.mem_filter] at hx; exact hx.1
  have hinj : Set.InjOn (bitsFun n)
      ↑((Finset.range (2 ^ n)).filter (fun k => parityN n (bits n k) = true)) :=
    (bitsFun_injOn n).mono (by intro x hx; exact hS hx)
  calc ((Finset.range (2 ^ n)).filter (fun k => parityN n (bits n k) = true)).card
      = (((Finset.range (2 ^ n)).filter (fun k => parityN n (bits n k) = true)).image
          (bitsFun n)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = (oddSet n).card := by rw [filter_image_eq_oddSet]
    _ = 2 ^ (n - 1) := card_oddSet hn

/-! ## §4 项数与字面量数的精确值 -/

/-- 每个 `minterm` 恰有 `n` 个文字。 -/
theorem minterm_length (n k : ℕ) : (minterm n k).length = n := by
  unfold minterm
  rw [List.length_map, List.length_range]

/-- 列表里全是常数 `n` 时，其和 = `n * 长度`。 -/
theorem sum_map_const {α : Type*} (n : ℕ) (l : List α) :
    (l.map (fun _ => n)).sum = n * l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]
      omega

/-- 过滤后列表的长度 = 对应 Finset 的基数（`List.range` 无重复）。 -/
theorem filter_length_eq_card (n : ℕ) :
    (List.filter (fun k => parityN n (bits n k) == true) (List.range (2 ^ n))).length
      = ((Finset.range (2 ^ n)).filter (fun k => parityN n (bits n k) = true)).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  rw [List.toFinset_filter, List.toFinset_range]
  have hset : (Finset.range (2 ^ n)).filter
        (fun x => (parityN n (bits n x) == true) = true)
      = (Finset.range (2 ^ n)).filter (fun k => parityN n (bits n k) = true) := by
    apply Finset.filter_congr
    intro x _
    simp
  rw [hset]

/-- **主定理（项数）**：`parityDNF n` 恰有 `2^(n-1)` 项。 -/
theorem parity_dnf_exact (n : ℕ) (hn : 0 < n) :
    (parityDNF n).length = 2 ^ (n - 1) := by
  unfold parityDNF
  rw [List.length_map, filter_length_eq_card, filter_card n hn]

/-- **主定理（字面量数）**：`parityDNF n` 恰有 `n * 2^(n-1)` 个字面量。 -/
theorem parity_size_exact (n : ℕ) (hn : 0 < n) :
    size (parityDNF n) = n * 2 ^ (n - 1) := by
  unfold parityDNF size
  rw [List.map_map]
  have hcongr : List.map (List.length ∘ minterm n)
        (List.filter (fun k => parityN n (bits n k) == true) (List.range (2 ^ n)))
      = List.map (fun _ => n)
        (List.filter (fun k => parityN n (bits n k) == true) (List.range (2 ^ n))) := by
    apply List.map_congr_left
    intro k _
    simp [Function.comp, minterm_length]
  have hlen := filter_length_eq_card n
  rw [hcongr, sum_map_const, hlen, filter_card n hn]

/-! ## §5 与下界对齐：`parityDNF` 达到 / 满足 `parity_*_lower` -/

/-- 项数下界 `parity_term_lower` 的 `2^(n-1)` 被 `parityDNF` 精确**取到**（等号）。 -/
theorem parity_term_lower_attained (n : ℕ) (hn : 0 < n) :
    2 ^ (n - 1) ≤ (parityDNF n).length :=
  Nat.le_of_eq (parity_dnf_exact n hn).symm

/-- `parityDNF` 也满足 `parity_size_lower` 的 `2^(n-1) ≤ size` 下界（实际更松）。 -/
theorem parity_size_lower_attained (n : ℕ) (hn : 0 < n) :
    2 ^ (n - 1) ≤ size (parityDNF n) := by
  rw [parity_size_exact n hn]
  calc 2 ^ (n - 1) = 1 * 2 ^ (n - 1) := (Nat.one_mul _).symm
    _ ≤ n * 2 ^ (n - 1) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hn)

/-! ## §6 小实例 `n = 1/2/3`：`decide` 机检 + `#eval` 读数 -/

-- 项数读数：`2^(n-1)` 给出 1 / 2 / 4
example : (parityDNF 1).length = 1 := by decide
example : (parityDNF 2).length = 2 := by decide
example : (parityDNF 3).length = 4 := by decide

-- 字面量读数：`n * 2^(n-1)` 给出 1 / 4 / 12
example : size (parityDNF 1) = 1 := by decide
example : size (parityDNF 2) = 4 := by decide
example : size (parityDNF 3) = 12 := by decide

-- 与主定理一致（把一般公式特化到 n = 1/2/3）
example : 2 ^ (1 - 1) = (parityDNF 1).length := by decide
example : 2 ^ (2 - 1) = (parityDNF 2).length := by decide
example : 2 ^ (3 - 1) = (parityDNF 3).length := by decide

end PvsNP.ParityDnfTight

open PvsNP.ParityDnfTight in
#eval (PvsNP.ParityDnfLower.parityDNF 1).length        -- 1
open PvsNP.ParityDnfTight in
#eval (PvsNP.ParityDnfLower.parityDNF 2).length        -- 2
open PvsNP.ParityDnfTight in
#eval (PvsNP.ParityDnfLower.parityDNF 3).length        -- 4  (n=3 项数)
open PvsNP.ParityDnfTight in
#eval PvsNP.Dnf.size (PvsNP.ParityDnfLower.parityDNF 3)  -- 12 (n=3 字面量)

/- 零 sorry / 零 admit / 零新增 axiom：以下三行把两条主定理的依赖公理打印出来，
   应当只有 `propext` / `Classical.choice` / `Quot.sound` 之类标准公理。 -/
#print axioms PvsNP.ParityDnfTight.parity_dnf_exact
#print axioms PvsNP.ParityDnfTight.parity_size_exact
#print axioms PvsNP.ParityDnfLower.card_oddSet
