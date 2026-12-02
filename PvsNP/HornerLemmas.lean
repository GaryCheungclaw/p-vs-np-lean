import PvsNP.ReadBlockTM
import PvsNP.TapeV3

/-!
# L7k · Horner 一般 k 引理（匹配机的地基）

交接卡：`CARD_L7k_Horner引理.md`。给 `MatchScanTM` 的一般 `k` 定理补数值层：
「向左走、逐位 Horner `acc ← 2·acc + b`」读 k 位后累加值 = 目标值。

只做引理层，不碰机器。位序：`bits k n = [b₀,…,b_{k-1}]`（低位在前），
左走读的是 `(bits k n).reverse`（高位在前），Horner 后正好还原数值。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace HornerLemmas

open PvsNP.ReadBlockTM PvsNP.TapeV3 PvsNP.StateBlock PvsNP.TapeL5g

/-! ## 1. `bits` 与 `stateBlock` 逐位同形 -/

/-- 位记号 `st b` 的位值就是 `b`（仅对 `b ≤ 1`，`st 2` 以上按 0 由机器拒绝）。 -/
theorem symBit_st (b : ℕ) (hb : b ≤ 1) : symBit (LSym.st b) = b := by
  interval_cases b <;> rfl

/-- `bits` 就是把 `stateBlock` 的 `st` 壳换成数值。 -/
theorem bits_eq_stateBlock_map (k n : ℕ) :
    bits k n = (stateBlock k n).map symBit := by
  rw [bits, stateBlock, List.map_map]
  refine List.map_congr_left ?_
  intro i _
  exact (symBit_st _ (by
    have h := Nat.mod_lt (n / 2 ^ i) (by norm_num : 0 < 2)
    omega)).symm

/-! ## 2. 核心目标：反序 `bits` 的 Horner 值 -/

/-- **`valList_rev_bits`**：从高位读序折叠 `bits k n` 恰得 `n % 2^k`。 -/
theorem valList_rev_bits (k n : ℕ) :
    valList ((bits k n).reverse) = n % 2 ^ k := by
  rw [bits_eq_stateBlock_map, ← List.map_reverse]
  exact valList_stateBlock_rev k n

/-! ## 3. 一步 Horner 与一般分解 -/

/-- **`horner_step`**：左走一格，累加器 `acc ↦ 2·acc + b`（定义即成立）。 -/
theorem horner_step (acc b : ℕ) (l : List ℕ) :
    walkVal acc (b :: l) = walkVal (acc * 2 + b) l := rfl

/-- `foldl` 形式与 `walkVal` 同形。 -/
theorem walkVal_eq_foldl (q : ℕ) : ∀ l : List ℕ,
    walkVal q l = l.foldl (fun q b => q * 2 + b) q
  | [] => rfl
  | b :: t => by
      rw [walkVal, walkVal_eq_foldl (q * 2 + b) t, List.foldl_cons]

/-- 累加器的仿射形式：`walkVal q l = q·2^|l| + valList l`（非线性项 `2^|l|` 单列）。 -/
theorem walkVal_eq (q : ℕ) : ∀ l : List ℕ,
    walkVal q l = q * 2 ^ l.length + valList l
  | [] => by simp [walkVal, valList]
  | b :: t => by
      rw [walkVal, walkVal_eq (q * 2 + b) t, List.length_cons, Nat.pow_succ]
      have hb : valList (b :: t) = b * 2 ^ t.length + valList t := by
        show (b :: t).foldl (fun q b => q * 2 + b) 0 = _
        rw [List.foldl_cons]
        simp only [Nat.zero_mul, Nat.zero_add]
        rw [← walkVal_eq_foldl b t]
        exact walkVal_eq b t
      rw [hb]
      ring

/-- **`valList_append`**：串接的 Horner 值（核心分解，`2^|l'|` 权重）。 -/
theorem valList_append (l l' : List ℕ) :
    valList (l ++ l') = valList l * 2 ^ l'.length + valList l' := by
  have h : valList (l ++ l') = walkVal (valList l) l' := by
    show (l ++ l').foldl (fun q b => q * 2 + b) 0 = walkVal (valList l) l'
    rw [List.foldl_append]
    exact (walkVal_eq_foldl (valList l) l').symm
  rw [h, walkVal_eq]

/-- 尾巴补一格：`valList (l ++ [b]) = valList l * 2 + b`。 -/
theorem valList_snoc (l : List ℕ) (b : ℕ) :
    valList (l ++ [b]) = valList l * 2 + b := by
  rw [valList_append]
  simp [valList]

/-! ## 4. 前缀界（`omega` 的关键前提） -/

/-- 全 0/1 位的串，值不超过 `2^长度 - 1`。 -/
theorem valList_le (l : List ℕ) (h : ∀ b ∈ l, b ≤ 1) :
    valList l ≤ 2 ^ l.length - 1 := by
  induction l with
  | nil => simp [valList]
  | cons b t ih =>
      have hb : b ≤ 1 := h b (by simp)
      have ht : ∀ x ∈ t, x ≤ 1 := fun x hx => h x (by simp [hx])
      have ih' := ih ht
      have hv : valList (b :: t) = b * 2 ^ t.length + valList t := by
        show (b :: t).foldl (fun q b => q * 2 + b) 0 = _
        rw [List.foldl_cons]
        simp only [Nat.zero_mul, Nat.zero_add]
        rw [← walkVal_eq_foldl b t]
        exact walkVal_eq b t
      rw [hv, List.length_cons, Nat.pow_succ]
      have hb2 : b * 2 ^ t.length ≤ 2 ^ t.length := by
        calc b * 2 ^ t.length ≤ 1 * 2 ^ t.length := Nat.mul_le_mul_right _ hb
          _ = 2 ^ t.length := one_mul _
      have hpos : 1 ≤ 2 ^ t.length := Nat.one_le_two_pow
      omega

/-- **前缀界**：读 `m` 位（0/1）后累加值 `< 2^m`。 -/
theorem valList_take_lt (l : List ℕ) (h : ∀ b ∈ l, b ≤ 1) (m : ℕ) :
    valList (l.take m) < 2 ^ m := by
  have hsub : ∀ b ∈ l.take m, b ≤ 1 := fun b hb => h b (List.mem_of_mem_take hb)
  have hle := valList_le (l.take m) hsub
  have hlen : (l.take m).length ≤ m := List.length_take_le ..
  have hpow : 2 ^ (l.take m).length ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hlen
  have hpos : 1 ≤ 2 ^ (l.take m).length := Nat.one_le_two_pow
  omega

/-! ## 5. 核心：读 m 步的累加值 = 目标值（带余尾分解） -/

/-- **`horner_k_steps`**：从高位读序走 `m ≤ k` 步，
`前 m 位值 · 2^{k-m} + 余尾值 = n % 2^k`。`m = k` 时余尾为空，得目标值。 -/
theorem horner_k_steps (k n m : ℕ) (_hm : m ≤ k) :
    valList ((bits k n).reverse.take m) * 2 ^ (k - m)
      + valList ((bits k n).reverse.drop m) = n % 2 ^ k := by
  have hlen : (bits k n).reverse.length = k := by simp [bits_length]
  have hsplit : (bits k n).reverse.take m ++ (bits k n).reverse.drop m
      = (bits k n).reverse := List.take_append_drop m _
  have happ := valList_append ((bits k n).reverse.take m) ((bits k n).reverse.drop m)
  rw [hsplit] at happ
  have hdrop : ((bits k n).reverse.drop m).length = k - m := by
    rw [List.length_drop, hlen]
  rw [hdrop, valList_rev_bits] at happ
  omega

/-- 走满 k 步：累加值就是 `n % 2^k`（`hm` 取 `le_rfl` 的推论形式）。 -/
theorem horner_k_full (k n : ℕ) :
    valList ((bits k n).reverse.take k) = n % 2 ^ k := by
  have h := horner_k_steps k n k le_rfl
  have hnil : (bits k n).reverse.drop k = [] := by
    exact List.drop_eq_nil_of_le (by simp [bits_length])
  rw [Nat.sub_self, hnil] at h
  simpa [valList] using h

/-! ## 6. decide 小测：k=3, n=5 ⇒ 位串 `[1,0,1]`，逐步 1,2,5 -/

example : bits 3 5 = [1, 0, 1] := by decide

example : valList ((bits 3 5).reverse.take 1) = 1 := by decide
example : valList ((bits 3 5).reverse.take 2) = 2 := by decide
example : valList ((bits 3 5).reverse) = 5 := by decide

/-! ## 7. 公理检查 -/

#print axioms valList_rev_bits
#print axioms horner_step
#print axioms walkVal_eq
#print axioms valList_append
#print axioms valList_le
#print axioms valList_take_lt
#print axioms horner_k_steps

end HornerLemmas
end PvsNP
