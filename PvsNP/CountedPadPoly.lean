import PvsNP.CountedPad

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

/-!
# pad 段预算的多项式形状

`padBudget d n` 里带 `⌊log₂n⌋` 和 `blk`（即 `2^m(n+2)-1`），这里放大成
**只含 `n+1`、`d`、`2^d`** 的形状：

    padBudget d n ≤ 2^24 * (d+3) * 16^d * (n+1)^(4d+6)

固定 `d` 时这就是 `O(n^(4d+6))`，够 `ODecidesInTime` 用（不追求紧）。

判据：零报错、无 sorryAx。
-/

namespace PvsNP
namespace PadCounted

/-- `blk m b ≤ 2^m (b+1)`。 -/
theorem blk_le_pow (m b : ℕ) : PowProof.blk m b ≤ 2 ^ m * (b + 1) :=
  Nat.sub_le _ _

/-- `2^(d·(log₂n+1)) ≤ 2^d · n^d`。 -/
theorem two_pow_mul_le (n d : ℕ) (hn : 1 ≤ n) :
    2 ^ (d * (Nat.log 2 n + 1)) ≤ 2 ^ d * n ^ d := by
  have hL : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hkey : d * (Nat.log 2 n + 1) = d + d * Nat.log 2 n := by ring
  rw [hkey, Nat.pow_add]
  have h2 : 2 ^ (d * Nat.log 2 n) = (2 ^ Nat.log 2 n) ^ d := by
    rw [Nat.mul_comm, Nat.pow_mul]
  rw [h2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL d)

/-- pad 用的 `B` 至少有 `n+1` 那么大。 -/
theorem blk_pad_ge (n d : ℕ) :
    n + 1 ≤ PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1) := by
  unfold PowProof.blk
  have h2 : 4 ≤ 2 ^ (d * (Nat.log 2 n + 1) + 2) := by
    have h3 : 2 ^ 2 ≤ 2 ^ (d * (Nat.log 2 n + 1) + 2) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    simpa using h3
  have h4 : 4 * (n + 1 + 1) ≤ 2 ^ (d * (Nat.log 2 n + 1) + 2) * (n + 1 + 1) :=
    Nat.mul_le_mul_right _ h2
  have h5 : n + 1 + 1 ≤ 4 * (n + 1 + 1) := by omega
  have h6 : n + 1 + 1 ≤ 2 ^ (d * (Nat.log 2 n + 1) + 2) * (n + 1 + 1) := le_trans h5 h4
  omega

/-- pad 用的 `B` 的粗上界：`8 · 2^d · (n+1)^(d+1)`。 -/
theorem blk_pad_le (n d : ℕ) (hn : 1 ≤ n) :
    PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1)
      ≤ 8 * 2 ^ d * (n + 1) ^ (d + 1) := by
  refine le_trans (blk_le_pow _ _) ?_
  have hpow : 2 ^ (d * (Nat.log 2 n + 1) + 2) = 4 * 2 ^ (d * (Nat.log 2 n + 1)) := by
    rw [show d * (Nat.log 2 n + 1) + 2 = d * (Nat.log 2 n + 1) + 1 + 1 from rfl]
    rw [Nat.pow_succ, Nat.pow_succ]
    ring
  rw [hpow]
  have hm := two_pow_mul_le n d hn
  -- 4 * 2^m * (n+2) ≤ 4 * (2^d · n^d) * (n+2)
  have h1 : 4 * 2 ^ (d * (Nat.log 2 n + 1)) * (n + 1 + 1)
      ≤ 4 * (2 ^ d * n ^ d) * (n + 1 + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm) (le_refl _)
  refine le_trans h1 ?_
  -- n^d · (n+2) ≤ (n+1)^(d+1) · 2
  have hN2 : n + 1 + 1 ≤ 2 * (n + 1) := by omega
  have hnd : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have hprod : n ^ d * (n + 1 + 1) ≤ (n + 1) ^ (d + 1) * 2 := by
    have hstep : n ^ d * (n + 1 + 1) ≤ (n + 1) ^ d * (2 * (n + 1)) :=
      Nat.mul_le_mul hnd hN2
    calc n ^ d * (n + 1 + 1) ≤ (n + 1) ^ d * (2 * (n + 1)) := hstep
      _ = (n + 1) ^ (d + 1) * 2 := by rw [Nat.pow_succ]; ring
  have hfin : 4 * (2 ^ d * n ^ d) * (n + 1 + 1) ≤ 4 * (2 ^ d * ((n + 1) ^ (d + 1) * 2)) := by
    have hx : 2 ^ d * (n ^ d * (n + 1 + 1)) ≤ 2 ^ d * ((n + 1) ^ (d + 1) * 2) :=
      Nat.mul_le_mul_left _ hprod
    calc 4 * (2 ^ d * n ^ d) * (n + 1 + 1) = 4 * (2 ^ d * (n ^ d * (n + 1 + 1))) := by ring
      _ ≤ 4 * (2 ^ d * ((n + 1) ^ (d + 1) * 2)) := Nat.mul_le_mul_left 4 hx
  refine le_trans hfin ?_
  rw [show 4 * (2 ^ d * ((n + 1) ^ (d + 1) * 2)) = 8 * 2 ^ d * (n + 1) ^ (d + 1) from by ring]

/-- `d ≤ 4^d`。 -/
theorem le_four_pow (d : ℕ) : d ≤ 4 ^ d := by
  induction d with
  | zero => norm_num
  | succ k ih =>
    have hpos : 0 < 4 ^ k := Nat.pow_pos (by norm_num : 0 < 4)
    have h1 : 4 ^ k ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- 四元乘积单调。 -/
theorem mul4_le {a a' b b' c c' e e' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c')
    (h4 : e ≤ e') : a * b * c * e ≤ a' * b' * c' * e' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4

/-- 第一步放大：`padBudget` ≤ `128·(d+3)·(n+1)·(m+3)·(B²+1)`（`B = blk (m+2) (n+1)`）。 -/
theorem padBudget_le_raw (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    padBudget d n ≤ 128 * (d + 3) * (n + 1)
      * (d * (Nat.log 2 n + 1) + 3)
      * (PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1)
          * PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1) + 1) := by
  simp only [padBudget]
  set L := Nat.log 2 n with hLdef
  set m := d * (L + 1) with hmdef
  set B := PowProof.blk (m + 2) (n + 1) with hBdef
  set N := n + 1 with hNdef
  set U := (m + 3) * (B * B + 1) with hUdef
  have hshape : 128 * (d + 3) * N * (m + 3) * (B * B + 1) = (128 * (d + 3) * N) * U := by
    rw [hUdef]; ring
  rw [hshape]
  have hN : 1 ≤ N := by rw [hNdef]; omega
  have hL1 : L + 1 ≤ N := by
    rw [hLdef, hNdef]
    have := Nat.log_le_self 2 n
    omega
  have hmN : m ≤ d * N := by
    rw [hmdef, hNdef]
    exact Nat.mul_le_mul_left d hL1
  have hNB : N ≤ B := by
    rw [hNdef, hBdef, hmdef, hLdef]
    exact blk_pad_ge n d
  have hU1 : 1 ≤ m + 3 := by omega
  have hU2 : N ≤ B * B + 1 := by
    have hmul := Nat.mul_le_mul hNB hNB
    have hlt : N ≤ N * N := by nlinarith
    omega
  have hU : N ≤ U := by
    rw [hUdef]
    have := Nat.mul_le_mul hU1 hU2
    rwa [Nat.one_mul] at this
  -- 三块
  have hp1 : 2 * (L + 1) * n + d * ((L + 1) * (L + 1)) + (2 * d + 6) * (L + 1) + (2 * n + 3)
      ≤ (32 * (d + 3) * N) * U := by
    have a1 : 2 * (L + 1) * n ≤ 2 * N * N := by
      have h2 : 2 * (L + 1) ≤ 2 * N := Nat.mul_le_mul_left 2 hL1
      exact Nat.mul_le_mul h2 (by omega)
    have a2 : d * ((L + 1) * (L + 1)) ≤ d * (N * N) :=
      Nat.mul_le_mul_left d (Nat.mul_le_mul hL1 hL1)
    have a3 : (2 * d + 6) * (L + 1) ≤ (2 * d + 6) * N := Nat.mul_le_mul_left _ hL1
    have a4 : 2 * n + 3 ≤ 2 * N + 3 := by omega
    have hm : 2 * N * N + d * (N * N) + (2 * d + 6) * N + (2 * N + 3) ≤ 32 * (d + 3) * N * N := by
      nlinarith [hN, hd]
    have hstep : 32 * (d + 3) * N * N ≤ (32 * (d + 3) * N) * U := by
      have hle := Nat.mul_le_mul_left (32 * (d + 3) * N) hU
      calc 32 * (d + 3) * N * N = (32 * (d + 3) * N) * N := by ring
        _ ≤ (32 * (d + 3) * N) * U := hle
    calc 2 * (L + 1) * n + d * ((L + 1) * (L + 1)) + (2 * d + 6) * (L + 1) + (2 * n + 3)
        ≤ 2 * N * N + d * (N * N) + (2 * d + 6) * N + (2 * N + 3) := by omega
      _ ≤ 32 * (d + 3) * N * N := hm
      _ ≤ (32 * (d + 3) * N) * U := hstep
  have hp2 : 2 * n + 2 * m + 6 + 1 ≤ (32 * (d + 3) * N) * U := by
    have h2 : 2 * n + 2 * m + 6 + 1 ≤ 16 * (d + 3) * N := by nlinarith [hN, hd, hmN]
    have h16 : 16 * (d + 3) * N ≤ 16 * (d + 3) * N * U := by
      have : 1 ≤ U := by rw [hUdef]; nlinarith [hU1, hU2]
      nlinarith
    have h32 : 16 * (d + 3) * N * U ≤ (32 * (d + 3) * N) * U := by
      have hle : 16 ≤ 32 := by norm_num
      have := Nat.mul_le_mul_right U (Nat.mul_le_mul_right N (Nat.mul_le_mul_right (d + 3) hle))
      calc 16 * (d + 3) * N * U = (16 * (d + 3) * N) * U := by ring
        _ ≤ (32 * (d + 3) * N) * U := this
    calc 2 * n + 2 * m + 6 + 1 ≤ 16 * (d + 3) * N := h2
      _ ≤ 16 * (d + 3) * N * U := h16
      _ ≤ (32 * (d + 3) * N) * U := h32
  have hp3 : (m + 2) * (2 * B * B + 11 * B + 6) + (2 * B * B + 5 * B + 3)
      ≤ (64 * (d + 3) * N) * U := by
    have h19 : 2 * B * B + 11 * B + 6 ≤ 19 * (B * B + 1) := by nlinarith
    have h19b : 2 * B * B + 5 * B + 3 ≤ 19 * (B * B + 1) := by nlinarith
    have hmm : (m + 2) * (2 * B * B + 11 * B + 6) ≤ (m + 3) * (19 * (B * B + 1)) :=
      Nat.mul_le_mul (by omega) h19
    have hsum : (m + 2) * (2 * B * B + 11 * B + 6) + (2 * B * B + 5 * B + 3)
        ≤ 38 * U := by
      rw [hUdef]
      nlinarith [hmm, h19b]
    have hfin : 38 * U ≤ (64 * (d + 3) * N) * U := by
      have hle : 38 ≤ 64 * (d + 3) * N := by nlinarith [hN, hd]
      exact Nat.mul_le_mul_right U hle
    exact le_trans hsum hfin
  -- 合成：三块相加
  have hP1 : 2 * (L + 1) * n + d * ((L + 1) * (L + 1)) + (2 * d + 6) * (L + 1) + (2 * n + 3)
      ≤ (32 * (d + 3) * N) * U := hp1
  have hP2 : 2 * n + 2 * m + 6 + 1 ≤ (32 * (d + 3) * N) * U := hp2
  have hP3 : (m + 2) * (2 * B * B + 11 * B + 6) + (2 * B * B + 5 * B + 3)
      ≤ (64 * (d + 3) * N) * U := hp3
  have hX : (128 * (d + 3) * N) * U
      = (32 * (d + 3) * N) * U + (32 * (d + 3) * N) * U + (64 * (d + 3) * N) * U := by ring
  rw [hX]
  nlinarith [hP1, hP2, hP3]

/-- 第二步放大：把 `blk` 换成 `8·2^d·(n+1)^(d+1)`，得到纯 `n,d,16^d` 的形状。 -/
theorem padBudget_poly (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    padBudget d n ≤ 2 ^ 24 * (d + 3) * 16 ^ d * (n + 1) ^ (2 * d + 4) := by
  refine le_trans (padBudget_le_raw d n hd hn) ?_
  set N := n + 1 with hNdef
  set B := PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1) with hBdef
  set m := d * (Nat.log 2 n + 1) with hmdef
  have hN : 1 ≤ N := by rw [hNdef]; omega
  have hL1 : Nat.log 2 n + 1 ≤ N := by
    rw [hNdef]
    have := Nat.log_le_self 2 n
    omega
  have hmN : m ≤ d * N := by
    rw [hmdef, hNdef]
    exact Nat.mul_le_mul_left d hL1
  have hBle : B ≤ 8 * 2 ^ d * N ^ (d + 1) := by
    rw [hNdef, hBdef, hmdef]
    exact blk_pad_le n d hn
  -- `B*B + 1 ≤ 65 · 4^d · N^(2d+2)`
  have hsq : B * B + 1 ≤ 65 * 4 ^ d * N ^ (2 * d + 2) := by
    have hB2 : B * B ≤ 64 * 4 ^ d * N ^ (2 * d + 2) := by
      have hsq0 := Nat.mul_le_mul hBle hBle
      have hY : N ^ (2 * d + 2) = N ^ (d + 1) * N ^ (d + 1) := by
        rw [show 2 * d + 2 = (d + 1) + (d + 1) from by ring, Nat.pow_add]
      have hX : 4 ^ d = 2 ^ d * 2 ^ d := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
      nlinarith [hsq0, hX, hY]
    have hpos : 1 ≤ 4 ^ d * N ^ (2 * d + 2) := by
      have ha : 1 ≤ 4 ^ d := pow_pos (by norm_num : (0:ℕ) < 4) d
      have hb : 1 ≤ N ^ (2 * d + 2) := pow_pos (by omega : (0:ℕ) < N) (2 * d + 2)
      have := Nat.mul_le_mul ha hb
      rwa [Nat.one_mul] at this
    nlinarith [hB2, hpos]
  have hm3 : m + 3 ≤ 4 * d * N := by nlinarith [hN, hd, hmN]
  -- 两块相乘放大
  have hstep : 128 * (d + 3) * N * (m + 3) * (B * B + 1)
      ≤ 128 * (d + 3) * N * (4 * d * N) * (65 * 4 ^ d * N ^ (2 * d + 2)) :=
    mul4_le (le_refl (128 * (d + 3))) (le_refl N) hm3 hsq
  refine le_trans hstep ?_
  -- 收尾
  have hd4 : d ≤ 4 ^ d := le_four_pow d
  have hd4' : d * 4 ^ d ≤ 16 ^ d := by
    have h16 : 16 ^ d = 4 ^ d * 4 ^ d := by
      rw [show (16 : ℕ) = 4 * 4 from rfl, Nat.mul_pow]
    rw [h16]
    exact Nat.mul_le_mul_right _ hd4
  have hNexp2 : N * N * N ^ (2 * d + 2) = N ^ (2 * d + 4) := by
    rw [show 2 * d + 4 = 2 + (2 * d + 2) from by ring, Nat.pow_add]
    ring
  have hNexp : N * N * N ^ (2 * d + 2) ≤ N ^ (2 * d + 4) := le_of_eq hNexp2
  have hL : 128 * (d + 3) * N * (4 * d * N) * (65 * 4 ^ d * N ^ (2 * d + 2))
      = 33280 * (d + 3) * (d * 4 ^ d) * (N * N * N ^ (2 * d + 2)) := by ring
  have hR : 2 ^ 24 * (d + 3) * 16 ^ d * N ^ (2 * d + 4)
      = 2 ^ 24 * (d + 3) * 16 ^ d * N ^ (2 * d + 4) := rfl
  rw [hL]
  calc 33280 * (d + 3) * (d * 4 ^ d) * (N * N * N ^ (2 * d + 2))
      ≤ 33280 * (d + 3) * 16 ^ d * (N * N * N ^ (2 * d + 2)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (33280 * (d + 3)) hd4')
    _ ≤ 33280 * (d + 3) * 16 ^ d * N ^ (2 * d + 4) :=
        Nat.mul_le_mul_left _ hNexp
    _ ≤ 2 ^ 24 * (d + 3) * 16 ^ d * N ^ (2 * d + 4) := by
        have h2 : 33280 ≤ 2 ^ 24 := by norm_num
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (d + 3) h2))

/-- pad 段的多项式步数版：固定 `d` 时 `O(n^(4d+6))`。 -/
theorem pad_run_within_poly (n d : ℕ) (hn : 1 ≤ n) (hd1 : 1 ≤ d) :
    ∃ c : Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅,
      (padChainTM d).RunWithin (2 ^ 24 * (d + 3) * 16 ^ d * (n + 1) ^ (2 * d + 4))
        (⟨Sum.inl (⟨0, by omega⟩ : LogQd d),
          List.replicate n c1 ++ cH :: ([] : List Γ₅), (0 : Γ₅), ([] : List Γ₅)⟩ :
          Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅) c ∧
      c.state = Sum.inr (Sum.inr ⟨6, by decide⟩) ∧ n ^ d ≤ PadProof.cnt c := by
  obtain ⟨c, hrun, hacc, hge⟩ := pad_run_within n d hn hd1
  exact ⟨c, TM.RunWithin.mono (M := padChainTM d) hrun (padBudget_poly d n hd1 hn), hacc, hge⟩


end PadCounted
end PvsNP

#print axioms PvsNP.PadCounted.blk_le_pow
#print axioms PvsNP.PadCounted.two_pow_mul_le
#print axioms PvsNP.PadCounted.blk_pad_ge
#print axioms PvsNP.PadCounted.blk_pad_le
#print axioms PvsNP.PadCounted.le_four_pow
#print axioms PvsNP.PadCounted.padBudget_le_raw
#print axioms PvsNP.PadCounted.padBudget_poly
#print axioms PvsNP.PadCounted.pad_run_within_poly
