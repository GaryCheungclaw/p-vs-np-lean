import PvsNP.MatchScanTM
import PvsNP.HornerLemmas

/-!
# L7m · `matchScan` 一般 `k` 定理

交接卡：`CARD_L7m_匹配机补全.md`。复用 `MatchScanTM.matchScanTM`（不改），补一般 `k` 的
行为定理：键态吃 `sep`、逐位 Horner 读块（`k` 步）、`sep` 处比对（块 1 比 `q`、块 2 比 `a`），
不中即 reject、全中在第 2 个 `sep` 上 accept（`2k+3` 步）；带子一字不改。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace MatchScanFull

open PvsNP.TapeV3 PvsNP.MatchScanTM PvsNP.HornerLemmas
open PvsNP.ReadBlockTM (valList walkVal)

/-! ## 1. 状态值算术 -/

theorem scanS_key_lt {k key m : ℕ} (hk : key < A k) (hm : m < 2 ^ (k + 1)) :
    A k + 2 ≤ (scanS k key m).val := by
  rw [scanS_val_of_lt hm hk]
  omega

theorem scanS_inj {k key m m' : ℕ} (hk : key < A k)
    (hm : m < 2 ^ (k + 1)) (hm' : m' < 2 ^ (k + 1)) (h : m = m') :
    scanS k key m = scanS k key m' := by
  have h1 := scanS_val_of_lt (k := k) (key := key) (m := m) hm hk
  have h2 := scanS_val_of_lt (k := k) (key := key) (m := m') hm' hk
  exact Fin.ext (by rw [h1, h2]; omega)

theorem two_pow_succ_pos (k : ℕ) : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _

/-- 键的十进制分解：`q` 是高位块、`a` 是低位块。 -/
theorem key_div (k q a : ℕ) (ha : a < 2 ^ k) :
    (q * 2 ^ k + a) / 2 ^ k = q := by
  rw [Nat.mul_comm q (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k),
    Nat.div_eq_of_lt ha, Nat.add_zero]

theorem key_mod (k q a : ℕ) (ha : a < 2 ^ k) :
    (q * 2 ^ k + a) % 2 ^ k = a := by
  rw [Nat.mul_comm q (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

/-! ## 2. 逐分支的 `δ` 求值 -/

/-- 键态吃 `sep`：进扫描态，`m = 0`。 -/
theorem δ_key {k : ℕ} (key : ℕ) (hk : key < A k)
    (hfin : key < A k + 2 + A k * 2 ^ (k + 1)) (l r : List Γ) :
    (matchScanTM k (⟨key, hfin⟩ : MatchScanTM.Q k)).step
        (zc k ⟨key, hfin⟩ (some V3Sym.sep :: l) r)
      = zc k (scanS k key 0) l (some V3Sym.sep :: r) := by
  have h0 : (⟨key, hfin⟩ : MatchScanTM.Q k).val < A k := hk
  have hnv : ¬ (matchScanTM k (⟨key, hfin⟩ : MatchScanTM.Q k)).halted
      (zc k ⟨key, hfin⟩ (some V3Sym.sep :: l) r) :=
    not_halted_key hk _ _ _
  rw [TM.step, ite_eq_right hnv]
  simp only [matchScanTM_δ, matchScanδ, h0, ↓reduceIte, zc, headOpt]
  rw [move_left_eq (matchScanTM k (⟨key, hfin⟩ : MatchScanTM.Q k)) rfl]
  simp [headOpt]

/-- 扫描态读一位 `bitSym x`（`x ≤ 1`、不溢出）：`acc ↦ 2acc + x`。 -/
theorem δ_bit {k : ℕ} (key ph acc x : ℕ) (hk : key < A k)
    (hm : ph * 2 ^ k + acc < 2 ^ (k + 1)) (hacc : acc < 2 ^ k)
    (_hx : x ≤ 1) (hx2 : acc * 2 + x < 2 ^ k) :
    matchScanδ k (scanS k key (ph * 2 ^ k + acc)) (bitSym x)
      = (scanS k key (ph * 2 ^ k + (acc * 2 + x)), bitSym x, Dir.left) := by
  have hpos1 : 0 < 2 ^ (k + 1) := two_pow_succ_pos k
  have hposk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hval := scanS_val_of_lt (k := k) (key := key) (m := ph * 2 ^ k + acc) hm hk
  have h0 : ¬ (scanS k key (ph * 2 ^ k + acc)).val < A k := by rw [hval]; omega
  have h1 : ¬ (scanS k key (ph * 2 ^ k + acc)).val < A k + 2 := by rw [hval]; omega
  have hj : (scanS k key (ph * 2 ^ k + acc)).val - (A k + 2)
      = key * 2 ^ (k + 1) + (ph * 2 ^ k + acc) := by rw [hval]; omega
  have hdiv : (key * 2 ^ (k + 1) + (ph * 2 ^ k + acc)) / 2 ^ (k + 1) = key := by
    rw [Nat.mul_comm key (2 ^ (k + 1)), Nat.mul_add_div hpos1,
    Nat.div_eq_of_lt hm, Nat.add_zero]
  have hmod : (key * 2 ^ (k + 1) + (ph * 2 ^ k + acc)) % 2 ^ (k + 1)
      = ph * 2 ^ k + acc := by
    rw [Nat.mul_comm key (2 ^ (k + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hacc' : (ph * 2 ^ k + acc) % 2 ^ k = acc := by
    rw [Nat.mul_comm ph (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hacc]
  have hph' : (ph * 2 ^ k + acc) / 2 ^ k = ph := by
    rw [Nat.mul_comm ph (2 ^ k), Nat.mul_add_div hposk, Nat.div_eq_of_lt hacc,
      Nat.add_zero]
  simp only [matchScanδ, h0, h1, ite_false, hj, hdiv, hmod, hacc', hph']
  have hif : acc + acc + x < 2 ^ k := by omega
  simp only [scanAux, bitSym, ite_eq_left hif]
  -- 目标：`scanS k key ((ph * 2 ^ k + acc) - acc + (acc + acc + x)) = scanS k key (ph * 2 ^ k + (acc * 2 + x))`
  have harg : (ph * 2 ^ k + acc) - acc + (acc + acc + x) = ph * 2 ^ k + (acc * 2 + x) := by
    omega
  rw [harg]

/-- `sep` 处比对成功（相位 0，比 `q`）：进相位 1、`acc = 0`。 -/
theorem δ_sep0_hit {k : ℕ} (key acc : ℕ) (hk : key < A k) (hacc : acc < 2 ^ k)
    (hm : key / 2 ^ k = acc) :
    matchScanδ k (scanS k key acc) (some V3Sym.sep)
      = (scanS k key (2 ^ k), some V3Sym.sep, Dir.left) := by
  have hm1 : acc < 2 ^ (k + 1) := by
    have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hpos1 : 0 < 2 ^ (k + 1) := two_pow_succ_pos k
  have hposk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hval := scanS_val_of_lt (k := k) (key := key) (m := acc) hm1 hk
  have h0 : ¬ (scanS k key acc).val < A k := by rw [hval]; omega
  have h1 : ¬ (scanS k key acc).val < A k + 2 := by rw [hval]; omega
  have hj : (scanS k key acc).val - (A k + 2) = key * 2 ^ (k + 1) + acc := by
    rw [hval]; omega
  have hdiv : (key * 2 ^ (k + 1) + acc) / 2 ^ (k + 1) = key := by
    rw [Nat.mul_comm key (2 ^ (k + 1)), Nat.mul_add_div hpos1,
    Nat.div_eq_of_lt hm1, Nat.add_zero]
  have hmod : (key * 2 ^ (k + 1) + acc) % 2 ^ (k + 1) = acc := by
    rw [Nat.mul_comm key (2 ^ (k + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hm1]
  have hacc' : acc % 2 ^ k = acc := Nat.mod_eq_of_lt hacc
  have hph' : acc / 2 ^ k = 0 := Nat.div_eq_of_lt hacc
  simp only [matchScanδ, h0, h1, ite_false, hj, hdiv, hmod, hacc', hph']
  simp only [scanAux, ite_eq_left (show acc = key / 2 ^ k from hm.symm), ↓reduceIte]

/-- `sep` 处比对失败（相位 0）：reject。 -/
theorem δ_sep0_miss {k : ℕ} (key acc : ℕ) (hk : key < A k) (hacc : acc < 2 ^ k)
    (hm : key / 2 ^ k ≠ acc) :
    matchScanδ k (scanS k key acc) (some V3Sym.sep)
      = (rejectS k, some V3Sym.sep, Dir.left) := by
  have hm1 : acc < 2 ^ (k + 1) := by
    have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hpos1 : 0 < 2 ^ (k + 1) := two_pow_succ_pos k
  have hval := scanS_val_of_lt (k := k) (key := key) (m := acc) hm1 hk
  have h0 : ¬ (scanS k key acc).val < A k := by rw [hval]; omega
  have h1 : ¬ (scanS k key acc).val < A k + 2 := by rw [hval]; omega
  have hj : (scanS k key acc).val - (A k + 2) = key * 2 ^ (k + 1) + acc := by
    rw [hval]; omega
  have hdiv : (key * 2 ^ (k + 1) + acc) / 2 ^ (k + 1) = key := by
    rw [Nat.mul_comm key (2 ^ (k + 1)), Nat.mul_add_div hpos1,
    Nat.div_eq_of_lt hm1, Nat.add_zero]
  have hmod : (key * 2 ^ (k + 1) + acc) % 2 ^ (k + 1) = acc := by
    rw [Nat.mul_comm key (2 ^ (k + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hm1]
  have hacc' : acc % 2 ^ k = acc := Nat.mod_eq_of_lt hacc
  have hph' : acc / 2 ^ k = 0 := Nat.div_eq_of_lt hacc
  simp only [matchScanδ, h0, h1, ite_false, hj, hdiv, hmod, hacc', hph']
  simp only [scanAux, ite_eq_right (show ¬ (acc = key / 2 ^ k) from fun h => hm h.symm), ↓reduceIte]

/-- `sep` 处比对成功（相位 1，比 `a`）：accept。 -/
theorem δ_sep1_hit {k : ℕ} (key acc : ℕ) (hk : key < A k) (hacc : acc < 2 ^ k)
    (hm : key % 2 ^ k = acc) :
    matchScanδ k (scanS k key (2 ^ k + acc)) (some V3Sym.sep)
      = (acceptS k, some V3Sym.sep, Dir.left) := by
  have hm1 : 2 ^ k + acc < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; omega
  have hpos1 : 0 < 2 ^ (k + 1) := two_pow_succ_pos k
  have hposk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hval := scanS_val_of_lt (k := k) (key := key) (m := 2 ^ k + acc) hm1 hk
  have h0 : ¬ (scanS k key (2 ^ k + acc)).val < A k := by rw [hval]; omega
  have h1 : ¬ (scanS k key (2 ^ k + acc)).val < A k + 2 := by rw [hval]; omega
  have hj : (scanS k key (2 ^ k + acc)).val - (A k + 2)
      = key * 2 ^ (k + 1) + (2 ^ k + acc) := by rw [hval]; omega
  have hdiv : (key * 2 ^ (k + 1) + (2 ^ k + acc)) / 2 ^ (k + 1) = key := by
    rw [Nat.mul_comm key (2 ^ (k + 1)), Nat.mul_add_div hpos1,
    Nat.div_eq_of_lt hm1, Nat.add_zero]
  have hmod : (key * 2 ^ (k + 1) + (2 ^ k + acc)) % 2 ^ (k + 1) = 2 ^ k + acc := by
    rw [Nat.mul_comm key (2 ^ (k + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hm1]
  have hacc' : (2 ^ k + acc) % 2 ^ k = acc := by
    rw [show 2 ^ k + acc = 2 ^ k * 1 + acc from by rw [Nat.mul_one]]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hacc]
  have hph' : (2 ^ k + acc) / 2 ^ k = 1 := by
    rw [show 2 ^ k + acc = 2 ^ k * 1 + acc from by rw [Nat.mul_one]]
    rw [Nat.mul_add_div hposk, Nat.div_eq_of_lt hacc, Nat.add_zero]
  simp only [matchScanδ, h0, h1, ite_false, hj, hdiv, hmod, hacc', hph']
  simp only [scanAux, ite_eq_right (show ¬ (1 = 0) from by omega),
    ite_eq_left (show acc = key % 2 ^ k from hm.symm)]

/-! ## 3. `step` 层：三位一体的单步 -/

/-- 扫描态读一位：`acc ↦ 2acc + x`，头左移一格。 -/
theorem step_bit {k : ℕ} {n0 : Q k} {key ph acc x : ℕ} (hk : key < A k)
    (hm : ph * 2 ^ k + acc < 2 ^ (k + 1)) (hacc : acc < 2 ^ k)
    (hx : x ≤ 1) (hx2 : acc * 2 + x < 2 ^ k) (l r : List Γ) :
    (matchScanTM k n0).step
        (zc k (scanS k key (ph * 2 ^ k + acc)) (bitSym x :: l) r)
      = zc k (scanS k key (ph * 2 ^ k + (acc * 2 + x))) l (bitSym x :: r) := by
  have hnv : ¬ (matchScanTM k n0).halted
      (zc k (scanS k key (ph * 2 ^ k + acc)) (bitSym x :: l) r) :=
    not_halted_scan (n0 := n0) (scanS_key_lt hk hm) _ _ _
  rw [TM.step, ite_eq_right hnv, matchScanTM_δ]
  simp only [zc, headOpt]
  rw [δ_bit key ph acc x hk hm hacc hx hx2]
  cases l <;> (simp only [TM.move, matchScanTM]; rfl)

/-- `sep` 比对成功（相位 0）的整步。 -/
theorem step_sep0_hit {k : ℕ} {n0 : Q k} {key acc : ℕ} (hk : key < A k)
    (hacc : acc < 2 ^ k) (hm : key / 2 ^ k = acc) (l r : List Γ) :
    (matchScanTM k n0).step
        (zc k (scanS k key acc)
          (some V3Sym.sep :: l) r)
      = zc k (scanS k key (2 ^ k)) l (some V3Sym.sep :: r) := by
  have hlt : acc < 2 ^ (k + 1) := by
    have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hnv : ¬ (matchScanTM k n0).halted
      (zc k (scanS k key acc)
          (some V3Sym.sep :: l) r) :=
    not_halted_scan (n0 := n0) (scanS_key_lt hk hlt) _ _ _
  rw [TM.step, ite_eq_right hnv, matchScanTM_δ]
  simp only [zc, headOpt]
  rw [δ_sep0_hit key acc hk hacc hm]
  cases l <;> (simp only [TM.move, matchScanTM]; rfl)

/-- `sep` 比对失败（相位 0）的整步：reject。 -/
theorem step_sep0_miss {k : ℕ} {n0 : Q k} {key acc : ℕ} (hk : key < A k)
    (hacc : acc < 2 ^ k) (hm : key / 2 ^ k ≠ acc) (l r : List Γ) :
    (matchScanTM k n0).step
        (zc k (scanS k key acc) (some V3Sym.sep :: l) r)
      = zc k (rejectS k) l (some V3Sym.sep :: r) := by
  have hlt : acc < 2 ^ (k + 1) := by
    have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hnv : ¬ (matchScanTM k n0).halted
      (zc k (scanS k key acc) (some V3Sym.sep :: l) r) :=
    not_halted_scan (n0 := n0) (scanS_key_lt hk hlt) _ _ _
  rw [TM.step, ite_eq_right hnv, matchScanTM_δ]
  simp only [zc, headOpt]
  rw [δ_sep0_miss key acc hk hacc hm]
  cases l <;> (simp only [TM.move, matchScanTM]; rfl)

/-- `sep` 比对成功（相位 1）的整步：accept。 -/
theorem step_sep1_hit {k : ℕ} {n0 : Q k} {key acc : ℕ} (hk : key < A k)
    (hacc : acc < 2 ^ k) (hm : key % 2 ^ k = acc) (l r : List Γ) :
    (matchScanTM k n0).step
        (zc k (scanS k key (2 ^ k + acc)) (some V3Sym.sep :: l) r)
      = zc k (acceptS k) l (some V3Sym.sep :: r) := by
  have hlt : 2 ^ k + acc < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hnv : ¬ (matchScanTM k n0).halted
      (zc k (scanS k key (2 ^ k + acc)) (some V3Sym.sep :: l) r) :=
    not_halted_scan (n0 := n0) (scanS_key_lt hk hlt) _ _ _
  rw [TM.step, ite_eq_right hnv, matchScanTM_δ]
  simp only [zc, headOpt]
  rw [δ_sep1_hit key acc hk hacc hm]
  cases l <;> (simp only [TM.move, matchScanTM]; rfl)


/-- `sep` 比对失败（相位 1）：reject。 -/
theorem δ_sep1_miss {k : ℕ} (key acc : ℕ) (hk : key < A k) (hacc : acc < 2 ^ k)
    (hm : key % 2 ^ k ≠ acc) :
    matchScanδ k (scanS k key (2 ^ k + acc)) (some V3Sym.sep)
      = (rejectS k, some V3Sym.sep, Dir.left) := by
  have hm1 : 2 ^ k + acc < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hpos1 : 0 < 2 ^ (k + 1) := two_pow_succ_pos k
  have hposk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hval := scanS_val_of_lt (k := k) (key := key) (m := 2 ^ k + acc) hm1 hk
  have h0 : ¬ (scanS k key (2 ^ k + acc)).val < A k := by rw [hval]; omega
  have h1 : ¬ (scanS k key (2 ^ k + acc)).val < A k + 2 := by rw [hval]; omega
  have hj : (scanS k key (2 ^ k + acc)).val - (A k + 2)
      = key * 2 ^ (k + 1) + (2 ^ k + acc) := by rw [hval]; omega
  have hdiv : (key * 2 ^ (k + 1) + (2 ^ k + acc)) / 2 ^ (k + 1) = key := by
    rw [Nat.mul_comm key (2 ^ (k + 1)), Nat.mul_add_div hpos1,
      Nat.div_eq_of_lt hm1, Nat.add_zero]
  have hmod : (key * 2 ^ (k + 1) + (2 ^ k + acc)) % 2 ^ (k + 1) = 2 ^ k + acc := by
    rw [Nat.mul_comm key (2 ^ (k + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hm1]
  have hacc' : (2 ^ k + acc) % 2 ^ k = acc := by
    rw [show 2 ^ k + acc = 2 ^ k * 1 + acc from by rw [Nat.mul_one]]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hacc]
  have hph' : (2 ^ k + acc) / 2 ^ k = 1 := by
    rw [show 2 ^ k + acc = 2 ^ k * 1 + acc from by rw [Nat.mul_one]]
    rw [Nat.mul_add_div hposk, Nat.div_eq_of_lt hacc, Nat.add_zero]
  simp only [matchScanδ, h0, h1, ite_false, hj, hdiv, hmod, hacc', hph']
  simp only [scanAux, ite_eq_right (show ¬ (1 = 0) from by omega),
    ite_eq_right (show ¬ (acc = key % 2 ^ k) from fun h => hm h.symm)]

/-- `sep` 比对失败（相位 1）的整步：reject。 -/
theorem step_sep1_miss {k : ℕ} {n0 : Q k} {key acc : ℕ} (hk : key < A k)
    (hacc : acc < 2 ^ k) (hm : key % 2 ^ k ≠ acc) (l r : List Γ) :
    (matchScanTM k n0).step
        (zc k (scanS k key (2 ^ k + acc)) (some V3Sym.sep :: l) r)
      = zc k (rejectS k) l (some V3Sym.sep :: r) := by
  have hlt : 2 ^ k + acc < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hnv : ¬ (matchScanTM k n0).halted
      (zc k (scanS k key (2 ^ k + acc)) (some V3Sym.sep :: l) r) :=
    not_halted_scan (n0 := n0) (scanS_key_lt hk hlt) _ _ _
  rw [TM.step, ite_eq_right hnv, matchScanTM_δ]
  simp only [zc, headOpt]
  rw [δ_sep1_miss key acc hk hacc hm]
  cases l <;> (simp only [TM.move, matchScanTM]; rfl)

/-! ## 4. 读块：`k` 步把一块读进累加器 -/

theorem bits_val_le_one (k n : ℕ) : ∀ b ∈ bits k n, b ≤ 1 := by
  intro b hb
  simp only [bits, List.mem_map, List.mem_range] at hb
  obtain ⟨i, -, rfl⟩ := hb
  have := Nat.mod_lt (n / 2 ^ i) (by norm_num : 0 < 2)
  omega

theorem valList_cons (b : ℕ) (t : List ℕ) :
    valList (b :: t) = b * 2 ^ t.length + valList t := by
  rw [show b :: t = [b] ++ t from rfl, valList_append]
  simp [valList]

theorem scanS_zero_zero {k key v : ℕ} (hk : key < A k) (hv : v < 2 ^ k) :
    scanS k key (0 * 2 ^ k + (0 * 2 ^ k + v)) = scanS k key v := by
  have hv' : v < 2 ^ (k + 1) :=
    Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))
  apply scanS_inj hk ?_ hv' ?_
  · have h : 0 * 2 ^ k + (0 * 2 ^ k + v) = v := by ring
    rw [h]; exact hv'
  · ring

theorem scanS_zero_add {k key v : ℕ} :
    scanS k key (0 * 2 ^ k + v) = scanS k key v := by
  congr 1
  rw [Nat.zero_mul, Nat.zero_add]

theorem scanS_one_zero {k key : ℕ} :
    scanS k key (1 * 2 ^ k + 0) = scanS k key (2 ^ k) := by
  congr 1
  ring

/-- 读 `bs.length` 位：累加器 `acc ↦ acc·2^|bs| + valList bs`。 -/
theorem scanBits (k : ℕ) (n0 : Q k) (key ph acc : ℕ) (hk : key < A k)
    (hm : ph * 2 ^ k + acc < 2 ^ (k + 1)) (hacc : acc < 2 ^ k)
    (bs : List ℕ) (hb : ∀ x ∈ bs, x ≤ 1)
    (hbound : acc * 2 ^ bs.length + valList bs < 2 ^ k)
    (rest r : List Γ) :
    (matchScanTM k n0).run bs.length
        (zc k (scanS k key (ph * 2 ^ k + acc)) (bs.map bitSym ++ rest) r)
      = zc k (scanS k key (ph * 2 ^ k + (acc * 2 ^ bs.length + valList bs)))
          rest (bs.reverse.map bitSym ++ r) := by
  induction bs generalizing acc r with
  | nil =>
      have hz : acc * 2 ^ ([] : List ℕ).length + valList [] = acc := by simp [valList]
      rw [hz]
      simp only [List.length_nil, List.map_nil, List.nil_append, List.reverse_nil]
      rfl
  | cons b t ih =>
      have hb1 : b ≤ 1 := hb b (by simp)
      have ht : ∀ x ∈ t, x ≤ 1 := fun x hx => hb x (by simp [hx])
      have hEq : acc * 2 ^ (b :: t).length + valList (b :: t)
          = (acc * 2 + b) * 2 ^ t.length + valList t := by
        rw [List.length_cons, valList_cons, Nat.pow_succ]
        ring
      have hb' : (acc * 2 + b) * 2 ^ t.length + valList t < 2 ^ k := by
        rw [← hEq]; exact hbound
      have hstep : acc * 2 + b < 2 ^ k := by
        have hle : acc * 2 + b ≤ (acc * 2 + b) * 2 ^ t.length :=
          Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        omega
      have hph2 : ph < 2 := by
        have hlt : ph * 2 ^ k < 2 ^ (k + 1) := by omega
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2] at hlt
        exact (Nat.mul_lt_mul_right (Nat.two_pow_pos k)).mp hlt
      have hmul : ph * 2 ^ k ≤ 2 ^ k := by
        have := Nat.mul_le_mul_right (2 ^ k) (by omega : ph ≤ 1)
        simpa using this
      have h2k : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
      have hm' : ph * 2 ^ k + (acc * 2 + b) < 2 ^ (k + 1) := by omega
      rw [show (b :: t).length = t.length + 1 from rfl]
      rw [show (b :: t).map bitSym ++ rest = bitSym b :: (t.map bitSym ++ rest) from rfl]
      rw [show (matchScanTM k n0).run (t.length + 1)
          (zc k (scanS k key (ph * 2 ^ k + acc)) (bitSym b :: (t.map bitSym ++ rest)) r)
        = (matchScanTM k n0).run t.length
            ((matchScanTM k n0).step
              (zc k (scanS k key (ph * 2 ^ k + acc)) (bitSym b :: (t.map bitSym ++ rest)) r))
        from rfl]
      rw [step_bit (n0 := n0) (key := key) (ph := ph) (acc := acc) (x := b) hk hm hacc hb1 hstep]
      rw [ih (acc * 2 + b) hm' hstep ht hb' (bitSym b :: r)]
      rw [show acc * 2 ^ (t.length + 1) + valList (b :: t)
          = (acc * 2 + b) * 2 ^ t.length + valList t from hEq]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

/-! ## 5. 整机运行定理 -/

theorem run_one {Q' Γ' : Type} [DecidableEq Q'] (M : TM Q' Γ') (c : Cfg Q' Γ') :
    M.run 1 c = M.step c := rfl

/-- 键态吃入口的 `sep`（`run 1`）。 -/
theorem matchScan_step_entry (k q q' a a' : ℕ) (hkey : q * 2 ^ k + a < A k) :
    (matchScanTM k (keyS k q a hkey)).run 1
        (zc k (keyS k q a hkey) (entry k q' a') [])
      = zc k (scanS k (q * 2 ^ k + a) 0)
          (bitsHi k q' ++ (some V3Sym.sep :: (bitsHi k a' ++ [some V3Sym.sep])))
          [some V3Sym.sep] := by
  have hfin : q * 2 ^ k + a < A k + 2 + A k * 2 ^ (k + 1) := by
    have := lt_pow_succ k; omega
  rw [show keyS k q a hkey = (⟨q * 2 ^ k + a, hfin⟩ : Q k) from Fin.ext rfl]
  rw [run_one]
  simpa [entry, bitsHi] using
    (δ_key (k := k) (key := q * 2 ^ k + a) hkey hfin
      (bitsHi k q' ++ (some V3Sym.sep :: (bitsHi k a' ++ [some V3Sym.sep]))) [])

/-- 读一整块 `bitsHi k v`（`k` 步）。 -/
theorem matchScan_step_block {k : ℕ} (n0 : Q k) (key : ℕ) (hk : key < A k)
    (ph : ℕ) (hph : ph * 2 ^ k + 0 < 2 ^ (k + 1))
    (v : ℕ) (hv : v < 2 ^ k) (rest r : List Γ) :
    (matchScanTM k n0).run k
        (zc k (scanS k key (ph * 2 ^ k + 0)) (bitsHi k v ++ rest) r)
      = zc k (scanS k key (ph * 2 ^ k + v)) rest ((bits k v).map bitSym ++ r) := by
  have hval : valList ((bits k v).reverse) = v := by
    rw [valList_rev_bits, Nat.mod_eq_of_lt hv]
  have h := scanBits k n0 key ph 0 hk hph (Nat.two_pow_pos k) ((bits k v).reverse)
    (fun x hx => bits_val_le_one k v x (by simpa using hx))
    (by rw [hval]; simpa using hv) rest r
  simpa [bitsHi, bits_length, hval] using h

/-- **命中**：键 `(q,a)` 与带上的 `(q,a)` 匹配 ⇒ `2k+3` 步后 accept。 -/
theorem matchScan_accept {k q a : ℕ} (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (hkey : q * 2 ^ k + a < A k) :
    ((matchScanTM k (keyS k q a hkey)).run (2 * k + 3)
        (zc k (keyS k q a hkey) (entry k q a) [])).state = acceptS k := by
  have h1 := matchScan_step_entry k q q a a hkey
  have h2 : (matchScanTM k (keyS k q a hkey)).run k
      (zc k (scanS k (q * 2 ^ k + a) 0)
        (bitsHi k q ++ (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep])))
        [some V3Sym.sep])
    = zc k (scanS k (q * 2 ^ k + a) q)
        (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep]))
        ((bits k q).map bitSym ++ [some V3Sym.sep]) := by
    have h := matchScan_step_block (k := k) (n0 := keyS k q a hkey)
      (key := q * 2 ^ k + a) hkey 0 (by simp) q hq
      (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep])) [some V3Sym.sep]
    simp only [scanS_zero_add] at h
    exact h
  have h3 : (matchScanTM k (keyS k q a hkey)).run 1
      (zc k (scanS k (q * 2 ^ k + a) q)
        (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep]))
        ((bits k q).map bitSym ++ [some V3Sym.sep]))
    = zc k (scanS k (q * 2 ^ k + a) (2 ^ k)) (bitsHi k a ++ [some V3Sym.sep])
        (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])) := by
    rw [run_one]
    simpa using step_sep0_hit hkey hq (key_div k q a ha)
      (bitsHi k a ++ [some V3Sym.sep]) ((bits k q).map bitSym ++ [some V3Sym.sep])
  have h4 : (matchScanTM k (keyS k q a hkey)).run k
      (zc k (scanS k (q * 2 ^ k + a) (2 ^ k)) (bitsHi k a ++ [some V3Sym.sep])
        (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])))
    = zc k (scanS k (q * 2 ^ k + a) (1 * 2 ^ k + a)) [some V3Sym.sep]
        ((bits k a).map bitSym ++ (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep]))) := by
    have h := matchScan_step_block (k := k) (n0 := keyS k q a hkey)
      (key := q * 2 ^ k + a) hkey 1
      (by rw [one_mul, Nat.add_zero]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
      a ha [some V3Sym.sep] (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep]))
    simp only [scanS_one_zero] at h
    exact h
  have h5 : (matchScanTM k (keyS k q a hkey)).run 1
      (zc k (scanS k (q * 2 ^ k + a) (1 * 2 ^ k + a)) [some V3Sym.sep]
        ((bits k a).map bitSym ++ (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep]))))
    = zc k (acceptS k) []
        (some V3Sym.sep :: ((bits k a).map bitSym ++ (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])))) := by
    have hst : scanS k (q * 2 ^ k + a) (1 * 2 ^ k + a)
        = scanS k (q * 2 ^ k + a) (2 ^ k + a) := by
      apply scanS_inj hkey
      · have : 2 ^ k + a < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have he : 1 * 2 ^ k + a = 2 ^ k + a := by ring
        rw [he]; exact this
      · have : 2 ^ k + a < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        exact this
      · ring
    rw [hst, run_one]
    simpa using step_sep1_hit (k := k) (n0 := keyS k q a hkey) hkey ha (key_mod k q a ha)
      [] ((bits k a).map bitSym ++ (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])))
  simp only [show 2 * k + 3 = 1 + (2 * k + 2) from by ring, TM.run_add, h1,
    show 2 * k + 2 = k + (k + 2) from by ring, h2,
    show k + 2 = 1 + (k + 1) from by ring, h3,
    h4, h5]
  rfl

/-- **第一块不符** ⇒ `k+2` 步后 reject。 -/
theorem matchScan_reject_q {k q q' a : ℕ} (_hq : q < 2 ^ k) (hq' : q' < 2 ^ k)
    (ha : a < 2 ^ k) (hkey : q * 2 ^ k + a < A k) (hne : q' ≠ q) :
    ((matchScanTM k (keyS k q a hkey)).run (k + 2)
        (zc k (keyS k q a hkey) (entry k q' a) [])).state = rejectS k := by
  have h1 := matchScan_step_entry k q q' a a hkey
  have h2 : (matchScanTM k (keyS k q a hkey)).run k
      (zc k (scanS k (q * 2 ^ k + a) 0)
        (bitsHi k q' ++ (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep])))
        [some V3Sym.sep])
    = zc k (scanS k (q * 2 ^ k + a) q')
        (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep]))
        ((bits k q').map bitSym ++ [some V3Sym.sep]) := by
    have h := matchScan_step_block (k := k) (n0 := keyS k q a hkey)
      (key := q * 2 ^ k + a) hkey 0 (by simp) q' hq'
      (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep])) [some V3Sym.sep]
    simp only [scanS_zero_add] at h
    exact h
  have h3 : (matchScanTM k (keyS k q a hkey)).run 1
      (zc k (scanS k (q * 2 ^ k + a) q')
        (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep]))
        ((bits k q').map bitSym ++ [some V3Sym.sep]))
    = zc k (rejectS k) (bitsHi k a ++ [some V3Sym.sep])
        (some V3Sym.sep :: ((bits k q').map bitSym ++ [some V3Sym.sep])) := by
    rw [run_one]
    simpa using step_sep0_miss hkey hq'
      (by rw [key_div k q a ha]; exact fun h => hne h.symm)
      (bitsHi k a ++ [some V3Sym.sep]) ((bits k q').map bitSym ++ [some V3Sym.sep])
  simp only [show k + 2 = 1 + (k + 1) from by ring, TM.run_add, h1,
    h2, h3]
  rfl

/-- **第二块不符** ⇒ `2k+3` 步后 reject。 -/
theorem matchScan_reject_a {k q a a' : ℕ} (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (ha' : a' < 2 ^ k) (hkey : q * 2 ^ k + a < A k) (hne : a' ≠ a) :
    ((matchScanTM k (keyS k q a hkey)).run (2 * k + 3)
        (zc k (keyS k q a hkey) (entry k q a') [])).state = rejectS k := by
  have h1 := matchScan_step_entry k q q a a' hkey
  have h2 : (matchScanTM k (keyS k q a hkey)).run k
      (zc k (scanS k (q * 2 ^ k + a) 0)
        (bitsHi k q ++ (some V3Sym.sep :: (bitsHi k a' ++ [some V3Sym.sep])))
        [some V3Sym.sep])
    = zc k (scanS k (q * 2 ^ k + a) q)
        (some V3Sym.sep :: (bitsHi k a' ++ [some V3Sym.sep]))
        ((bits k q).map bitSym ++ [some V3Sym.sep]) := by
    have h := matchScan_step_block (k := k) (n0 := keyS k q a hkey)
      (key := q * 2 ^ k + a) hkey 0 (by simp) q hq
      (some V3Sym.sep :: (bitsHi k a' ++ [some V3Sym.sep])) [some V3Sym.sep]
    simp only [scanS_zero_add] at h
    exact h
  have h3 : (matchScanTM k (keyS k q a hkey)).run 1
      (zc k (scanS k (q * 2 ^ k + a) q)
        (some V3Sym.sep :: (bitsHi k a' ++ [some V3Sym.sep]))
        ((bits k q).map bitSym ++ [some V3Sym.sep]))
    = zc k (scanS k (q * 2 ^ k + a) (2 ^ k)) (bitsHi k a' ++ [some V3Sym.sep])
        (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])) := by
    rw [run_one]
    simpa using step_sep0_hit hkey hq (key_div k q a ha)
      (bitsHi k a' ++ [some V3Sym.sep]) ((bits k q).map bitSym ++ [some V3Sym.sep])
  have h4 : (matchScanTM k (keyS k q a hkey)).run k
      (zc k (scanS k (q * 2 ^ k + a) (2 ^ k)) (bitsHi k a' ++ [some V3Sym.sep])
        (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])))
    = zc k (scanS k (q * 2 ^ k + a) (1 * 2 ^ k + a')) [some V3Sym.sep]
        ((bits k a').map bitSym ++ (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep]))) := by
    have h := matchScan_step_block (k := k) (n0 := keyS k q a hkey)
      (key := q * 2 ^ k + a) hkey 1
      (by rw [one_mul, Nat.add_zero]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
      a' ha' [some V3Sym.sep] (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep]))
    simp only [scanS_one_zero] at h
    exact h
  have h5 : (matchScanTM k (keyS k q a hkey)).run 1
      (zc k (scanS k (q * 2 ^ k + a) (1 * 2 ^ k + a')) [some V3Sym.sep]
        ((bits k a').map bitSym ++ (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep]))))
    = zc k (rejectS k) []
        (some V3Sym.sep :: ((bits k a').map bitSym ++ (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])))) := by
    have hst : scanS k (q * 2 ^ k + a) (1 * 2 ^ k + a')
        = scanS k (q * 2 ^ k + a) (2 ^ k + a') := by
      apply scanS_inj hkey
      · have : 2 ^ k + a' < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have he : 1 * 2 ^ k + a' = 2 ^ k + a' := by ring
        rw [he]; exact this
      · have : 2 ^ k + a' < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        exact this
      · ring
    rw [hst, run_one]
    simpa using step_sep1_miss (k := k) (n0 := keyS k q a hkey) hkey ha'
      (by rw [key_mod k q a ha]; exact fun h => hne h.symm)
      [] ((bits k a').map bitSym ++ (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])))
  simp only [show 2 * k + 3 = 1 + (2 * k + 2) from by ring, TM.run_add, h1,
    show 2 * k + 2 = k + (k + 2) from by ring, h2,
    show k + 2 = 1 + (k + 1) from by ring, h3,
    h4, h5]
  rfl


/-- **带子不改**：`2k+2` 步（accept 前一步）时展平带面 = 初始展平。 -/
theorem matchScan_tape_eq {k q a : ℕ} (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (hkey : q * 2 ^ k + a < A k) :
    flat ((matchScanTM k (keyS k q a hkey)).run (2 * k + 2)
        (zc k (keyS k q a hkey) (entry k q a) []))
      = flat (zc k (keyS k q a hkey) (entry k q a) []) := by
  have h1 := matchScan_step_entry k q q a a hkey
  have h2 : (matchScanTM k (keyS k q a hkey)).run k
      (zc k (scanS k (q * 2 ^ k + a) 0)
        (bitsHi k q ++ (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep])))
        [some V3Sym.sep])
    = zc k (scanS k (q * 2 ^ k + a) q)
        (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep]))
        ((bits k q).map bitSym ++ [some V3Sym.sep]) := by
    have h := matchScan_step_block (k := k) (n0 := keyS k q a hkey)
      (key := q * 2 ^ k + a) hkey 0 (by simp) q hq
      (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep])) [some V3Sym.sep]
    simp only [scanS_zero_add] at h
    exact h
  have h3 : (matchScanTM k (keyS k q a hkey)).run 1
      (zc k (scanS k (q * 2 ^ k + a) q)
        (some V3Sym.sep :: (bitsHi k a ++ [some V3Sym.sep]))
        ((bits k q).map bitSym ++ [some V3Sym.sep]))
    = zc k (scanS k (q * 2 ^ k + a) (2 ^ k)) (bitsHi k a ++ [some V3Sym.sep])
        (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])) := by
    rw [run_one]
    simpa using step_sep0_hit hkey hq (key_div k q a ha)
      (bitsHi k a ++ [some V3Sym.sep]) ((bits k q).map bitSym ++ [some V3Sym.sep])
  have h4 : (matchScanTM k (keyS k q a hkey)).run k
      (zc k (scanS k (q * 2 ^ k + a) (2 ^ k)) (bitsHi k a ++ [some V3Sym.sep])
        (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])))
    = zc k (scanS k (q * 2 ^ k + a) (1 * 2 ^ k + a)) [some V3Sym.sep]
        ((bits k a).map bitSym ++ (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep]))) := by
    have h := matchScan_step_block (k := k) (n0 := keyS k q a hkey)
      (key := q * 2 ^ k + a) hkey 1
      (by rw [one_mul, Nat.add_zero]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
      a ha [some V3Sym.sep] (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep]))
    simp only [scanS_one_zero] at h
    exact h
  have hrun : (matchScanTM k (keyS k q a hkey)).run (2 * k + 2)
      (zc k (keyS k q a hkey) (entry k q a) [])
    = zc k (scanS k (q * 2 ^ k + a) (1 * 2 ^ k + a)) [some V3Sym.sep]
        ((bits k a).map bitSym ++ (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep]))) := by
    simp only [show 2 * k + 2 = 1 + (2 * k + 1) from by ring, TM.run_add, h1,
      show 2 * k + 1 = k + (k + 1) from by ring, h2,
      show k + 1 = 1 + k from by ring, TM.run_add, h3, h4]
  rw [hrun]
  simp [flat, zc, entry, bitsHi, headOpt, List.reverse_append, List.map_reverse,
    List.append_assoc]

/-! ## 6. 良形（写回原符号、从不右移） -/

theorem matchScan_wf (k : ℕ) :
    (∀ (q : Q k) (a : Γ), (matchScanδ k q a).2.1 = a) ∧
    (∀ (q : Q k) (a : Γ), (matchScanδ k q a).2.2 ≠ Dir.right) :=
  ⟨δ_snd k, δ_dir k⟩

/-! ## 7. `decide` 小测（k=2, q=1, a=2，非回文） -/

example : ((matchScanTM 2 (keyS 2 1 2 (by decide))).run 7
    (zc 2 (keyS 2 1 2 (by decide)) (entry 2 1 2) [])).state = acceptS 2 := by decide
example : ((matchScanTM 2 (keyS 2 1 2 (by decide))).run 4
    (zc 2 (keyS 2 1 2 (by decide)) (entry 2 2 2) [])).state = rejectS 2 := by decide
example : ((matchScanTM 2 (keyS 2 1 2 (by decide))).run 7
    (zc 2 (keyS 2 1 2 (by decide)) (entry 2 1 3) [])).state = rejectS 2 := by decide

end MatchScanFull
end PvsNP
