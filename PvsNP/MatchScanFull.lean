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
theorem δ_key {k : ℕ} (key : ℕ) (hk : key < A k) (l r : List Γ) :
    (matchScanTM k (⟨key, by omega⟩ : MatchScanTM.Q k)).step
        (zc k ⟨key, by omega⟩ (some V3Sym.sep :: l) r)
      = zc k (scanS k key 0) l (some V3Sym.sep :: r) := by
  have h0 : (⟨key, by omega⟩ : MatchScanTM.Q k).val < A k := hk
  have hnv : ¬ (matchScanTM k (⟨key, by omega⟩ : MatchScanTM.Q k)).halted
      (zc k ⟨key, by omega⟩ (some V3Sym.sep :: l) r) :=
    not_halted_key hk _ _ _
  rw [TM.step, ite_eq_right hnv]
  simp only [matchScanTM_δ, matchScanδ, h0, ↓reduceIte, zc, headOpt]
  rw [move_left_eq (matchScanTM k (⟨key, by omega⟩ : MatchScanTM.Q k)) rfl]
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

/-! ## 4. 良形（写回原符号、从不右移） -/

theorem matchScan_wf (k : ℕ) :
    (∀ (q : Q k) (a : Γ), (matchScanδ k q a).2.1 = a) ∧
    (∀ (q : Q k) (a : Γ), (matchScanδ k q a).2.2 ≠ Dir.right) :=
  ⟨δ_snd k, δ_dir k⟩

/-! ## 5. `decide` 小测（k=2, q=1, a=2，非回文） -/

example : ((matchScanTM 2 (keyS 2 1 2 (by decide))).run 7
    (zc 2 (keyS 2 1 2 (by decide)) (entry 2 1 2) [])).state = acceptS 2 := by decide
example : ((matchScanTM 2 (keyS 2 1 2 (by decide))).run 4
    (zc 2 (keyS 2 1 2 (by decide)) (entry 2 2 2) [])).state = rejectS 2 := by decide
example : ((matchScanTM 2 (keyS 2 1 2 (by decide))).run 7
    (zc 2 (keyS 2 1 2 (by decide)) (entry 2 1 3) [])).state = rejectS 2 := by decide

end MatchScanFull
end PvsNP
