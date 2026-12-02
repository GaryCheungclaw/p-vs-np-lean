import PvsNP.ScanMatchV3
import PvsNP.MatchScanOpen
import PvsNP.MatchScanFull
import PvsNP.HornerLemmas

/-!
# L7as · 循环两腿（回卷腿 + 命中前不碰 reject）

交接卡：`CARD_L7as_回卷腿.md`。缺口（`340a6ed`）：`scanLoop_round` / `scanLoop_miss_all` 缺两样：

1. **回卷腿**：`matchScan` 落空后读头停在项内，回标边只改状态不回头；
   本文件新增最小机 `rewindTM`（一路左走到 `sep`，走到后停），
   `rewindToSep_run`：`p.length + 2` 步、落点 `sep`、带面 `p.reverse ++ (a :: r)`。
2. **中途不变式**：`matchScan` 在 `k+1` 步内（第一块内）不进 `rejectS`
   → `matchScan_not_reject_before`；整条命中路径 `2k+2` 步内不进 `rejectS`
   → `matchScan_not_reject_before_full`（前提 `q' = q`，即第一块比对成功）。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ScanLoopLegs

open PvsNP.TapeV3 PvsNP.MatchScanTM PvsNP.MatchScanFull
open PvsNP.ReadBlockTM (valList)

/-! ## 1. 回卷腿：左走到 `sep` 的最小机 -/

abbrev Γ : Type := Option V3Sym

/-- 两态：`0` = 走，`1` = 停（accept = reject，停住即取）。 -/
abbrev RSt : Type := Fin 2

def goS : RSt := ⟨0, by omega⟩
def stopS : RSt := ⟨1, by omega⟩

theorem goS_ne_stopS : goS ≠ stopS := by
  intro h
  have hv := congrArg Fin.val h
  simp [goS, stopS] at hv

def rwδ (q : RSt) (a : Γ) : RSt × Γ × Dir :=
  if (q : ℕ) = 0 then
    (if a = some V3Sym.sep then (stopS, a, Dir.stay) else (goS, a, Dir.left))
  else (stopS, a, Dir.stay)

/-- **回卷机**：状态 `0` 一路左走，踩到 `sep` 就停在它上面。 -/
def rewindTM : TM RSt Γ where
  start := goS
  accept := stopS
  reject := stopS
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := rwδ

theorem not_halted_goS (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (rewindTM).halted ⟨goS, l, a, r⟩ := by
  rintro (h | h)
  · exact goS_ne_stopS h
  · exact goS_ne_stopS h

/-- 走一步（头不是 `sep`）：左移一格。 -/
theorem step_move_left {a : Γ} (ha : a ≠ some V3Sym.sep) (l r : List Γ) :
    (rewindTM).step ⟨goS, l, a, r⟩ = ⟨goS, l.tail, l.headD none, a :: r⟩ := by
  have hδ : (rewindTM).δ goS a = (goS, a, Dir.left) := by
    simp [rewindTM, rwδ, goS, stopS, ha]
  rw [TM.step, ite_eq_right (not_halted_goS l a r), hδ]
  cases l <;> simp [TM.move, rewindTM]

/-- 踩到 `sep`：停在原地（halting 态）。 -/
theorem step_on_sep (l r : List Γ) :
    (rewindTM).step ⟨goS, l, some V3Sym.sep, r⟩
      = ⟨stopS, l, some V3Sym.sep, r⟩ := by
  have hδ : (rewindTM).δ goS (some V3Sym.sep) = (stopS, some V3Sym.sep, Dir.stay) := by
    simp [rewindTM, rwδ, goS, stopS]
  rw [TM.step, ite_eq_right (not_halted_goS l _ r), hδ]
  rfl

/-- **回卷腿**：从「头在 `a`、往深处依次是 `p` 再接 `sep`」出发，`p.length + 2` 步后
停在该 `sep` 上；带面不变（只是左移了 `p` 与 `a` 进右盘，顺序 `p.reverse ++ a :: r`）。 -/
theorem rewindToSep_run (p : List Γ) (rest : List Γ) (a : Γ) (r : List Γ)
    (ha : a ≠ some V3Sym.sep) (hp : ∀ x ∈ p, x ≠ some V3Sym.sep) :
    (rewindTM).run (p.length + 2) ⟨goS, p ++ (some V3Sym.sep :: rest), a, r⟩
      = ⟨stopS, rest, some V3Sym.sep, p.reverse ++ (a :: r)⟩ := by
  induction p generalizing a r with
  | nil =>
      show (rewindTM).run (1 + 1) ⟨goS, some V3Sym.sep :: rest, a, r⟩
        = ⟨stopS, rest, some V3Sym.sep, a :: r⟩
      rw [TM.run_add]
      have h1 : (rewindTM).step ⟨goS, some V3Sym.sep :: rest, a, r⟩
          = ⟨goS, rest, some V3Sym.sep, a :: r⟩ := by
        simpa using step_move_left (a := a) ha (some V3Sym.sep :: rest) r
      have h2 : (rewindTM).step ⟨goS, rest, some V3Sym.sep, a :: r⟩
          = ⟨stopS, rest, some V3Sym.sep, a :: r⟩ := step_on_sep rest (a :: r)
      rw [show (rewindTM).run 1 ⟨goS, some V3Sym.sep :: rest, a, r⟩
            = (rewindTM).step ⟨goS, some V3Sym.sep :: rest, a, r⟩ from rfl, h1,
          show (rewindTM).run 1 ⟨goS, rest, some V3Sym.sep, a :: r⟩
            = (rewindTM).step ⟨goS, rest, some V3Sym.sep, a :: r⟩ from rfl, h2]
  | cons b p ih =>
      have hb : b ≠ some V3Sym.sep := hp b (by simp)
      have hp' : ∀ x ∈ p, x ≠ some V3Sym.sep := fun x hx => hp x (by simp [hx])
      have hlen : (b :: p).length + 2 = 1 + (p.length + 2) := by simp; omega
      show (rewindTM).run ((b :: p).length + 2)
          ⟨goS, b :: (p ++ (some V3Sym.sep :: rest)), a, r⟩
        = ⟨stopS, rest, some V3Sym.sep, (b :: p).reverse ++ (a :: r)⟩
      rw [hlen, TM.run_add]
      have hstep : (rewindTM).step ⟨goS, b :: (p ++ (some V3Sym.sep :: rest)), a, r⟩
          = ⟨goS, p ++ (some V3Sym.sep :: rest), b, a :: r⟩ := by
        simpa using step_move_left (a := a) ha (b :: (p ++ (some V3Sym.sep :: rest))) r
      rw [show (rewindTM).run 1 ⟨goS, b :: (p ++ (some V3Sym.sep :: rest)), a, r⟩
            = (rewindTM).step ⟨goS, b :: (p ++ (some V3Sym.sep :: rest)), a, r⟩ from rfl, hstep,
        ih b (a :: r) hb hp']
      simp [List.reverse_cons, List.append_assoc]

/-! ## 2. 命中前不碰 `rejectS` -/

/-- 位符号与 `sep` 不同。 -/
theorem bitSym_ne_sep (x : ℕ) : MatchScanTM.bitSym x ≠ some V3Sym.sep := by
  simp [MatchScanTM.bitSym]

/-- `bits` 每位 ≤ 1。 -/
theorem bits_le_one (k v : ℕ) : ∀ b ∈ bits k v, b ≤ 1 := by
  intro b hb
  simp only [bits, List.mem_map, List.mem_range] at hb
  obtain ⟨i, _, rfl⟩ := hb
  have := Nat.mod_lt (v / 2 ^ i) (by norm_num : 0 < 2)
  omega

/-- `scanS` 不是 `rejectS`。 -/
theorem scanS_ne_reject (k key m : ℕ) (hk : key < A k) (hm : m < 2 ^ (k + 1)) :
    scanS k key m ≠ rejectS k := by
  intro h
  have hv := congrArg Fin.val h
  have hge := scanS_key_lt hk hm
  simp only [rejectS_val] at hv
  omega

/-- `keyS` 不是 `rejectS`。 -/
theorem keyS_ne_reject (k q a : ℕ) (hkey : q * 2 ^ k + a < A k) :
    keyS k q a hkey ≠ rejectS k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [keyS, rejectS_val] at hv
  omega

/-- 读一块的前 `u` 位（`acc = 0` 起步）：状态仍是 `scanS`。 -/
theorem block_prefix_zero (k : ℕ) (n0 : Q k) (key ph : ℕ) (hk : key < A k)
    (hph : ph * 2 ^ k + 0 < 2 ^ (k + 1))
    (bse : List ℕ) (hb : ∀ x ∈ bse, x ≤ 1) (hklen : bse.length ≤ k)
    (rest r : List Γ) (u : ℕ) (hu : u ≤ bse.length) :
    ((matchScanTM k n0).run u
        (zc k (scanS k key (ph * 2 ^ k + 0)) (bse.map MatchScanTM.bitSym ++ rest) r)).state
      = scanS k key (ph * 2 ^ k + valList (bse.take u)) := by
  have hsplit : bse.map MatchScanTM.bitSym ++ rest
      = (bse.take u).map MatchScanTM.bitSym ++ ((bse.drop u).map MatchScanTM.bitSym ++ rest) := by
    conv_lhs => rw [← List.take_append_drop u bse, List.map_append]
    rw [List.append_assoc]
  have hbnd : 0 * 2 ^ (bse.take u).length + valList (bse.take u) < 2 ^ k := by
    have h1 : valList (bse.take u) < 2 ^ u :=
      PvsNP.HornerLemmas.valList_take_lt bse (fun x hx => hb x hx) u
    have h2 : u ≤ k := Nat.le_trans hu hklen
    have h3 : 2 ^ u ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h2
    simp only [Nat.zero_mul, Nat.zero_add]
    omega
  have hrun := scanBits k n0 key ph 0 hk hph (Nat.two_pow_pos k) (bse.take u)
    (fun x hx => hb x (List.mem_of_mem_take hx)) hbnd
    ((bse.drop u).map MatchScanTM.bitSym ++ rest) r
  rw [show (bse.take u).length = u from by rw [List.length_take]; omega] at hrun
  rw [hsplit]
  rw [show ((matchScanTM k n0).run u
        (zc k (scanS k key (ph * 2 ^ k + 0))
          ((bse.take u).map MatchScanTM.bitSym ++ ((bse.drop u).map MatchScanTM.bitSym ++ rest)) r)).state
      = (zc k (scanS k key (ph * 2 ^ k + (0 * 2 ^ u + valList (bse.take u))))
          ((bse.drop u).map MatchScanTM.bitSym ++ rest) ((bse.take u).reverse.map MatchScanTM.bitSym ++ r)).state
      from congrArg Cfg.state hrun]
  simp only [zc_state, Nat.zero_mul, Nat.zero_add]

/-- **第一块内不进 reject**：入口起 `k+1` 步内状态都不是 `rejectS`。 -/
theorem matchScan_not_reject_before (k q a q' a' : ℕ) (_hq : q < 2 ^ k) (_ha : a < 2 ^ k)
    (_hq' : q' < 2 ^ k) (_ha' : a' < 2 ^ k) (hkey : q * 2 ^ k + a < A k) :
    ∀ t, t ≤ k + 1 →
      ((matchScanTM k (keyS k q a hkey)).run t
        (zc k (keyS k q a hkey) (entry k q' a') [])).state ≠ rejectS k := by
  intro t ht
  cases t with
  | zero =>
      simp only [TM.run]
      exact keyS_ne_reject k q a hkey
  | succ u =>
      have hu : u ≤ (bits k q').reverse.length := by
        rw [List.length_reverse, bits_length]
        omega
      have hph : 0 * 2 ^ k + 0 < 2 ^ (k + 1) := by simp
      have hrev : ∀ x ∈ (bits k q').reverse, x ≤ 1 :=
        fun x hx => bits_le_one k q' x (List.mem_reverse.mp hx)
      rw [show u + 1 = 1 + u from by ring, TM.run_add,
        matchScan_step_entry k q q' a a' hkey]
      rw [show MatchScanTM.bitsHi k q' = (bits k q').reverse.map MatchScanTM.bitSym from rfl,
        show (0 : ℕ) = 0 * 2 ^ k + 0 from by simp,
        block_prefix_zero k (keyS k q a hkey) (q * 2 ^ k + a) 0 hkey hph
        ((bits k q').reverse) hrev
        (by rw [List.length_reverse, bits_length])
        (some V3Sym.sep :: (MatchScanTM.bitsHi k a' ++ [some V3Sym.sep])) [some V3Sym.sep] u hu]
      refine scanS_ne_reject k _ _ hkey ?_
      have h1 : valList ((bits k q').reverse.take u) < 2 ^ u :=
        PvsNP.HornerLemmas.valList_take_lt _ hrev u
      have h2 : u ≤ k := by
        rw [List.length_reverse, bits_length] at hu; exact hu
      have h3 : 2 ^ u ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h2
      have h4 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [Nat.zero_mul, Nat.zero_add]
      omega

/-- **命中路径全程不进 reject**：`q` 块比中时，入口起 `2k+2` 步内状态都不是 `rejectS`
（第 `2k+3` 步才可能 accept / reject）。 -/
theorem matchScan_not_reject_before_full (k q a a' : ℕ) (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (ha' : a' < 2 ^ k) (hkey : q * 2 ^ k + a < A k) :
    ∀ t, t ≤ 2 * k + 2 →
      ((matchScanTM k (keyS k q a hkey)).run t
        (zc k (keyS k q a hkey) (entry k q a') [])).state ≠ rejectS k := by
  intro t ht
  have hA := matchScan_step_entry k q q a a' hkey
  have hB : (matchScanTM k (keyS k q a hkey)).run k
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
  have hC : (matchScanTM k (keyS k q a hkey)).run 1
      (zc k (scanS k (q * 2 ^ k + a) q)
        (some V3Sym.sep :: (bitsHi k a' ++ [some V3Sym.sep]))
        ((bits k q).map bitSym ++ [some V3Sym.sep]))
      = zc k (scanS k (q * 2 ^ k + a) (2 ^ k)) (bitsHi k a' ++ [some V3Sym.sep])
          (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])) := by
    rw [run_one]
    simpa using step_sep0_hit hkey hq (key_div k q a ha)
      (bitsHi k a' ++ [some V3Sym.sep]) ((bits k q).map bitSym ++ [some V3Sym.sep])
  by_cases hle : t ≤ k + 1
  · exact matchScan_not_reject_before k q a q a' hq ha hq ha' hkey t hle
  · have hge : k + 2 ≤ t := by omega
    obtain ⟨j, rfl⟩ : ∃ j, t = k + 2 + j := ⟨t - (k + 2), by omega⟩
    have hj : j ≤ k := by omega
    have hK2 : (matchScanTM k (keyS k q a hkey)).run (k + 2)
        (zc k (keyS k q a hkey) (entry k q a') [])
        = zc k (scanS k (q * 2 ^ k + a) (2 ^ k)) (bitsHi k a' ++ [some V3Sym.sep])
            (some V3Sym.sep :: ((bits k q).map bitSym ++ [some V3Sym.sep])) := by
      rw [show k + 2 = 1 + (k + 1) from by ring, TM.run_add, hA,
        TM.run_add (m := k) (n := 1), hB, hC]
    rw [show k + 2 + j = (k + 2) + j from rfl, TM.run_add (m := k + 2) (n := j), hK2]
    have hph2 : 1 * 2 ^ k + 0 < 2 ^ (k + 1) := by
      simp only [Nat.one_mul, Nat.add_zero]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hrev2 : ∀ x ∈ (bits k a').reverse, x ≤ 1 :=
      fun x hx => bits_le_one k a' x (List.mem_reverse.mp hx)
    have hlen2 : (bits k a').reverse.length ≤ k := by rw [List.length_reverse, bits_length]
    have hlen3 : j ≤ (bits k a').reverse.length := by
      rw [List.length_reverse, bits_length]; exact hj
    rw [show MatchScanTM.bitsHi k a' = (bits k a').reverse.map MatchScanTM.bitSym from rfl,
      show scanS k (q * 2 ^ k + a) (2 ^ k) = scanS k (q * 2 ^ k + a) (1 * 2 ^ k + 0) from by simp,
      block_prefix_zero k (keyS k q a hkey) (q * 2 ^ k + a) 1 hkey hph2
        ((bits k a').reverse) hrev2 hlen2
        [some V3Sym.sep] (some V3Sym.sep :: ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep]))
        j hlen3]
    refine scanS_ne_reject k _ _ hkey ?_
    have h1 : valList ((bits k a').reverse.take j) < 2 ^ j :=
      PvsNP.HornerLemmas.valList_take_lt _ hrev2 j
    have h2 : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hj
    have h3 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [Nat.one_mul]
    omega

end ScanLoopLegs
end PvsNP

/-! ## 3. 公理体检 -/

#print axioms PvsNP.ScanLoopLegs.rewindToSep_run
#print axioms PvsNP.ScanLoopLegs.matchScan_not_reject_before
#print axioms PvsNP.ScanLoopLegs.matchScan_not_reject_before_full
