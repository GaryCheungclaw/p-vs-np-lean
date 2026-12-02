import PvsNP.RoundFullBridge

/-!
# L7bb · 落空归一机（首步看头，决定往哪边回卷）

交接卡：`CARD_L7bb_落空归一.md`。上一线（`7b5f682`）的结论：

* 第一块不符（`q' ≠ q`）：落空后 `sep` 在**左**，`rewindTM` 走 `k+1` 步能回项首；
* 第二块不符（`a' ≠ a`）：落空后读头落在**空白**上、`sep` 在**右**，`rewindTM` 卡死，
  镜像机 `rewindRTM` 走 `2` 步；
* 两种落空的**状态是同一个 `rejectS k`**，组合机分不清 ⇒ 需要一台首步看头的归一机。

## 本文件：`rewindNormTM`（3 态）

状态 `0` = 望/左走，`1` = 右走，`2` = 停（`accept = reject = 停`）。

`δ 0 a`：`a = sep` ⇒ 停；`a = blank` ⇒ 转 `1` 右移一格；否则（位符号）⇒ 留在 `0` 左移一格。
`δ 1 a`：`a = sep` ⇒ 停；否则右移一格。

两条出口**状态逐字相同**（都是 `haltS`），且平带（`flat`）**一字不改**，只把读头落到 `sep` 上
—— 这正是组合机需要的统一出口。

判据：零 `sorry` / `admit` / 新 axiom；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace RewindNormalize

open PvsNP.TapeV3 PvsNP.MatchScanTM PvsNP.ScanLoopLegs
open PvsNP.RoundFullBridge (bitsHi_ne_sep)

abbrev Γ : Type := Option V3Sym

/-! ## 1. 机器定义 -/

/-- 三态：`0` 望/左走，`1` 右走，`2` 停（accept = reject，停住即取）。 -/
abbrev NSt : Type := Fin 3

def lookS : NSt := ⟨0, by omega⟩
def rightS : NSt := ⟨1, by omega⟩
def haltS : NSt := ⟨2, by omega⟩

/-- 首步看头：`sep` 停；空白往右；其余（位符号）往左。 -/
def nδ (q : NSt) (a : Γ) : NSt × Γ × Dir :=
  if (q : ℕ) = 0 then
    (if a = some V3Sym.sep then (haltS, a, Dir.stay)
     else if a = none then (rightS, a, Dir.right)
     else (lookS, a, Dir.left))
  else if (q : ℕ) = 1 then
    (if a = some V3Sym.sep then (haltS, a, Dir.stay) else (rightS, a, Dir.right))
  else (haltS, a, Dir.stay)

/-- **落空归一机**：首步看头符号，决定往左还是往右找 `sep`。 -/
def rewindNormTM : TM NSt Γ where
  start := lookS
  accept := haltS
  reject := haltS
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := nδ

/-- 展平带面（左带反序存放）。 -/
def flat (c : Cfg NSt Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-! ## 2. 停机判定与单步 -/

theorem halted_iff (c : Cfg NSt Γ) : (rewindNormTM).halted c ↔ c.state = haltS := by
  simp [TM.halted, rewindNormTM]

theorem lookS_ne_haltS : lookS ≠ haltS := by decide
theorem rightS_ne_haltS : rightS ≠ haltS := by decide

theorem not_halted_of_ne {q : NSt} (hq : q ≠ haltS) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (rewindNormTM).halted ⟨q, l, a, r⟩ := by
  intro h
  exact hq ((halted_iff _).mp h)

/-- 踩到 `sep`：停住（任何状态都停，只有 `0`/`1` 会到达）。 -/
theorem step_look_on_sep (l r : List Γ) :
    (rewindNormTM).step ⟨lookS, l, some V3Sym.sep, r⟩
      = ⟨haltS, l, some V3Sym.sep, r⟩ := by
  have hδ : (rewindNormTM).δ lookS (some V3Sym.sep) = (haltS, some V3Sym.sep, Dir.stay) := by
    simp [rewindNormTM, nδ, lookS, haltS]
  rw [TM.step, ite_eq_right (not_halted_of_ne lookS_ne_haltS l _ r), hδ]
  rfl

/-- 空白上：转右走，右移一格（首步看头的「往右」分支）。 -/
theorem step_look_on_none (l r : List Γ) :
    (rewindNormTM).step ⟨lookS, l, none, r⟩
      = ⟨rightS, none :: l, r.headD none, r.tail⟩ := by
  have hδ : (rewindNormTM).δ lookS none = (rightS, none, Dir.right) := by
    simp [rewindNormTM, nδ, lookS, rightS, haltS]
  rw [TM.step, ite_eq_right (not_halted_of_ne lookS_ne_haltS l _ r), hδ]
  cases r <;> simp [TM.move, rewindNormTM]

/-- 位符号上：留在 `0` 一路左走，左移一格。 -/
theorem step_look_left {a : Γ} (ha : a ≠ some V3Sym.sep) (ha' : a ≠ none) (l r : List Γ) :
    (rewindNormTM).step ⟨lookS, l, a, r⟩
      = ⟨lookS, l.tail, MatchScanTM.headOpt l, a :: r⟩ := by
  have hδ : (rewindNormTM).δ lookS a = (lookS, a, Dir.left) := by
    simp [rewindNormTM, nδ, lookS, haltS, ha, ha']
  rw [TM.step, ite_eq_right (not_halted_of_ne lookS_ne_haltS l a r), hδ]
  cases l <;> simp [TM.move, rewindNormTM, MatchScanTM.headOpt]

/-- 右走态：踩到 `sep` 停。 -/
theorem step_right_on_sep (l r : List Γ) :
    (rewindNormTM).step ⟨rightS, l, some V3Sym.sep, r⟩
      = ⟨haltS, l, some V3Sym.sep, r⟩ := by
  have hδ : (rewindNormTM).δ rightS (some V3Sym.sep) = (haltS, some V3Sym.sep, Dir.stay) := by
    simp [rewindNormTM, nδ, lookS, rightS, haltS]
  rw [TM.step, ite_eq_right (not_halted_of_ne rightS_ne_haltS l _ r), hδ]
  rfl

/-- 右走态：非 `sep` 右移一格。 -/
theorem step_right_move {a : Γ} (ha : a ≠ some V3Sym.sep) (l r : List Γ) :
    (rewindNormTM).step ⟨rightS, l, a, r⟩
      = ⟨rightS, a :: l, r.headD none, r.tail⟩ := by
  have hδ : (rewindNormTM).δ rightS a = (rightS, a, Dir.right) := by
    simp [rewindNormTM, nδ, lookS, rightS, haltS, ha]
  rw [TM.step, ite_eq_right (not_halted_of_ne rightS_ne_haltS l a r), hδ]
  cases r <;> simp [TM.move, rewindNormTM]

/-! ## 3. 左路：`sep` 在左，`p.length + 2` 步 -/

/-- **左路回卷**：头在位符号 `a` 上，往左依次是 `p`（全是位符号）再接 `sep`；
`p.length + 2` 步后停在 `sep` 上，出口状态 `haltS`。 -/
theorem rewindNorm_left_run (p rest : List Γ) (a : Γ) (r : List Γ)
    (ha : a ≠ some V3Sym.sep) (ha' : a ≠ none)
    (hp : ∀ x ∈ p, x ≠ some V3Sym.sep ∧ x ≠ none) :
    (rewindNormTM).run (p.length + 2)
        ⟨lookS, p ++ (some V3Sym.sep :: rest), a, r⟩
      = ⟨haltS, rest, some V3Sym.sep, p.reverse ++ (a :: r)⟩ := by
  induction p generalizing a r with
  | nil =>
      show (rewindNormTM).run (1 + 1) ⟨lookS, some V3Sym.sep :: rest, a, r⟩
        = ⟨haltS, rest, some V3Sym.sep, a :: r⟩
      rw [TM.run_add]
      have h1 : (rewindNormTM).step ⟨lookS, some V3Sym.sep :: rest, a, r⟩
          = ⟨lookS, rest, some V3Sym.sep, a :: r⟩ := by
        simpa [MatchScanTM.headOpt] using
          step_look_left (a := a) ha ha' (some V3Sym.sep :: rest) r
      have h2 : (rewindNormTM).step ⟨lookS, rest, some V3Sym.sep, a :: r⟩
          = ⟨haltS, rest, some V3Sym.sep, a :: r⟩ := step_look_on_sep rest (a :: r)
      rw [show (rewindNormTM).run 1 ⟨lookS, some V3Sym.sep :: rest, a, r⟩
            = (rewindNormTM).step ⟨lookS, some V3Sym.sep :: rest, a, r⟩ from rfl, h1,
          show (rewindNormTM).run 1 ⟨lookS, rest, some V3Sym.sep, a :: r⟩
            = (rewindNormTM).step ⟨lookS, rest, some V3Sym.sep, a :: r⟩ from rfl, h2]
  | cons b p ih =>
      have hb : b ≠ some V3Sym.sep := (hp b (by simp)).1
      have hb' : b ≠ none := (hp b (by simp)).2
      have hp' : ∀ x ∈ p, x ≠ some V3Sym.sep ∧ x ≠ none :=
        fun x hx => hp x (by simp [hx])
      have hlen : (b :: p).length + 2 = 1 + (p.length + 2) := by simp; omega
      show (rewindNormTM).run ((b :: p).length + 2)
          ⟨lookS, b :: (p ++ (some V3Sym.sep :: rest)), a, r⟩
        = ⟨haltS, rest, some V3Sym.sep, (b :: p).reverse ++ (a :: r)⟩
      rw [hlen, TM.run_add]
      have hstep : (rewindNormTM).step ⟨lookS, b :: (p ++ (some V3Sym.sep :: rest)), a, r⟩
          = ⟨lookS, p ++ (some V3Sym.sep :: rest), b, a :: r⟩ := by
        simpa [MatchScanTM.headOpt] using
          step_look_left (a := a) ha ha' (b :: (p ++ (some V3Sym.sep :: rest))) r
      rw [show (rewindNormTM).run 1 ⟨lookS, b :: (p ++ (some V3Sym.sep :: rest)), a, r⟩
            = (rewindNormTM).step ⟨lookS, b :: (p ++ (some V3Sym.sep :: rest)), a, r⟩ from rfl, hstep,
        ih b (a :: r) hb hb' hp']
      simp [List.reverse_cons, List.append_assoc]

/-! ## 4. 右路：`sep` 在右，`2` 步 -/

/-- **右路回卷**：头在空白上、右侧第一格是 `sep`；`2` 步后停在 `sep` 上，出口状态 `haltS`。 -/
theorem rewindNorm_right_run (l rest : List Γ) :
    (rewindNormTM).run 2 ⟨lookS, l, none, some V3Sym.sep :: rest⟩
      = ⟨haltS, none :: l, some V3Sym.sep, rest⟩ := by
  show (rewindNormTM).run (1 + 1) ⟨lookS, l, none, some V3Sym.sep :: rest⟩ = _
  rw [TM.run_add,
    show (rewindNormTM).run 1 ⟨lookS, l, none, some V3Sym.sep :: rest⟩
      = (rewindNormTM).step ⟨lookS, l, none, some V3Sym.sep :: rest⟩ from rfl]
  have h1 : (rewindNormTM).step ⟨lookS, l, none, some V3Sym.sep :: rest⟩
      = ⟨rightS, none :: l, some V3Sym.sep, rest⟩ := by
    simpa using step_look_on_none l (some V3Sym.sep :: rest)
  rw [h1,
    show (rewindNormTM).run 1 ⟨rightS, none :: l, some V3Sym.sep, rest⟩
      = (rewindNormTM).step ⟨rightS, none :: l, some V3Sym.sep, rest⟩ from rfl,
    step_right_on_sep]

/-! ## 5. 统一出口（组合机所需） -/

/-- **归一机统一出口**：两路落空都走到**同一个状态** `haltS`，
且平带（`flat`）两边都**一字不改**（只把读头挪到 `sep` 上）。 -/
theorem rewindNorm_unified (p rest la ra : List Γ) (a : Γ) (r : List Γ)
    (ha : a ≠ some V3Sym.sep) (ha' : a ≠ none)
    (hp : ∀ x ∈ p, x ≠ some V3Sym.sep ∧ x ≠ none) :
    (rewindNormTM).run (p.length + 2)
        ⟨lookS, p ++ (some V3Sym.sep :: rest), a, r⟩
      = ⟨haltS, rest, some V3Sym.sep, p.reverse ++ (a :: r)⟩
    ∧ (rewindNormTM).run 2 ⟨lookS, la, none, some V3Sym.sep :: ra⟩
      = ⟨haltS, none :: la, some V3Sym.sep, ra⟩
    ∧ flat (⟨haltS, rest, some V3Sym.sep, p.reverse ++ (a :: r)⟩ : Cfg NSt Γ)
      = flat (⟨lookS, p ++ (some V3Sym.sep :: rest), a, r⟩ : Cfg NSt Γ)
    ∧ flat (⟨haltS, none :: la, some V3Sym.sep, ra⟩ : Cfg NSt Γ)
      = flat (⟨lookS, la, none, some V3Sym.sep :: ra⟩ : Cfg NSt Γ) := by
  refine ⟨rewindNorm_left_run p rest a r ha ha' hp, rewindNorm_right_run la ra, ?_, ?_⟩
  · simp [flat, List.reverse_append, List.append_assoc]
  · simp [flat]

/-! ## 6. 接上 `bitsHi`：`k+1` 步、`2` 步（落空形状的实例） -/

theorem bitsHi_ne_none (k v : ℕ) :
    ∀ x ∈ MatchScanTM.bitsHi k v, x ≠ none := by
  intro x hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  simp [MatchScanTM.bitSym]

theorem bitsHi_tail_ok (k v : ℕ) :
    ∀ x ∈ (MatchScanTM.bitsHi k v).tail, x ≠ some V3Sym.sep ∧ x ≠ none := by
  intro x hx
  have hx' : x ∈ MatchScanTM.bitsHi k v := List.mem_of_mem_tail hx
  exact ⟨bitsHi_ne_sep k v x hx', bitsHi_ne_none k v x hx'⟩

theorem headOpt_bitsHi_ne_none {k v : ℕ} (hk : 1 ≤ k) :
    MatchScanTM.headOpt (MatchScanTM.bitsHi k v) ≠ none := by
  have hlen : (MatchScanTM.bitsHi k v).length = k := by
    simp [MatchScanTM.bitsHi, bits_length]
  cases hb : MatchScanTM.bitsHi k v with
  | nil => simp [hb] at hlen; omega
  | cons x xs =>
      have hx : x ∈ MatchScanTM.bitsHi k v := by rw [hb]; simp
      have h := bitsHi_ne_none k v x hx
      simpa [MatchScanTM.headOpt] using h

theorem headOpt_bitsHi_ne_sep' (k v : ℕ) :
    MatchScanTM.headOpt (MatchScanTM.bitsHi k v) ≠ some V3Sym.sep :=
  PvsNP.RoundFullBridge.headOpt_bitsHi_ne_sep k v

/-- 左路实例（`q` 块不符的落空形状）：`k + 1` 步回到项首 `sep`（`k ≥ 1`）。 -/
theorem rewindNorm_left (k q' a : ℕ) (l : List Γ) (hk : 1 ≤ k) :
    (rewindNormTM).run (k + 1)
        ⟨lookS, (MatchScanTM.bitsHi k a).tail ++ (some V3Sym.sep :: l),
          MatchScanTM.headOpt (MatchScanTM.bitsHi k a),
          some V3Sym.sep :: ((bits k q').map MatchScanTM.bitSym ++ [some V3Sym.sep])⟩
      = ⟨haltS, l, some V3Sym.sep,
          (MatchScanTM.bitsHi k a).tail.reverse
            ++ (MatchScanTM.headOpt (MatchScanTM.bitsHi k a)
                :: (some V3Sym.sep
                    :: ((bits k q').map MatchScanTM.bitSym ++ [some V3Sym.sep])))⟩ := by
  have hlen : (MatchScanTM.bitsHi k a).length = k := by
    simp [MatchScanTM.bitsHi, bits_length]
  have hsteps : k + 1 = (MatchScanTM.bitsHi k a).tail.length + 2 := by
    cases hb : MatchScanTM.bitsHi k a with
    | nil => simp [hb] at hlen; omega
    | cons x xs => simp [hb] at hlen ⊢; omega
  rw [hsteps]
  exact rewindNorm_left_run (MatchScanTM.bitsHi k a).tail l
    (MatchScanTM.headOpt (MatchScanTM.bitsHi k a)) _
    (headOpt_bitsHi_ne_sep' k a) (headOpt_bitsHi_ne_none hk) (bitsHi_tail_ok k a)

end RewindNormalize
end PvsNP

/-! ## 7. 公理体检 -/

#print axioms PvsNP.RewindNormalize.rewindNorm_left_run
#print axioms PvsNP.RewindNormalize.rewindNorm_right_run
#print axioms PvsNP.RewindNormalize.rewindNorm_unified
#print axioms PvsNP.RewindNormalize.rewindNorm_left
