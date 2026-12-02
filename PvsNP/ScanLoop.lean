import PvsNP.ScanMatchV3
import PvsNP.MatchScanOpen

/-!
# L7ar · 循环本体（m 轮逐项比对，`scanLoop`）

交接卡：`CARD_L7ar_循环本体.md`。

## 交付

1. `handoff_cfg_eq_open`：交接带面 = `zc (entry ++ rest) acc`（开世界版，`rest`/`acc` 原样带着）。
2. `round_hit_open` / `round_miss_q_open` / `round_miss_a_open`：**一轮**在开世界里的三条收口。
   这是归纳步 i → i+1 里「第 i 轮」那一半（命中 ⇒ accept；落空 ⇒ reject，带面 `rest`/`acc` 已知）。

## 缺口（诚实写清）

* 落空后要「从下一项首 `(i+1,0)` 起步」，缺两样东西，本文件都没有：
  1. **回卷腿**：`matchScan` 落空时读头停在项内（左侧是 `entry.tail` 的一段倒序），
     要回到项尾必须在机器里加一条把读头走回项末的腿——`loopTM` 的回标边只改状态、不回头；
  2. **中途不变式**：连跑 `m` 轮还需要「命中前不碰 `rejectS`」「落空前不碰 `acceptS`」的
     轨迹不变式（`matchScan_*` 只给终态），否则环状回标的桥接不成立。
* 所以 `scanLoop_round`（完整 i → i+1）与 `scanLoop_miss_all`（`m*(N+1+2k+3)` 步 reject）
  **未落地**；本文件交的是它们的「一轮」半边。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ScanLoop

open PvsNP.TapeV3 PvsNP.MatchScanTM PvsNP.MatchScanFull

abbrev Gam : Type := ScanMatchV3.Gam

/-! ## 1. 开世界的交接带面 -/

/-- 交接带面 = `zc (entry ++ rest) acc`：四项分别由假设给（`rest`/`acc` 原样带着）。 -/
theorem handoff_cfg_eq_open (k : ℕ) (qm am : ℕ)
    (hkey : qm * 2 ^ k + am < MatchScanTM.A k) (qt at0 : ℕ)
    (l : List Gam) (a0 : Gam) (r : List Gam) (rest acc : List Gam)
    (hleft : ((a0 :: r).take (ScanMatchV3.wN k)).reverse ++ l
      = (MatchScanTM.entry k qt at0).tail ++ rest)
    (hhead : ((a0 :: r).drop (ScanMatchV3.wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (ScanMatchV3.wN k)).tail = acc) :
    (⟨MatchScanTM.keyS k qm am hkey,
      ((a0 :: r).take (ScanMatchV3.wN k)).reverse ++ l,
      ((a0 :: r).drop (ScanMatchV3.wN k)).headD none,
      ((a0 :: r).drop (ScanMatchV3.wN k)).tail⟩ : Cfg (MatchScanTM.Q k) Gam)
      = MatchScanTM.zc k (MatchScanTM.keyS k qm am hkey)
          (MatchScanTM.entry k qt at0 ++ rest) acc := by
  rw [hleft, hhead, hright]
  simp [MatchScanTM.zc, MatchScanTM.headOpt, MatchScanTM.entry]

/-! ## 2. 一轮的开世界收口（三条） -/

/-- **命中那轮（开世界）**：`N+1+(2k+3)` 步收在 `acceptS`。 -/
theorem round_hit_open (k : ℕ) (q a : ℕ) (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (hkey : q * 2 ^ k + a < MatchScanTM.A k)
    (l : List Gam) (a0 : Gam) (r : List Gam) (rest acc : List Gam)
    (hlen : ScanMatchV3.wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (ScanMatchV3.wN k)).reverse ++ l
      = (MatchScanTM.entry k q a).tail ++ rest)
    (hhead : ((a0 :: r).drop (ScanMatchV3.wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (ScanMatchV3.wN k)).tail = acc) :
    ((ScanMatchV3.roundTM k q a hkey).run (ScanMatchV3.wN k + 1 + (2 * k + 3))
        (SeqTM.mapState Sum.inl
          (⟨ScanMatchV3.wSt k 0, l, a0, r⟩ : Cfg (Fin (ScanMatchV3.wN k + 2)) Gam))).state
      = Sum.inr (MatchScanTM.acceptS k) := by
  rw [ScanMatchV3.round_run k q a hkey l a0 r hlen hgood]
  show Sum.inr ((MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run (2 * k + 3)
      ⟨MatchScanTM.keyS k q a hkey,
        ((a0 :: r).take (ScanMatchV3.wN k)).reverse ++ l,
        ((a0 :: r).drop (ScanMatchV3.wN k)).headD none,
        ((a0 :: r).drop (ScanMatchV3.wN k)).tail⟩).state = Sum.inr (MatchScanTM.acceptS k)
  rw [handoff_cfg_eq_open k q a hkey q a l a0 r rest acc hleft hhead hright]
  exact congrArg Sum.inr (MatchScanOpen.matchScan_accept_open hq ha hkey rest acc)

/-- **第一块不符（开世界）**：`N+1+(k+2)` 步收在 `rejectS`。 -/
theorem round_miss_q_open (k : ℕ) (q q' a : ℕ) (hq : q < 2 ^ k) (hq' : q' < 2 ^ k)
    (ha : a < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : q' ≠ q)
    (l : List Gam) (a0 : Gam) (r : List Gam) (rest acc : List Gam)
    (hlen : ScanMatchV3.wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (ScanMatchV3.wN k)).reverse ++ l
      = (MatchScanTM.entry k q' a).tail ++ rest)
    (hhead : ((a0 :: r).drop (ScanMatchV3.wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (ScanMatchV3.wN k)).tail = acc) :
    ((ScanMatchV3.roundTM k q a hkey).run (ScanMatchV3.wN k + 1 + (k + 2))
        (SeqTM.mapState Sum.inl
          (⟨ScanMatchV3.wSt k 0, l, a0, r⟩ : Cfg (Fin (ScanMatchV3.wN k + 2)) Gam))).state
      = Sum.inr (MatchScanTM.rejectS k) := by
  rw [ScanMatchV3.round_run k q a hkey l a0 r hlen hgood]
  show Sum.inr ((MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run (k + 2)
      ⟨MatchScanTM.keyS k q a hkey,
        ((a0 :: r).take (ScanMatchV3.wN k)).reverse ++ l,
        ((a0 :: r).drop (ScanMatchV3.wN k)).headD none,
        ((a0 :: r).drop (ScanMatchV3.wN k)).tail⟩).state = Sum.inr (MatchScanTM.rejectS k)
  rw [handoff_cfg_eq_open k q a hkey q' a l a0 r rest acc hleft hhead hright]
  exact congrArg Sum.inr (MatchScanOpen.matchScan_reject_q_open hq hq' ha hkey hne rest acc)

/-- **第二块不符（开世界）**：`N+1+(2k+3)` 步收在 `rejectS`。 -/
theorem round_miss_a_open (k : ℕ) (q a a' : ℕ) (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (ha' : a' < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : a' ≠ a)
    (l : List Gam) (a0 : Gam) (r : List Gam) (rest acc : List Gam)
    (hlen : ScanMatchV3.wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (ScanMatchV3.wN k)).reverse ++ l
      = (MatchScanTM.entry k q a').tail ++ rest)
    (hhead : ((a0 :: r).drop (ScanMatchV3.wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (ScanMatchV3.wN k)).tail = acc) :
    ((ScanMatchV3.roundTM k q a hkey).run (ScanMatchV3.wN k + 1 + (2 * k + 3))
        (SeqTM.mapState Sum.inl
          (⟨ScanMatchV3.wSt k 0, l, a0, r⟩ : Cfg (Fin (ScanMatchV3.wN k + 2)) Gam))).state
      = Sum.inr (MatchScanTM.rejectS k) := by
  rw [ScanMatchV3.round_run k q a hkey l a0 r hlen hgood]
  show Sum.inr ((MatchScanTM.matchScanTM k (MatchScanTM.keyS k q a hkey)).run (2 * k + 3)
      ⟨MatchScanTM.keyS k q a hkey,
        ((a0 :: r).take (ScanMatchV3.wN k)).reverse ++ l,
        ((a0 :: r).drop (ScanMatchV3.wN k)).headD none,
        ((a0 :: r).drop (ScanMatchV3.wN k)).tail⟩).state = Sum.inr (MatchScanTM.rejectS k)
  rw [handoff_cfg_eq_open k q a hkey q a' l a0 r rest acc hleft hhead hright]
  exact congrArg Sum.inr (MatchScanOpen.matchScan_reject_a_open hq ha ha' hkey hne rest acc)

end ScanLoop
end PvsNP

/-! ## 3. 公理体检 -/

#print axioms PvsNP.ScanLoop.handoff_cfg_eq_open
#print axioms PvsNP.ScanLoop.round_hit_open
#print axioms PvsNP.ScanLoop.round_miss_q_open
#print axioms PvsNP.ScanLoop.round_miss_a_open
