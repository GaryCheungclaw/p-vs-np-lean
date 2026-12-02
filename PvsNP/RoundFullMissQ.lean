import PvsNP.RewindNormalize

/-!
# L7bf · 拼一轮完整（跳项 + 比对 + 归一 + 落点）

交接卡：`CARD_L7bf_拼一轮.md`。（注：`PvsNP/RoundFull.lean` 已被 P22 一整圈占用，本文件独立命名，不改旧件。）

本轮只做 **`roundFull_miss_q`**（第一块不符）：

* 第一段：`roundTM` 走 `wN k + 1 + (k + 2)` 步，落空配置（`RoundFullBridge.matchScan_reject_q_cfg`）
  是 `⟨rejectS k, (bitsHi k a).tail ++ [sep], headOpt (bitsHi k a), sep :: 尾⟩`；
* 第二段：把这条配置的**状态换成 `lookS`**（带面一字不动）喂给归一机；
  `RewindNormalize.rewindNorm_left` 走 `k + 1` 步，出口 `haltS`、头在**项首 `sep`**、
  左带清空、整项在右 —— 正是「下一项起点」。

**归一机出口够不够？够。** 左路出口已经是「头在项首 `sep`、flat 不变」，
不需要再接 `rewindToSepTM`；`RewindNormalize.rewindNorm_unified` 的 flat 等式就是这一步的凭据。

判据：零 `sorry` / `admit` / 新 axiom；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace RoundFull

open PvsNP.TapeV3 PvsNP.MatchScanTM PvsNP.ScanMatchV3 PvsNP.SeqTM
open PvsNP.RewindNormalize

/-- 把 `roundTM` 的出口配置**去掉状态、换成归一机首态**（带面一字不动）。
这就是 `roundTM → rewindNormTM` 的接口。 -/
def enterNorm {Q : Type} (c : Cfg Q (Option V3Sym)) : Cfg NSt RewindNormalize.Γ :=
  ⟨lookS, c.left, c.head, c.right⟩

theorem bitsHi_ne_nil {k : ℕ} (hk : 1 ≤ k) (v : ℕ) : MatchScanTM.bitsHi k v ≠ [] := by
  intro h
  have hlen : (MatchScanTM.bitsHi k v).length = k := by
    simp [MatchScanTM.bitsHi, bits_length]
  rw [h] at hlen
  simp at hlen
  omega

/-! ## 主定理：第一块不符的一轮 → 下一项起点 -/

/-- **`roundFull_miss_q`**：`roundTM`（`wN k + 1 + (k + 2)` 步）落空后，
归一机再走 `k + 1` 步，停在**下一项起点** `sep` 上。

总步数 = `(wN k + 1 + (k + 2)) + (k + 1)`，两段相加。 -/
theorem roundFull_miss_q (k : ℕ) (q q' a : ℕ) (hq : q < 2 ^ k) (hq' : q' < 2 ^ k)
    (ha : a < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : q' ≠ q)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hlen : wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (wN k)).reverse ++ l = (MatchScanTM.entry k q' a).tail)
    (hhead : ((a0 :: r).drop (wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (wN k)).tail = []) (hk : 1 ≤ k) :
    (rewindNormTM).run (k + 1)
        (enterNorm ((roundTM k q a hkey).run (wN k + 1 + (k + 2))
          (SeqTM.mapState Sum.inl (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam))))
      = ⟨haltS, [], some V3Sym.sep,
          (MatchScanTM.bitsHi k a).tail.reverse
            ++ (MatchScanTM.headOpt (MatchScanTM.bitsHi k a)
                :: (some V3Sym.sep :: ((bits k q').map MatchScanTM.bitSym ++ [some V3Sym.sep])))⟩ := by
  -- 第一段：roundTM 的精确出口（配置级）
  rw [round_run k q a hkey l a0 r hlen hgood (k + 2)]
  rw [handoff_cfg_eq k q a hkey q' a l a0 r hleft hhead hright]
  rw [RoundFullBridge.matchScan_reject_q_cfg (k := k) (q := q) (q' := q') (a := a)
    hq hq' ha hkey hne]
  -- 第二段：归一机左路（`p = (bitsHi k a).tail`、`l = []`）
  simp only [enterNorm, SeqTM.mapState_left, SeqTM.mapState_head,
    SeqTM.mapState_right, MatchScanTM.zc_left, MatchScanTM.zc_head, MatchScanTM.zc_right]
  have htail : (MatchScanTM.bitsHi k a ++ [some V3Sym.sep]).tail
      = (MatchScanTM.bitsHi k a).tail ++ [some V3Sym.sep] := by
    cases hb : MatchScanTM.bitsHi k a with
    | nil => exact absurd hb (bitsHi_ne_nil hk a)
    | cons x xs => simp
  have hheadE : MatchScanTM.headOpt (MatchScanTM.bitsHi k a ++ [some V3Sym.sep])
      = MatchScanTM.headOpt (MatchScanTM.bitsHi k a) := by
    cases hb : MatchScanTM.bitsHi k a with
    | nil => exact absurd hb (bitsHi_ne_nil hk a)
    | cons x xs => rfl
  rw [htail, hheadE]
  exact rewindNorm_left k q' a [] hk

end RoundFull
end PvsNP

/-! ## 公理体检 -/

#print axioms PvsNP.RoundFull.roundFull_miss_q
