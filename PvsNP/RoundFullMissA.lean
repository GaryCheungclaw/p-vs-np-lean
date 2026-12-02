import PvsNP.RoundFullMissQ

/-!
# L7bj · 拼一轮完整（第二块不符：`a' ≠ a`，`sep` 在右）

交接卡：`CARD_L7bj_第二块不符.md`。与 `roundFull_miss_q` 对照：

* 第一段：`roundTM` 走 `wN k + 1 + (2k+3)` 步，落空配置
  （`RoundFullBridge.matchScan_reject_a_cfg`）是
  `⟨rejectS k, [], none, sep :: (bits k a' ++ (sep :: (bits k q ++ [sep])))⟩`
  —— 读头被 `Dir.left` 推出项外，落在空白上，整项在**右**侧。
* 第二段：`RewindNormalize.rewindNorm_right_run` 走 **2** 步，出口 `haltS`、
  头在**项首 `sep`**、右带是整项剩余。

总步数 = `(wN k + 1 + (2k+3)) + 2`，两段相加。

## ⚠️ 出口与 `roundFull_miss_q` 的逐字对照（诚实记录）

* 状态：两边都是 `haltS`（逐字同）。
* 头：两边都是 `some V3Sym.sep`（逐字同）。
* 右带：两边都是「`sep` 起头、项内容在后」的形状（同形，内容不同 —— 本来两项就不同）。
* **左带：不一致**。`miss_q` 的出口左带是 `[]`；`miss_a` 的右路回卷天生在 `sep`
  左边留下刚跨过的那个**空白格**，出口左带是 `[none]`。差的是**恰好一个 blank 单元**，
  带语义上等价（空白格是隐式的），但**字面上不是同一条配置**。
  要真正逐字接到下一轮，中间需要一条「吃掉左带首格 blank」的桥（本文件未做）。

判据：零 `sorry` / `admit` / 新 axiom；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace RoundFull

open PvsNP.TapeV3 PvsNP.MatchScanTM PvsNP.ScanMatchV3 PvsNP.SeqTM
open PvsNP.RewindNormalize

/-! ## 主定理：第二块不符的一轮 → 归一机右路出口 -/

/-- **`roundFull_miss_a`**：`roundTM`（`wN k + 1 + (2k+3)` 步）在**第二块**落空后，
归一机（右路）再走 `2` 步，停在项首 `sep` 上（左带留一格 blank，见文件头对照）。 -/
theorem roundFull_miss_a (k : ℕ) (q a a' : ℕ) (hq : q < 2 ^ k) (ha : a < 2 ^ k)
    (ha' : a' < 2 ^ k) (hkey : q * 2 ^ k + a < MatchScanTM.A k) (hne : a' ≠ a)
    (l : List Gam) (a0 : Gam) (r : List Gam)
    (hlen : wN k ≤ (a0 :: r).length) (hgood : ∀ x ∈ (a0 :: r), x ≠ none)
    (hleft : ((a0 :: r).take (wN k)).reverse ++ l = (MatchScanTM.entry k q a').tail)
    (hhead : ((a0 :: r).drop (wN k)).headD none = some V3Sym.sep)
    (hright : ((a0 :: r).drop (wN k)).tail = []) :
    (rewindNormTM).run 2
        (enterNorm ((roundTM k q a hkey).run (wN k + 1 + (2 * k + 3))
          (SeqTM.mapState Sum.inl (⟨wSt k 0, l, a0, r⟩ : Cfg (Fin (wN k + 2)) Gam))))
      = ⟨haltS, none :: [], some V3Sym.sep,
          (bits k a').map MatchScanTM.bitSym
            ++ (some V3Sym.sep :: ((bits k q).map MatchScanTM.bitSym ++ [some V3Sym.sep]))⟩ := by
  -- 第一段：roundTM 的精确出口（配置级）
  rw [round_run k q a hkey l a0 r hlen hgood (2 * k + 3)]
  rw [handoff_cfg_eq k q a hkey q a' l a0 r hleft hhead hright]
  rw [RoundFullBridge.matchScan_reject_a_cfg (k := k) (q := q) (a := a) (a' := a')
    hq ha ha' hkey hne]
  -- 第二段：归一机右路（左带 `[]`、读头空白、`sep` 在右）
  simp only [enterNorm, SeqTM.mapState_left, SeqTM.mapState_head,
    SeqTM.mapState_right, MatchScanTM.zc_left, MatchScanTM.zc_head, MatchScanTM.zc_right]
  exact rewindNorm_right_run [] _

end RoundFull
end PvsNP

/-! ## 公理体检 -/

#print axioms PvsNP.RoundFull.roundFull_miss_a
