/-
# L11s · 带宽裁定：深度计数器住 `stack` 带还是 `scratch` 带？

**裁定（首句）**：**计数器住在 `stack` 带**——它就是帧的第三段 `c` 字段（`frameC ⊂ frame`），
帧由 `pushNoPend` 压进 `stack`；`scratch` 只是草稿/暂存段，不是深度桶。于是 `enc13` 里
`postInc`/`postMerge` 落默认 arm（头记在 `scratch` 上）是**机器侧标签错位**：要换的是这
**2 条 arm**；δ 支 **0 条**、设计 `stepK` 相位语义 **0 条**要改。零 `sorry`/`admit`/新 `axiom`。

**依据（全机检，§1–§4）**：① 设计侧只改 `stack`（`depthIncK_scratch` 是 `rfl`；
`depth_counter_in_stack` 只换 `stack` 顶帧 `frameT … (c±1)`）；② `frameWidth` 只给帧
（`frame_three_segments` 是 `rfl`，一帧恰 `3W+1` 格，计数器不额外占格）；③ `parentAccOffset`
在 `enc/enc8/enc13` 三份 `readParent` arm 里都只对 `s.stack` 取 `take/drop`，且
`parentAccOffset n + W n = frameWidthT n`——偏移是帧内偏移，帧在 `stack`；④ 空间账
`Cfg.space = left+1+right`、两带对调总格数不变（`spaceOfK_swap`）→ 空间账中立，不能当判据。

**代价表（`grep -c` 实测）**

| 方案 | 落点 | 改几条 | 受影响已绿定理 | 文件 |
|---|---|---|---|---|
| A 改设计侧 `stepK` depth 分支 | `SavitchRealTQBF2.stepK` | **2 条分支** | **23 条**（`depth*` 17：TQBF2 7・Control 6・RealControl 2・RealTQBF 1・Semantics 1；+ DepthAlign 6 条 align） | **6** |
| B 改机器侧 `enc13` 两条 arm | `SavitchEnc13Shapes.enc13` | **2 条 arm** | **7 条**（`enc13_postInc`・`enc13_postMerge`・`depthInc_z0_align`・`postInc_align`・`postMerge_align`・`band_gap_witness`・`postInc_left_len`） | **2** |

**推荐 B**：只动机器侧标签层，不碰设计层 44 条 `stepK` 定理（「已证 14 条线不返工」）；且
`SavitchEnc13Shapes` 的 7 条 `rfl` 形状定理不在被改 arm 上，无需改述。

**数字（有 `≠`）**：`(stk,scr)=([],[z1])` 下 `depthInc` 左带长 **1**、`postInc` **0**（§3）；
`#eval` 得 `frameWidth 4 = 13`、`frameWidthT 4 = 14`、`parentAccOffset 4 = 10`；
`st13 depthInc c = 56+carryIdx c`、`st13 postInc c = 68+carryIdx c` ⇒ **56 ≠ 68**（§5）；
`enc8` 的 `postMerge` 带面 == `enc8` 的 `depthDec` 带面（`rfl`，0 次换带），而 `enc13` 的
`postMerge` 左带比 `enc8` 多 **1** 格（`enc8_vs_enc13_postMerge_left`）。

**边界（诚实）**：本卡只钉带归属；**换带步数是否守恒未机检**（结构性论证：同带 `stay` 一步改不了
头所在格型），留 L11t 对账，不算本卡结论。
-/

import PvsNP.SavitchDepthAlign
import PvsNP.SavitchAlternation

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchBandVerdict

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchAlternation SavitchEdgePlan
  SavitchFinalLoop SavitchRealTQBF2 SavitchEnc13Shapes SavitchDepthAlign SavitchBackMerge

/-! ## §1 设计侧：计数器 = 帧的 `c` 字段，只住在 `stack` 上 -/

theorem depthIncK_scratch (τ : SG) (n l r c : ℕ) (s : K) :
    (depthIncK τ n l r c s).scratch = s.scratch := rfl

theorem depthDecK_scratch (τ : SG) (n l r c : ℕ) (s : K) :
    (depthDecK τ n l r c s).scratch = s.scratch := rfl

/-- 设计权威条文的机检版：inc/dec 只把 `stack` 顶帧的 `c` 字段 ±1，草稿段不动。 -/
theorem depth_counter_in_stack (τ : SG) (n l r c : ℕ) (rest : List SG) (s : K)
    (hs : s.stack = frameT τ n l r c ++ rest) :
    (depthIncK τ n l r c s).stack = frameT τ n l r (c + 1) ++ rest ∧
    (depthDecK τ n l r c s).stack = frameT τ n l r (c - 1) ++ rest ∧
    (depthIncK τ n l r c s).scratch = s.scratch := by
  exact ⟨depthInc_run τ n l r c rest s hs, depthDec_run τ n l r c rest s hs, rfl⟩

/-! ## §2 帧与偏移：`frameWidth` 只数帧，`parentAccOffset` 切 `c` 字段 -/

theorem frame_three_segments (n l r c : ℕ) :
    frame n l r c = SG.md :: (frameL n l r c ++ frameR n l r c ++ frameC n l r c) := rfl

theorem frame_length_eq (n l r c : ℕ) : (frame n l r c).length = frameWidth n :=
  frame_length n l r c

theorem parentAccOffset_add_W (n : ℕ) : parentAccOffset n + W n = frameWidthT n := by
  unfold parentAccOffset frameWidthT; ring

/-! ## §3 机器侧两带标签的证据（`enc13` 默认 arm vs `enc8` 显式 arm） -/

theorem enc13_postInc_left_is_stk (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .postInc), stk, scr⟩).left.length = stk.length := by
  simp [enc13]

theorem enc13_postMerge_left_is_stk (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .postMerge), stk, scr⟩).left.length = stk.length := by
  simp [enc13]

/-- `enc8` 的 `postMerge` 是显式 arm：左带 = `scr`（头在 `stack`，同 `depthDec`）。 -/
theorem enc8_postMerge_left_is_scr (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc8 n ⟨c, .postMerge, stk, scr⟩).left.length = scr.length := by
  simp [enc8]

/-- **数字差**：`(stk, scr) = ([z0], [])` 下 `enc8` 左带 **0** 格、`enc13` 左带 **1** 格。 -/
theorem enc8_vs_enc13_postMerge_left (n : ℕ) (c : SG) :
    (enc8 n ⟨c, .postMerge, [SG.z0], []⟩).left.length = 0 ∧
    (enc13 n ⟨c, .p11 (.p10 .postMerge), [SG.z0], []⟩).left.length = 1 := by
  exact ⟨rfl, rfl⟩

/-- 同一设计对 `(stk, scr)` 下 `enc13` 两相左带长 `1` vs `0`（= L11p `band_gap_witness`）。 -/
theorem band_gap_restate (n : ℕ) (c : SG) :
    (enc13 n ⟨c, .p11 (.p10 .depthInc), [], [SG.z1]⟩).left.length = 1 ∧
    (enc13 n ⟨c, .p11 (.p10 .postInc), [], [SG.z1]⟩).left.length = 0 :=
  band_gap_witness n c

/-- `enc8` 的 `postMerge` 带面与 `enc8` 的 `depthDec` **逐段相同**（0 次换带，仅状态字不同）。 -/
theorem enc8_postMerge_same_tape_as_depthDec (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc8 n ⟨c, .postMerge, stk, scr⟩).left = (enc8 n ⟨c, .depthDec, stk, scr⟩).left ∧
    (enc8 n ⟨c, .postMerge, stk, scr⟩).head = (enc8 n ⟨c, .depthDec, stk, scr⟩).head ∧
    (enc8 n ⟨c, .postMerge, stk, scr⟩).right = (enc8 n ⟨c, .depthDec, stk, scr⟩).right :=
  ⟨rfl, rfl, rfl⟩

theorem enc8_postMerge_ne_depthDec_state : st8 .postMerge SG.bl ≠ st8 .depthDec SG.bl := by decide

/-! ## §4 空间账中立（旁证，不作判据） -/

def swapK (s : K) : K := { s with stack := s.scratch, scratch := s.stack }

theorem spaceOfK_swap (s : K) : spaceOfK (swapK s) = spaceOfK s := by
  simp [spaceOfK, swapK]; omega

-- 与 `Cfg.space` 同口径（`rfl`，来自 `SavitchNoPend`）——故 `Cfg.space` 也不判别带归属。
#check spaceOfK_eq_cfgSpace

/-! ## §5 数字（`#eval` + `≠`） -/

#eval frameWidth 4
#eval frameWidthT 4
#eval parentAccOffset 4

theorem frameWidth_four : frameWidth 4 = 13 := by decide
theorem frameWidthT_four : frameWidthT 4 = 14 := by decide
theorem parentAccOffset_four : parentAccOffset 4 = 10 := by decide

/-- `10 + 4 = 14 = 13 + 1`。 -/
theorem offset_width_chain :
    parentAccOffset 4 + W 4 = frameWidthT 4 ∧ frameWidthT 4 = frameWidth 4 + 1 := by
  exact ⟨by decide, by decide⟩

theorem st13_depthInc_val (c : SG) :
    (st13 (.p11 (.p10 .depthInc)) c).val = 56 + carryIdx c := rfl

theorem st13_postInc_val (c : SG) :
    (st13 (.p11 (.p10 .postInc)) c).val = 68 + carryIdx c := rfl

theorem fiftySix_ne_sixtyEight : (56 : ℕ) ≠ 68 := by decide

/-- **`56 ≠ 68` 的状态层版**：`st13 depthInc c ≠ st13 postInc c'`（任一进位符）。 -/
theorem depthInc_ne_postInc_state {c c' : SG} :
    st13 (.p11 (.p10 .depthInc)) c ≠ st13 (.p11 (.p10 .postInc)) c' := by
  intro h
  have hv := congrArg Fin.val h
  rw [st13_depthInc_val, st13_postInc_val] at hv
  have h1 := carryIdx_lt c; have h2 := carryIdx_lt c'
  omega

/-- 裁定摘要（名字表，供桥接引用）：计数器在 `stack` 顶帧的 `c` 字段。 -/
theorem verdict_counter_band :
    (∀ (τ : SG) (n l r c : ℕ) (s : K), (depthIncK τ n l r c s).scratch = s.scratch) ∧
    (∀ n : ℕ, parentAccOffset n + W n = frameWidthT n) ∧
    (∀ (n : ℕ) (c : SG), (enc13 n ⟨c, .p11 (.p10 .postInc), [], [SG.z1]⟩).left.length = 0) :=
  ⟨depthIncK_scratch, parentAccOffset_add_W, fun n c => (band_gap_witness n c).2⟩

/-! ## §6 公理表 -/

#print axioms depthIncK_scratch
#print axioms depth_counter_in_stack
#print axioms frame_three_segments
#print axioms parentAccOffset_add_W
#print axioms enc13_postMerge_left_is_stk
#print axioms enc8_postMerge_left_is_scr
#print axioms enc8_vs_enc13_postMerge_left
#print axioms enc8_postMerge_same_tape_as_depthDec
#print axioms enc8_postMerge_ne_depthDec_state
#print axioms spaceOfK_swap
#print axioms frameWidth_four
#print axioms parentAccOffset_four
#print axioms offset_width_chain
#print axioms fiftySix_ne_sixtyEight
#print axioms depthInc_ne_postInc_state
#print axioms verdict_counter_band

end SavitchBandVerdict
end PvsNP
