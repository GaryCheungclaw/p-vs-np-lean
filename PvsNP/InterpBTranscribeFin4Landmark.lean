import PvsNP.InterpBTranscribeFin4

/-!
# L229 · 带地标的展开机 `landTM`（解决 L226 障碍 A/B）

**不改任何已存在的 `.lean`。** 方案与总账见 `NOTES_L229.md`。

核心设计（一句话）：纸带上留**唯一**地标 `▷`（`mark`），紧贴「已展开/未展开」边界，
即下一个待展开符号的正左方。回扫 = 「左走直到遇到 `▷`」——有限状态可做，**不需要数距离**；
`▷` 右侧每组 `s ⊥ ⊥ ⊥` 的 3 个空白正好是 `exOne` 需要的工作格（障碍 A 变资源）。

本文件证：扫描找地标、一步落到下一符号、判空停/续、**前进引理**
（每轮未展开尾长度严格减 1）、扫描保纸带、每轮摊还步数。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM

set_option autoImplicit false
set_option maxHeartbeats 400000

/-! ## §1 机 `landTM`：scan → adv → chk → exp / halt -/

/-- 相位：`scan` 左走找地标；`adv` 站在地标上；`chk` 站在下一个未展开符号上；
`exp` 交棒给展开机（占位、不停机）；`halt` 停机。 -/
inductive LdPh
  | scan | adv | chk | exp | halt
  deriving DecidableEq, Repr

/-- 状态。 -/
structure LdSt where
  ph : LdPh
  deriving DecidableEq

/-- **带地标的展开机**：`mark` = 地标 `▷`，`pad` = 空白。
`scan`：非 `mark` 就左走，见 `mark` 一步转 `adv`。
`adv`：在 `mark` 上，右移一步到下一符号（`chk`）。
`chk`：符号为 `pad` ⇒ `halt`（全展开完）；否则进 `exp`（原地，等展开机接手）。
`exp`：占位，原地不停机（合成整机时把 `exStepTM` 拼在这里）。 -/
def landTM {Γ : Type} [DecidableEq Γ] (mark pad : Γ) : TM LdSt Γ where
  start := ⟨LdPh.scan⟩
  accept := ⟨LdPh.halt⟩
  reject := ⟨LdPh.halt⟩
  blank := pad
  inp := fun _ => pad
  δ := fun st g =>
    match st.ph with
    | LdPh.scan => if g = mark then (⟨LdPh.adv⟩, g, Dir.stay) else (⟨LdPh.scan⟩, g, Dir.left)
    | LdPh.adv => (⟨LdPh.chk⟩, g, Dir.right)
    | LdPh.chk => if g = pad then (⟨LdPh.halt⟩, g, Dir.stay) else (⟨LdPh.exp⟩, g, Dir.stay)
    | LdPh.exp => (⟨LdPh.exp⟩, g, Dir.stay)
    | LdPh.halt => (st, g, Dir.stay)

section Land

variable {Γ : Type} [DecidableEq Γ] {mark pad : Γ}

/-- 非 `halt` 态不停机。 -/
theorem land_not_halted (ph : LdPh) (hph : ph ≠ LdPh.halt) (L : List Γ) (g : Γ) (R : List Γ) :
    ¬ (landTM mark pad).halted ⟨⟨ph⟩, L, g, R⟩ := by
  rintro (h | h) <;> (have := congrArg LdSt.ph h; simp [landTM] at this; exact hph this)

/-- `scan` 遇非地标、左侧非空：左走一格。 -/
theorem land_step_scan_left (l : List Γ) (b g : Γ) (R : List Γ) (hg : g ≠ mark) :
    (landTM mark pad).step ⟨⟨LdPh.scan⟩, b :: l, g, R⟩
      = ⟨⟨LdPh.scan⟩, l, b, g :: R⟩ := by
  have hnh := land_not_halted (mark := mark) (pad := pad) LdPh.scan (by simp) (b :: l) g R
  rw [TM.step, if_neg hnh]
  have hδ : (landTM mark pad).δ ⟨LdPh.scan⟩ g = (⟨LdPh.scan⟩, g, Dir.left) := by
    simp [landTM, hg]
  rw [hδ]; rfl

/-- `scan` 遇非地标、左侧空：左走一格（空白进左带）。 -/
theorem land_step_scan_nil (g : Γ) (R : List Γ) (hg : g ≠ mark) :
    (landTM mark pad).step ⟨⟨LdPh.scan⟩, [], g, R⟩
      = ⟨⟨LdPh.scan⟩, [], pad, g :: R⟩ := by
  have hnh := land_not_halted (mark := mark) (pad := pad) LdPh.scan (by simp) [] g R
  rw [TM.step, if_neg hnh]
  have hδ : (landTM mark pad).δ ⟨LdPh.scan⟩ g = (⟨LdPh.scan⟩, g, Dir.left) := by
    simp [landTM, hg]
  rw [hδ]; rfl

/-- `scan` 见地标：一步转 `adv`（原地不动，**不越过**地标）。 -/
theorem land_step_scan_mark (L : List Γ) (R : List Γ) :
    (landTM mark pad).step ⟨⟨LdPh.scan⟩, L, mark, R⟩
      = ⟨⟨LdPh.adv⟩, L, mark, R⟩ := by
  have hnh := land_not_halted (mark := mark) (pad := pad) LdPh.scan (by simp) L mark R
  rw [TM.step, if_neg hnh]
  have hδ : (landTM mark pad).δ ⟨LdPh.scan⟩ mark = (⟨LdPh.adv⟩, mark, Dir.stay) := by
    simp [landTM]
  rw [hδ]; rfl

/-- **扫描 `run` 闭式**：左带 `pre ++ [▷]`（`pre` 全非地标）、头 `g ≠ ▷`
⇒ `|pre|+1` 步后头落到 `▷` 上，纸带不变。 -/
theorem land_scan_run (pre : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark) :
    (landTM mark pad).run (pre.length + 1) ⟨⟨LdPh.scan⟩, pre ++ [mark], g, R⟩
      = ⟨⟨LdPh.scan⟩, [], mark, pre.reverse ++ (g :: R)⟩ := by
  induction pre generalizing g R with
  | nil =>
      simp only [List.nil_append, List.length_nil]
      rw [show 0 + 1 = 1 from rfl]
      rw [show (landTM mark pad).run 1 ⟨⟨LdPh.scan⟩, [mark], g, R⟩
            = (landTM mark pad).step ⟨⟨LdPh.scan⟩, [mark], g, R⟩ from rfl]
      rw [land_step_scan_left (mark := mark) (pad := pad) [] mark g R hg]
      simp
  | cons b l ih =>
      rw [show (b :: l).length + 1 = (l.length + 1) + 1 from by rw [List.length_cons], TM.run]
      rw [show (b :: l) ++ [mark] = b :: (l ++ [mark]) from rfl]
      rw [land_step_scan_left (mark := mark) (pad := pad) (l ++ [mark]) b g R hg]
      rw [ih b (g :: R) (hpre b (by simp)) (fun x hx => hpre x (List.mem_cons_of_mem b hx))]
      simp [List.reverse_cons, List.append_assoc]

/-- 扫描后再一步：转 `adv`，头在 `▷` 上。 -/
theorem land_scan_adv (pre : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark) :
    (landTM mark pad).run (pre.length + 2) ⟨⟨LdPh.scan⟩, pre ++ [mark], g, R⟩
      = ⟨⟨LdPh.adv⟩, [], mark, pre.reverse ++ (g :: R)⟩ := by
  rw [show pre.length + 2 = (pre.length + 1) + 1 from by omega]
  rw [TM.run_add (M := landTM mark pad) (pre.length + 1) 1]
  rw [land_scan_run (mark := mark) (pad := pad) pre g R hg hpre]
  rw [show (landTM mark pad).run 1 ⟨⟨LdPh.scan⟩, [], mark, pre.reverse ++ (g :: R)⟩
        = (landTM mark pad).step ⟨⟨LdPh.scan⟩, [], mark, pre.reverse ++ (g :: R)⟩ from rfl]
  rw [land_step_scan_mark]

/-- `adv`（在 `▷` 上）右移一步：头落到 `▷` 右侧第一格，状态 `chk`。 -/
theorem land_step_adv_cons (L : List Γ) (b : Γ) (R : List Γ) :
    (landTM mark pad).step ⟨⟨LdPh.adv⟩, L, mark, b :: R⟩
      = ⟨⟨LdPh.chk⟩, mark :: L, b, R⟩ := by
  have hnh := land_not_halted (mark := mark) (pad := pad) LdPh.adv (by simp) L mark (b :: R)
  rw [TM.step, if_neg hnh]
  have hδ : (landTM mark pad).δ ⟨LdPh.adv⟩ mark = (⟨LdPh.chk⟩, mark, Dir.right) := by
    simp [landTM]
  rw [hδ]; rfl

/-- `adv` 右侧为空：右移造空白头。 -/
theorem land_step_adv_nil (L : List Γ) :
    (landTM mark pad).step ⟨⟨LdPh.adv⟩, L, mark, []⟩
      = ⟨⟨LdPh.chk⟩, mark :: L, pad, []⟩ := by
  have hnh := land_not_halted (mark := mark) (pad := pad) LdPh.adv (by simp) L mark []
  rw [TM.step, if_neg hnh]
  have hδ : (landTM mark pad).δ ⟨LdPh.adv⟩ mark = (⟨LdPh.chk⟩, mark, Dir.right) := by
    simp [landTM]
  rw [hδ]; rfl

/-- `run 1 = step`（定义性）。 -/
theorem land_run_one (c : Cfg LdSt Γ) :
    (landTM mark pad).run 1 c = (landTM mark pad).step c := rfl

/-- 从地标起两步：`scan` → `adv` → `chk`（头落到下一符号）。 -/
theorem land_scan_to_chk (s : Γ) (rest : List Γ) :
    (landTM mark pad).run 2 ⟨⟨LdPh.scan⟩, [], mark, s :: rest⟩
      = ⟨⟨LdPh.chk⟩, [mark], s, rest⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (M := landTM mark pad) 1 1]
  rw [land_run_one, land_run_one]
  rw [land_step_scan_mark]
  rw [land_step_adv_cons]

/-- **落到下一个未展开符号**：`|pre|+3` 步（扫到 `▷`、转 `adv`、再右移到下一符号）。 -/
theorem land_reach_next (pre : List Γ) (g : Γ) (R : List Γ) (s : Γ) (rest : List Γ)
    (hg : g ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark)
    (hT : pre.reverse ++ (g :: R) = s :: rest) :
    (landTM mark pad).run (pre.length + 3) ⟨⟨LdPh.scan⟩, pre ++ [mark], g, R⟩
      = ⟨⟨LdPh.chk⟩, [mark], s, rest⟩ := by
  rw [show pre.length + 3 = (pre.length + 1) + 2 from by omega]
  rw [TM.run_add (M := landTM mark pad) (pre.length + 1) 2]
  rw [land_scan_run (mark := mark) (pad := pad) pre g R hg hpre]
  rw [hT]
  exact land_scan_to_chk (mark := mark) (pad := pad) s rest

/-- `chk` 遇空白：一步停下（全部展开完）。 -/
theorem land_step_chk_pad (L : List Γ) (R : List Γ) :
    (landTM mark pad).step ⟨⟨LdPh.chk⟩, L, pad, R⟩
      = ⟨⟨LdPh.halt⟩, L, pad, R⟩ := by
  have hnh := land_not_halted (mark := mark) (pad := pad) LdPh.chk (by simp) L pad R
  rw [TM.step, if_neg hnh]
  have hδ : (landTM mark pad).δ ⟨LdPh.chk⟩ pad = (⟨LdPh.halt⟩, pad, Dir.stay) := by
    simp [landTM]
  rw [hδ]; rfl

/-- `chk` 遇非空白（还有未展开符号）：进 `exp`，原地可续。 -/
theorem land_step_chk_other (L : List Γ) (g : Γ) (R : List Γ) (hg : g ≠ pad) :
    (landTM mark pad).step ⟨⟨LdPh.chk⟩, L, g, R⟩
      = ⟨⟨LdPh.exp⟩, L, g, R⟩ := by
  have hnh := land_not_halted (mark := mark) (pad := pad) LdPh.chk (by simp) L g R
  rw [TM.step, if_neg hnh]
  have hδ : (landTM mark pad).δ ⟨LdPh.chk⟩ g = (⟨LdPh.exp⟩, g, Dir.stay) := by
    simp [landTM, hg]
  rw [hδ]; rfl

/-- **前进引理**：未展开尾 = `s :: rest`（`s ≠ ⊥`）时，`|pre|+3` 步后机在 `exp` 态、头正压在 `s` 上，
**未停机**（可继续展开），且剩余尾变成 `rest` —— 长度严格减 1。 -/
theorem land_progress (pre : List Γ) (g : Γ) (R : List Γ) (s : Γ) (rest : List Γ)
    (hg : g ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark) (hs : s ≠ pad)
    (hT : pre.reverse ++ (g :: R) = s :: rest) :
    (landTM mark pad).run (pre.length + 4) ⟨⟨LdPh.scan⟩, pre ++ [mark], g, R⟩
      = ⟨⟨LdPh.exp⟩, [mark], s, rest⟩ ∧ ¬ (landTM mark pad).halted ⟨⟨LdPh.exp⟩, [mark], s, rest⟩ := by
  refine ⟨?_, land_not_halted (mark := mark) (pad := pad) LdPh.exp (by simp) [mark] s rest⟩
  rw [show pre.length + 4 = (pre.length + 1) + 3 from by omega]
  rw [TM.run_add (M := landTM mark pad) (pre.length + 1) 3]
  rw [land_scan_run (mark := mark) (pad := pad) pre g R hg hpre]
  rw [hT]
  rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run_add (M := landTM mark pad) 2 1]
  rw [land_scan_to_chk (mark := mark) (pad := pad) s rest]
  rw [land_run_one, land_step_chk_other (mark := mark) (pad := pad) [mark] s rest hs]

/-- 纸带回读（`landTM` 的 `allCells`）。 -/
def landCells {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ (c.head :: c.right)

/-- **全部展开完就停**：`▷` 右侧已无未展开符号（遇到 `⊥`）⇒ `\|pre\|+4` 步后进 `halt`（停机）。 -/
theorem land_halt_done (pre : List Γ) (g : Γ) (R : List Γ) (rest : List Γ)
    (hg : g ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark)
    (hT : pre.reverse ++ (g :: R) = pad :: rest) :
    (landTM mark pad).run (pre.length + 4) ⟨⟨LdPh.scan⟩, pre ++ [mark], g, R⟩
      = ⟨⟨LdPh.halt⟩, [mark], pad, rest⟩ := by
  rw [show pre.length + 4 = (pre.length + 1) + 3 from by omega]
  rw [TM.run_add (M := landTM mark pad) (pre.length + 1) 3]
  rw [land_scan_run (mark := mark) (pad := pad) pre g R hg hpre]
  rw [hT]
  rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run_add (M := landTM mark pad) 2 1]
  rw [land_scan_to_chk (mark := mark) (pad := pad) pad rest]
  rw [land_run_one, land_step_chk_pad]

/-- **扫描保纸带**：扫描前后纸带完全一致（只动头、不改符号）——摊销账的前提。 -/
theorem land_scan_preserves (pre : List Γ) (g : Γ) (R : List Γ)
    (hg : g ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark) :
    landCells ((landTM mark pad).run (pre.length + 1)
        ⟨⟨LdPh.scan⟩, pre ++ [mark], g, R⟩)
      = landCells ⟨(⟨LdPh.scan⟩ : LdSt), pre ++ [mark], g, R⟩ := by
  rw [land_scan_run (mark := mark) (pad := pad) pre g R hg hpre]
  simp [landCells, List.reverse_append, List.append_assoc]

/-- **整轮不写纸带**：扫到 `▷` + 右移到下一符号后，纸带与出发时逐格相同（只是头位置变了）。
—— 回扫/定位是纯白工，可放心计入摊销。 -/
theorem land_round_preserves (pre : List Γ) (g : Γ) (R : List Γ) (s : Γ) (rest : List Γ)
    (hg : g ≠ mark) (hpre : ∀ x ∈ pre, x ≠ mark)
    (hT : pre.reverse ++ (g :: R) = s :: rest) :
    landCells ((landTM mark pad).run (pre.length + 3)
        ⟨⟨LdPh.scan⟩, pre ++ [mark], g, R⟩)
      = landCells ⟨(⟨LdPh.scan⟩ : LdSt), pre ++ [mark], g, R⟩ := by
  rw [land_reach_next (mark := mark) (pad := pad) pre g R s rest hg hpre hT]
  simp [landCells, List.reverse_append, List.append_assoc, hT]

/-- 每轮回扫步数摊销：`|pre|+2 ≤ 2·(|pre|+1)`。 -/
theorem land_round_cost (pre : List Γ) : pre.length + 2 ≤ 2 * (pre.length + 1) := by
  omega

/-- **总账**：每符号轮数 ≤ `2L+8`、共 `L` 个符号 ⇒ 总步数 ≤ `L(2L+8) ≤ transcribeCost L`。
（`transcribeCost L = 4L(4L+4)` 的二次账兼容。） -/
theorem land_total_cost (L : ℕ) : L * (2 * L + 8) ≤ PvsNP.InterpBTranscribe.transcribeCost L := by
  unfold PvsNP.InterpBTranscribe.transcribeCost
  nlinarith

end Land

#print axioms PvsNP.InterpBTranscribeFin4.land_scan_run
#print axioms PvsNP.InterpBTranscribeFin4.land_reach_next
#print axioms PvsNP.InterpBTranscribeFin4.land_scan_preserves
#print axioms PvsNP.InterpBTranscribeFin4.land_progress
#print axioms PvsNP.InterpBTranscribeFin4.land_halt_done
#print axioms PvsNP.InterpBTranscribeFin4.land_round_preserves

end InterpBTranscribeFin4
end PvsNP
