/-
# L15z · 回扫 11 步的符号归纳（把计数事实换成沿 δ 表的结构归纳）

只新建本文件 `PvsNP/RewindInductive.lean`，不改任何已有文件
（`HeadStayBound.lean` / `BandSuffices.lean` / `BandPrecondition.lean` 原样）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡补的是什么

L15x 自己写的诚实边界：头位/带长上界是在 `cLap` 的 `34` 个具体点上 `decide`，
没有「回扫只走 `11`」的符号归纳；L15q 只证了 `BandOK ⇒ 回扫 11 步` 这个**计数**事实。

本卡把回扫阶段写成**不变式** `scanInv c`（回扫态 + 头在走廊内 + `BandOK`），
沿 `realTM24` 的 δ 表**逐条验证保持**（非空白分支写回同格左移、空白分支原地停并进出口），
再用归纳一般地证出：从回扫起点（头偏移 `10`）出发**恰好 `11` 步**离开回扫态、
头**不出带面**——不是 `34` 个点 `decide`。

## 回扫在 δ 表上的两条分支（实测轨迹 `t = 11..22`）
- 起点 `t = 11`：状态码 `2014`（`wbRew = 14`），头偏移 `10`，面偏移 `1..10` 全非空白、偏移 `0` 空白。
- `t = 11..21`：每步「读非空白 → 写回同一格 → 左移一格」，头 `10 → 0`（`10` 步）。
- `t = 21 → 22`：头在偏移 `0` 读到空白 → 原地 `stay`、进 `15` 号出口态（第 `11` 步）。
- 这 `11` 步正是 L15q `rewindSteps` 的 `11`（`10` 次左移 + `1` 次撞空白停下）。
- 真正的 `done`（码 `127`）在第 `34` 步（整圈收口）；本卡只论**回扫**这 `11` 步，
  不把 `t = 22` 谎称成 `127`。
-/

import PvsNP.HeadStayBound

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchRewindInductive

open TM SavitchRealTM SavitchStackTM SavitchCombined SavitchScratchW
  SavitchWriteBack SavitchSimRel24 SavitchSimR24Phase
  SavitchBandPrecondition SavitchBandShort SavitchBlockReset SavitchLapLedgerWB

open SavitchBlockReset (realTM24 Q24)
open SavitchBandPrecondition (bandOf cellAt bandWidth corridorOK BandOK)

/-! ## §0 回扫态 / 出口态 / 不变式 -/

/-- 回扫态 `14`（`wbRew`）。 -/
def rwState : Q24 := .inl (.inr (14 : SavitchWriteBack.WBCode))

/-- 回扫出口态 `15`（`wbExit`）。 -/
def exState : Q24 := .inl (.inr (15 : SavitchWriteBack.WBCode))

/-- **回扫不变式**：处于回扫态（码 `2014`）、头在走廊内（偏移 `≤ 10`）、带面满足 `BandOK`
    （`BandOK` 即「偏移 `0` 空白 ∧ 偏移 `1..10` 非空白 ∧ 带面 ≥ 11」——回扫走廊）。 -/
def scanInv (c : Cfg Q24 Alph) : Prop :=
  c.state = rwState ∧ SavitchSimRel24.headPos24 c ≤ 10 ∧ BandOK c

/-! ## §1 基本事实 -/

/-- 头所在格就是 `head` 本身（`band = left.reverse ++ head :: right`，下标 `|left|`）。 -/
theorem cellAt_headPos (c : Cfg Q24 Alph) :
    cellAt (bandOf c) (SavitchSimRel24.headPos24 c) = c.head := by
  simp [cellAt, bandOf, SavitchSimRel24.band24, SavitchSimRel24.headPos24]

/-- `rwState` 不是停机态（accept / reject 落在 `Q23.inl` 段，回扫态在 `Q23.inr` 段）。 -/
theorem not_halted_rw (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM24.halted (⟨rwState, l, a, r⟩ : Cfg Q24 Alph) := by
  simp only [TM.halted]
  rintro (h | h) <;> exact absurd h (by decide)

/-- 左移同一格后带面不变（`l ≠ []`；写回符号就是原 `head`，所以带面逐字不动）。 -/
theorem band_move_left (s : Q24) (b : Alph) (l' : List Alph) (a : Alph) (r : List Alph) :
    bandOf (realTM24.move s (b :: l') a r Dir.left) = bandOf (⟨s, b :: l', a, r⟩ : Cfg Q24 Alph) := by
  simp [bandOf, SavitchSimRel24.band24, TM.move, List.reverse_cons, List.append_assoc]

/-- 左移一格后头位减一。 -/
theorem headPos_move_left (s : Q24) (b : Alph) (l' : List Alph) (a : Alph) (r : List Alph) :
    SavitchSimRel24.headPos24 (realTM24.move s (b :: l') a r Dir.left) = l'.length := by
  simp [SavitchSimRel24.headPos24, TM.move]

/-! ## §2 δ 表：回扫两条分支（逐条验证保持） -/

/-- **δ 表非空白分支**：回扫态读到非空白 → 写回同一格、左移一格、仍在回扫态。 -/
theorem step_rw_nonblank (c : Cfg Q24 Alph)
    (hst : c.state = rwState) (hg : c.head ≠ blankA) :
    realTM24.step c = realTM24.move rwState c.left c.head c.right Dir.left := by
  obtain ⟨s, l, a, r⟩ := c
  change s = rwState at hst
  change a ≠ blankA at hg
  subst hst
  simp only [TM.step]
  rw [if_neg (not_halted_rw l a r)]
  simp [realTM24, SavitchBlockReset.delta24, SavitchLapLedgerWB.delta23,
    rwState, wbRew, hg]

/-- **δ 表空白分支**：回扫态读到空白 → 原地 `stay`、进 `15` 号出口态（带面不动）。 -/
theorem step_rw_blank (c : Cfg Q24 Alph)
    (hst : c.state = rwState) (hg : c.head = blankA) :
    realTM24.step c = ⟨exState, c.left, c.head, c.right⟩ := by
  obtain ⟨s, l, a, r⟩ := c
  change s = rwState at hst
  change a = blankA at hg
  subst hst
  simp only [TM.step]
  rw [if_neg (not_halted_rw l a r)]
  simp [realTM24, SavitchBlockReset.delta24, SavitchLapLedgerWB.delta23,
    rwState, exState, wbRew, wbExit, TM.move, hg]

/-! ## §3 不变式的一步保持（非空白分支） -/

/-- 带面相等时 `BandOK` 搬运（走廊三项都只看带面）。 -/
theorem BandOK_of_band_eq {c d : Cfg Q24 Alph} (hb : bandOf d = bandOf c) :
    BandOK c → BandOK d := by
  rintro ⟨hw, hc0, hcor⟩
  have hw' : 11 ≤ bandWidth d := by
    unfold bandWidth; rw [hb]; unfold bandWidth at hw; exact hw
  refine ⟨hw', ?_, ?_⟩
  · rw [hb]; exact hc0
  · unfold corridorOK
    rw [hb]
    unfold corridorOK at hcor
    exact hcor

/-- 回扫不变式在头 `≥ 1` 时一步保持，且头位减一、带面不变。 -/
theorem step_scanInv (c : Cfg Q24 Alph) (hinv : scanInv c)
    (hpos : 1 ≤ SavitchSimRel24.headPos24 c) :
    scanInv (realTM24.step c) ∧
      SavitchSimRel24.headPos24 (realTM24.step c) = SavitchSimRel24.headPos24 c - 1 ∧
      bandOf (realTM24.step c) = bandOf c := by
  obtain ⟨hst, hle, hok⟩ := hinv
  obtain ⟨hw, hc0, hcor⟩ := hok
  -- 头在 `1..10`，走廊该格非空白
  have hhead : c.head ≠ blankA := by
    have H := (List.all_eq_true.mp hcor) (SavitchSimRel24.headPos24 c - 1)
      (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq] at H
    rwa [show 1 + (SavitchSimRel24.headPos24 c - 1) = SavitchSimRel24.headPos24 c from by omega,
      cellAt_headPos c] at H
  rw [step_rw_nonblank c hst hhead]
  obtain ⟨s, l, a, r⟩ := c
  change s = rwState at hst
  change l.length ≤ 10 at hle
  subst hst
  cases l with
  | nil => simp [SavitchSimRel24.headPos24] at hpos
  | cons b l' =>
      simp only [TM.move]
      have hb : bandOf (⟨rwState, l', b, a :: r⟩ : Cfg Q24 Alph)
          = bandOf (⟨rwState, b :: l', a, r⟩ : Cfg Q24 Alph) := by
        simp [bandOf, SavitchSimRel24.band24, List.reverse_cons, List.append_assoc]
      have hle' : l'.length ≤ 10 := by
        simp only [List.length_cons] at hle; omega
      refine ⟨⟨rfl, hle', ?_⟩, ?_, hb⟩
      · exact BandOK_of_band_eq hb ⟨hw, hc0, hcor⟩
      · simp [SavitchSimRel24.headPos24, List.length_cons]

/-! ## §4 沿 `run` 的归纳：头沿走廊左移到偏移 `0` -/

/-- `run (n+1) c = step (run n c)`。 -/
theorem run_succ (n : ℕ) (c : Cfg Q24 Alph) :
    realTM24.run (n + 1) c = realTM24.step (realTM24.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [TM.run]; exact ih (realTM24.step c)

/-- **归纳主引理**：从回扫起点（头偏移 `10`）出发，`k ≤ 10` 步后头偏移 `10 − k`、
    不变式保持、带面逐字不变。 -/
theorem run_rewind (k : ℕ) (c : Cfg Q24 Alph) (hk : k ≤ 10)
    (hinv : scanInv c) (h10 : SavitchSimRel24.headPos24 c = 10) :
    SavitchSimRel24.headPos24 (realTM24.run k c) = 10 - k ∧
      scanInv (realTM24.run k c) ∧
      bandOf (realTM24.run k c) = bandOf c := by
  induction k with
  | zero => exact ⟨h10, hinv, rfl⟩
  | succ k ih =>
      obtain ⟨hH, hinv', hb⟩ := ih (by omega)
      have hpos : 1 ≤ SavitchSimRel24.headPos24 (realTM24.run k c) := by rw [hH]; omega
      obtain ⟨hinv2, hhead2, hb2⟩ := step_scanInv (realTM24.run k c) hinv' hpos
      rw [run_succ]
      refine ⟨?_, hinv2, hb2.trans hb⟩
      rw [hhead2, hH]; omega

/-! ## §5 恰好 `11` 步离开回扫态 + 头不出带面 -/

/-- **恰好 `11` 步（验收 2）**：从回扫起点出发，`10` 步走到头偏移 `0`（仍在回扫态），
    第 `11` 步读到空白、原地停、进出口态 `15`——回扫结束。 -/
theorem scan_steps_eq_11 (c : Cfg Q24 Alph) (hinv : scanInv c)
    (h10 : SavitchSimRel24.headPos24 c = 10) :
    SavitchSimRel24.headPos24 (realTM24.run 10 c) = 0 ∧
      (realTM24.run 10 c).state = rwState ∧
      (realTM24.run 11 c).state = exState ∧
      SavitchSimRel24.headPos24 (realTM24.run 11 c) = 0 ∧
      bandOf (realTM24.run 11 c) = bandOf c := by
  obtain ⟨hH10, hinv10, hb10⟩ := run_rewind 10 c (by omega) hinv h10
  obtain ⟨hst10, hle10, hok10⟩ := hinv10
  -- 第 10 步头在偏移 0：`head = cellAt band 0 = blankA`
  have hhead0 : (realTM24.run 10 c).head = blankA := by
    rw [← cellAt_headPos (realTM24.run 10 c), hH10]
    exact hok10.2.1
  have hstep11 := step_rw_blank (realTM24.run 10 c) hst10 hhead0
  have r11 : realTM24.run 11 c = realTM24.step (realTM24.run 10 c) := by
    rw [show (11 : ℕ) = 10 + 1 from rfl, run_succ]
  have hH10' : (realTM24.run 10 c).left.length = 0 := by
    simpa [SavitchSimRel24.headPos24] using hH10
  refine ⟨hH10, hst10, ?_, ?_, ?_⟩
  · rw [r11, hstep11]
  · rw [r11, hstep11]; simpa [SavitchSimRel24.headPos24] using hH10'
  · rw [r11, hstep11]; exact hb10

/-- **头不出带面（验收 4）**：回扫 `0..11` 步内，头位始终 `< 带面长`，带面逐字不变
    ——头一直在原带面内，绝不越出左端。 -/
theorem no_out_of_band (c : Cfg Q24 Alph) (hinv : scanInv c)
    (h10 : SavitchSimRel24.headPos24 c = 10) :
    ∀ k, k ≤ 11 → SavitchSimRel24.headPos24 (realTM24.run k c) < (bandOf c).length ∧
      bandOf (realTM24.run k c) = bandOf c := by
  intro k hk
  have hlen : 11 ≤ (bandOf c).length := hinv.2.2.1
  rcases Nat.lt_or_ge k 11 with hlt | hge
  · obtain ⟨hH, _, hb⟩ := run_rewind k c (by omega) hinv h10
    exact ⟨by omega, hb⟩
  · have hk11 : k = 11 := by omega
    subst hk11
    obtain ⟨-, -, -, hH11, hb11⟩ := scan_steps_eq_11 c hinv h10
    exact ⟨by omega, hb11⟩

/-- **头位单调左移、相对起点位移 ≤ 11（验收 3）**：`k ≤ 10` 时头正好左移 `k` 格
    （位移 `= k ≤ 10 < 11`）；第 `11` 步停在偏移 `0`。 -/
theorem head_le_11 (c : Cfg Q24 Alph) (hinv : scanInv c)
    (h10 : SavitchSimRel24.headPos24 c = 10) :
    (∀ k, k ≤ 10 → SavitchSimRel24.headPos24 (realTM24.run k c) = 10 - k) ∧
      (∀ k, k ≤ 10 → SavitchSimRel24.headPos24 (realTM24.run (k + 1) c)
        ≤ SavitchSimRel24.headPos24 (realTM24.run k c)) ∧
      SavitchSimRel24.headPos24 (realTM24.run 11 c) ≤ 11 := by
  refine ⟨fun k hk => (run_rewind k c hk hinv h10).1, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_or_ge k 10 with hlt | hge
    · obtain ⟨hHk, -, -⟩ := run_rewind k c (by omega) hinv h10
      obtain ⟨hHk1, -, -⟩ := run_rewind (k + 1) c (by omega) hinv h10
      omega
    · have hk10 : k = 10 := by omega
      subst hk10
      obtain ⟨hH10, -, -, hH11, -⟩ := scan_steps_eq_11 c hinv h10
      show SavitchSimRel24.headPos24 (realTM24.run 11 c)
        ≤ SavitchSimRel24.headPos24 (realTM24.run 10 c)
      omega
  · obtain ⟨-, -, -, hH11, -⟩ := scan_steps_eq_11 c hinv h10
    omega

/-! ## §6 落到真机 `cLap`：回扫起点是 `t = 11` -/

/-- 真机回扫起点：第 `11` 步（刚进回扫态 `2014`）。 -/
def cRewind : Cfg Q24 Alph := realTM24.run 11 cLap

/-- 回扫起点满足不变式（状态 `2014`、头 `10`、`BandOK`）。 -/
theorem cRewind_scanInv : scanInv cRewind := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- 回扫起点头在偏移 `10`。 -/
theorem cRewind_head : SavitchSimRel24.headPos24 cRewind = 10 := by decide

/-- **验收 2 落地**：真机回扫恰好 `11` 步（`t = 11 → 22`），第 `10` 步头到偏移 `0`，
    第 `11` 步进出口态 `15`。 -/
theorem cLap_rewind_11 :
    SavitchSimRel24.headPos24 (realTM24.run 10 cRewind) = 0 ∧
      (realTM24.run 10 cRewind).state = rwState ∧
      (realTM24.run 11 cRewind).state = exState ∧
      SavitchSimRel24.headPos24 (realTM24.run 11 cRewind) = 0 := by
  obtain ⟨a, b, c, d, -⟩ := scan_steps_eq_11 cRewind cRewind_scanInv cRewind_head
  exact ⟨a, b, c, d⟩

/-- **验收 5（与计数引理对上）**：结构的 `11` 步（`scan_steps_eq_11`）与
    L15q 的计数 `rewindSteps cLap = 11` 是同一个数，且 `11 ≠ 10`（不是 `10` 步左移就完）。 -/
theorem count_agree :
    SavitchBandPrecondition.rewindSteps cLap = 11 ∧
      (SavitchSimRel24.headPos24 (realTM24.run 10 cRewind) = 0) ∧
      (11 : ℕ) ≠ 10 :=
  ⟨SavitchBandPrecondition.band_ok_implies_rewind11 cLap SavitchBandPrecondition.band_ok_main,
    (scan_steps_eq_11 cRewind cRewind_scanInv cRewind_head).1, by decide⟩

/-! ## §7 `#eval` 对照：实测回扫步数与头位轨迹 -/

-- 回扫起点起 `0..11` 步的头位轨迹：`10,9,...,0,0`（第 `11` 步停）。
#eval ((List.range 12).map (fun k => SavitchSimRel24.headPos24 (realTM24.run k cRewind)))
-- 状态码轨迹：`2014` × 10 步，第 `10` 步仍 `2014`，第 `11` 步 `2015`（出口态）。
#eval ((List.range 12).map (fun k => codeOf (realTM24.run k cRewind)))
-- 带面在回扫期间逐字不变（`true`），且 `BandOK` 起点成立。
#eval ((List.range 12).all (fun k =>
  decide (bandOf (realTM24.run k cRewind) = bandOf cRewind)),
  decide (BandOK cRewind))
-- 具体不等对照。
#eval (decide ((11 : ℕ) ≠ 10), (11 : ℕ), (10 : ℕ))

/-! ## §8 数字与公理表 -/

/-- **`11 ≠ 10`**：回扫是 `11` 步（`10` 次左移 + `1` 次撞空白停），不是 `10` 步。 -/
theorem num_eleven_ne_ten : (11 : ℕ) ≠ 10 := by decide

#print axioms cellAt_headPos
#print axioms not_halted_rw
#print axioms band_move_left
#print axioms headPos_move_left
#print axioms step_rw_nonblank
#print axioms step_rw_blank
#print axioms step_scanInv
#print axioms run_succ
#print axioms run_rewind
#print axioms scan_steps_eq_11
#print axioms no_out_of_band
#print axioms head_le_11
#print axioms cRewind_scanInv
#print axioms cRewind_head
#print axioms cLap_rewind_11
#print axioms count_agree
#print axioms num_eleven_ne_ten

end SavitchRewindInductive
end PvsNP
