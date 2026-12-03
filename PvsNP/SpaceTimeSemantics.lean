/-
A17 · 语义半边：把时空图的转移接回真的 `TM.step`

## 本卡做了什么（3 行）
1. **转移对齐**：`cell_step_eq_TM`——三格窗口配置（左/右带各 ≤ 1 格、且未停机）走一步后，
   偏移 `-1/0/+1` 三格的符号 == `wstep` 给出的新窗口三格；逐格、逐项对齐。
   整体版：`windowOf_step : windowOf (TM.step c) = wstep (windowOf c)`。
2. **全带一致**：`band_step_eq`（编码层相等）+ `band_step_eq_conv`（用 `enc` 单射把
   编码相等落回窗口相等——`enc` 单射是 A12 的 `enc_injective`，这里直接引用）。
3. **门数不变**：接上语义后每格仍 9 门（`stepGate_size` 原样引用），并证 `9 ≠ 19`、`9 ≠ 10`。

## 诚实边界（差在哪：两处，各给反例；没有改 `TM.step`/`cellAt` 去迁就）
- **停机边界**：`TM.step` 在停机配置上是不动点；`wstep` 根本没有停机概念，照样按 δ 动。
  反例 `halted_mismatch`：`⟨true, [], false, []⟩`（accept = reject = true ⇒ 已停机），
  走一步后状态位 `true ≠ false`。差的**方向**：一边「冻住」、一边「继续动」。
- **窗口边界**：`windowOf` 把窗外截成空白。**左带超过 1 格**时，左移会把 `l[1]` 顶到头格，
  而窗口里只有 `l[0]`，看不到它。反例 `fits_boundary_mismatch`：
  `⟨false, [true, true], false, []⟩` → 新左格 `true ≠ false`。
  差的**方向**：只在「带子长出窗口」那一侧差；窗口内（各侧 ≤ 1 格）逐字相等。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTime

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.SpaceTimeSemantics

open PvsNP
open PvsNP.DagSemantics
open PvsNP.SpaceTime

/-! ## §0 三格窗口 ↔ 真配置 -/

/-- 三格窗口配置 → 真配置：左一格 `b0`、头格 `b1`、右一格 `b2`。 -/
def toCfg (w : WCfg) : Cfg Bool Bool := ⟨w.state, [w.b0], w.b1, [w.b2]⟩

/-- 真配置 → 三格窗口（窗口外一律截成空白 `false`）。 -/
def windowOf (c : Cfg Bool Bool) : WCfg :=
  ⟨c.state, c.left.getD 0 false, c.head, c.right.getD 0 false⟩

/-- 窗口 → 配置 → 窗口：不丢东西。 -/
theorem windowOf_toCfg (w : WCfg) : windowOf (toCfg w) = w := by
  obtain ⟨s, b0, b1, b2⟩ := w
  rfl

/-- `toCfg` 出来的配置确实「装得进」三格窗口（两侧各 ≤ 1 格）。 -/
theorem toCfg_fits (w : WCfg) :
    (toCfg w).left.length ≤ 1 ∧ (toCfg w).right.length ≤ 1 := by
  obtain ⟨s, b0, b1, b2⟩ := w
  refine ⟨?_, ?_⟩ <;> simp [toCfg]

/-! ## §1 与 `DagSemantics.delta` 同一条 δ 的真 TM -/

/-- `Q = Γ = Bool`、`δ := DagSemantics.delta`、`accept = reject = true`
（与 `SpaceTime.demo` 是同一台机，这里自带一份方便展开）。 -/
def WDemo : TM Bool Bool where
  start := false
  accept := true
  reject := true
  blank := false
  inp := id
  δ := PvsNP.DagSemantics.delta

theorem WDemo_halted_iff (c : Cfg Bool Bool) : WDemo.halted c ↔ c.state = true := by
  obtain ⟨s, l, hd, r⟩ := c
  cases s <;> simp [TM.halted, WDemo]

/-! ## §2 头两侧各一格时的 `move` 窗口形（逐 Dir，逐项列清） -/

/-- 右移、右带 ≤ 1 格：`b0 ← 写符号`，`b1 ← 右邻居`，`b2 ← 空白`。 -/
theorem windowOf_move_right (s' : Bool) (l : List Bool) (a' : Bool) (r : List Bool)
    (hr : r.length ≤ 1) :
    windowOf (WDemo.move s' l a' r Dir.right) = ⟨s', a', r.getD 0 false, false⟩ := by
  cases r with
  | nil => rfl
  | cons b r' =>
    cases r' with
    | nil => rfl
    | cons c r'' =>
      simp only [List.length_cons] at hr
      omega

/-- 左移、左带 ≤ 1 格：`b0 ← 空白`，`b1 ← 左邻居`，`b2 ← 写符号`。 -/
theorem windowOf_move_left (s' : Bool) (l : List Bool) (a' : Bool) (r : List Bool)
    (hl : l.length ≤ 1) :
    windowOf (WDemo.move s' l a' r Dir.left) = ⟨s', false, l.getD 0 false, a'⟩ := by
  cases l with
  | nil => rfl
  | cons b l' =>
    cases l' with
    | nil => rfl
    | cons c l'' =>
      simp only [List.length_cons] at hl
      omega

/-- 不动：窗口原样（只换状态与写符号）。 -/
theorem windowOf_move_stay (s' : Bool) (l : List Bool) (a' : Bool) (r : List Bool) :
    windowOf (WDemo.move s' l a' r Dir.stay) = ⟨s', l.getD 0 false, a', r.getD 0 false⟩ :=
  rfl

/-! ## §3 一步对齐：`windowOf (TM.step c) = wstep (windowOf c)` -/

theorem windowOf_step (c : Cfg Bool Bool) (hstate : c.state = false)
    (hl : c.left.length ≤ 1) (hr : c.right.length ≤ 1) :
    windowOf (WDemo.step c) = wstep (windowOf c) := by
  obtain ⟨s, l, hd, r⟩ := c
  cases s
  · -- 未停机：`δ false hd = (true, ¬hd, left)`
    have hstep : WDemo.step ⟨false, l, hd, r⟩ = WDemo.move true l (!hd) r Dir.left := by
      have hh : ¬ WDemo.halted ⟨false, l, hd, r⟩ := by
        rw [WDemo_halted_iff]; simp
      rw [TM.step, ite_eq_right hh]
      rfl
    rw [hstep, windowOf_move_left true l (!hd) r hl]
    rfl
  · -- 与 `hstate` 矛盾
    exact absurd hstate (by simp)

/-- **验收 2：全带一致（编码层）**。 -/
theorem band_step_eq (c : Cfg Bool Bool) (hstate : c.state = false)
    (hl : c.left.length ≤ 1) (hr : c.right.length ≤ 1) :
    enc (windowOf (WDemo.step c)) = enc (wstep (windowOf c)) := by
  rw [windowOf_step c hstate hl hr]

/-- `enc` 单射落成「相等」：编码相等 ⇔ 窗口相等。 -/
theorem enc_eq_iff (a b : WCfg) : enc a = enc b ↔ a = b :=
  ⟨fun h => enc_injective h, fun h => h ▸ rfl⟩

/-- **验收 2′：编码相等 ⇒ 窗口逐位相等**（用单射，不是自己再拆一遍）。 -/
theorem band_step_eq_conv (c : Cfg Bool Bool) (hstate : c.state = false)
    (hl : c.left.length ≤ 1) (hr : c.right.length ≤ 1) :
    windowOf (WDemo.step c) = wstep (windowOf c) :=
  (enc_eq_iff _ _).mp (band_step_eq c hstate hl hr)

/-! ## §4 逐格版本：偏移 -1/0/+1 每格都对上 -/

theorem cellRel_mone {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    cellRel M ⟨s, l, a, r⟩ (-1) = l.getD 0 M.blank := by
  simpa using cellRel_neg M s l a r 0

theorem cellRel_one {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    cellRel M ⟨s, l, a, r⟩ 1 = r.getD 0 M.blank := by
  simpa using cellRel_pos M s l a r 0

/-- 偏移 `-1/0/+1` 的格子就是窗口的 `b0/b1/b2`（定义层面对齐）。 -/
theorem cellRel_window (c : Cfg Bool Bool) :
    cellRel WDemo c (-1) = (windowOf c).b0 ∧
    cellRel WDemo c 0 = (windowOf c).b1 ∧
    cellRel WDemo c 1 = (windowOf c).b2 := by
  obtain ⟨s, l, hd, r⟩ := c
  refine ⟨?_, ?_, ?_⟩
  · rw [cellRel_mone]; rfl
  · rw [cellRel_zero]; rfl
  · rw [cellRel_one]; rfl

/-- **验收 1（核心）**：走一步后，相对头偏移 `-1/0/+1` 的每一格 == `wstep` 新窗口的对应格。 -/
theorem cell_step_eq_TM (c : Cfg Bool Bool) (hstate : c.state = false)
    (hl : c.left.length ≤ 1) (hr : c.right.length ≤ 1) :
    cellRel WDemo (WDemo.step c) (-1) = (wstep (windowOf c)).b0 ∧
    cellRel WDemo (WDemo.step c) 0 = (wstep (windowOf c)).b1 ∧
    cellRel WDemo (WDemo.step c) 1 = (wstep (windowOf c)).b2 := by
  obtain ⟨h0, h1, h2⟩ := cellRel_window (WDemo.step c)
  have h := windowOf_step c hstate hl hr
  exact ⟨h0.trans (by rw [h]), h1.trans (by rw [h]), h2.trans (by rw [h])⟩

theorem WDemo_run_one (c : Cfg Bool Bool) : WDemo.run 1 c = WDemo.step c := rfl

/-- 头坐标：未停机时 δ 的方向恒为 `left`，一步后头在 `-1`。 -/
theorem headAt_one (c : Cfg Bool Bool) (hstate : c.state = false) :
    headAt WDemo c 1 = -1 := by
  obtain ⟨s, l, hd, r⟩ := c
  cases s
  · have hnh : ¬ WDemo.halted ⟨false, l, hd, r⟩ := by
      rw [WDemo_halted_iff]; simp
    show (if WDemo.halted ⟨false, l, hd, r⟩ then (0 : ℤ)
        else (0 : ℤ) + shift ((WDemo.δ false hd).2.2)) = -1
    rw [ite_eq_right hnh]
    rfl
  · exact absurd hstate (by simp)

/-- 卡面原话的 `cellAt 1` 版本：时刻 1、绝对坐标 `-2`、`-1`、`0` 三格 = 新窗口三格。 -/
theorem cellAt_one_eq_TM (c : Cfg Bool Bool) (hstate : c.state = false)
    (hl : c.left.length ≤ 1) (hr : c.right.length ≤ 1) :
    cellAt WDemo c 1 (-2) = (wstep (windowOf c)).b0 ∧
    cellAt WDemo c 1 (-1) = (wstep (windowOf c)).b1 ∧
    cellAt WDemo c 1 0 = (wstep (windowOf c)).b2 := by
  obtain ⟨hA, hB, hC⟩ := cell_step_eq_TM c hstate hl hr
  have h1 := headAt_one c hstate
  have e2 : ((-2 : ℤ) - headAt WDemo c 1) = -1 := by rw [h1]; norm_num
  have e1 : ((-1 : ℤ) - headAt WDemo c 1) = 0 := by rw [h1]; norm_num
  have e0 : ((0 : ℤ) - headAt WDemo c 1) = 1 := by rw [h1]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold cellAt; rw [e2, WDemo_run_one]; exact hA
  · unfold cellAt; rw [e1, WDemo_run_one]; exact hB
  · unfold cellAt; rw [e0, WDemo_run_one]; exact hC

/-! ## §5 边界反例：两处，方向各不相同 -/

/-- 停机边界：`TM.step` 冻住，`wstep` 还在动（状态位 `true → false`）。 -/
def haltCfg : Cfg Bool Bool := ⟨true, [], false, []⟩

theorem halted_mismatch : windowOf (WDemo.step haltCfg) ≠ wstep (windowOf haltCfg) := by
  decide

/-- 窗口边界：左带 2 格，左移把 `l[1]` 顶到头格，窗口（只有 `l[0]`）看不到它。 -/
def wideCfg : Cfg Bool Bool := ⟨false, [true, true], false, []⟩

theorem fits_boundary_mismatch : windowOf (WDemo.step wideCfg) ≠ wstep (windowOf wideCfg) := by
  decide

/-- 反例确实只踩了「长出窗口」这一条：`wideCfg` 的左带不满足 ≤ 1 格。 -/
theorem wideCfg_not_fits : ¬ wideCfg.left.length ≤ 1 := by
  decide

/-! ## §6 门数不变（接语义不偷偷加门） -/

theorem gates_still_nine : stepGate.gates.length = 9 := stepGate_size

theorem nine_ne_nineteen : (9 : ℕ) ≠ 19 := by decide

theorem nine_ne_ten : (9 : ℕ) ≠ 10 := by decide

/-! ## §7 数字 -/

/-- 一组装得进窗口的配置：状态 `false`、左 `true`、头 `true`、右 `false`。 -/
def wDemoCfg : Cfg Bool Bool := ⟨false, [true], true, [false]⟩

-- 装得进窗口 ⇒ 一步后两侧编码一致（应与下面两行输出相同）
#eval enc (windowOf (WDemo.step wDemoCfg))
#eval enc (wstep (windowOf wDemoCfg))
-- 边界反例的两侧编码（应不同：`[false,false,...]` vs `[...,false,true,...]`）
#eval enc (windowOf (WDemo.step wideCfg))
#eval enc (wstep (windowOf wideCfg))
-- 每格门数 / 对照 19 / 10
#eval (stepGate.gates.length, (9 : ℕ) == 19, (9 : ℕ) == 10)

end PvsNP.SpaceTimeSemantics

#print axioms PvsNP.SpaceTimeSemantics.windowOf_step
#print axioms PvsNP.SpaceTimeSemantics.band_step_eq
#print axioms PvsNP.SpaceTimeSemantics.band_step_eq_conv
#print axioms PvsNP.SpaceTimeSemantics.cell_step_eq_TM
#print axioms PvsNP.SpaceTimeSemantics.cellAt_one_eq_TM
#print axioms PvsNP.SpaceTimeSemantics.halted_mismatch
#print axioms PvsNP.SpaceTimeSemantics.fits_boundary_mismatch
#print axioms PvsNP.SpaceTimeSemantics.gates_still_nine
#print axioms PvsNP.SpaceTimeSemantics.nine_ne_nineteen
