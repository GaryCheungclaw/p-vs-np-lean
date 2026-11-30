/-
# L265 · `driverE`：正确停机语义（`done` 右看 4 格：本格 + 右 3 格）

**新文件**（不改任何已存在 `.lean`）。上游：L253 `compactDriver` + L259 `driver_run`。

## 为什么必须换机（NOTES_L259 §3.1）

L253 的 `done` 只**看一格**：读头空白 ⇒ 哨兵停机；否则 ⇒ 回 `pre` 再压一轮。
但一轮压实要求「本格 + 右 3 格全非空白」（`drv_round` 的前提），剩余行只有 1–3 格时
`done` 仍会回 `pre` 起一轮**非法**的压实 ⇒ 结果不可信。正确语义必须**右看 4 格**。

相位是 `CSt` 的字段 ⇒ 加相位就得换状态类型。本文件的新机 `driverE`：

* 状态类型 `CStE`（相位 `CPhE` = 原 6 相 + `chk` / `chkdec` / `back3`）；
* `pre..scan` 五相 δ 与 `compactDriver` **逐字相同**（单步引理为 `sed` 搬迁版）；
* `done`（非空白）→ `chk`；`chk` / `chkdec` 依次读右 3 格，任遇空白 ⇒ 哨兵停机；
* 四格全非空白 ⇒ `back3` 左移 3 格回行首 ⇒ `pre`（带不动、无写）；
* 于是「一轮」= `drvE_round`（`2|T|+11` 步到 `done`）+ 检查 8 步 = `2|T|+19` 步闭环。

交付：状态类型与机器、逐相位单步语义（旧相搬迁 + 新相 6 条）、
`drvE_end_halt`（4 格内有空白 ⇒ 4 步内进哨兵 = 正确停机）、
`drvE_chk_go` / `drvE_end_not_halted`（四格全非空白 ⇒ 8 步回 `pre`、不停机）。
-/

import PvsNP.MvFrontCompactDriver

namespace PvsNP
namespace MvFrontCompact

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option linter.unusedVariables false

/-! ## 1. 扩展机 `driverE` -/

/-- 扩展相位：原 6 相 + 停机检查 3 相（`chk` 读本格、`chkdec` 右移递减、`back3` 左移归位）。 -/
inductive CPhE
  | pre | up0 | up | back | scan | done
  | chk | chkdec | back3
  deriving DecidableEq, Repr

/-- 扩展机状态：相位 + 3 格延迟线（`d0` 最新、`d2` 最老）。 -/
structure CStE where
  ph : CPhE
  d0 : Option Bool
  d1 : Option Bool
  d2 : Option Bool
  deriving DecidableEq

/-- 哨兵终态（不可达；延迟线非空 ⇒ 与任何可达态都不同）。 -/
def sentinelE : CStE := ⟨CPhE.done, none, none, some true⟩

/-- **收尾机**：`pre..scan` 同 `compactTM`；`done` 改为「右看 4 格」的停机判据。

相位账（`done` 之后的 8 步）：
`done ─(非空白)→ chk ─(非空白)→ chkdec(some true) ─→ chkdec(some false) ─→ chkdec(none)
─→ back3(some true) ─→ back3(some false) ─→ back3(none) ─→ pre`，
三步右移、三步左移、零写，恰好读 `g0,g1,g2,g3` 后回行首。 -/
def driverE : TM CStE (Option Bool) where
  start := ⟨CPhE.pre, none, none, none⟩
  accept := sentinelE
  reject := sentinelE
  blank := none
  inp := fun b => some b
  δ := fun st g =>
    match st.ph with
    | CPhE.pre => (⟨CPhE.up0, none, none, none⟩, none, Dir.stay)
    | CPhE.up0 => (⟨CPhE.up, st.d0, st.d1, st.d2⟩, g, Dir.right)
    | CPhE.up =>
        if g = none then (⟨CPhE.back, st.d0, st.d1, st.d2⟩, g, Dir.stay)
        else (⟨CPhE.up, st.d0, st.d1, st.d2⟩, g, Dir.right)
    | CPhE.back => (⟨CPhE.scan, st.d0, st.d1, st.d2⟩, g, Dir.left)
    | CPhE.scan =>
        if g = none then (⟨CPhE.done, none, none, none⟩, st.d2, Dir.stay)
        else (⟨CPhE.scan, g, st.d0, st.d1⟩, st.d2, Dir.left)
    | CPhE.done =>
        if g = none then (sentinelE, g, Dir.stay)
        else (⟨CPhE.chk, none, none, none⟩, g, Dir.stay)
    | CPhE.chk =>
        if g = none then (sentinelE, g, Dir.stay)
        else (⟨CPhE.chkdec, some true, none, none⟩, g, Dir.right)
    | CPhE.chkdec =>
        if g = none then (sentinelE, g, Dir.stay)
        else if st.d0 = some true then
          (⟨CPhE.chkdec, some false, none, none⟩, g, Dir.right)
        else if st.d0 = some false then
          (⟨CPhE.chkdec, none, none, none⟩, g, Dir.right)
        else (⟨CPhE.back3, some true, none, none⟩, g, Dir.left)
    | CPhE.back3 =>
        if st.d0 = some true then
          (⟨CPhE.back3, some false, none, none⟩, g, Dir.left)
        else if st.d0 = some false then
          (⟨CPhE.back3, none, none, none⟩, g, Dir.left)
        else (⟨CPhE.pre, none, none, none⟩, g, Dir.stay)

/-! ## 2. 逐相位单步语义 -/

/-- 除哨兵外不停机。 -/
theorem drvE_not_halted (ph : CPhE) (d0 d1 d2 : Option Bool) (L : List (Option Bool))
    (g : Option Bool) (R : List (Option Bool))
    (h : (⟨ph, d0, d1, d2⟩ : CStE) ≠ sentinelE) :
    ¬ driverE.halted ⟨⟨ph, d0, d1, d2⟩, L, g, R⟩ := by
  rintro (h1 | h1)
  · exact h (h1 : _ = sentinelE)
  · exact h (h1 : _ = sentinelE)

/-- `pre` 一步：写界标，转 `up0`。 -/
theorem drvE_pre (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    driverE.step ⟨⟨CPhE.pre, d0, d1, d2⟩, L, g, R⟩
      = ⟨⟨CPhE.up0, none, none, none⟩, L, none, R⟩ := by
  have hnh := drvE_not_halted CPhE.pre d0 d1 d2 L g R (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ ⟨CPhE.pre, d0, d1, d2⟩ g
      = (⟨CPhE.up0, none, none, none⟩, none, Dir.stay) := by simp [driverE]
  rw [hδ]; rfl

/-- `up0` 一步：右移一格，转 `up`。 -/
theorem drvE_up0 (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) :
    driverE.step ⟨⟨CPhE.up0, d0, d1, d2⟩, L, g, g₁ :: R⟩
      = ⟨⟨CPhE.up, d0, d1, d2⟩, g :: L, g₁, R⟩ := by
  have hnh := drvE_not_halted CPhE.up0 d0 d1 d2 L g (g₁ :: R) (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ ⟨CPhE.up0, d0, d1, d2⟩ g
      = (⟨CPhE.up, d0, d1, d2⟩, g, Dir.right) := by simp [driverE]
  rw [hδ]; rfl

/-- `up` 一步（当前格非空白）：右移。 -/
theorem drvE_up_right (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) (hg : g ≠ none) :
    driverE.step ⟨⟨CPhE.up, d0, d1, d2⟩, L, g, g₁ :: R⟩
      = ⟨⟨CPhE.up, d0, d1, d2⟩, g :: L, g₁, R⟩ := by
  have hnh := drvE_not_halted CPhE.up d0 d1 d2 L g (g₁ :: R) (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ ⟨CPhE.up, d0, d1, d2⟩ g
      = (⟨CPhE.up, d0, d1, d2⟩, g, Dir.right) := by simp [driverE, hg]
  rw [hδ]; rfl

/-- `up` 一步（当前格空白）：原地转 `back`。 -/
theorem drvE_up_stop (d0 d1 d2 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    driverE.step ⟨⟨CPhE.up, d0, d1, d2⟩, L, none, R⟩
      = ⟨⟨CPhE.back, d0, d1, d2⟩, L, none, R⟩ := by
  have hnh := drvE_not_halted CPhE.up d0 d1 d2 L none R (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ ⟨CPhE.up, d0, d1, d2⟩ none
      = (⟨CPhE.back, d0, d1, d2⟩, none, Dir.stay) := by simp [driverE]
  rw [hδ]; rfl

/-- `back` 一步：左移一格，转 `scan`。 -/
theorem drvE_back (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (b : Option Bool)
    (g : Option Bool) (R : List (Option Bool)) :
    driverE.step ⟨⟨CPhE.back, d0, d1, d2⟩, b :: L, g, R⟩
      = ⟨⟨CPhE.scan, d0, d1, d2⟩, L, b, g :: R⟩ := by
  have hnh := drvE_not_halted CPhE.back d0 d1 d2 (b :: L) g R (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ ⟨CPhE.back, d0, d1, d2⟩ g
      = (⟨CPhE.scan, d0, d1, d2⟩, g, Dir.left) := by simp [driverE]
  rw [hδ]; rfl

/-- `scan` 一步（非界标）：写 `d2`，左移，延迟线推入 `g`。 -/
theorem drvE_scan_right (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (b : Option Bool)
    (R : List (Option Bool)) (g : Option Bool) (hg : g ≠ none) :
    driverE.step ⟨⟨CPhE.scan, d0, d1, d2⟩, b :: L, g, R⟩
      = ⟨⟨CPhE.scan, g, d0, d1⟩, L, b, d2 :: R⟩ := by
  have hnh := drvE_not_halted CPhE.scan d0 d1 d2 (b :: L) g R (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ ⟨CPhE.scan, d0, d1, d2⟩ g
      = (⟨CPhE.scan, g, d0, d1⟩, d2, Dir.left) := by simp [driverE, hg]
  rw [hδ]; rfl

/-- `scan` 收尾（界标）：写 `d2`，清延迟线，转 `done`（**不停机**）。 -/
theorem drvE_scan_stop (d0 d1 d2 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    driverE.step ⟨⟨CPhE.scan, d0, d1, d2⟩, L, none, R⟩
      = ⟨⟨CPhE.done, none, none, none⟩, L, d2, R⟩ := by
  have hnh := drvE_not_halted CPhE.scan d0 d1 d2 L none R (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ ⟨CPhE.scan, d0, d1, d2⟩ none
      = (⟨CPhE.done, none, none, none⟩, d2, Dir.stay) := by simp [driverE]
  rw [hδ]; rfl


/-! ## 3. `done` 相：两种出口 -/

/-- **`done` 非空白**：尚未定局，进 `chk` 复查 4 格。读头不动、不写带。 -/
theorem drvE_done_chk (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool))
    (hg : g ≠ none) :
    driverE.step ⟨⟨CPhE.done, none, none, none⟩, L, g, R⟩
      = ⟨⟨CPhE.chk, none, none, none⟩, L, g, R⟩ := by
  have hnh := drvE_not_halted CPhE.done none none none L g R (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ (⟨CPhE.done, none, none, none⟩ : CStE) g
      = (⟨CPhE.chk, none, none, none⟩, g, Dir.stay) := by simp [driverE, hg]
  rw [hδ]; rfl

/-- **`done` 空白**：进哨兵终态（正确停机）。 -/
theorem drvE_done_halt (L : List (Option Bool)) (R : List (Option Bool)) :
    driverE.step ⟨⟨CPhE.done, none, none, none⟩, L, none, R⟩
      = ⟨sentinelE, L, none, R⟩ := by
  have hδ : driverE.δ (⟨CPhE.done, none, none, none⟩ : CStE) none
      = (sentinelE, none, Dir.stay) := by simp [driverE, sentinelE]
  have hnh : ¬ driverE.halted ⟨⟨CPhE.done, none, none, none⟩, L, none, R⟩ :=
    drvE_not_halted CPhE.done none none none L none R (by simp [sentinelE])
  rw [TM.step, if_neg hnh, hδ]; rfl

/-! ### 3.1 `chk`：读本格，右移一格，装计数器 `d0 = some true` -/

/-- `chk` 遇空白 ⇒ 哨兵停机。 -/
theorem drvE_chk_halt (L : List (Option Bool)) (R : List (Option Bool)) :
    driverE.step ⟨⟨CPhE.chk, none, none, none⟩, L, none, R⟩
      = ⟨sentinelE, L, none, R⟩ := by
  have hδ : driverE.δ (⟨CPhE.chk, none, none, none⟩ : CStE) none
      = (sentinelE, none, Dir.stay) := by simp [driverE, sentinelE]
  have hnh : ¬ driverE.halted ⟨⟨CPhE.chk, none, none, none⟩, L, none, R⟩ :=
    drvE_not_halted CPhE.chk none none none L none R (by simp [sentinelE])
  rw [TM.step, if_neg hnh, hδ]; rfl

/-- `chk` 非空白 ⇒ 右移一格进 `chkdec`（计数器 = `some true`）。 -/
theorem drvE_chk_next (L : List (Option Bool)) (g g₁ : Option Bool) (R : List (Option Bool))
    (hg : g ≠ none) :
    driverE.step ⟨⟨CPhE.chk, none, none, none⟩, L, g, g₁ :: R⟩
      = ⟨⟨CPhE.chkdec, some true, none, none⟩, g :: L, g₁, R⟩ := by
  have hnh := drvE_not_halted CPhE.chk none none none L g (g₁ :: R) (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ (⟨CPhE.chk, none, none, none⟩ : CStE) g
      = (⟨CPhE.chkdec, some true, none, none⟩, g, Dir.right) := by
    simp [driverE, hg]
  rw [hδ]; rfl

/-! ### 3.2 `chkdec`：读一格、右移、计数器递减（`some true → some false → none`） -/

/-- `chkdec` 遇空白 ⇒ 哨兵停机（**核心的停机分支**）。 -/
theorem drvE_chkdec_halt (d0 d1 d2 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    driverE.step ⟨⟨CPhE.chkdec, d0, d1, d2⟩, L, none, R⟩
      = ⟨sentinelE, L, none, R⟩ := by
  have hδ : driverE.δ (⟨CPhE.chkdec, d0, d1, d2⟩ : CStE) none
      = (sentinelE, none, Dir.stay) := by simp [driverE, sentinelE]
  have hnh : ¬ driverE.halted ⟨⟨CPhE.chkdec, d0, d1, d2⟩, L, none, R⟩ :=
    drvE_not_halted CPhE.chkdec d0 d1 d2 L none R (by simp [sentinelE])
  rw [TM.step, if_neg hnh, hδ]; rfl

/-- `chkdec` 非空白、计数 `some true` ⇒ 右移、计数归 `some false`。 -/
theorem drvE_chkdec_right1 (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) (hg : g ≠ none) :
    driverE.step ⟨⟨CPhE.chkdec, some true, none, none⟩, L, g, g₁ :: R⟩
      = ⟨⟨CPhE.chkdec, some false, none, none⟩, g :: L, g₁, R⟩ := by
  have hnh := drvE_not_halted CPhE.chkdec (some true) none none L g (g₁ :: R)
    (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ (⟨CPhE.chkdec, some true, none, none⟩ : CStE) g
      = (⟨CPhE.chkdec, some false, none, none⟩, g, Dir.right) := by
    simp [driverE, hg]
  rw [hδ]; rfl

/-- `chkdec` 非空白、计数 `some false` ⇒ 右移、计数归 `none`。 -/
theorem drvE_chkdec_right2 (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) (hg : g ≠ none) :
    driverE.step ⟨⟨CPhE.chkdec, some false, none, none⟩, L, g, g₁ :: R⟩
      = ⟨⟨CPhE.chkdec, none, none, none⟩, g :: L, g₁, R⟩ := by
  have hnh := drvE_not_halted CPhE.chkdec (some false) none none L g (g₁ :: R)
    (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ (⟨CPhE.chkdec, some false, none, none⟩ : CStE) g
      = (⟨CPhE.chkdec, none, none, none⟩, g, Dir.right) := by
    simp [driverE, hg]
  rw [hδ]; rfl

/-- `chkdec` 非空白、计数已 `none` ⇒ 左移进 `back3`（4 格过检）。 -/
theorem drvE_chkdec_back3 (b : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) (hg : g ≠ none) :
    driverE.step ⟨⟨CPhE.chkdec, none, none, none⟩, b :: L, g, R⟩
      = ⟨⟨CPhE.back3, some true, none, none⟩, L, b, g :: R⟩ := by
  have hnh := drvE_not_halted CPhE.chkdec none none none (b :: L) g R (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ (⟨CPhE.chkdec, none, none, none⟩ : CStE) g
      = (⟨CPhE.back3, some true, none, none⟩, g, Dir.left) := by
    simp [driverE, hg]
  rw [hδ]; rfl

/-! ### 3.3 `back3`：左移 3 格回行首，然后放手回 `pre` -/

/-- `back3` 计数 `some true` ⇒ 左移，计数归 `some false`。 -/
theorem drvE_back3_left1 (b : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    driverE.step ⟨⟨CPhE.back3, some true, none, none⟩, b :: L, g, R⟩
      = ⟨⟨CPhE.back3, some false, none, none⟩, L, b, g :: R⟩ := by
  have hnh := drvE_not_halted CPhE.back3 (some true) none none (b :: L) g R
    (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ (⟨CPhE.back3, some true, none, none⟩ : CStE) g
      = (⟨CPhE.back3, some false, none, none⟩, g, Dir.left) := by
    simp [driverE]
  rw [hδ]; rfl

/-- `back3` 计数 `some false` ⇒ 左移，计数归 `none`。 -/
theorem drvE_back3_left2 (b : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    driverE.step ⟨⟨CPhE.back3, some false, none, none⟩, b :: L, g, R⟩
      = ⟨⟨CPhE.back3, none, none, none⟩, L, b, g :: R⟩ := by
  have hnh := drvE_not_halted CPhE.back3 (some false) none none (b :: L) g R
    (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ (⟨CPhE.back3, some false, none, none⟩ : CStE) g
      = (⟨CPhE.back3, none, none, none⟩, g, Dir.left) := by
    simp [driverE]
  rw [hδ]; rfl

/-- `back3` 计数 `none` ⇒ 回 `pre`（一轮真正闭合）。 -/
theorem drvE_back3_go (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    driverE.step ⟨⟨CPhE.back3, none, none, none⟩, L, g, R⟩
      = ⟨⟨CPhE.pre, none, none, none⟩, L, g, R⟩ := by
  have hnh := drvE_not_halted CPhE.back3 none none none L g R (by simp [sentinelE])
  rw [TM.step, if_neg hnh]
  have hδ : driverE.δ (⟨CPhE.back3, none, none, none⟩ : CStE) g
      = (⟨CPhE.pre, none, none, none⟩, g, Dir.stay) := by
    simp [driverE]
  rw [hδ]; rfl

/-! ## 4. `up` 相带尾随空白（跨轮必需的一般化） -/

/-- `up` 相在**非空白段** `R` 上前进、停在第一个空白处；空白之后是任意 `P`。
（L241 `up_run` 的 `P = []` 特例；跨轮时一轮出口必带空白，故必须一般化。） -/
theorem drvE_up (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool))
    (P : List (Option Bool)) (hg : g ≠ none) (hR : ∀ x ∈ R, x ≠ none) :
    driverE.run (R.length + 1) ⟨⟨CPhE.up, none, none, none⟩, L, g, R ++ none :: P⟩
      = ⟨⟨CPhE.up, none, none, none⟩, R.reverse ++ (g :: L), none, P⟩ := by
  induction R generalizing L g with
  | nil =>
      rw [show ([] : List (Option Bool)).length + 1 = 1 from rfl]
      rw [show ([] ++ none :: P : List (Option Bool)) = none :: P from rfl]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [drvE_up_right none none none L g none P hg]
      rfl
  | cons g₁ R' ih =>
      rw [show (g₁ :: R').length + 1 = (R'.length + 1) + 1 from by simp, TM.run]
      simp only [List.cons_append]
      rw [drvE_up_right none none none L g g₁ (R' ++ none :: P) hg]
      rw [ih (L := g :: L) (g := g₁) (hR g₁ (by simp))
            (fun x hx => hR x (List.mem_cons_of_mem g₁ hx))]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 5. `scan_go`（驱动机版；`r` 任意） -/

/-- `scan` 相 `run` 闭式：`|A|+2` 步走完向左扫，出口 `done`（延迟线清空）。 -/
theorem drvE_scan (A : List (Option Bool)) (g : Option Bool) (d0 d1 d2 : Option Bool)
    (r : List (Option Bool)) (hg : g ≠ none) (hA : ∀ x ∈ A, x ≠ none) :
    driverE.run (A.length + 2) ⟨⟨CPhE.scan, d0, d1, d2⟩, A ++ [none], g, r⟩
      = ⟨⟨CPhE.done, none, none, none⟩, [], scanHead A g d0 d1 d2,
          scanRight A g d0 d1 d2 r⟩ := by
  induction A generalizing g d0 d1 d2 r with
  | nil =>
      rw [show ([].length + 2) = 1 + 1 from rfl, TM.run]
      rw [show ([] : List (Option Bool)) ++ [none] = none :: [] from rfl]
      rw [drvE_scan_right d0 d1 d2 [] none r g hg]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [drvE_scan_stop g d0 d1 [] (d2 :: r)]
      rfl
  | cons a A' ih =>
      rw [show (a :: A').length + 2 = (A'.length + 2) + 1 from by simp, TM.run]
      rw [show (a :: A') ++ [none] = a :: (A' ++ [none]) from rfl]
      rw [drvE_scan_right d0 d1 d2 (A' ++ [none]) a r g hg]
      rw [ih (g := a) (d0 := g) (d1 := d0) (d2 := d1) (r := d2 :: r)
            (hA a (by simp)) (fun x hx => hA x (List.mem_cons_of_mem a hx))]
      rfl

/-! ## 6. 单轮：`pre ▸ up0 ▸ up ▸ back ▸ scan ▸ done` -/

/-- `pre` + `up0` 两步：写界标并进 `up` 相。 -/
theorem drvE_pre_up0 (x y : Option Bool) (R : List (Option Bool)) :
    driverE.run 2 ⟨⟨CPhE.pre, none, none, none⟩, [], x, y :: R⟩
      = ⟨⟨CPhE.up, none, none, none⟩, [none], y, R⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
  rw [drvE_pre none none none [] x (y :: R)]
  rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
  rw [drvE_up0 none none none [] none y R]
  rfl

/-- **单轮 `run` 闭式（驱动机版，带尾随段 `P`）**：
入口行 `a::b::c::d::T.reverse`（全非空白）后跟一个空白再跟任意 `P`；
`2|T|+11` 步后：相位 `next`（**不停机**）、左带空、读头回行首、
行首格 = `d`（第 4 格）、右带 = `T.reverse ++ none⁴ ++ P`（整行左移 3 格、尾补 4 空）。 -/
theorem drvE_round (a b c d : Option Bool) (T P : List (Option Bool))
    (ha : a ≠ none) (hb : b ≠ none) (hc : c ≠ none) (hd : d ≠ none)
    (hT : ∀ z ∈ T, z ≠ none) :
    driverE.run (2 * T.length + 11)
        ⟨⟨CPhE.pre, none, none, none⟩, [], a, b :: c :: d :: (T.reverse ++ none :: P)⟩
      = ⟨⟨CPhE.done, none, none, none⟩, [], d, T.reverse ++ none :: none :: none :: none :: P⟩ := by
  have r1 : ∀ c : Cfg CStE (Option Bool), driverE.run 1 c = driverE.step c :=
    fun c => rfl
  cases T with
  | nil =>
      -- 行 = a::b::c::d，共 10 步 = 2 + 2 + 1 + 1 + 4
      simp only [List.reverse_nil, List.nil_append]
      rw [show 2 * ([] : List (Option Bool)).length + 11 = 2 + (3 + (1 + (1 + 4))) from rfl]
      rw [TM.run_add, TM.run_add, TM.run_add, TM.run_add]
      rw [r1, r1]
      rw [drvE_pre_up0 a b (c :: d :: (none :: P))]
      rw [show (c :: d :: (none :: P) : List (Option Bool)) = (c :: d :: []) ++ none :: P
            from rfl]
      rw [show (3 : ℕ) = (c :: d :: ([] : List (Option Bool))).length + 1 from rfl]
      rw [drvE_up [none] b (c :: d :: []) P hb (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hc
            · exact hd)]
      rw [show (c :: d :: ([] : List (Option Bool))).reverse ++ (b :: [none])
            = d :: (c :: (b :: [none])) from rfl]
      rw [drvE_up_stop none none none (d :: c :: b :: [none]) P]
      rw [drvE_back none none none (c :: b :: [none]) d none P]
      rw [show (c :: b :: [none] : List (Option Bool)) = (c :: b :: []) ++ [none] from rfl]
      rw [show (4 : ℕ) = (c :: b :: ([] : List (Option Bool))).length + 2 from rfl]
      rw [drvE_scan (c :: b :: []) d none none none (none :: P) hd (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hc
            · exact hb)]
      simp [scanHead, scanRight]
  | cons y Y' =>
      have hYhead : y ≠ none := hT y (by simp)
      rw [show 2 * (y :: Y').length + 11 = 2 + ((Y'.length + 4) + (1 + (1 + (Y'.length + 5))))
            from by simp; omega]
      rw [TM.run_add, TM.run_add, TM.run_add, TM.run_add]
      rw [r1, r1]
      rw [drvE_pre_up0 a b (c :: d :: ((y :: Y').reverse ++ none :: P))]
      rw [show (c :: d :: ((y :: Y').reverse ++ none :: P) : List (Option Bool))
            = (c :: d :: (y :: Y').reverse) ++ none :: P from rfl]
      have hnb2 : ∀ z ∈ (c :: d :: (y :: Y').reverse), z ≠ none := by
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz'
        · exact hc
        · exact hd
        · exact hT z (by simpa [List.mem_reverse, or_comm] using hz')
      rw [show Y'.length + 4 = (c :: d :: (y :: Y').reverse).length + 1 from by simp]
      rw [drvE_up [none] b (c :: d :: (y :: Y').reverse) P hb hnb2]
      rw [show (c :: d :: (y :: Y').reverse).reverse ++ (b :: [none])
            = y :: (Y' ++ [d, c, b, none]) from by
            rw [show (c :: d :: (y :: Y').reverse).reverse
                  = (y :: Y') ++ [d, c] from by
                  simp [List.reverse_cons, List.reverse_append, List.append_assoc]]
            simp [List.append_assoc]]
      rw [drvE_up_stop none none none (y :: (Y' ++ [d, c, b, none])) P]
      rw [drvE_back none none none (Y' ++ [d, c, b, none]) y none P]
      have hA : ∀ x ∈ (Y' ++ [d, c, b]), x ≠ none := by
        intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx' | rfl | rfl | rfl
        · exact hT x (by simp [hx'])
        · exact hd
        · exact hc
        · exact hb
      rw [show (Y' ++ [d, c, b, none] : List (Option Bool)) = (Y' ++ [d, c, b]) ++ [none]
            from by simp [List.append_assoc]]
      rw [show Y'.length + 5 = (Y' ++ [d, c, b]).length + 2 from by simp]
      rw [drvE_scan (Y' ++ [d, c, b]) y none none none (none :: P) hYhead hA]
      rw [scanHead_tail3 Y' d c b y none none none]
      rw [scanRight_tail3 Y' d c b y none none none (none :: P)]
      simp [List.reverse_cons, List.append_assoc]


/-! ## 7. 收尾：右看 4 格（本格 + 右 3 格） -/

/-- `run 2` 的具体展开（尾两步消歧用；定义相等）。 -/
theorem drvE_run_two (c : Cfg CStE (Option Bool)) :
    driverE.run 2 c = driverE.step (driverE.step c) := rfl

/-- **`run` 的前 3 步 + 后 2 步分解**（`8 = 3 + (1 + 2 + 2)` 的实用形式）。 -/
theorem drvE_run_eight_split (c : Cfg CStE (Option Bool)) :
    driverE.run 8 c
      = driverE.run 2 (driverE.run 2 (driverE.step (driverE.run 3 c))) := by
  rw [show (8 : ℕ) = 3 + 5 from rfl, TM.run_add]
  rw [show (5 : ℕ) = 2 + 3 from rfl, TM.run_add]
  rw [show (3 : ℕ) = 1 + 2 from rfl, TM.run_add]
  rfl

/-- **4 格全非空白 ⇒ 8 步回 `pre`**：三步右移、三步左移、零写，
读头回行首、带不动、延迟线清空 ⇒ 可迭代。 -/
theorem drvE_chk_go (g0 g1 g2 g3 : Option Bool) (L R : List (Option Bool))
    (h0 : g0 ≠ none) (h1 : g1 ≠ none) (h2 : g2 ≠ none) (h3 : g3 ≠ none) :
    driverE.run 8 ⟨⟨CPhE.done, none, none, none⟩, L, g0, g1 :: g2 :: g3 :: R⟩
      = ⟨⟨CPhE.pre, none, none, none⟩, L, g0, g1 :: g2 :: g3 :: R⟩ := by
  have r1 : ∀ c : Cfg CStE (Option Bool), driverE.run 1 c = driverE.step c := fun c => rfl
  rw [show (8 : ℕ) = 1 + 7 from rfl, TM.run_add, r1,
      drvE_done_chk L g0 (g1 :: g2 :: g3 :: R) h0]
  rw [show (7 : ℕ) = 1 + 6 from rfl, TM.run_add, r1,
      drvE_chk_next L g0 g1 (g2 :: g3 :: R) h0]
  rw [show (6 : ℕ) = 1 + 5 from rfl, TM.run_add, r1,
      drvE_chkdec_right1 (g0 :: L) g1 g2 (g3 :: R) h1]
  rw [show (5 : ℕ) = 1 + 4 from rfl, TM.run_add, r1,
      drvE_chkdec_right2 (g1 :: g0 :: L) g2 g3 R h2]
  rw [show (4 : ℕ) = 1 + 3 from rfl, TM.run_add, r1,
      drvE_chkdec_back3 g2 (g1 :: g0 :: L) g3 R h3]
  rw [show (3 : ℕ) = 1 + 2 from rfl, TM.run_add, r1,
      drvE_back3_left1 g1 (g0 :: L) g2 (g3 :: R)]
  rw [drvE_run_two]
  rw [drvE_back3_left2 g0 L g1 (g2 :: g3 :: R)]
  rw [drvE_back3_go L g0 (g1 :: g2 :: g3 :: R)]

/-- **剩余不足 4 格 ⇒ 正确停机**：4 格（本格 `g0` + 右 3 格）里有空白，
则 `5` 步之内进哨兵、`driverE.halted` 成立 —— 不再起非法的压实轮。 -/
theorem drvE_end_halt (g0 g1 g2 g3 : Option Bool) (L R : List (Option Bool))
    (h : g0 = none ∨ g1 = none ∨ g2 = none ∨ g3 = none) :
    driverE.halted
      (driverE.run 5 ⟨⟨CPhE.done, none, none, none⟩, L, g0, g1 :: g2 :: g3 :: R⟩) := by
  have r1 : ∀ c : Cfg CStE (Option Bool), driverE.run 1 c = driverE.step c := fun c => rfl
  by_cases h0 : g0 = none
  · subst h0
    rw [show (5 : ℕ) = 1 + 4 from rfl, TM.run_add, r1,
        drvE_done_halt L (g1 :: g2 :: g3 :: R)]
    rw [TM.run_of_halted driverE (Or.inl rfl) 4]
    exact Or.inl rfl
  · by_cases h1 : g1 = none
    · subst h1
      rw [show (5 : ℕ) = 1 + 4 from rfl, TM.run_add, r1,
          drvE_done_chk L g0 (none :: g2 :: g3 :: R) h0]
      rw [show (4 : ℕ) = 1 + 3 from rfl, TM.run_add, r1,
          drvE_chk_next L g0 none (g2 :: g3 :: R) h0]
      rw [show (3 : ℕ) = 1 + 2 from rfl, TM.run_add, r1,
          drvE_chkdec_halt (some true) none none (g0 :: L) (g2 :: g3 :: R)]
      rw [TM.run_of_halted driverE (Or.inl rfl) 2]
      exact Or.inl rfl
    · by_cases h2 : g2 = none
      · subst h2
        rw [show (5 : ℕ) = 1 + 4 from rfl, TM.run_add, r1,
            drvE_done_chk L g0 (g1 :: none :: g3 :: R) h0]
        rw [show (4 : ℕ) = 1 + 3 from rfl, TM.run_add, r1,
            drvE_chk_next L g0 g1 (none :: g3 :: R) h0]
        rw [show (3 : ℕ) = 1 + 2 from rfl, TM.run_add, r1,
            drvE_chkdec_right1 (g0 :: L) g1 none (g3 :: R) h1]
        rw [drvE_run_two]
        rw [drvE_chkdec_halt (some false) none none (g1 :: g0 :: L) (g3 :: R)]
        rw [TM.step_of_halted driverE (Or.inl rfl)]
        exact Or.inl rfl
      · have h3 : g3 = none := by
          rcases h with h | h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact absurd h h2
          · exact h
        subst h3
        rw [show (5 : ℕ) = 1 + 4 from rfl, TM.run_add, r1,
            drvE_done_chk L g0 (g1 :: g2 :: none :: R) h0]
        rw [show (4 : ℕ) = 1 + 3 from rfl, TM.run_add, r1,
            drvE_chk_next L g0 g1 (g2 :: none :: R) h0]
        rw [show (3 : ℕ) = 1 + 2 from rfl, TM.run_add, r1,
            drvE_chkdec_right1 (g0 :: L) g1 g2 (none :: R) h1]
        rw [drvE_run_two]
        rw [drvE_chkdec_right2 (g1 :: g0 :: L) g2 none R h2]
        rw [drvE_chkdec_halt none none none (g2 :: g1 :: g0 :: L) R]
        exact Or.inl rfl

/-- **四格全非空白 ⇒ 不停机**（`drvE_chk_go` + `pre ≠ sentinel` 的直接推论）。 -/
theorem drvE_end_not_halted (g0 g1 g2 g3 : Option Bool) (L R : List (Option Bool))
    (h0 : g0 ≠ none) (h1 : g1 ≠ none) (h2 : g2 ≠ none) (h3 : g3 ≠ none) :
    ¬ driverE.halted
      (driverE.run 8 ⟨⟨CPhE.done, none, none, none⟩, L, g0, g1 :: g2 :: g3 :: R⟩) := by
  rw [drvE_chk_go g0 g1 g2 g3 L R h0 h1 h2 h3]
  exact drvE_not_halted CPhE.pre none none none L g0 (g1 :: g2 :: g3 :: R)
    (by simp [sentinelE])

/-! ## 8. 整轮闭环：`drvE_round` + 右看 4 格 = `2|T|+19` 步（可迭代） -/

/-- **整轮闭环（可迭代）**：入口行 `a b c d`、其后是 `T = T'' ++ [z,y,x]`（全非空白）
⇒ `2|T|+19` 步后回 `pre`、读头在新行首（原第 4 格 `d`）、右带 = `T.reverse ++ none⁴ ++ P`
（整行左移 3 格、尾补 4 空）。⇒ 与 L259 `driver_run` 的归纳形状一致，
只需把每轮成本 `2|T|+12` 换成 `2|T|+19`。 -/
theorem drvE_cycle (a b c d x y z : Option Bool) (T'' P : List (Option Bool))
    (ha : a ≠ none) (hb : b ≠ none) (hc : c ≠ none) (hd : d ≠ none)
    (hx : x ≠ none) (hy : y ≠ none) (hz : z ≠ none)
    (hT : ∀ w ∈ T'', w ≠ none) :
    driverE.run (2 * (T'' ++ [z, y, x]).length + 19)
        ⟨⟨CPhE.pre, none, none, none⟩, [],
          a, b :: c :: d :: (x :: y :: z :: (T''.reverse ++ none :: P))⟩
      = ⟨⟨CPhE.pre, none, none, none⟩, [], d,
          x :: y :: z :: (T''.reverse ++ none :: none :: none :: none :: P)⟩ := by
  have hT3 : ∀ w ∈ (T'' ++ [z, y, x]), w ≠ none := by
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | rfl | rfl | rfl
    · exact hT w hw
    · exact hz
    · exact hy
    · exact hx
  have hrev : (T'' ++ [z, y, x]).reverse = x :: y :: z :: T''.reverse := by
    simp [List.reverse_append]
  rw [show 2 * (T'' ++ [z, y, x]).length + 19
        = (2 * (T'' ++ [z, y, x]).length + 11) + 8 from by ring, TM.run_add]
  rw [show (x :: y :: z :: (T''.reverse ++ none :: P))
        = (T'' ++ [z, y, x]).reverse ++ none :: P from by rw [hrev]; simp]
  rw [drvE_round a b c d (T'' ++ [z, y, x]) P ha hb hc hd hT3]
  rw [show (T'' ++ [z, y, x]).reverse ++ none :: none :: none :: none :: P
        = x :: y :: z :: (T''.reverse ++ none :: none :: none :: none :: P) from by
        rw [hrev]; simp]
  rw [drvE_chk_go d x y z [] (T''.reverse ++ none :: none :: none :: none :: P) hd hx hy hz]

/-- 一轮 `2n+19 ≤ 2(n+10)²`（步数账；`n = |T|`）。 -/
theorem drvE_cycle_cost (n : ℕ) : 2 * n + 19 ≤ 2 * (n + 10) ^ 2 := by
  nlinarith [Nat.zero_le n]

end MvFrontCompact
end PvsNP

#print axioms PvsNP.MvFrontCompact.drvE_not_halted
#print axioms PvsNP.MvFrontCompact.drvE_pre
#print axioms PvsNP.MvFrontCompact.drvE_up0
#print axioms PvsNP.MvFrontCompact.drvE_up_right
#print axioms PvsNP.MvFrontCompact.drvE_up_stop
#print axioms PvsNP.MvFrontCompact.drvE_back
#print axioms PvsNP.MvFrontCompact.drvE_scan_right
#print axioms PvsNP.MvFrontCompact.drvE_scan_stop
#print axioms PvsNP.MvFrontCompact.drvE_done_chk
#print axioms PvsNP.MvFrontCompact.drvE_done_halt
#print axioms PvsNP.MvFrontCompact.drvE_chk_halt
#print axioms PvsNP.MvFrontCompact.drvE_chk_next
#print axioms PvsNP.MvFrontCompact.drvE_chkdec_halt
#print axioms PvsNP.MvFrontCompact.drvE_chkdec_right1
#print axioms PvsNP.MvFrontCompact.drvE_chkdec_right2
#print axioms PvsNP.MvFrontCompact.drvE_chkdec_back3
#print axioms PvsNP.MvFrontCompact.drvE_back3_left1
#print axioms PvsNP.MvFrontCompact.drvE_back3_left2
#print axioms PvsNP.MvFrontCompact.drvE_back3_go
#print axioms PvsNP.MvFrontCompact.drvE_up
#print axioms PvsNP.MvFrontCompact.drvE_scan
#print axioms PvsNP.MvFrontCompact.drvE_pre_up0
#print axioms PvsNP.MvFrontCompact.drvE_round
#print axioms PvsNP.MvFrontCompact.drvE_run_two
#print axioms PvsNP.MvFrontCompact.drvE_chk_go
#print axioms PvsNP.MvFrontCompact.drvE_end_halt
#print axioms PvsNP.MvFrontCompact.drvE_end_not_halted
#print axioms PvsNP.MvFrontCompact.drvE_cycle
#print axioms PvsNP.MvFrontCompact.drvE_cycle_cost
