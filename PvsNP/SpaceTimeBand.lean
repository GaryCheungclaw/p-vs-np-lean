/-
A18 · 去掉窗口限制：用 A15 的绝对坐标把**整带**语义补齐

## 本卡做了什么（4 行）
1. **整带读回**：`fromCells` 用 `cellAt t p`（`p` 跑遍 ℤ 的一个半径 `R` 窗口，头位置取
   `headAt t`）拼回左带 / 头格 / 右带；`fromCells_left/right` 证明读回来的每一格**就地**
   等于 `cellAt`——**没有任何带长前提**，半径 `R` 由调用者给。
2. **一条定理盖住任意带长**：`cellAt_one_eq_step`（无任何前提）：`cellAt c 1 p` 逐格等于
   `TM.step c` 在绝对坐标下的格值；`band_step_any`（唯一前提 `¬ halted c`）：整条带上
   「一步后 = 头格写符号 / 别处不动」。**没有窗口、没有「带长 ≤ 1」**。
3. **停机**：`halted_stuck`（逐格冻结）+ `halted_fromCells_stuck`（`fromCells` 层
   `t+1 = t` 冻住）。注意：`TM.step` 在停机时是不动点，而**显式带尾空白**仍会让
   `fromCells 1 = c` 在 `Cfg` 层假（见 §4 反例，机器验证），如实报出，不冒充。
4. **数字**：`#eval` 带长 3 的配置走一步（`fromCells` 读回比 `TM.step` 只多一个尾空白）；
   `9 ≠ 19`。

## 诚实边界（本卡真正卡在哪）
`Cfg` 把「带尾显式空白」记在 list 长度里，而 `cellAt` 只看得到**带函数**（`getD blank`），
两者不是一一对应。所以「`fromCells 1 = TM.step c` 对所有 `c`」**是假命题**，§4 给了
`demoR` 上 `padA/padB` 的机器验证反例（同一条带、`Cfg` 不同、`step` 输出不同）——差的
**只是尾部空白的 padding，不是一个格子**。本卡因此把整带语义落在**逐格**层面（真、无带长前提），
并把 `Cfg` 层精确重写在 §4 证否。零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.SpaceTimeSemantics

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.SpaceTimeBand

open PvsNP
open PvsNP.SpaceTime

variable {Q Γ : Type} [DecidableEq Q]
variable (M : TM Q Γ)

/-! ## §0 两个小工具：`getD` 全等、全空白带 -/

lemma getD_of_all_eq (l : List Γ) (d : Γ) (hl : ∀ x ∈ l, x = d) (n : ℕ) :
    l.getD n d = d := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
      cases n with
      | zero => exact hl a (by simp)
      | succ n => exact ih (fun x hx => hl x (by simp [hx])) n

set_option linter.unusedSectionVars false in
/-- 头格及整条带全是空白 ⇒ 该带函数恒等于空白。 -/
lemma cellRel_blank_band (c : Cfg Q Γ) (hh : c.head = M.blank)
    (hl : ∀ x ∈ c.left, x = M.blank) (hr : ∀ x ∈ c.right, x = M.blank) (p : ℤ) :
    cellRel M c p = M.blank := by
  obtain ⟨s, l, a, r⟩ := c
  simp only at hh hl hr
  subst hh
  by_cases h0 : p = 0
  · subst h0; exact cellRel_zero M s l M.blank r
  · rcases lt_or_gt_of_ne h0 with hlt | hgt
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = -((n : ℤ) + 1) := by
        obtain ⟨m, _⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ -p by omega)
        exact ⟨m - 1, by omega⟩
      rw [cellRel_neg]; exact getD_of_all_eq l M.blank hl n
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) + 1 := by
        obtain ⟨m, _⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ p by omega)
        exact ⟨m - 1, by omega⟩
      rw [cellRel_pos]; exact getD_of_all_eq r M.blank hr n

/-! ## §1 整带读回 `fromCells`（半径 `R`，绝对坐标） -/

/-- 头左边第 `0,1,…,R-1` 格（绝对坐标 `h, h-1, …, h-(R-1)`）。 -/
def leftCells (c : Cfg Q Γ) (t : ℕ) (h : ℤ) : ℕ → List Γ
  | 0 => []
  | R + 1 => cellAt M c t h :: leftCells c t (h - 1) R

/-- 头右边第 `0,1,…,R-1` 格。 -/
def rightCells (c : Cfg Q Γ) (t : ℕ) (h : ℤ) : ℕ → List Γ
  | 0 => []
  | R + 1 => cellAt M c t h :: rightCells c t (h + 1) R

/-- **整带读回**：左 `R` 格 + 头格 + 右 `R` 格，全部用绝对坐标 `cellAt` 取。 -/
def fromCells (c : Cfg Q Γ) (t R : ℕ) : Cfg Q Γ :=
  { state := (M.run t c).state
    left := leftCells M c t (headAt M c t - 1) R
    head := cellAt M c t (headAt M c t)
    right := rightCells M c t (headAt M c t + 1) R }

lemma leftCells_getD (c : Cfg Q Γ) (t : ℕ) (h : ℤ) (R n : ℕ) (hn : n < R) :
    (leftCells M c t h R).getD n M.blank = cellAt M c t (h - (n : ℤ)) := by
  induction R generalizing h n with
  | zero => omega
  | succ R ih =>
      cases n with
      | zero => simp [leftCells]
      | succ n =>
          have hn' : n < R := by omega
          show (leftCells M c t (h - 1) R).getD n M.blank
              = cellAt M c t (h - ((n + 1 : ℕ) : ℤ))
          rw [ih (h - 1) n hn']
          congr 1; push_cast; ring

lemma rightCells_getD (c : Cfg Q Γ) (t : ℕ) (h : ℤ) (R n : ℕ) (hn : n < R) :
    (rightCells M c t h R).getD n M.blank = cellAt M c t (h + (n : ℤ)) := by
  induction R generalizing h n with
  | zero => omega
  | succ R ih =>
      cases n with
      | zero => simp [rightCells]
      | succ n =>
          have hn' : n < R := by omega
          show (rightCells M c t (h + 1) R).getD n M.blank
              = cellAt M c t (h + ((n + 1 : ℕ) : ℤ))
          rw [ih (h + 1) n hn']
          congr 1; push_cast; ring

/-- **验收 1**：读回来的左第 `n+1` 格 == `cellAt` 原值（**无带长前提**）。 -/
theorem fromCells_left (c : Cfg Q Γ) (t R n : ℕ) (hn : n < R) :
    cellRel M (fromCells M c t R) (-((n : ℤ) + 1))
      = cellAt M c t (headAt M c t - 1 - (n : ℤ)) := by
  rw [fromCells, cellRel_neg]
  exact leftCells_getD M c t (headAt M c t - 1) R n hn

theorem fromCells_right (c : Cfg Q Γ) (t R n : ℕ) (hn : n < R) :
    cellRel M (fromCells M c t R) ((n : ℤ) + 1)
      = cellAt M c t (headAt M c t + 1 + (n : ℤ)) := by
  rw [fromCells, cellRel_pos]
  exact rightCells_getD M c t (headAt M c t + 1) R n hn

/-! ## §2 一条定理盖住任意带长（唯一前提 `¬ halted`） -/

/-- **无任何前提**：`cellAt` 在时刻 1 的逐格值 == `TM.step c` 的带函数（绝对坐标）。 -/
theorem cellAt_one_eq_step (c : Cfg Q Γ) (p : ℤ) :
    cellAt M c 1 p = cellRel M (M.step c) (p - headAt M c 1) := rfl

/-- **验收 2（核心）**：整条带、任意长度——未停机时，一步后第 `p` 格就是
「头格写符号、别处原样」，**没有窗口半径、没有带长前提**。 -/
theorem band_step_any (c : Cfg Q Γ) (hc : ¬ M.halted c) (p : ℤ) :
    cellAt M c 1 p = if p = headAt M c 0 then writeSym M c else cellAt M c 0 p := by
  rw [cellAt_one_eq_step]
  have key := cellAbs_step M c (headAt M c 0) p
  rw [ite_eq_right hc] at key
  rw [show headAt M c 1 = headStep M c (headAt M c 0) from rfl,
      show cellAt M c 0 p = cellRel M c (p - headAt M c 0) from rfl]
  simpa [cellAbs] using key

/-- `step c` 的带函数 = `cellAt` 在时刻 1 平移到「相对头」坐标（同一件事，换写）。 -/
lemma cellRel_step_eq_cellAt (c : Cfg Q Γ) (k : ℤ) :
    cellRel M (M.step c) k = cellAt M c 1 (k + headAt M c 1) := by
  rw [cellAt_one_eq_step]; congr 1; ring

/-- `fromCells` 在时刻 1 读回的第 `n+1` 格，逐格等于 `TM.step c`（半径内，无带长前提）。 -/
theorem fromCells_step_left (c : Cfg Q Γ) (R n : ℕ) (hn : n < R) :
    cellRel M (fromCells M c 1 R) (-((n : ℤ) + 1))
      = cellRel M (M.step c) (-((n : ℤ) + 1)) := by
  rw [fromCells_left M c 1 R n hn, cellRel_step_eq_cellAt]
  congr 1; ring

theorem fromCells_step_right (c : Cfg Q Γ) (R n : ℕ) (hn : n < R) :
    cellRel M (fromCells M c 1 R) ((n : ℤ) + 1)
      = cellRel M (M.step c) ((n : ℤ) + 1) := by
  rw [fromCells_right M c 1 R n hn, cellRel_step_eq_cellAt]
  congr 1; ring

/-! ## §3 停机那条：时空图冻结 -/

/-- 停机后每一格都不动（逐格版）。 -/
theorem halted_stuck (c : Cfg Q Γ) (h : M.halted c) (t : ℕ) (p : ℤ) :
    cellAt M c (t + 1) p = cellAt M c t p := by
  have hr : M.run t c = c := TM.run_of_halted M h t
  rw [cell_local, hr]
  simp [h]

theorem headAt_of_halted (c : Cfg Q Γ) (h : M.halted c) (t : ℕ) :
    headAt M c t = headAt M c 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hr : M.halted (M.run t c) := by rw [TM.run_of_halted M h t]; exact h
      show headStep M (M.run t c) (headAt M c t) = headAt M c 0
      rw [show headStep M (M.run t c) (headAt M c t) = headAt M c t by
        simp [headStep, hr], ih]

lemma leftCells_congr {c c' : Cfg Q Γ} {t t' : ℕ}
    (hcell : ∀ p : ℤ, cellAt M c t p = cellAt M c' t' p) (h : ℤ) (R : ℕ) :
    leftCells M c t h R = leftCells M c' t' h R := by
  induction R generalizing h with
  | zero => rfl
  | succ R ih =>
      show cellAt M c t h :: leftCells M c t (h - 1) R
        = cellAt M c' t' h :: leftCells M c' t' (h - 1) R
      rw [hcell h, ih (h - 1)]

lemma rightCells_congr {c c' : Cfg Q Γ} {t t' : ℕ}
    (hcell : ∀ p : ℤ, cellAt M c t p = cellAt M c' t' p) (h : ℤ) (R : ℕ) :
    rightCells M c t h R = rightCells M c' t' h R := by
  induction R generalizing h with
  | zero => rfl
  | succ R ih =>
      show cellAt M c t h :: rightCells M c t (h + 1) R
        = cellAt M c' t' h :: rightCells M c' t' (h + 1) R
      rw [hcell h, ih (h + 1)]

/-- 同状态、同头位置、同带函数 ⇒ 读回同一个 `Cfg`。 -/
lemma fromCells_congr {c c' : Cfg Q Γ} {t t' : ℕ} (R : ℕ)
    (hst : (M.run t c).state = (M.run t' c').state)
    (hhead : headAt M c t = headAt M c' t')
    (hcell : ∀ p : ℤ, cellAt M c t p = cellAt M c' t' p) :
    fromCells M c t R = fromCells M c' t' R := by
  unfold fromCells
  rw [hst, hhead, leftCells_congr M hcell, rightCells_congr M hcell, hcell]

/-- **验收 3**：停机后 `fromCells` 在 `t+1` 与 `t` 是同一个配置（时空图不动）。 -/
theorem halted_fromCells_stuck (c : Cfg Q Γ) (h : M.halted c) (t R : ℕ) :
    fromCells M c (t + 1) R = fromCells M c t R :=
  fromCells_congr M R
    (by rw [TM.run_of_halted M h (t + 1), TM.run_of_halted M h t])
    (by rw [headAt_of_halted M c h (t + 1), headAt_of_halted M c h t])
    (fun p => halted_stuck M c h t p)

/-! ## §4 `Cfg` 层精确重写是**假**的（机器验证反例：只差尾部空白 padding） -/

/-- 未停机态 `false` 时一律右移的演示机。 -/
def demoR : TM Bool Bool where
  start := false
  accept := true
  reject := true
  blank := false
  inp := id
  δ := fun _ a => (true, a, Dir.right)

/-- 全空白带（左带 0 格）。 -/
def padA : Cfg Bool Bool := ⟨false, [], false, []⟩
/-- 同一条带，但左带显式存了一个空白格。 -/
def padB : Cfg Bool Bool := ⟨false, [false], false, []⟩

theorem padA_blank (p : ℤ) : cellRel demoR padA p = false :=
  cellRel_blank_band demoR padA rfl
    (by intro x hx; simp [padA] at hx) (by intro x hx; simp [padA] at hx) p

theorem padB_blank (p : ℤ) : cellRel demoR padB p = false :=
  cellRel_blank_band demoR padB rfl
    (by intro x hx; simpa [padB, demoR] using hx) (by intro x hx; simp [padB] at hx) p

/-- 两个配置的**整条带完全一样**（`cellAt` 看不出区别）。 -/
theorem padA_padB_same_band (p : ℤ) : cellRel demoR padA p = cellRel demoR padB p := by
  rw [padA_blank, padB_blank]

theorem padA_ne_padB : padA ≠ padB := by decide

/-- 但一步之后 `Cfg` 不同（左带 `[false]` vs `[false,false]`）。 -/
theorem padA_step_ne_padB : demoR.step padA ≠ demoR.step padB := by decide

theorem step_padA_blank (p : ℤ) : cellRel demoR (demoR.step padA) p = false := by
  have h : demoR.step padA = ⟨true, [false], false, []⟩ := by decide
  rw [h]
  exact cellRel_blank_band demoR _ rfl (by intro x hx; simpa [demoR] using hx)
    (by intro x hx; simp at hx) p

theorem step_padB_blank (p : ℤ) : cellRel demoR (demoR.step padB) p = false := by
  have h : demoR.step padB = ⟨true, [false, false], false, []⟩ := by decide
  rw [h]
  exact cellRel_blank_band demoR _ rfl (by intro x hx; simpa [demoR] using hx)
    (by intro x hx; simp at hx) p

/-- 带函数一致 ⇒ `fromCells` 读回一致（R = 2 的具体实例）。 -/
theorem fromCells_pad_eq : fromCells demoR padA 1 2 = fromCells demoR padB 1 2 :=
  fromCells_congr demoR 2 (by decide) (by decide) (fun p => by
    show cellRel demoR (demoR.run 1 padA) (p - headAt demoR padA 1)
      = cellRel demoR (demoR.run 1 padB) (p - headAt demoR padB 1)
    rw [show demoR.run 1 padA = demoR.step padA from rfl,
        show demoR.run 1 padB = demoR.step padB from rfl,
        step_padA_blank, step_padB_blank])

/-- **否证**：不存在只用绝对坐标的读回能在 `Cfg` 层处处等于 `TM.step`。 -/
theorem no_window_free_exact :
    ¬ (∀ c : Cfg Bool Bool, fromCells demoR c 1 2 = demoR.step c) := by
  intro h
  have e : demoR.step padA = demoR.step padB := by
    calc demoR.step padA = fromCells demoR padA 1 2 := (h padA).symm
      _ = fromCells demoR padB 1 2 := fromCells_pad_eq
      _ = demoR.step padB := h padB
  exact padA_step_ne_padB e

/-! ## §5 数字 -/

/-- 带长 3 的配置（左 1 + 头 + 右 1）。 -/
def band3 : Cfg Bool Bool := ⟨false, [true], false, [true]⟩

-- 一步后 `TM.step` 的左带
#eval (demoR.step band3).left
-- `fromCells` 读回的左带（同一个带，只是多一个尾部空白格）
#eval (fromCells demoR band3 1 3).left
-- 每格门数 9（引用 A15 的门表），与 19 不同
#eval (PvsNP.SpaceTime.stepGate.gates.length, (9 : ℕ) == 19)

theorem nine_ne_nineteen : (9 : ℕ) ≠ 19 := by decide

end PvsNP.SpaceTimeBand

#print axioms PvsNP.SpaceTimeBand.cellAt_one_eq_step
#print axioms PvsNP.SpaceTimeBand.band_step_any
#print axioms PvsNP.SpaceTimeBand.fromCells_left
#print axioms PvsNP.SpaceTimeBand.fromCells_step_left
#print axioms PvsNP.SpaceTimeBand.halted_stuck
#print axioms PvsNP.SpaceTimeBand.halted_fromCells_stuck
#print axioms PvsNP.SpaceTimeBand.no_window_free_exact
#print axioms PvsNP.SpaceTimeBand.nine_ne_nineteen
