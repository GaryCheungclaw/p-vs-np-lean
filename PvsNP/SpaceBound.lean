import PvsNP.DecSemNil
import PvsNP.SpaceBoundTM

/-!
# E8a：空间账（`decPTM` 的非空白格上界，多项式形式）

本文件回答一个问题：`decPTM M dflt W m j` 在跑 `decPSteps` 步以内，**到底占多少格**？
结论是一条**与机器细节无关**的多项式界：

    nbnd (decPTM …) ((decPTM …).run t ((decPTM …).init (b :: bs)))
      ≤ 4000 * (m + j + n + k + W) ^ 4      （对一切 `t ≤ decPSteps …`）

## 走法（为什么不逐相算空间）

`move` 每步最多让带子长 +1（右移撞空补一格、左移撞空补一格，其余不变），所以

    totalLen (run t c) ≤ totalLen c + t

这条通用线性增长已经由 `SpaceBoundTM.step_space_le_succ` / `run_space_le_add` 证过
（`Cfg.space` 就是本文件的 `totalLen`）。于是**只要**「步数是多项式」，两头一夹就是
多项式空间 —— 不需要逐相空间不变式（那正是 `PROJECT_STATUS` 说最容易翻车的地方）。

## 交付

* §1 `totalLen` / `step_totalLen_le` / `run_totalLen_le`：通用 `+1` 增长（复用
  `SpaceBoundTM` 的 `Cfg.space` 版本，逐字同一命题）；
* §2 `nbnd`（非空白格数）+ `nbnd_le_totalLen` + `run_nbnd_le`；
* §3 `costOf_le_40`（`costOf ≤ 40 (P + W·|左带| + |右带| + W + 1)`，由 `SimIterate.costOf_le`
  加 `2k ≤ P`、`2K ≤ 2W` 折算）+ `sum_costOf_le`（`n` 轮求和）；
* §4 各段步数的多项式上界（`setupSteps` / `padLSteps` / `padRGSteps`）；
* §5 `pad` 之后左右带长度的线性账（`pad2_run_info` + 通用增长）；
* §6 **主定理** `decP_space_bound`（非空输入）；
* §7 `decP_space_bound_nil`（空输入，`decPStepsNil`）；
* §8 实测：`k = K = 1, W = 5, m = 1, j = 3, n = 3` 扫全程 `decPSteps = 984` 步，
  `max nbnd = 12`（`decide` 机器验证：`≤ 12` 且取到），界 `4000·13^4 = 114,244,000` 压得住。

## 诚实备注（幂次）

`padL` 每趟要走 `lw = (j−2)·W` 步，一共 `|格区| ≈ W(m+3)` 趟，所以 `decPSteps`
本身是**四次**量级（`W²·j·m`），**立方界是假的**。本文件用四次界 —— 仍是多项式，
只是常数与幂次都比卡片里试写的立方宽一档。

零 sorry、零 admit。公理只用 `propext` / `Classical.choice` / `Quot.sound`（沿用前作）。
-/

namespace PvsNP
namespace SpaceBound

open PvsNP.HeadTM3
open PvsNP.SetupTM
open PvsNP.ShiftTM
open PvsNP.PadGrow
open PvsNP.DecPad
open PvsNP.SimRel
open PvsNP.SimIterate
open PvsNP.SimBound
open PvsNP.DecSem
open PvsNP.DecSemNil

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

variable {k K : ℕ}

/-! ## 1. 通用长度账（`totalLen` = `Cfg.space`） -/

/-- 带长：左带 + 读头格 + 右带（与 `Cfg.space` 逐字相同）。 -/
abbrev totalLen {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + 1 + c.right.length

/-- **单步带长最多 +1**。 -/
theorem step_totalLen_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    totalLen (M.step c) ≤ totalLen c + 1 :=
  step_space_le_succ M c

/-- **跑 `t` 步：带长 ≤ 初值 + t**。 -/
theorem run_totalLen_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    totalLen (M.run t c) ≤ totalLen c + t :=
  run_space_le_add M t c

/-- 初值带长 ≤ `|x| + 1`。 -/
theorem totalLen_init_le {Q Γ : Type} (M : TM Q Γ) (x : List Bool) :
    totalLen (M.init x) ≤ x.length + 1 :=
  init_space_le_sb M x

/-! ## 2. 非空白格计数 -/

/-- 非空白格数（左右带各数非空白，读头格按是否空白计 0/1）。 -/
def nbnd {Q Γ : Type} [DecidableEq Γ] (M : TM Q Γ) (c : Cfg Q Γ) : ℕ :=
  (c.left.filter (· ≠ M.blank)).length + (if c.head = M.blank then 0 else 1) +
    (c.right.filter (· ≠ M.blank)).length

/-- **非空白格 ≤ 带长**。 -/
theorem nbnd_le_totalLen {Q Γ : Type} [DecidableEq Γ] (M : TM Q Γ) (c : Cfg Q Γ) :
    nbnd M c ≤ totalLen c := by
  have h1 : (c.left.filter (· ≠ M.blank)).length ≤ c.left.length :=
    List.length_filter_le _ _
  have h2 : (c.right.filter (· ≠ M.blank)).length ≤ c.right.length :=
    List.length_filter_le _ _
  simp only [nbnd, totalLen]
  split_ifs <;> omega

/-- **跑 `t` 步：非空白格 ≤ 初值带长 + t**。 -/
theorem run_nbnd_le {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ) (t : ℕ)
    (c : Cfg Q Γ) :
    nbnd M (M.run t c) ≤ totalLen c + t :=
  le_trans (nbnd_le_totalLen M _) (run_totalLen_le M t c)

/-! ## 3. `costOf` 的多项式上界与 `n` 轮求和 -/

/-- `lc` 里的每个值都 `+ 2 ≤ W`（`K + 3 ≤ W` 时；与机器状态无关）。 -/
theorem lc_val_width (c : Cfg (Fin k) (Fin K)) (W : ℕ) (hK : K + 3 ≤ W) :
    ∀ v ∈ lc c, v + 2 ≤ W := by
  intro v hv
  simp only [lc, List.mem_reverse, List.mem_map] at hv
  obtain ⟨x, -, rfl⟩ := hv
  have := x.isLt
  omega

/-- 一步要写的符号也塞得进一格（`K + 3 ≤ W` 时）。 -/
theorem delta_val_width (M : TM (Fin k) (Fin K)) (W : ℕ) (hK : K + 3 ≤ W)
    (c : Cfg (Fin k) (Fin K)) :
    (M.δ c.state c.head).2.1.val + 2 ≤ W := by
  have := (M.δ c.state c.head).2.1.isLt
  omega

/-- **单轮成本的 40 倍线性界**（`P ≥ 2k+1`、`K + 3 ≤ W`）。

由 `SimIterate.costOf_le`（`6P + 4W·|lc| + 4W + 2k + 2K + 47`）折算：
`2k ≤ P`、`2K ≤ 2W`，右边 `40 (P + W·|lc| + |rc| + W + 1)` 有富余。 -/
theorem costOf_le_40 (M : TM (Fin k) (Fin K)) (W P : ℕ) (c : Cfg (Fin k) (Fin K))
    (hW : 2 ≤ W) (hP : 2 * k + 1 ≤ P) (hK : K + 3 ≤ W)
    (hlc : ∀ v ∈ lc c, v + 2 ≤ W)
    (hgv : (M.δ c.state c.head).2.1.val + 2 ≤ W) :
    costOf W P M c ≤ 40 * (P + W * (lc c).length + (rc c).length + W + 1) := by
  have hqP : c.state.val ≤ P := by have := c.state.isLt; omega
  have hbase := costOf_le M W P c hW hqP hlc hgv
  have hlenlc : (lc c).length = c.left.length := by simp [lc]
  have hk : 2 * k ≤ P := by omega
  have hK2 : 2 * K ≤ 2 * W := by omega
  have hrc0 : 0 ≤ (rc c).length := Nat.zero_le _
  have hW0 : 0 ≤ W := Nat.zero_le _
  have hP0 : 0 ≤ P := Nat.zero_le _
  have hWl0 : 0 ≤ W * c.left.length := Nat.zero_le _
  rw [hlenlc]
  linarith

/-- **`n` 轮成本求和**：每轮 ≤ `40 (P + W·lenB + W + 1)`，合计 `n ·` 它。

`hlen` 用的是**带 `W` 缩放**的形式（`W·|lc| + |rc| ≤ W·lenB`），这样调用方不必碰
`ℕ` 的截断减法（从 `|lc| ≤ lenL`、`|rc| ≤ lenL` 直接给 `W·|lc| + |rc| ≤ W·(2·lenL)`）。 -/
theorem sum_costOf_le (M : TM (Fin k) (Fin K)) (W P lenB n : ℕ)
    (c : Cfg (Fin k) (Fin K))
    (hW : 2 ≤ W) (hP : 2 * k + 1 ≤ P) (hK : K + 3 ≤ W)
    (hlen : ∀ i < n, W * (lc (M.run i c)).length + (rc (M.run i c)).length ≤ W * lenB)
    (hlc : ∀ i < n, ∀ v ∈ lc (M.run i c), v + 2 ≤ W)
    (hgv : ∀ i < n, (M.δ (M.run i c).state (M.run i c).head).2.1.val + 2 ≤ W) :
    ∑ i ∈ Finset.range n, costOf W P M (M.run i c) ≤ n * (40 * (P + W * lenB + W + 1)) := by
  calc ∑ i ∈ Finset.range n, costOf W P M (M.run i c)
      ≤ ∑ i ∈ Finset.range n, 40 * (P + W * lenB + W + 1) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hi' : i < n := Finset.mem_range.mp hi
        have h := costOf_le_40 M W P (M.run i c) hW hP hK (hlc i hi') (hgv i hi')
        have hle : P + W * (lc (M.run i c)).length + (rc (M.run i c)).length + W + 1
            ≤ P + W * lenB + W + 1 := by
          have := hlen i hi'
          omega
        calc costOf W P M (M.run i c)
            ≤ 40 * (P + W * (lc (M.run i c)).length + (rc (M.run i c)).length + W + 1) := h
          _ ≤ 40 * (P + W * lenB + W + 1) := Nat.mul_le_mul_left 40 hle
    _ = n * (40 * (P + W * lenB + W + 1)) := by
        rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]

/-! ## 4. 各段步数的多项式上界 -/

/-- 左边距两轮的闭式（直接 `ring`）。 -/
theorem marginSteps_eq (W m : ℕ) : marginSteps W m = 2*W^2 + 4*W*m + 10*W + 4*m + 19 := by
  simp only [marginSteps]
  ring

/-- 摊开一格的开销上界 `2W(len+1) + W + 4`（`W ≥ 1`）。 -/
theorem cellSteps_le (W len : ℕ) (hW : 1 ≤ W) : cellSteps W len ≤ (len+1)*(2*W) + W + 4 := by
  have hstep : (len+1)*(2*(W-1)+1) + (len+1) = (len+1)*(2*W) := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  simp only [cellSteps]
  omega

/-- 摊开 `m` 格的步数：`expandSteps ≤ W·m² + 2W·m + 4m`。 -/
theorem expandSteps_le (W m : ℕ) (hW : 1 ≤ W) :
    expandSteps W m ≤ W*m*m + 2*(W*m) + 4*m := by
  induction m with
  | zero => simp [expandSteps]
  | succ m ih =>
    rw [expandSteps]
    have hcell := cellSteps_le W m hW
    have hsq : W*(m+1)*(m+1) = W*m*m + 2*(W*m) + W := by ring
    have h2 : (m+1)*(2*W) = 2*(W*m) + 2*W := by ring
    nlinarith [hcell, ih, hsq, h2]

/-- **摊开机（非空输入）的步数上界**。 -/
theorem setupSteps_le (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (hW : 1 ≤ W) :
    setupSteps M dflt W m
      ≤ W*m*m + 2*W^2 + 7*(W*m) + 14*W + 10*m + 6*k + 47 := by
  rw [setupSteps, marginSteps_eq]
  have hexp := expandSteps_le W m hW
  have hWm : W*(m+2) = W*m + 2*W := by ring
  nlinarith [hexp, hWm]

/-- **摊开机（空输入）的步数上界**。 -/
theorem shiftSteps_le (W : ℕ) (S : List ΓH) :
    shiftSteps W S ≤ (S.length+2)*(2*W+3) := by
  have e1 : S.length + 3 + (S.length + 1) * (2*W+1)
      = 2*(W*S.length) + 2*S.length + 2*W + 4 := by ring
  have e2 : (S.length+2)*(2*W+3) = 2*(W*S.length) + 3*S.length + 4*W + 6 := by ring
  simp only [shiftSteps]
  rw [e1, e2]
  omega

theorem setupStepsNil_le (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ) (hW : 1 ≤ W)
    (hK : K + 3 ≤ W) :
    setupStepsNil M dflt W ≤ 2*W^2 + 21*W + 6*k + 51 := by
  have hcell : (cellP M W).length = W := cellP_length M hK
  rw [setupStepsNil, setupNilPrefixSteps]
  set s1 := shiftSteps W ([] : List ΓH) with hs1
  set s2 := shiftSteps W (cellP M W) with hs2
  have h1 : s1 ≤ 4*W + 6 := by
    have h : shiftSteps W ([] : List ΓH) ≤ ((([] : List ΓH).length) + 2) * (2*W+3) := shiftSteps_le W _
    have e : ((([] : List ΓH).length) + 2) * (2*W+3) = 4*W+6 := by
      simp only [List.length_nil]
      ring
    rw [hs1]
    exact h.trans (le_of_eq e)
  have h2 : s2 ≤ 2*W^2 + 7*W + 6 := by
    have h : shiftSteps W (cellP M W) ≤ ((cellP M W).length + 2) * (2*W+3) := shiftSteps_le W _
    rw [hcell] at h
    have e : (W+2)*(2*W+3) = 2*W^2+7*W+6 := by ring
    rw [hs2]
    exact h.trans (le_of_eq e)
  omega

/-- 左侧插垫机的步数上界（`|vs| ≤ m`；`lw ≤ j·W`）。 -/
theorem padLSteps_le (M : TM (Fin k) (Fin K)) (W j : ℕ) (v₀ : ℕ) (vs : List ℕ) (m : ℕ)
    (hW : 1 ≤ W) (hvs : vs.length ≤ m) :
    padLSteps M W j v₀ vs
      ≤ 4*k + 11*W + 2*(j*W) + 5*(W*m) + (4*W*(m+1))*(3*(j*W)+1) + 22 := by
  have hlw : lw W j ≤ j*W := Nat.mul_le_mul_right W (by omega)
  have hu1 : 2*lw W j + 1 ≤ 3*(j*W) + 1 := by omega
  have hvs' : W*vs.length ≤ W*m := Nat.mul_le_mul_left W hvs
  have hu2 : 3*W + W*vs.length + 1 ≤ 4*W*(m+1) := by nlinarith [hvs']
  have hprod : (3*W + W*vs.length + 1) * (2*lw W j + 1) ≤ (4*W*(m+1)) * (3*(j*W)+1) :=
    Nat.mul_le_mul hu2 hu1
  simp only [padLSteps]
  nlinarith [hprod, hvs']

/-- 右插垫段的步数上界（`|格区| ≤ jW + W + Wm`）。 -/
theorem padRGSteps_le (W j lenL m : ℕ) (hlenL : lenL ≤ j*W + W + W*m) :
    padRGSteps k W j lenL ≤ 4*k + 15 + 2*(j*W) + 2*(j*W + W + W*m) := by
  have e : 2 * j * W = 2*(j*W) := by ring
  rw [padRGSteps_closed, e]
  omega

/-! ## 5. `pad` 之后左右带长度的线性账 -/

/-- **`pad` 过的配置跑 `i` 步后 `W·|左带| + |右带| ≤ W·(2(m+n+j)+2)`**。

用 `pad2_run_info`：两边只差尾部若干格空白（垫宽 `≤ j`），未垫的那台从 `init` 出发
带长 `≤ m + 1 + i`（通用增长 §1），于是 padded 那台的左右带各 ≤ `m+1+i+j`。 -/
theorem pad_run_len_le (M : TM (Fin k) (Fin K)) (W j n : ℕ) (x : List Bool) (m : ℕ)
    (hW : 1 ≤ W) (hlen : x.length = m) :
    ∀ i < n, W * (lc (M.run i (initPadR M j x))).length
        + (rc (M.run i (initPadR M j x))).length
      ≤ W * (2 * (2 * (m + n + j) + 2)) := by
  intro i hi
  obtain ⟨-, -, jl', jr', h1, h2, h3, h4, hlf, hrt⟩ :=
    pad2_run_info M (pad2_initPadR M j x) i
  have hL : (lc (M.run i (initPadR M j x))).length =
      (M.run i (initPadR M j x)).left.length := by simp [lc]
  have hR : (rc (M.run i (initPadR M j x))).length =
      (M.run i (initPadR M j x)).right.length := by simp [rc]
  rw [hL, hR]
  have hbase : totalLen (M.run i (M.init x)) ≤ m + 1 + i := by
    have h := run_totalLen_le M i (M.init x)
    have h0 := totalLen_init_le M x
    rw [hlen] at h0
    omega
  have hp : (M.run i (M.init x)).left.length ≤ m + 1 + i := by
    have h' : (M.run i (M.init x)).left.length ≤ totalLen (M.run i (M.init x)) := by
      simp only [totalLen]; omega
    omega
  have hq : (M.run i (M.init x)).right.length ≤ m + 1 + i := by
    have h' : (M.run i (M.init x)).right.length ≤ totalLen (M.run i (M.init x)) := by
      simp only [totalLen]; omega
    omega
  have hlenl : (M.run i (initPadR M j x)).left.length ≤ m + 1 + i + j := by
    rw [hlf, List.length_append, List.length_replicate]
    omega
  have hlenr : (M.run i (initPadR M j x)).right.length ≤ m + 1 + i + j := by
    rw [hrt, List.length_append, List.length_replicate]
    omega
  have hX : m + 1 + i + j ≤ 2 * (m + n + j) + 2 := by omega
  have hA : W * (M.run i (initPadR M j x)).left.length ≤ W * (2 * (m + n + j) + 2) :=
    Nat.mul_le_mul_left W (le_trans hlenl hX)
  have hB : (M.run i (initPadR M j x)).right.length ≤ W * (2 * (m + n + j) + 2) := by
    refine le_trans (le_trans hlenr hX) ?_
    have := Nat.mul_le_mul_right (2 * (m + n + j) + 2) hW
    simpa using this
  have hfin : W * (2 * (m + n + j) + 2) + W * (2 * (m + n + j) + 2)
      = W * (2 * (2 * (m + n + j) + 2)) := by ring
  omega

/-! ## 6. 多项式工具箱（把各段折成 `常数 × S^4`） -/

theorem pow4_pos {S : ℕ} (hS : 1 ≤ S) : 1 ≤ S^4 := by
  calc 1 = 1^4 := by norm_num
    _ ≤ S^4 := Nat.pow_le_pow_left hS 4

theorem pow4_eq (S : ℕ) : S^4 = S*S*S*S := by
  rw [show (4:ℕ) = 3+1 from rfl, pow_succ, pow_succ, pow_succ, pow_one]

theorem pow3_le_pow4 {S : ℕ} (hS : 1 ≤ S) : S*S*S ≤ S^4 := by
  have h := Nat.mul_le_mul_left (S*S*S) hS
  rw [Nat.mul_one] at h
  exact le_trans h (le_of_eq (pow4_eq S).symm)

theorem le_pow4 {S x : ℕ} (hx : x ≤ S) (hS : 1 ≤ S) : x ≤ S^4 := by
  calc x ≤ S := hx
    _ ≤ S^4 := by
        calc S = S^1 := (pow_one S).symm
          _ ≤ S^4 := Nat.pow_le_pow_right hS (by norm_num)

theorem sq_le_pow4 {S x : ℕ} (hx : x ≤ S) (hS : 1 ≤ S) : x^2 ≤ S^4 :=
  calc x^2 ≤ S^2 := Nat.pow_le_pow_left hx 2
    _ ≤ S^4 := Nat.pow_le_pow_right hS (by norm_num)

theorem mul_le_pow4 {S x y : ℕ} (hx : x ≤ S) (hy : y ≤ S) (hS : 1 ≤ S) : x*y ≤ S^4 :=
  calc x*y ≤ S*S := Nat.mul_le_mul hx hy
    _ = S^2 := (pow_two S).symm
    _ ≤ S^4 := Nat.pow_le_pow_right hS (by norm_num)

theorem mul3_le_pow4 {S x y z : ℕ} (hx : x ≤ S) (hy : y ≤ S) (hz : z ≤ S)
    (hS : 1 ≤ S) : x*y*z ≤ S^4 :=
  calc x*y*z ≤ S*S*S := Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
    _ = S^3 := by ring
    _ ≤ S^4 := Nat.pow_le_pow_right hS (by norm_num)

/-! ## 7. 主定理：非空输入的空间界 -/

/-- **`decPSteps` 是四次的**（`S = m+j+n+k+W`）。 -/
theorem decPSteps_le (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) :
    decPSteps M dflt W m j n b bs ≤ 2000 * (m + j + n + k + W)^4 := by
  have hW1 : 1 ≤ W := by omega
  have hW2 : 2 ≤ W := by omega
  -- 基本不等式：各变量 ≤ S
  have hS1 : 1 ≤ (m + j + n + k + W) := by omega
  have hkS : k ≤ (m + j + n + k + W) := by omega
  have hmS : m ≤ (m + j + n + k + W) := by omega
  have hjS : j ≤ (m + j + n + k + W) := by omega
  have hnS : n ≤ (m + j + n + k + W) := by omega
  have hWS : W ≤ (m + j + n + k + W) := by omega
  have hvslen : (bs.map fun c => (M.inp c).val).length ≤ m := by
    simp only [List.length_map]
    have := hlen
    simp at this
    omega
  have hv₀ : (M.inp b).val + 2 ≤ W := by have := (M.inp b).isLt; omega
  have hvs : ∀ v ∈ bs.map fun c => (M.inp c).val, v + 2 ≤ W := by
    intro v hv
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hv
    have := (M.inp c).isLt; omega
  -- (a) setup 段
  have e_setup : setupSteps M dflt W m
      ≤ 87 * (m + j + n + k + W)^4 := by
    have h := setupSteps_le M dflt W m hW1
    have h1 : W*m*m ≤ (m + j + n + k + W)^4 := mul3_le_pow4 hWS hmS hmS hS1
    have h2 : W^2 ≤ (m + j + n + k + W)^4 := sq_le_pow4 hWS hS1
    have h3 : W*m ≤ (m + j + n + k + W)^4 := mul_le_pow4 hWS hmS hS1
    have h4 : W ≤ (m + j + n + k + W)^4 := le_pow4 hWS hS1
    have h5 : m ≤ (m + j + n + k + W)^4 := le_pow4 hmS hS1
    have h6 : k ≤ (m + j + n + k + W)^4 := le_pow4 hkS hS1
    have h7 : 47 * 1 ≤ 47 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 47 (pow4_pos hS1)
    have h2' : 2 * W^2 ≤ 2 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 2 h2
    have h3' : 7 * (W*m) ≤ 7 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 7 h3
    have h4' : 14 * W ≤ 14 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 14 h4
    have h5' : 10 * m ≤ 10 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 10 h5
    have h6' : 6 * k ≤ 6 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 6 h6
    linarith
  -- (b) padL 段
  have e_padL : padLSteps M W j (M.inp b).val (bs.map fun c => (M.inp c).val)
      ≤ 76 * (m + j + n + k + W)^4 := by
    have h := padLSteps_le M W j (M.inp b).val (bs.map fun c => (M.inp c).val) m hW1 hvslen
    -- A · B ≤ 32 S^4
    have hA : 4*W*(m+1) ≤ 8*((m + j + n + k + W) * (m + j + n + k + W)) := by
      have h1 : W ≤ (m + j + n + k + W) := hWS
      have h2 : m + 1 ≤ 2 * (m + j + n + k + W) := by omega
      have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 4) h1) h2
      have e : 4 * (m + j + n + k + W) * (2 * (m + j + n + k + W))
          = 8 * ((m + j + n + k + W) * (m + j + n + k + W)) := by ring
      exact le_trans this (le_of_eq e)
    have hB : 3*(j*W)+1 ≤ 4*((m + j + n + k + W) * (m + j + n + k + W)) := by
      have h1 : j*W ≤ (m + j + n + k + W) * (m + j + n + k + W) :=
        Nat.mul_le_mul hjS hWS
      have h2 : 1 ≤ (m + j + n + k + W) * (m + j + n + k + W) := by
        have := Nat.mul_le_mul hS1 hS1
        simpa using this
      nlinarith [h1, h2]
    have hprod : (4*W*(m+1))*(3*(j*W)+1)
        ≤ 32 * (m + j + n + k + W)^4 := by
      have hm := Nat.mul_le_mul hA hB
      calc (4*W*(m+1))*(3*(j*W)+1)
          ≤ (8*((m + j + n + k + W) * (m + j + n + k + W)))
              * (4*((m + j + n + k + W) * (m + j + n + k + W))) := hm
        _ = 32 * ((m + j + n + k + W) * (m + j + n + k + W)
              * (m + j + n + k + W) * (m + j + n + k + W)) := by ring_nf
        _ = 32 * (m + j + n + k + W)^4 := by rw [pow4_eq]
    have hk4 : k ≤ (m + j + n + k + W)^4 := le_pow4 hkS hS1
    have hW4 : W ≤ (m + j + n + k + W)^4 := le_pow4 hWS hS1
    have hjW4 : j*W ≤ (m + j + n + k + W)^4 := mul_le_pow4 hjS hWS hS1
    have hWm4 : W*m ≤ (m + j + n + k + W)^4 := mul_le_pow4 hWS hmS hS1
    have hk4' : 4 * k ≤ 4 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 4 hk4
    have hW4' : 11 * W ≤ 11 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 11 hW4
    have hjW4' : 2 * (j*W) ≤ 2 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 2 hjW4
    have hWm4' : 5 * (W*m) ≤ 5 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 5 hWm4
    have h22 : 22 * 1 ≤ 22 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 22 (pow4_pos hS1)
    linarith
  -- (c) padR 段
  have e_padR : padRGSteps k W j
      (cellRegionL M W j (M.inp b).val (bs.map fun c => (M.inp c).val)).length
      ≤ 27 * (m + j + n + k + W)^4 := by
    have hlenL : (cellRegionL M W j (M.inp b).val
        (bs.map fun c => (M.inp c).val)).length = j*W + W + W*(bs.map fun c => (M.inp c).val).length :=
      cellRegionL_length M W j (M.inp b).val (bs.map fun c => (M.inp c).val) hK hv₀ hvs
    have h := padRGSteps_le (k := k) W j
      (cellRegionL M W j (M.inp b).val (bs.map fun c => (M.inp c).val)).length m (by
        rw [hlenL]
        have hlen' : (bs.map fun c => (M.inp c).val).length ≤ m := by
          simp only [List.length_map]
          have := hlen
          simp at this
          omega
        have := Nat.mul_le_mul_left W hlen'
        omega)
    have hk4 : k ≤ (m + j + n + k + W)^4 := le_pow4 hkS hS1
    have hW4 : W ≤ (m + j + n + k + W)^4 := le_pow4 hWS hS1
    have hjW4 : j*W ≤ (m + j + n + k + W)^4 := mul_le_pow4 hjS hWS hS1
    have hWm4 : W*m ≤ (m + j + n + k + W)^4 := mul_le_pow4 hWS hmS hS1
    have hk4' : 4 * k ≤ 4 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 4 hk4
    have h15 : 15 * 1 ≤ 15 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 15 (pow4_pos hS1)
    have hjW4' : 2 * (j*W) ≤ 2 * (m + j + n + k + W)^4 := Nat.mul_le_mul_left 2 hjW4
    have hsum4 : j*W + W + W*m ≤ 3 * (m + j + n + k + W)^4 := by linarith
    have hsum4' : 2 * (j*W + W + W*m) ≤ 2 * (3 * (m + j + n + k + W)^4) :=
      Nat.mul_le_mul_left 2 hsum4
    linarith
  -- (d) sim 段
  have e_sim : (∑ i ∈ Finset.range n, costOf W (2 * k + 1) M (M.run i (initPadR M j (b :: bs))))
      ≤ 840 * (m + j + n + k + W)^4 := by
    have hlenB := pad_run_len_le M W j n (b :: bs) m hW1 (by simpa using hlen)
    have h := sum_costOf_le M W (2 * k + 1) (2 * (2 * (m + n + j) + 2)) n
      (initPadR M j (b :: bs)) hW2 (by omega) hK hlenB
      (fun i _ => lc_val_width _ W hK)
      (fun i _ => delta_val_width M W hK _)
    -- 内层 ≤ 840 S²
    have hinner : 40 * (2 * k + 1 + W * (2 * (2 * (m + n + j) + 2)) + W + 1)
        ≤ 840 * ((m + j + n + k + W) * (m + j + n + k + W)) := by
      have h1 : W * (2 * (2 * (m + n + j) + 2))
          ≤ 16 * ((m + j + n + k + W) * (m + j + n + k + W)) := by
        have e2 : W * (2 * (2 * (m + n + j) + 2)) = W * (4 * (m + n + j) + 4) := by ring
        rw [e2]
        have hj : m + n + j ≤ 3 * (m + j + n + k + W) := by omega
        have hmul : W * (4 * (m + n + j) + 4) ≤ W * (4 * (3 * (m + j + n + k + W)) + 4) := by
          have : 4 * (m + n + j) + 4 ≤ 4 * (3 * (m + j + n + k + W)) + 4 := by omega
          exact Nat.mul_le_mul_left W this
        have e : W * (4 * (3 * (m + j + n + k + W)) + 4)
            ≤ 12 * ((m + j + n + k + W) * (m + j + n + k + W))
              + 4 * (m + j + n + k + W) := by
          have hW' : W ≤ (m + j + n + k + W) := hWS
          have h12 : 12 * (W * (m + j + n + k + W))
              ≤ 12 * ((m + j + n + k + W) * (m + j + n + k + W)) :=
            Nat.mul_le_mul_left 12 (Nat.mul_le_mul hW' (le_refl _))
          have e' : W * (4 * (3 * (m + j + n + k + W)) + 4)
              = 12 * (W * (m + j + n + k + W)) + 4 * W := by ring
          rw [e']
          have : 4 * W ≤ 4 * (m + j + n + k + W) := Nat.mul_le_mul_left 4 hW'
          linarith
        have h4 : 4 * (m + j + n + k + W) ≤ 4 * ((m + j + n + k + W) * (m + j + n + k + W)) := by
          have h2 : 1 ≤ (m + j + n + k + W) := hS1
          nlinarith [Nat.mul_le_mul hS1 hS1]
        linarith [hmul, e, h4]
      have hk : 2 * k + 1 ≤ 3 * (m + j + n + k + W) := by omega
      have hW : W ≤ (m + j + n + k + W) := hWS
      have hS2 : 1 ≤ (m + j + n + k + W) * (m + j + n + k + W) := by
        have := Nat.mul_le_mul hS1 hS1; simpa using this
      -- 汇总
      have hsum : 2 * k + 1 + W * (2 * (2 * (m + n + j) + 2)) + W + 1
          ≤ 3 * ((m + j + n + k + W) * (m + j + n + k + W))
            + 16 * ((m + j + n + k + W) * (m + j + n + k + W))
            + 2 * (m + j + n + k + W) := by linarith
      have hfin : 3 * ((m + j + n + k + W) * (m + j + n + k + W))
          + 16 * ((m + j + n + k + W) * (m + j + n + k + W))
          + 2 * (m + j + n + k + W)
          ≤ 21 * ((m + j + n + k + W) * (m + j + n + k + W)) := by
        have : 2 * (m + j + n + k + W) ≤ 2 * ((m + j + n + k + W) * (m + j + n + k + W)) := by
          nlinarith [Nat.mul_le_mul hS1 hS1]
        linarith
      have := hsum.trans hfin
      nlinarith [this]
    calc ∑ i ∈ Finset.range n, costOf W (2 * k + 1) M (M.run i (initPadR M j (b :: bs)))
        ≤ n * (40 * (2 * k + 1 + W * (2 * (2 * (m + n + j) + 2)) + W + 1)) := h
      _ ≤ n * (840 * ((m + j + n + k + W) * (m + j + n + k + W))) :=
          Nat.mul_le_mul_left n hinner
      _ ≤ (m + j + n + k + W) * (840 * ((m + j + n + k + W) * (m + j + n + k + W))) :=
          Nat.mul_le_mul_right _ hnS
      _ = 840 * ((m + j + n + k + W) * (m + j + n + k + W) * (m + j + n + k + W)) := by ring
      _ ≤ 840 * (m + j + n + k + W)^4 := by
          have : (m + j + n + k + W) * (m + j + n + k + W) * (m + j + n + k + W)
              ≤ (m + j + n + k + W)^4 := by
            have e : (m + j + n + k + W) * (m + j + n + k + W) * (m + j + n + k + W)
                = (m + j + n + k + W)^3 := by ring_nf
            rw [e]
            exact Nat.pow_le_pow_right hS1 (by norm_num)
          exact Nat.mul_le_mul_left 840 this
  -- (e) 总装
  have hone : 1 ≤ (m + j + n + k + W)^4 := pow4_pos hS1
  rw [decPSteps]
  linarith

/-- **主定理（非空输入）**：`decPTM` 在 `decPSteps` 步以内的任何时刻，非空白格数
≤ `4000 · (m+j+n+k+W)^4`（步数界 `decPSteps ≤ 2000 · S^4` 再夹带长）。 -/
theorem decP_space_bound (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) :
    ∀ t ≤ decPSteps M dflt W m j n b bs,
      nbnd (decPTM M dflt W m j)
        ((decPTM M dflt W m j).run t ((decPTM M dflt W m j).init (b :: bs)))
      ≤ 4000 * (m + j + n + k + W)^4 := by
  intro t ht
  have hsteps := decPSteps_le M dflt W m j n b bs hlen hW hK
  have h1 : nbnd (decPTM M dflt W m j)
      ((decPTM M dflt W m j).run t ((decPTM M dflt W m j).init (b :: bs)))
      ≤ totalLen ((decPTM M dflt W m j).init (b :: bs)) + t := run_nbnd_le _ t _
  have h2 : totalLen ((decPTM M dflt W m j).init (b :: bs)) ≤ m + 1 := by
    have h := totalLen_init_le (decPTM M dflt W m j) (b :: bs)
    rw [hlen] at h
    exact h
  have hS1 : 1 ≤ (m + j + n + k + W) := by omega
  have hm4 : m ≤ (m + j + n + k + W)^4 :=
    le_pow4 (by omega : m ≤ m + j + n + k + W) hS1
  have h14 : 1 ≤ (m + j + n + k + W)^4 := pow4_pos hS1
  linarith

/-! ## 8. 空输入版 -/

/-- **`decPStepsNil` 是四次的**（`S = j+n+k+W`，即 `m = 0`）。 -/
theorem decPStepsNil_le (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W j n : ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) :
    decPStepsNil M dflt W j n ≤ 2000 * (0 + j + n + k + W)^4 := by
  have hW1 : 1 ≤ W := by omega
  have hW2 : 2 ≤ W := by omega
  have hS1 : 1 ≤ (0 + j + n + k + W) := by omega
  have hkS : k ≤ (0 + j + n + k + W) := by omega
  have hjS : j ≤ (0 + j + n + k + W) := by omega
  have hnS : n ≤ (0 + j + n + k + W) := by omega
  have hWS : W ≤ (0 + j + n + k + W) := by omega
  -- (a) setup 段
  have e_setup : setupStepsNil M dflt W ≤ 80 * (0 + j + n + k + W)^4 := by
    have h := setupStepsNil_le M dflt W hW1 hK
    have h1 : W^2 ≤ (0 + j + n + k + W)^4 := sq_le_pow4 hWS hS1
    have h2 : W ≤ (0 + j + n + k + W)^4 := le_pow4 hWS hS1
    have h3 : k ≤ (0 + j + n + k + W)^4 := le_pow4 hkS hS1
    have h1' : 2 * W^2 ≤ 2 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 2 h1
    have h2' : 20 * W ≤ 20 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 20 h2
    have h3' : 6 * k ≤ 6 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 6 h3
    have h4 : 50 * 1 ≤ 50 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 50 (pow4_pos hS1)
    linarith
  -- (b) padL 段（`vs = []`，即 `m = 0`）
  have e_padL : padLSteps M W j M.blank.val []
      ≤ 55 * (0 + j + n + k + W)^4 := by
    have h := padLSteps_le M W j M.blank.val [] 0 hW1 (by simp)
    have hA : 4*W*(0+1) ≤ 4 * (0 + j + n + k + W) := by
      have := Nat.mul_le_mul_left 4 (le_refl W)
      nlinarith [hWS, this]
    have hB : 3*(j*W)+1 ≤ 4*((0 + j + n + k + W) * (0 + j + n + k + W)) := by
      have h1 : j*W ≤ (0 + j + n + k + W) * (0 + j + n + k + W) := Nat.mul_le_mul hjS hWS
      have h2 : 1 ≤ (0 + j + n + k + W) * (0 + j + n + k + W) := by
        have := Nat.mul_le_mul hS1 hS1; simpa using this
      nlinarith [h1, h2]
    have hprod : (4*W*(0+1))*(3*(j*W)+1) ≤ 16 * (0 + j + n + k + W)^4 := by
      have hm := Nat.mul_le_mul hA hB
      calc (4*W*(0+1))*(3*(j*W)+1)
          ≤ (4 * (0 + j + n + k + W)) * (4*((0 + j + n + k + W) * (0 + j + n + k + W))) := hm
        _ = 16 * ((0 + j + n + k + W) * (0 + j + n + k + W) * (0 + j + n + k + W)) := by ring_nf
        _ ≤ 16 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 16 (pow3_le_pow4 hS1)
    have hk4 : k ≤ (0 + j + n + k + W)^4 := le_pow4 hkS hS1
    have hW4 : W ≤ (0 + j + n + k + W)^4 := le_pow4 hWS hS1
    have hjW4 : j*W ≤ (0 + j + n + k + W)^4 := mul_le_pow4 hjS hWS hS1
    have hk4' : 4 * k ≤ 4 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 4 hk4
    have hW4' : 11 * W ≤ 11 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 11 hW4
    have hjW4' : 2 * (j*W) ≤ 2 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 2 hjW4
    have h22 : 22 * 1 ≤ 22 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 22 (pow4_pos hS1)
    linarith
  -- (c) padR 段
  have e_padR : padRGSteps k W j (cellRegionL M W j M.blank.val []).length
      ≤ 25 * (0 + j + n + k + W)^4 := by
    have hv₀ : M.blank.val + 2 ≤ W := by have := M.blank.isLt; omega
    have hlenL : (cellRegionL M W j M.blank.val []).length = j*W + W + W*0 := by
      rw [cellRegionL_length M W j M.blank.val [] hK hv₀ (by simp)]
      simp
    have h := padRGSteps_le (k := k) W j (cellRegionL M W j M.blank.val []).length 0 (by
        rw [hlenL])
    have hk4 : k ≤ (0 + j + n + k + W)^4 := le_pow4 hkS hS1
    have hW4 : W ≤ (0 + j + n + k + W)^4 := le_pow4 hWS hS1
    have hjW4 : j*W ≤ (0 + j + n + k + W)^4 := mul_le_pow4 hjS hWS hS1
    have hk4' : 4 * k ≤ 4 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 4 hk4
    have h15 : 15 * 1 ≤ 15 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 15 (pow4_pos hS1)
    have hjW4' : 2 * (j*W) ≤ 2 * (0 + j + n + k + W)^4 := Nat.mul_le_mul_left 2 hjW4
    have hsum4 : j*W + W + W*0 ≤ 2 * (0 + j + n + k + W)^4 := by linarith
    have hsum4' : 2 * (j*W + W + W*0) ≤ 2 * (2 * (0 + j + n + k + W)^4) :=
      Nat.mul_le_mul_left 2 hsum4
    linarith
  -- (d) sim 段
  have e_sim : (∑ i ∈ Finset.range n, costOf W (2 * k + 1) M (M.run i (initPadR M j [])))
      ≤ 840 * (0 + j + n + k + W)^4 := by
    have hlenB := pad_run_len_le M W j n ([] : List Bool) 0 hW1 rfl
    have h := sum_costOf_le M W (2 * k + 1) (2 * (2 * (0 + n + j) + 2)) n
      (initPadR M j ([] : List Bool)) hW2 (by omega) hK hlenB
      (fun i _ => lc_val_width _ W hK)
      (fun i _ => delta_val_width M W hK _)
    have hinner : 40 * (2 * k + 1 + W * (2 * (2 * (0 + n + j) + 2)) + W + 1)
        ≤ 840 * ((0 + j + n + k + W) * (0 + j + n + k + W)) := by
      have h1 : W * (2 * (2 * (0 + n + j) + 2))
          ≤ 16 * ((0 + j + n + k + W) * (0 + j + n + k + W)) := by
        have e2 : W * (2 * (2 * (0 + n + j) + 2)) = W * (4 * (0 + n + j) + 4) := by ring
        rw [e2]
        have hj : 0 + n + j ≤ 2 * (0 + j + n + k + W) := by omega
        have hmul : W * (4 * (0 + n + j) + 4) ≤ W * (4 * (2 * (0 + j + n + k + W)) + 4) := by
          have : 4 * (0 + n + j) + 4 ≤ 4 * (2 * (0 + j + n + k + W)) + 4 := by omega
          exact Nat.mul_le_mul_left W this
        have e : W * (4 * (2 * (0 + j + n + k + W)) + 4)
            ≤ 8 * ((0 + j + n + k + W) * (0 + j + n + k + W))
              + 4 * (0 + j + n + k + W) := by
          have hW' : W ≤ (0 + j + n + k + W) := hWS
          have h8 : 8 * (W * (0 + j + n + k + W))
              ≤ 8 * ((0 + j + n + k + W) * (0 + j + n + k + W)) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul hW' (le_refl _))
          have e' : W * (4 * (2 * (0 + j + n + k + W)) + 4)
              = 8 * (W * (0 + j + n + k + W)) + 4 * W := by ring
          rw [e']
          have : 4 * W ≤ 4 * (0 + j + n + k + W) := Nat.mul_le_mul_left 4 hW'
          linarith
        have h4 : 4 * (0 + j + n + k + W) ≤ 4 * ((0 + j + n + k + W) * (0 + j + n + k + W)) := by
          nlinarith [Nat.mul_le_mul hS1 hS1]
        have h8 : 8 * (W * (0 + j + n + k + W))
            ≤ 8 * ((0 + j + n + k + W) * (0 + j + n + k + W)) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul hWS (le_refl _))
        have h4w : 4 * W ≤ 4 * (0 + j + n + k + W) := Nat.mul_le_mul_left 4 hWS
        linarith [hmul, e, h4, h8, h4w]
      have hk : 2 * k + 1 ≤ 3 * (0 + j + n + k + W) := by omega
      have hW : W ≤ (0 + j + n + k + W) := hWS
      have hSS : (0 + j + n + k + W) ≤ (0 + j + n + k + W) * (0 + j + n + k + W) := by
        have h := Nat.mul_le_mul_left (0 + j + n + k + W) hS1
        simpa using h
      have hS21 : 1 ≤ (0 + j + n + k + W) * (0 + j + n + k + W) := by
        have h := Nat.mul_le_mul hS1 hS1
        simpa using h
      have hsum : 2 * k + 1 + W * (2 * (2 * (0 + n + j) + 2)) + W + 1
          ≤ 3 * ((0 + j + n + k + W) * (0 + j + n + k + W))
            + 16 * ((0 + j + n + k + W) * (0 + j + n + k + W))
            + 2 * (0 + j + n + k + W) := by linarith [hSS, hS21]
      have hfin : 3 * ((0 + j + n + k + W) * (0 + j + n + k + W))
          + 16 * ((0 + j + n + k + W) * (0 + j + n + k + W))
          + 2 * (0 + j + n + k + W)
          ≤ 21 * ((0 + j + n + k + W) * (0 + j + n + k + W)) := by
        have : 2 * (0 + j + n + k + W) ≤ 2 * ((0 + j + n + k + W) * (0 + j + n + k + W)) := by
          nlinarith [Nat.mul_le_mul hS1 hS1]
        linarith
      have hres := hsum.trans hfin
      nlinarith [hres]
    calc ∑ i ∈ Finset.range n, costOf W (2 * k + 1) M (M.run i (initPadR M j []))
        ≤ n * (40 * (2 * k + 1 + W * (2 * (2 * (0 + n + j) + 2)) + W + 1)) := h
      _ ≤ n * (840 * ((0 + j + n + k + W) * (0 + j + n + k + W))) :=
          Nat.mul_le_mul_left n hinner
      _ ≤ (0 + j + n + k + W) * (840 * ((0 + j + n + k + W) * (0 + j + n + k + W))) :=
          Nat.mul_le_mul_right _ hnS
      _ = 840 * ((0 + j + n + k + W) * (0 + j + n + k + W) * (0 + j + n + k + W)) := by ring
      _ ≤ 840 * (0 + j + n + k + W)^4 := by
          have : (0 + j + n + k + W) * (0 + j + n + k + W) * (0 + j + n + k + W)
              ≤ (0 + j + n + k + W)^4 := by
            have e : (0 + j + n + k + W) * (0 + j + n + k + W) * (0 + j + n + k + W)
                = (0 + j + n + k + W)^3 := by ring_nf
            rw [e]
            exact Nat.pow_le_pow_right hS1 (by norm_num)
          exact Nat.mul_le_mul_left 840 this
  have hone : 1 ≤ (0 + j + n + k + W)^4 := pow4_pos hS1
  rw [decPStepsNil]
  linarith

/-- **主定理（空输入）**：`decPTM M dflt W 0 j` 在 `decPStepsNil` 步以内，
非空白格数 ≤ `4000 · (j+n+k+W)^4`。 -/
theorem decP_space_bound_nil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W j n : ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) :
    ∀ t ≤ decPStepsNil M dflt W j n,
      nbnd (decPTM M dflt W 0 j)
        ((decPTM M dflt W 0 j).run t ((decPTM M dflt W 0 j).init []))
      ≤ 4000 * (0 + j + n + k + W)^4 := by
  intro t ht
  have hsteps := decPStepsNil_le M dflt W j n hW hK
  have h1 : nbnd (decPTM M dflt W 0 j)
      ((decPTM M dflt W 0 j).run t ((decPTM M dflt W 0 j).init []))
      ≤ totalLen ((decPTM M dflt W 0 j).init []) + t := run_nbnd_le _ t _
  have h2 : totalLen ((decPTM M dflt W 0 j).init []) ≤ 0 + 1 := by
    have h := totalLen_init_le (decPTM M dflt W 0 j) []
    simpa using h
  have hS1 : 1 ≤ (0 + j + n + k + W) := by omega
  have h14 : 1 ≤ (0 + j + n + k + W)^4 := pow4_pos hS1
  linarith


/-! ## 9. 语义自检：`k = K = 1, W = 5, m = 1, j = 3, n = 3`（`ΓH = Fin 10`，`blank = hz`）

见证机 `M1b`（`δ` 恒 `(0,0,stay)`、`accept = reject = 0`）。全程 `decPSteps = 984` 步，
**实测 `max nbnd = 12`**：下面两条 `decide` 一条给「≤ 12」（全程扫描），一条给「取到」。
界 `4000 · 13^4 = 114,244,000` 压得住（主定理的实例也在这里跑一遍）。

（用 `decide` 而不是 `#eval`：`decPTM` 被标了 `noncomputable`，`#eval` 不能编译；
`decide` 走内核归约，不受此限。数字与外部 `#eval decPSteps` 得到的 984 一致。） -/

/-- 总步数实测。 -/
example : decPSteps PvsNP.SetupTM.M1b 0 5 1 3 3 true [] = 984 := by decide

/-- **全过程非空白格 ≤ 12**（扫 `t ∈ [0, 984]`）。 -/
example : ∀ t ≤ decPSteps PvsNP.SetupTM.M1b 0 5 1 3 3 true [],
    nbnd (decPTM PvsNP.SetupTM.M1b 0 5 1 3)
      ((decPTM PvsNP.SetupTM.M1b 0 5 1 3).run t
        ((decPTM PvsNP.SetupTM.M1b 0 5 1 3).init [true])) ≤ 12 := by
  set_option maxRecDepth 1000000 in
  decide

/-- **12 取到**（所以 12 就是真的最大值）。 -/
example : ∃ t, t ≤ decPSteps PvsNP.SetupTM.M1b 0 5 1 3 3 true [] ∧
    nbnd (decPTM PvsNP.SetupTM.M1b 0 5 1 3)
      ((decPTM PvsNP.SetupTM.M1b 0 5 1 3).run t
        ((decPTM PvsNP.SetupTM.M1b 0 5 1 3).init [true])) = 12 := by
  set_option maxRecDepth 1000000 in
  decide

/-- 主定理的直接实例（非空输入）：界 `4000 · 13^4`。 -/
example : ∀ t ≤ decPSteps PvsNP.SetupTM.M1b 0 5 1 3 3 true [],
    nbnd (decPTM PvsNP.SetupTM.M1b 0 5 1 3)
      ((decPTM PvsNP.SetupTM.M1b 0 5 1 3).run t
        ((decPTM PvsNP.SetupTM.M1b 0 5 1 3).init [true]))
      ≤ 4000 * (1 + 3 + 3 + 1 + 5)^4 :=
  decP_space_bound PvsNP.SetupTM.M1b 0 5 1 3 3 true [] rfl (by norm_num) (by norm_num)

/-- 主定理的直接实例（空输入）。 -/
example : ∀ t ≤ decPStepsNil PvsNP.SetupTM.M1b 0 5 3 3,
    nbnd (decPTM PvsNP.SetupTM.M1b 0 5 0 3)
      ((decPTM PvsNP.SetupTM.M1b 0 5 0 3).run t
        ((decPTM PvsNP.SetupTM.M1b 0 5 0 3).init []))
      ≤ 4000 * (0 + 3 + 3 + 1 + 5)^4 :=
  decP_space_bound_nil PvsNP.SetupTM.M1b 0 5 3 3 (by norm_num) (by norm_num)

end SpaceBound
end PvsNP
