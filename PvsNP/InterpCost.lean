import PvsNP.InterpStepTM

/-!
# S2-N104 · 代价总账：单步 `4L + 2w + 20` ⇒ `t` 步递推 ⇒ 多项式上界

本文件只做账，不重证任何机器。上游 `chain5_run_right/left` 已给出一步的实际步数与出口
带子，`chain5_steps` 给出 `2L+8+1+(L+w+2)+1+w+1+(L+2)+1+4 = 4L+2w+20`。

1. **单步闭式**：`stepCost L w = 4L+2w+20` 就是 `chain5` 的实际步数
   （`chain5_run_right_cost` / `chain5_run_left_cost`，等式不是界）。
2. **`t` 步总账**：`runCost` 是逐拍实际账本，`totalBudget` 是其上界；
   `totalBudget_succ` 精确递推，`totalBudget_closed` 精确闭式
   `t·stepCost L₀ w + 2·t·(t−1)`，`runCost_le_budget` 把实际账本压上去。
3. **多项式判据（先判真假）**：单步是当前空间的一次多项式
   （`stepCost ≤ 26·(L+w+1)`）；`t` 步总账是 `t` 的二次。但 **`t` 本身一般不能
   界成 `n` 的多项式**（通用解释器，被模拟机可能跑 `2^n` 步）：
   `no_unconditional_polynomial` 机检了对任意 `D` 取 `n = 4^D, t = 2^n` 总账
   就超过 `(n+1)^D`。所以正确说法是**「每步多项式」**，不是「总时间多项式」；
   只有额外假设 `t ≤ (n+1)^a` 时才是 `n` 的多项式（`totalBudget_poly`：
   `D = 2a`、常数 `28`；`a = 2` 时 `D = 4`）。
4. **空间**：带长 = 被模拟格数 + `width + 2`（`zLen_entry_eq`）；左右移都精确
   保持格数（`chain5_space_right_abs` / `chain5_space_left`），故片段内跑 `t` 步
   `zLen` 逐字不变（`zLen_iterate`），是 `+0` 而非 `+O(1)`。`width` 是定长状态块
   宽（固定机器常数，约 `log |Q|`），不随 `n` 涨。

单步、递推、闭式、空间都是等式；只有多项式上界是 `≤`。零 `sorry`/`admit`/新
`axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace InterpCost

open PvsNP.UniversalSpaceSim
open PvsNP.InterpStep
open PvsNP.InterpStepTM
open PvsNP.FixedStateBlock
open PvsNP.TapeLayout
open PvsNP.WalkTM
open PvsNP.InterpComposite
open PvsNP.StateMoveTM

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

/-! ## §1 单步代价：`4L + 2w + 20` -/

/-- 一步模拟的代价：`L = cfg.left.length`，`w = width`。 -/
def stepCost (L w : ℕ) : ℕ := 4 * L + 2 * w + 20

/-- 上游 `chain5_steps` 逐字就是 `stepCost`（不重新数）。 -/
theorem stepCost_eq_chain5 (L w : ℕ) :
    stepCost L w = 2 * L + 8 + 1 + (L + w + 2) + 1 + w + 1 + (L + 2) + 1 + 4 := by
  rw [chain5_steps]
  simp [stepCost]

/-- 单步代价对左带长度单调（右移会加长左带）。 -/
theorem stepCost_mono {L L' w : ℕ} (h : L ≤ L') : stepCost L w ≤ stepCost L' w := by
  simp only [stepCost]
  omega

/-- **单步是空间的一次多项式**：常数 `26`，次数 `1`。 -/
theorem stepCost_le_linear (L w : ℕ) : stepCost L w ≤ 26 * (L + w + 1) := by
  simp only [stepCost]
  omega

/-- **右移一步恰好 `stepCost L w` 步**（把上游 `chain5_run_right` 的步数换成 `stepCost`）。 -/
theorem chain5_run_right_cost (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ)
    (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS')
    (r1 : ℕ) (rs : List ℕ) (hr : cfg.right = r1 :: rs) :
    (chain5 a' (cfg.left.length + width + 2) width k' Dir.right).run (stepCost cfg.left.length width)
      ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
      cfg.right.map Sym.data⟩
    = ⟨Sum.inr Qmv.fin, a' :: (stateBlock width k' ++ Sym.sep :: (cfg.left.map Sym.data)).reverse,
      Sym.mark, cfg.right.map Sym.data⟩ := by
  rw [stepCost_eq_chain5]
  exact chain5_run_right c cfg a' width k' w BS' hBS r1 rs hr

/-- **左移一步也恰好 `stepCost L w` 步**。 -/
theorem chain5_run_left_cost (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ)
    (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS')
    (pre : List ℕ) (d : ℕ) (hl : cfg.left = pre ++ [d]) :
    (chain5 a' (cfg.left.length + width + 2) width k' Dir.left).run (stepCost cfg.left.length width)
      ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
      cfg.right.map Sym.data⟩
    = ⟨Sum.inr Qmv.fin, (pre.map Sym.data).reverse ++ Sym.sep :: (stateBlock width k').reverse,
      Sym.mark, Sym.data d :: a' :: cfg.right.map Sym.data⟩ := by
  rw [stepCost_eq_chain5]
  exact chain5_run_left c cfg a' width k' w BS' hBS pre d hl

/-- 卡上的数字：`|left| = 3, width = 2 ⇒ 36`。 -/
example : stepCost 3 2 = 36 := by decide

/-! ## §2 左带长度演化：每步至多 `+1` -/

/-- `simStep` 至多把左带加长 1 格（右移 `+1`，左移 `−1`，不动 `+0`）。 -/
theorem simStep_left_len_le (c : MachineCode) (cfg : SimCfg) :
    (c.simStep cfg).left.length ≤ cfg.left.length + 1 := by
  obtain ⟨st, l, hd, rr⟩ := cfg
  by_cases h : st % c.k = c.accept % c.k ∨ st % c.k = c.reject % c.k
  · rw [c.simStep_of_halted _ h]
    simp [MachineCode.normalize]
  · rw [c.simStep_of_not_halted _ h]
    simp only [MachineCode.stepCore]
    split
    · simp
    · split
      · simp
      · simp; omega
    · split <;> simp

/-- 被模拟 `t` 拍后的配置。 -/
def iterCfg (c : MachineCode) (cfg : SimCfg) : ℕ → SimCfg
  | 0 => cfg
  | t + 1 => c.simStep (iterCfg c cfg t)

/-- **`t` 拍后左带长度 ≤ 初始 + `t`**（归纳用 `simStep_left_len_le`）。 -/
theorem iterCfg_left_le (c : MachineCode) (cfg : SimCfg) (t : ℕ) :
    (iterCfg c cfg t).left.length ≤ cfg.left.length + t := by
  induction t with
  | zero => simp [iterCfg]
  | succ n ih =>
      show (c.simStep (iterCfg c cfg n)).left.length ≤ cfg.left.length + (n + 1)
      have h := simStep_left_len_le c (iterCfg c cfg n)
      omega

/-- 被模拟格数每拍至多 `+1`（上游 `simStep_cellsUsed_le` 的迭代版）。 -/
theorem iterCfg_cellsUsed_le (c : MachineCode) (cfg : SimCfg) (t : ℕ) :
    (iterCfg c cfg t).cellsUsed ≤ cfg.cellsUsed + t := by
  induction t with
  | zero => simp [iterCfg]
  | succ n ih =>
      show (c.simStep (iterCfg c cfg n)).cellsUsed ≤ cfg.cellsUsed + (n + 1)
      have h := simStep_cellsUsed_le c (iterCfg c cfg n)
      omega

/-! ## §3 总账：精确递推 + 精确闭式 + 实际账本压上界 -/

/-- 实际账本：第 `i` 拍花的是 `stepCost (L₀ + i) w` 的形式，其中 `L₀ + i` 取代第 `i` 拍
开始时的左带长度 `(iterCfg c cfg i).left.length`。 -/
def runCost (c : MachineCode) (w : ℕ) (cfg : SimCfg) : ℕ → ℕ
  | 0 => 0
  | t + 1 => runCost c w cfg t + stepCost ((iterCfg c cfg t).left.length) w

/-- 精确递推（定义即等式）。 -/
theorem runCost_succ (c : MachineCode) (w : ℕ) (cfg : SimCfg) (t : ℕ) :
    runCost c w cfg (t + 1) = runCost c w cfg t + stepCost ((iterCfg c cfg t).left.length) w :=
  rfl

/-- 实际账本 = 逐拍代价之和（“总账”的字面形式）。 -/
theorem runCost_eq_sum (c : MachineCode) (w : ℕ) (cfg : SimCfg) (t : ℕ) :
    runCost c w cfg t = (Finset.range t).sum (fun i => stepCost ((iterCfg c cfg i).left.length) w) := by
  induction t with
  | zero => simp [runCost]
  | succ n ih => rw [runCost_succ, ih, Finset.sum_range_succ]

/-- 上界账本：左带按最快情形 `L_i = L₀ + i` 走。 -/
def totalBudget (t L0 w : ℕ) : ℕ := (Finset.range t).sum (fun i => stepCost (L0 + i) w)

/-- 上界账本的精确递推。 -/
theorem totalBudget_succ (t L0 w : ℕ) :
    totalBudget (t + 1) L0 w = totalBudget t L0 w + stepCost (L0 + t) w := by
  simp [totalBudget, Finset.sum_range_succ]

/-- 三角和的小工具：`t(t−1) + 2t = t(t+1)`（`t = 0` 时按截断减法也成立）。 -/
theorem helper_mul (t : ℕ) : t * (t - 1) + 2 * t = t * (t + 1) := by
  cases t with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one]; ring

/-- **精确闭式**：`Σ_{i<t} (4(L₀+i) + 2w + 20) = t·stepCost L₀ w + 2·t·(t−1)`。 -/
theorem totalBudget_closed (t L0 w : ℕ) :
    totalBudget t L0 w = t * stepCost L0 w + 2 * (t * (t - 1)) := by
  induction t with
  | zero => simp [totalBudget]
  | succ n ih =>
      rw [totalBudget_succ, ih]
      have hs : stepCost (L0 + n) w = stepCost L0 w + 4 * n := by
        simp only [stepCost]; omega
      rw [hs, Nat.succ_sub_one]
      have hh := helper_mul n
      nlinarith [hh]

/-- **二次上界（无条件，对任意 `t`）**：`t·stepCost L₀ w + 2t²`。 -/
theorem totalBudget_le_quadratic (t L0 w : ℕ) :
    totalBudget t L0 w ≤ t * stepCost L0 w + 2 * (t * t) := by
  rw [totalBudget_closed]
  have h1 : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
  have h2 : 2 * (t * (t - 1)) ≤ 2 * (t * t) := Nat.mul_le_mul_left 2 h1
  exact Nat.add_le_add_left h2 _

/-- **实际账本压到上界账本**（无条件）：取 `L₀ = cfg.left.length`，逐拍用左带长度增长
的 Lipschitz 界把 `(iterCfg c cfg i).left.length` 压到 `cfg.left.length + i`。 -/
theorem runCost_le_budget (c : MachineCode) (w : ℕ) (cfg : SimCfg) (t : ℕ) :
    runCost c w cfg t ≤ totalBudget t cfg.left.length w := by
  induction t with
  | zero => simp [runCost, totalBudget]
  | succ n ih =>
      rw [runCost_succ, totalBudget_succ]
      have h1 : runCost c w cfg n + stepCost ((iterCfg c cfg n).left.length) w
          ≤ totalBudget n cfg.left.length w + stepCost ((iterCfg c cfg n).left.length) w :=
        Nat.add_le_add_right ih _
      have h2 : totalBudget n cfg.left.length w + stepCost ((iterCfg c cfg n).left.length) w
          ≤ totalBudget n cfg.left.length w + stepCost (cfg.left.length + n) w := by
        apply Nat.add_le_add_left
        exact stepCost_mono (iterCfg_left_le c cfg n)
      exact le_trans h1 h2

/-- 数字核对：`L₀ = 3, w = 2` 时三拍是 `36 + 40 + 44 = 120`。 -/
example : totalBudget 3 3 2 = 120 := by decide

/-! ## §4 多项式上界与「`t` 能不能界成 `n` 的多项式」 -/

/-- **条件版多项式上界**：若 `L₀, w ≤ n+1` 且 `t ≤ (n+1)^a`（`a ≥ 1`），
则总账 `≤ 28·(n+1)^{2a}`。显式次数 `D = 2a`，常数 `28`。 -/
theorem totalBudget_poly (n t L0 w a : ℕ) (ha : 1 ≤ a)
    (hL : L0 ≤ n + 1) (hw : w ≤ n + 1) (ht : t ≤ (n + 1) ^ a) :
    totalBudget t L0 w ≤ 28 * (n + 1) ^ (2 * a) := by
  have hN1 : 1 ≤ n + 1 := by omega
  have hS : stepCost L0 w ≤ 26 * (n + 1) := by
    simp only [stepCost]; omega
  have htS : t * stepCost L0 w ≤ (n + 1) ^ a * (26 * (n + 1)) := Nat.mul_le_mul ht hS
  have h1 : t * stepCost L0 w ≤ 26 * (n + 1) ^ (2 * a) := by
    calc t * stepCost L0 w ≤ (n + 1) ^ a * (26 * (n + 1)) := htS
      _ = 26 * ((n + 1) ^ a * (n + 1)) := by ring
      _ = 26 * (n + 1) ^ (a + 1) := by rw [← pow_succ]
      _ ≤ 26 * (n + 1) ^ (2 * a) :=
          Nat.mul_le_mul_left 26 (Nat.pow_le_pow_right hN1 (by omega))
  have h2t : t * t ≤ (n + 1) ^ a * (n + 1) ^ a := Nat.mul_le_mul ht ht
  have hp : (n + 1) ^ a * (n + 1) ^ a = (n + 1) ^ (2 * a) := by
    rw [← pow_add]; congr 1; omega
  have h2 : 2 * (t * t) ≤ 2 * (n + 1) ^ (2 * a) := by
    apply Nat.mul_le_mul_left
    rw [hp] at h2t
    exact h2t
  have hq : 2 * (t * (t - 1)) ≤ 2 * (t * t) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t (Nat.sub_le t 1))
  rw [totalBudget_closed]
  omega

/-- 常用的具体版：`t ≤ (n+1)²` ⇒ `D = 4`。 -/
theorem totalBudget_poly_quadratic (n t L0 w : ℕ)
    (hL : L0 ≤ n + 1) (hw : w ≤ n + 1) (ht : t ≤ (n + 1) ^ 2) :
    totalBudget t L0 w ≤ 28 * (n + 1) ^ 4 := by
  have := totalBudget_poly n t L0 w 2 (by norm_num) hL hw ht
  simpa using this

/-- `D + 2D² < 2·4^D`（反例里用来吃掉指数差）。 -/
theorem pow_four_strict (D : ℕ) : D + 2 * D * D < 2 * 4 ^ D := by
  induction D with
  | zero => norm_num
  | succ d ih =>
      rw [pow_succ]
      cases d with
      | zero => norm_num
      | succ e => nlinarith [ih, Nat.one_le_pow e 4 (by norm_num)]

/-- `2^{2k} = 4^k`。 -/
theorem two_pow_two_mul (k : ℕ) : 2 ^ (2 * k) = 4 ^ k := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]

/-- **`(4^D + 1)^D < 4^{4^D}`**：取 `n = 4^D, t = 2^n` 时 `t² = 4^n` 压过任何 `(n+1)^D`。 -/
theorem four_pow_gt_poly (D : ℕ) : (4 ^ D + 1) ^ D < 4 ^ (4 ^ D) := by
  have h1 : 4 ^ D + 1 ≤ 2 * 4 ^ D := by
    have := Nat.one_le_pow D 4 (by norm_num)
    omega
  have h2 : (4 ^ D + 1) ^ D ≤ (2 * 4 ^ D) ^ D := Nat.pow_le_pow_left h1 D
  have h3 : (2 * 4 ^ D) ^ D = 2 ^ D * (4 ^ D) ^ D := Nat.mul_pow 2 (4 ^ D) D
  have h4 : (4 ^ D) ^ D = 4 ^ (D * D) := by rw [← pow_mul]
  have h5 : 2 ^ (D + 2 * (D * D)) < 2 ^ (2 * 4 ^ D) := by
    apply Nat.pow_lt_pow_right (by norm_num)
    nlinarith [pow_four_strict D]
  have h6 : 2 ^ D * 4 ^ (D * D) = 2 ^ (D + 2 * (D * D)) := by
    rw [← two_pow_two_mul (D * D), ← pow_add]
  have h7 : 2 ^ (2 * 4 ^ D) = 4 ^ (4 ^ D) := two_pow_two_mul (4 ^ D)
  calc (4 ^ D + 1) ^ D ≤ (2 * 4 ^ D) ^ D := h2
    _ = 2 ^ D * (4 ^ D) ^ D := h3
    _ = 2 ^ D * 4 ^ (D * D) := by rw [h4]
    _ = 2 ^ (D + 2 * (D * D)) := h6
    _ < 2 ^ (2 * 4 ^ D) := h5
    _ = 4 ^ (4 ^ D) := h7

/-- **反例（判据的要害）**：不存在统一的固定次数多项式上界。
对任意 `D`，取 `n = 4^D`、`t = 2^n`，总账就超过 `(n+1)^D`。
所以「总时间是输入的多项式」是**假**的；只能说「每步是当前空间的多项式」。 -/
theorem no_unconditional_polynomial :
    ∀ D : ℕ, ∃ n t : ℕ, t = 2 ^ n ∧ (n + 1) ^ D < totalBudget t n n := by
  intro D
  refine ⟨4 ^ D, 2 ^ (4 ^ D), rfl, ?_⟩
  have hn1 : 1 ≤ 4 ^ D := Nat.one_le_pow D 4 (by norm_num)
  have ht2 : 2 ≤ 2 ^ (4 ^ D) := by
    have h := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn1
    simpa using h
  have hsq : (2 ^ (4 ^ D)) * (2 ^ (4 ^ D)) ≤ totalBudget (2 ^ (4 ^ D)) (4 ^ D) (4 ^ D) := by
    rw [totalBudget_closed]
    have h1 : (2 ^ (4 ^ D)) * (2 ^ (4 ^ D)) ≤ 2 * ((2 ^ (4 ^ D)) * ((2 ^ (4 ^ D)) - 1)) := by
      obtain ⟨s, hs⟩ : ∃ s, 2 ^ (4 ^ D) = s + 2 := ⟨2 ^ (4 ^ D) - 2, by omega⟩
      rw [hs]
      have hsub : (s + 2) - 1 = s + 1 := by omega
      rw [hsub]
      nlinarith
    have h2 : 2 * ((2 ^ (4 ^ D)) * ((2 ^ (4 ^ D)) - 1))
        ≤ (2 ^ (4 ^ D)) * stepCost (4 ^ D) (4 ^ D)
          + 2 * ((2 ^ (4 ^ D)) * ((2 ^ (4 ^ D)) - 1)) := Nat.le_add_left _ _
    omega
  have hpow : (2 ^ (4 ^ D)) * (2 ^ (4 ^ D)) = 4 ^ (4 ^ D) := by
    calc (2 ^ (4 ^ D)) * (2 ^ (4 ^ D))
        = 2 ^ (4 ^ D + 4 ^ D) := (pow_add 2 (4 ^ D) (4 ^ D)).symm
      _ = 2 ^ (2 * (4 ^ D)) := by rw [show 4 ^ D + 4 ^ D = 2 * (4 ^ D) from by omega]
      _ = 4 ^ (4 ^ D) := two_pow_two_mul (4 ^ D)
  rw [hpow] at hsq
  exact lt_of_lt_of_le (four_pow_gt_poly D) hsq

/-- 具体见证：`n = 10, t = 2^10` 时总账已是 `2177024`，超过 `11^4 = 14641`。 -/
example : (10 + 1) ^ 4 < totalBudget (2 ^ 10) 10 10 := by
  rw [totalBudget_closed]
  norm_num [stepCost]

/-! ## §5 空间：`zLen = 被模拟格数 + width + 2`，片段内逐拍不变 -/

/-- **入口带长**：`width + 2 + cellsUsed`（`layoutFixed` 的长度换一种写法）。 -/
theorem zLen_entry_eq {Q : Type} (width : ℕ) (cfg : SimCfg) (q : Q) :
    zLen (⟨q, Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse,
      Sym.data cfg.head, cfg.right.map Sym.data⟩ : Cfg Q Sym)
      = width + 2 + cfg.cellsUsed := by
  simp only [zLen, SimCfg.cellsUsed, stateBlock_length, List.length_append, List.length_cons,
    List.length_reverse, List.length_map, List.length_nil]
  omega

/-- **右移单步带长精确不变**，并且绝对值就是 `width + 2 + 初始 cellsUsed`。 -/
theorem chain5_space_right_abs (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ)
    (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS')
    (r1 : ℕ) (rs : List ℕ) (hr : cfg.right = r1 :: rs) :
    zLen ((chain5 a' (cfg.left.length + width + 2) width k' Dir.right).run (stepCost cfg.left.length width)
      ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
      cfg.right.map Sym.data⟩)
    = width + 2 + cfg.cellsUsed := by
  rw [stepCost_eq_chain5, chain5_space_right c cfg a' width k' w BS' hBS r1 rs hr]
  exact zLen_entry_eq width cfg _

/-- **左移单步带长精确不变**（按 `zLen` 直接算，出口与入口相等）。 -/
theorem chain5_space_left (c : MachineCode) (cfg : SimCfg) (a' : Sym) (width k' : ℕ)
    (w : Sym) (BS' : List Sym) (hBS : stateBlock width cfg.state = w :: BS')
    (pre : List ℕ) (d : ℕ) (hl : cfg.left = pre ++ [d]) :
    zLen ((chain5 a' (cfg.left.length + width + 2) width k' Dir.left).run (stepCost cfg.left.length width)
      ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
      cfg.right.map Sym.data⟩)
    = zLen (⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl Ctrl.toLeft : Ctrl ⊕ CarryCtrl) : (Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) : ((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) : (((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk),
      Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep :: (stateBlock width cfg.state).reverse, Sym.data cfg.head,
      cfg.right.map Sym.data⟩ : Cfg (((((Ctrl ⊕ CarryCtrl) ⊕ Qrw (cfg.left.length + width + 2)) ⊕ Qst width) ⊕ Qwk) ⊕ Qmv) Sym) := by
  rw [stepCost_eq_chain5, chain5_run_left c cfg a' width k' w BS' hBS pre d hl]
  have hlen : cfg.left.length = pre.length + 1 := by rw [hl]; simp
  simp only [zLen, stateBlock_length, List.length_append, List.length_cons, List.length_reverse,
    List.length_map, List.length_nil]
  omega

/-- 自定义迭代（`Function.iterate` 不在这个工具链的默认命名空间里）。 -/
def iterC {Q Γ : Type} (F : Cfg Q Γ → Cfg Q Γ) : ℕ → Cfg Q Γ → Cfg Q Γ
  | 0, c => c
  | t + 1, c => F (iterC F t c)

/-- **`t` 步空间不涨**：只要每拍 `zLen` 精确保持，`t` 拍后仍精确相等。 -/
theorem zLen_iterate {Q Γ : Type} (F : Cfg Q Γ → Cfg Q Γ) (hF : ∀ c, zLen (F c) = zLen c) :
    ∀ t (c : Cfg Q Γ), zLen (iterC F t c) = zLen c
  | 0, c => rfl
  | t + 1, c => by
      show zLen (F (iterC F t c)) = zLen c
      rw [hF, zLen_iterate F hF t c]

/-- 总判据：单步多项式 + 二次总账 + 无统一多项式反例 + 条件多项式，四件一起。 -/
theorem cost_dichotomy :
    (∀ L w : ℕ, stepCost L w ≤ 26 * (L + w + 1)) ∧
    (∀ t L0 w : ℕ, totalBudget t L0 w ≤ t * stepCost L0 w + 2 * (t * t)) ∧
    (∀ D : ℕ, ∃ n t : ℕ, t = 2 ^ n ∧ (n + 1) ^ D < totalBudget t n n) ∧
    (∀ n t L0 w : ℕ, L0 ≤ n + 1 → w ≤ n + 1 → t ≤ (n + 1) ^ 2 →
      totalBudget t L0 w ≤ 28 * (n + 1) ^ 4) :=
  ⟨stepCost_le_linear, totalBudget_le_quadratic, no_unconditional_polynomial,
    totalBudget_poly_quadratic⟩

/-! ## 公理自检 -/

#print axioms stepCost_eq_chain5
#print axioms chain5_run_right_cost
#print axioms chain5_run_left_cost
#print axioms totalBudget_closed
#print axioms runCost_le_budget
#print axioms totalBudget_poly
#print axioms no_unconditional_polynomial
#print axioms zLen_entry_eq
#print axioms chain5_space_right_abs
#print axioms chain5_space_left
#print axioms zLen_iterate
#print axioms cost_dichotomy

end InterpCost
end PvsNP
