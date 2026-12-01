/-
# S2-N103 · 真权衡：同一个 `m`、同一个 `L` 下的 A / B 对照（步数来自 `run`）

前置：`PvsNP/CarryTradeoff.lean`（A/B/C 三栏的账）、`PvsNP/SymEncoding.lean`（B 栏真机器
`shiftM` 的 `run` 定理）、`PvsNP/WalkTM.lean`（`leftLen_run_lip` 那类「一步至多变一格」的
通用引理——本文件照抄其思路给 `right` 侧写了一条）。

## 这份文件要回答的问题

`CarryTradeoff.carry_tradeoff` 只是**并排陈述**四条独立事实（审计 AUDIT8 §2.1：没有 A 的步数、
没有「此消彼长」、第三合取项是 `rfl`）。本文件在同一组 `(m, L)` 上把**状态数**与 **`run`
出来的步数**放进**同一条定理**，并给出一个不是常数的交换比。

## 两栏的动作（同一个 `L` 的两笔账）

- **A 栏**（`carryMF m`）：把一个符号**搬过 `L` 格**（`L` = 搬运距离）。状态数 `2m+1`，
  停机时刻**恰** `L+3`（`A_halted` + `A_noHalt`，都是 `run` 语句，不是 `def`）。
- **B 栏**（`shiftM`）：把 **`L` 个符号**（每个编码成 `s = blockWidth m` 个比特 ⇒ `L·s` 个
  比特格）**各挪一格**。状态数 `4`，`L·s+2` 步内停机（`B_halted`），且**不早于** `L·s` 步
  （`B_noHalt`，用右带每步至多缩一格）。

两栏都是「`L` 个符号格的搬运」：A 是 1 个符号走 `L` 格，B 是 `L` 个符号各走 1 格。

1. `4 < 2m+1`（`m ≥ 2`）：A 的状态数严格多。
2. `L ≥ 3` 时 B 的停机下界 `L·s ≥ L+3` = A 的**精确**停机时刻：B 的步数严格不少。
3. **交换比不是常数**（`no_constant_exchange`）：对任意常数 `C`，都存在 `(m, L)` 使
   `C·(L+3) < L·s` —— 想省 `2m-3` 个状态，代价格数无界地涨（「真权衡不成立」的机检形式）。

## 口径与自检（诚实披露）

- 两栏的「步数」都来自 `run` 定理：A 用本文件的 `A_run_toCell` / `A_run_done`（照
  `FixedStateBlock.scan_to_mark` 的结构给 `carryMF` 重证），B 用上游 `shift_run_start`。
  **没有任何 `def` 规定步数**（对照 `CarryTradeoff.BSteps`，那是定义出来的总账）。
- A 的停机时刻是**精确**的：`L+3` 停、`t < L+3` 不停（`A_noHalt`）。
- B 的停机时刻被夹在 `[L·s, L·s+2]`：上界由 `shift_run_start` 给出，下界由右带长的 Lipschitz
  界给出。**没有**证到 `L·s+1`（差一格；需逐格轨迹，见 §5）。所以 §4 的 `L·s` 是**下界**。
- 两栏动作不同型（1 符号走 `L` 格 vs `L` 符号各走 1 格），只有「`L` 个符号格」对齐：同一笔
  **信息搬运量**，不是同一个函数。

零 `sorry` / `admit` / 新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.CarryTradeoff
import PvsNP.WalkTM

namespace PvsNP
namespace CarryTradeoffSharp

open PvsNP.CarryTradeoff
open PvsNP.SymEncoding
open PvsNP.FixedStateBlock
open PvsNP.TapeLayout
open PvsNP.InterpStep
open PvsNP.WalkTM

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## §1 A 栏：单符号搬过 `L` 格，`L+3` 步**精确**停机 -/

/-- A 栏起点：左带 `L` 个零、头在 `0`、右带空（于是 `mark` 恰在右带第 `L` 格）。 -/
def aStart (m L : ℕ) (hm : 0 < m) : Cfg (CarryCtrlF m) Sym :=
  probeCfgF (m := m) ⟨0, List.replicate L 0, 0, []⟩ ⟨0, hm⟩

/-! ### §1a 单步小引理（`carryMF` 版，照 `FixedStateBlock` 的 `carryM` 逐条对位） -/

theorem carryMF_step_scan_cons (m : ℕ) (hm : 0 < m) (x : Fin m) (l : List Sym)
    (a b : Sym) (r : List Sym) (ha : a ≠ Sym.mark) :
    (carryMF m hm).step ⟨CarryCtrlF.scan x, l, a, b :: r⟩
      = ⟨CarryCtrlF.scan x, a :: l, b, r⟩ := by
  simp [TM.step, TM.halted, carryMF, ha, TM.move]

theorem carryMF_step_scan_mark (m : ℕ) (hm : 0 < m) (x : Fin m) (l : List Sym)
    (b : Sym) (r : List Sym) :
    (carryMF m hm).step ⟨CarryCtrlF.scan x, l, Sym.mark, b :: r⟩
      = ⟨CarryCtrlF.toCell x, Sym.mark :: l, b, r⟩ := by
  simp [TM.step, TM.halted, carryMF, TM.move]

theorem carryMF_step_toCell (m : ℕ) (hm : 0 < m) (x : Fin m) (l : List Sym)
    (a : Sym) (r : List Sym) :
    (carryMF m hm).step ⟨CarryCtrlF.toCell x, l, a, r⟩
      = ⟨CarryCtrlF.done, l, Sym.data x.val, r⟩ := by
  simp [TM.step, TM.halted, carryMF, TM.move]

/-! ### §1b 扫到 `mark`：`|xs| + 2` 步（`scan_to_mark` 的 `carryMF` 版） -/

theorem carryMF_scan_to_mark (m : ℕ) (hm : 0 < m) (x : Fin m) (b : Sym)
    (l xs : List Sym) (r1 : Sym) (rs : List Sym)
    (hb : b ≠ Sym.mark) (hxs : ∀ y ∈ xs, y ≠ Sym.mark) :
    (carryMF m hm).run (xs.length + 2) ⟨CarryCtrlF.scan x, l, b, xs ++ Sym.mark :: r1 :: rs⟩
      = ⟨CarryCtrlF.toCell x, Sym.mark :: xs.reverse ++ b :: l, r1, rs⟩ := by
  induction xs generalizing b l with
  | nil =>
      change (carryMF m hm).step ((carryMF m hm).step
          ⟨CarryCtrlF.scan x, l, b, Sym.mark :: r1 :: rs⟩)
        = ⟨CarryCtrlF.toCell x, Sym.mark :: b :: l, r1, rs⟩
      rw [carryMF_step_scan_cons m hm x l b Sym.mark (r1 :: rs) hb,
        carryMF_step_scan_mark m hm x (b :: l) r1 rs]
  | cons y ys ih =>
      have hy : y ≠ Sym.mark := hxs y (by simp)
      have hys : ∀ z ∈ ys, z ≠ Sym.mark := fun z hz => hxs z (by simp [hz])
      change (carryMF m hm).run (ys.length + 2)
        ((carryMF m hm).step ⟨CarryCtrlF.scan x, l, b, y :: (ys ++ Sym.mark :: r1 :: rs)⟩) = _
      rw [carryMF_step_scan_cons m hm x l b y (ys ++ Sym.mark :: r1 :: rs) hb]
      simpa [List.reverse_cons, List.append_assoc] using ih y (b :: l) hy hys

/-! ### §1c `L+2` 步到 `toCell`，`L+3` 步停机 -/

theorem A_run_toCell (m L : ℕ) (hm : 0 < m) :
    (carryMF m hm).run (L + 2) (aStart m L hm)
      = ⟨CarryCtrlF.toCell ⟨0, hm⟩,
          Sym.mark :: (List.replicate L (Sym.data 0)).reverse ++ [Sym.sep],
          Sym.data 0, []⟩ := by
  have h := carryMF_scan_to_mark (m := m) (hm := hm) ⟨0, hm⟩ Sym.sep []
      (List.replicate L (Sym.data 0)) (Sym.data 0) []
      (fun h => mark_ne_sep h.symm)
      (fun y hy => by
        have hy' := List.eq_of_mem_replicate hy
        subst hy'
        exact data_ne_mark 0)
  simpa [aStart, probeCfgF] using h

theorem A_run_done (m L : ℕ) (hm : 0 < m) :
    (carryMF m hm).run (L + 3) (aStart m L hm)
      = ⟨CarryCtrlF.done,
          Sym.mark :: (List.replicate L (Sym.data 0)).reverse ++ [Sym.sep],
          Sym.data 0, []⟩ := by
  rw [show L + 3 = (L + 2) + 1 from rfl, TM.run_add, A_run_toCell]
  exact carryMF_step_toCell m hm ⟨0, hm⟩ _ _ _

theorem A_halted (m L : ℕ) (hm : 0 < m) :
    (carryMF m hm).halted ((carryMF m hm).run (L + 3) (aStart m L hm)) := by
  rw [TM.halted, A_run_done]
  exact Or.inl rfl

/-- `L+3` 之前一步都不停（`L+2` 时状态还是 `toCell`，而停机态只有 `done`）。 -/
theorem A_noHalt (m L : ℕ) (hm : 0 < m) (t : ℕ) (ht : t < L + 3) :
    ¬ (carryMF m hm).halted ((carryMF m hm).run t (aStart m L hm)) := by
  intro h
  have ht2 : t ≤ L + 2 := by omega
  have hfix : (carryMF m hm).run (L + 2) (aStart m L hm)
      = (carryMF m hm).run t (aStart m L hm) := by
    rw [show L + 2 = t + (L + 2 - t) from by omega, TM.run_add]
    exact TM.run_of_halted _ h _
  have hstate : ((carryMF m hm).run (L + 2) (aStart m L hm)).state = CarryCtrlF.done := by
    rw [hfix]
    exact h.elim id id
  rw [A_run_toCell] at hstate
  exact absurd hstate (by simp)

/-! ## §2 B 栏：`L·s` 个比特格各挪一格，`L·s+2` 步内停机、不早于 `L·s` -/

/-- B 栏起点：`n+1` 个比特格（`n` 个 `false` + 一个 `false`）后跟 `mark`。 -/
def bStart (n : ℕ) : Cfg ShiftCtrl Sym :=
  ⟨ShiftCtrl.go none, [], bitSym false, (List.replicate n false).map bitSym ++ [Sym.mark]⟩

theorem B_run_done (n : ℕ) :
    shiftM.run (n + 3) (bStart n)
      = ⟨ShiftCtrl.done, leftOf (false :: false :: List.replicate n false),
          bitSym (lastBit (false :: false :: List.replicate n false)), []⟩ := by
  simpa [bStart] using shift_run_start false (List.replicate n false) []

theorem B_halted (n : ℕ) : shiftM.halted (shiftM.run (n + 3) (bStart n)) := by
  rw [TM.halted, B_run_done]
  exact Or.inl rfl

theorem bStart_right_length (n : ℕ) : (bStart n).right.length = n + 1 := by
  simp [bStart]

/-! ### §2a 右带每步至多缩一格（`leftLen_step_lip` 的右带对偶） -/

theorem rightLen_step_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    c.right.length ≤ (M.step c).right.length + 1 := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases h : M.halted ⟨q, l, a, r⟩
  · simp [TM.step, h]
  · rw [TM.step, ite_eq_right h]
    obtain ⟨q', a', d⟩ := M.δ q a
    cases d with
    | stay => simp [TM.move]
    | left => cases l <;> simp [TM.move] <;> omega
    | right => cases r <;> simp [TM.move]

theorem rightLen_run_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    c.right.length ≤ (M.run t c).right.length + t := by
  induction t generalizing c with
  | zero => simp [TM.run]
  | succ t ih =>
      rw [TM.run_succ]
      have h1 := rightLen_step_le M (M.run t c)
      have h2 := ih c
      omega

/-- `L·s` 步之前一步都不停。 -/
theorem B_noHalt (n t : ℕ) (ht : t < n + 1) :
    ¬ shiftM.halted (shiftM.run t (bStart n)) := by
  intro h
  have hfix : shiftM.run (n + 3) (bStart n) = shiftM.run t (bStart n) := by
    rw [show n + 3 = t + (n + 3 - t) from by omega, TM.run_add]
    exact TM.run_of_halted _ h _
  have hlen : (bStart n).right.length ≤ (shiftM.run (n + 3) (bStart n)).right.length + t := by
    rw [hfix]
    exact rightLen_run_le shiftM t _
  rw [B_run_done, bStart_right_length] at hlen
  simp at hlen
  omega

/-! ## §3 两栏各自的状态数 + 步数（`run` 语句，非 `def`） -/

/-- **A 栏账**：状态数 `2m+1`（恰等），`L+3` 步停机且不早停。 -/
theorem A_column (m L : ℕ) (hm : 0 < m) :
    Fintype.card (CarryCtrlF m) = 2 * m + 1
    ∧ (carryMF m hm).halted ((carryMF m hm).run (L + 3) (aStart m L hm))
    ∧ (∀ t, t < L + 3 → ¬ (carryMF m hm).halted ((carryMF m hm).run t (aStart m L hm))) :=
  ⟨A_stateCount m, A_halted m L hm, fun t ht => A_noHalt m L hm t ht⟩

/-- **B 栏账**：状态数 `4`，`L·s+2` 步内停机、不早于 `L·s` 步（`s = blockWidth m`）。 -/
theorem B_column (m L : ℕ) (hm : 2 ≤ m) (hL : 1 ≤ L) :
    Fintype.card ShiftCtrl = 4
    ∧ shiftM.halted (shiftM.run (L * blockWidth m + 2) (bStart (L * blockWidth m - 1)))
    ∧ (∀ t, t < L * blockWidth m →
        ¬ shiftM.halted (shiftM.run t (bStart (L * blockWidth m - 1)))) := by
  have hs : 0 < L * blockWidth m := by
    have : 0 < blockWidth m := by simp [blockWidth]
    exact Nat.mul_pos (by omega) this
  refine ⟨B_stateCount, ?_, ?_⟩
  · have h := B_halted (n := L * blockWidth m - 1)
    rwa [show L * blockWidth m - 1 + 3 = L * blockWidth m + 2 from by omega] at h
  · intro t ht
    exact B_noHalt (n := L * blockWidth m - 1) t (by omega)


/-! ## §3b `blockWidth` 的机检刻画（修 `CarryTradeoff.blockWidth` 文档里 `⌈log₂ m⌉` 的错误） -/

/-- **`blockWidth` 是「最小 `w` 使 `m < 2^w`」**（`m ≥ 1`）：
`blockWidth m ≤ w ↔ m < 2^w`。于是 `blockWidth 4 = 3`（`4 < 8`，而 `¬ 4 < 4`），
**不是** `⌈log₂ 4⌉ = 2`。 -/
theorem blockWidth_spec {m : ℕ} (hm : 0 < m) (w : ℕ) : blockWidth m ≤ w ↔ m < 2 ^ w := by
  constructor
  · intro h
    have h2 : m.log2 < w := by simp [blockWidth] at h; omega
    exact (Nat.log2_lt (n := m) (k := w) (by omega)).mp h2
  · intro h
    have h2 := (Nat.log2_lt (n := m) (k := w) (by omega)).mpr h
    simp [blockWidth]; omega

theorem blockWidth_four : blockWidth 4 = 3 := by decide


/-! ## §4 真权衡：状态数与 `run` 步数放进同一条定理 -/

/-- **状态数那一半**：`m ≥ 2` 时 A 的状态数严格多于 B。 -/
theorem tradeoff_states (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (CarryCtrlF m) = 2 * m + 1
    ∧ Fintype.card ShiftCtrl = 4
    ∧ 4 < Fintype.card (CarryCtrlF m) := by
  refine ⟨A_stateCount m, B_stateCount, ?_⟩
  rw [A_stateCount]; omega

/-- **步数那一半**：`L ≥ 3` 时 B 的停机下界 `L·s` 已经不少于 A 的**精确**停机时刻 `L+3`。
两栏同时出现在结论里，且都是 `run` 语句。 -/
theorem tradeoff_steps (m L : ℕ) (hm : 2 ≤ m) (hL : 3 ≤ L) :
    (carryMF m (by omega)).halted ((carryMF m (by omega)).run (L + 3) (aStart m L (by omega)))
    ∧ (∀ t, t < L * blockWidth m →
        ¬ shiftM.halted (shiftM.run t (bStart (L * blockWidth m - 1))))
    ∧ L + 3 ≤ L * blockWidth m := by
  have hs : 2 ≤ blockWidth m := by
    have h1 : 1 ≤ Nat.log2 m :=
      (Nat.le_log2 (by omega : m ≠ 0)).mpr (by simpa using hm)
    simp only [blockWidth]; omega
  refine ⟨A_halted m L (by omega), (B_column m L hm (by omega)).2.2, ?_⟩
  nlinarith

/-- **交换比不是常数**：对任意 `C`，都存在 `(m, L)` 使得（i）A 的状态严格多于 B，
（ii）`C` 倍 A 的步数仍盖不住 B 的步数下界 `L·s`。也就是说「省状态」的代价无法用任何
固定倍数折算——这才是「真权衡（无法同时最优）」的机检形式。 -/
theorem no_constant_exchange (C : ℕ) :
    ∃ m L : ℕ, 2 ≤ m ∧ 3 ≤ L
      ∧ 4 < Fintype.card (CarryCtrlF m)
      ∧ C * (L + 3) < L * blockWidth m := by
  have hm2 : 2 ≤ 2 ^ (C + 3) :=
    Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega : C + 3 ≠ 0))
  refine ⟨2 ^ (C + 3), C + 3, hm2, by omega, ?_, ?_⟩
  · rw [A_stateCount]; omega
  · have hs : blockWidth (2 ^ (C + 3)) = C + 4 := by
      simp [blockWidth, Nat.log2_two_pow]
    rw [hs]
    nlinarith

/-- **具体一例 `m = 2, L = 3`**：A 状态 `5`、B 状态 `4`；A 恰 `6` 步停（`5` 步时还不停）；
B 的块是 `3·2 = 6` 个比特格，`8` 步内停、`6` 步前不停。 -/
theorem concrete_two_three :
    Fintype.card (CarryCtrlF 2) = 5 ∧ Fintype.card ShiftCtrl = 4
    ∧ blockWidth 2 = 2
    ∧ (carryMF 2 (by omega)).halted ((carryMF 2 (by omega)).run 6 (aStart 2 3 (by omega)))
    ∧ ¬ (carryMF 2 (by omega)).halted ((carryMF 2 (by omega)).run 5 (aStart 2 3 (by omega)))
    ∧ shiftM.halted (shiftM.run 8 (bStart 5))
    ∧ ¬ shiftM.halted (shiftM.run 5 (bStart 5)) :=
  ⟨A_stateCount 2, B_stateCount, by decide, A_halted 2 3 (by omega),
    A_noHalt 2 3 (by omega) 5 (by omega), by simpa using B_halted 5, B_noHalt 5 5 (by omega)⟩

/-- **具体一例 `m = 5, L = 10`**：A 状态 `11`、B 状态 `4`；`s = 3`，A 恰 `13` 步停；
B 的块是 `30` 个比特格，`32` 步内停、`30` 步前不停。 -/
theorem concrete_five_ten :
    Fintype.card (CarryCtrlF 5) = 11 ∧ Fintype.card ShiftCtrl = 4
    ∧ blockWidth 5 = 3
    ∧ (carryMF 5 (by omega)).halted ((carryMF 5 (by omega)).run 13 (aStart 5 10 (by omega)))
    ∧ ¬ (carryMF 5 (by omega)).halted ((carryMF 5 (by omega)).run 12 (aStart 5 10 (by omega)))
    ∧ shiftM.halted (shiftM.run 32 (bStart 29))
    ∧ ¬ shiftM.halted (shiftM.run 29 (bStart 29)) :=
  ⟨A_stateCount 5, B_stateCount, by decide, A_halted 5 10 (by omega),
    A_noHalt 5 10 (by omega) 12 (by omega), by simpa using B_halted 29,
    B_noHalt 29 29 (by omega)⟩

/-! ## §5 自检结论与卡点 -/

/-!
1. **前提不空**：`m ≥ 2`、`L ≥ 3` 都可实例化（§4 两个具体例）；`aStart` / `bStart` 是显式配置。
2. **只证到上界/下界的地方**（诚实披露）：B 的停机时刻只有 `[L·s, L·s+2]` 这个夹逼，
   **没有**精确到 `L·s+1`（差一格；要证它需要 B 的逐格轨迹 `run t = ⟨go …, take t …⟩`，
   本文件没做）。所以 §4 用的是 B 的**下界** `L·s`。A 的 `L+3` 是精确的（有 `A_noHalt`）。
3. **不是真「同一函数」**：A 是 1 个符号走 `L` 格，B 是 `L` 个符号各走 1 格；对齐的是
   「`L` 个符号格的搬运量」。这不是同一个函数在两个算法下的代价，而是两笔同量级信息搬运的
   代价对比——写清楚，不冒充更强的结论。
-/

/-! ## 公理自检 -/

#print axioms A_run_toCell
#print axioms A_run_done
#print axioms A_halted
#print axioms A_noHalt
#print axioms B_run_done
#print axioms B_halted
#print axioms rightLen_step_le
#print axioms rightLen_run_le
#print axioms B_noHalt
#print axioms blockWidth_spec
#print axioms blockWidth_four
#print axioms A_column
#print axioms B_column
#print axioms tradeoff_states
#print axioms tradeoff_steps
#print axioms no_constant_exchange
#print axioms concrete_two_three
#print axioms concrete_five_ten

end CarryTradeoffSharp
end PvsNP
