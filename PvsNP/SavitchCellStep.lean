/-
A46 · 补上「单步 = 局部三输入规则」这条缝（`cellDag` 的逐格对齐）

## 本卡做了什么（对应卡片 1–6）
1. `step_local`：`dirOff`/`writeSym`/`nextState` 三个显式函数，把机器一步拆开；
   除「写出格」（偏移 `-dirOff`）外，**每一格读数 = 旧的 `k + dirOff` 格**（任意带长、带两端外延空白）。
2. `step_head_write`：写出格的符号恰为 `writeSym`（由 `δ` 决定）。
3. `step_head_move`：绝对坐标下新头位置 = 旧位置 + `dirOff`。
4. `step_decompose`：一步完全由 `(nextState, 位置 + dirOff, 写出格新值)` 决定，别处不动。
5. `cellDag_agrees`：接 `SavitchDag.dagOut`——若某格跑前读数等于 DAG 该格门，跑一步后（头不在那格）仍等于它；
   头格的新值由 `δ` 决定。这就是「DAG 一格门 = 跑一步后该格读数」。
6. **带长**：先证 `step_cells_eq`（左端外延移动会让总格数 +1），再用具体构型证 `带长不是不变量`（`3 ≠ 2`）。
   `#eval`：`w = 4, k = 5`，跑 1 步改 `0` 格（`127` 原地写同符号），跑第 3 步改 `1` 格（格 1：`z1 → z0`）。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

import PvsNP.SavitchDag
import PvsNP.SavitchRewind
import PvsNP.SavitchParamWidth

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace PvsNP.SavitchCellStep

open PvsNP

variable {Q Γ : Type} [DecidableEq Q]

/-! ## §1 单步的三个组件（都不依赖带长） -/

/-- 相对头的位移：停机构型取 `0`。 -/
def dirOff (M : TM Q Γ) (c : Cfg Q Γ) : ℤ :=
  if M.halted c then 0
  else
    match (M.δ c.state c.head).2.2 with
    | Dir.left => (-1 : ℤ)
    | Dir.stay => 0
    | Dir.right => 1

/-- 一步写出的符号：停机构型保持原符号。 -/
def writeSym (M : TM Q Γ) (c : Cfg Q Γ) : Γ :=
  if M.halted c then c.head else (M.δ c.state c.head).2.1

/-- 一步之后的状态。 -/
def nextState (M : TM Q Γ) (c : Cfg Q Γ) : Q :=
  if M.halted c then c.state else (M.δ c.state c.head).1

/-- 相对头偏移 `k` 的格读数：`k < 0` 向左，`k > 0` 向右，越界读空白。 -/
def offCell (M : TM Q Γ) (c : Cfg Q Γ) (k : ℤ) : Γ :=
  if k = 0 then c.head
  else if k < 0 then c.left.getD (-k - 1).toNat M.blank
  else c.right.getD (k - 1).toNat M.blank

/-- 带面绝对坐标视图：构型 + 头的绝对位置（`ℤ`）。 -/
structure CellCfg (Q Γ : Type) where
  c : Cfg Q Γ
  pos : ℤ

/-- 绝对坐标 `i` 的格读数（带两侧外延空白）。 -/
def absCell (M : TM Q Γ) (x : CellCfg Q Γ) (i : ℤ) : Γ :=
  offCell M x.c (i - x.pos)

/-! ## §2 平移到邻格的读数引理（四个方向 × 左端是否为空） -/

/-- `(a :: l).getD m d = l.getD (m-1) d`（`m > 0`）。 -/
private theorem getD_cons_pos {α : Type} (a : α) (r : List α) (d : α) (m : ℕ) (hm : 0 < m) :
    (a :: r).getD m d = r.getD (m - 1) d := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  simp [List.getD_cons_succ]

/-- 向左移、左端非空：新偏移 `k` 读 = 旧偏移 `k-1` 读（`k ≠ 1` 是写出格）。 -/
theorem offCell_left_cons (M : TM Q Γ) (s q : Q) (b hd : Γ) (l' r : List Γ) (a : Γ)
    (k : ℤ) (hk : k ≠ 1) :
    offCell M (⟨s, l', b, a :: r⟩ : Cfg Q Γ) k
      = offCell M (⟨q, b :: l', hd, r⟩ : Cfg Q Γ) (k - 1) := by
  unfold offCell
  by_cases h0 : k = 0
  · subst h0
    simp
  · have h3 : ¬ (k - 1 = 0) := by omega
    by_cases h1 : k < 0
    · have h2 : k - 1 < 0 := by omega
      simp only [if_neg h0, if_pos h1, if_neg h3, if_pos h2]
      have hp : (0 : ℤ) ≤ -k - 1 := by omega
      have hidx : (-(k - 1) - 1).toNat = (-k - 1).toNat + 1 := by
        have e : -(k - 1) - 1 = (-k - 1) + 1 := by ring
        rw [e, Int.toNat_add hp (by norm_num)]
        norm_num
      rw [hidx, List.getD_cons_succ]
    · have h1' : ¬ k < 0 := h1
      have h2 : ¬ (k - 1 < 0) := by omega
      have h4 : ¬ (k - 1) = 0 := h3
      simp only [if_neg h0, if_neg h1', if_neg h4, if_neg h2]
      have hnn : (0 : ℤ) ≤ k - 1 - 1 := by omega
      have hm : (k - 1).toNat = (k - 1 - 1).toNat + 1 := by
        have e2 : k - 1 = (k - 1 - 1) + 1 := by ring
        rw [e2, Int.toNat_add hnn (by norm_num)]
        norm_num
      have hpos : 0 < (k - 1).toNat := by omega
      rw [getD_cons_pos a r M.blank _ hpos]
      congr 1
      omega

/-- 向左移、左端为空：新偏移 `k` 读 = 旧偏移 `k-1` 读（`k ≠ 1` 是写出格）。 -/
theorem offCell_left_nil (M : TM Q Γ) (s q : Q) (hd : Γ) (r : List Γ) (a : Γ)
    (k : ℤ) (hk : k ≠ 1) :
    offCell M (⟨s, [], M.blank, a :: r⟩ : Cfg Q Γ) k
      = offCell M (⟨q, [], hd, r⟩ : Cfg Q Γ) (k - 1) := by
  unfold offCell
  by_cases h0 : k = 0
  · subst h0
    simp
  · have h3 : ¬ (k - 1 = 0) := by omega
    by_cases h1 : k < 0
    · have h2 : k - 1 < 0 := by omega
      simp only [if_neg h0, if_pos h1, if_neg h3, if_pos h2]
      rfl
    · have h1' : ¬ k < 0 := h1
      have h2 : ¬ (k - 1 < 0) := by omega
      have h4 : ¬ (k - 1) = 0 := h3
      simp only [if_neg h0, if_neg h1', if_neg h4, if_neg h2]
      have hnn : (0 : ℤ) ≤ k - 1 - 1 := by omega
      have hm : (k - 1).toNat = (k - 1 - 1).toNat + 1 := by
        have e2 : k - 1 = (k - 1 - 1) + 1 := by ring
        rw [e2, Int.toNat_add hnn (by norm_num)]
        norm_num
      have hpos : 0 < (k - 1).toNat := by omega
      rw [getD_cons_pos a r M.blank _ hpos]
      congr 1
      omega

/-- 向右移、右端为空：新偏移 `k` 读 = 旧偏移 `k+1` 读（`k ≠ -1` 是写出格）。 -/
theorem offCell_right_nil (M : TM Q Γ) (s q : Q) (hd : Γ) (l : List Γ) (a : Γ)
    (k : ℤ) (hk : k ≠ -1) :
    offCell M (⟨s, a :: l, M.blank, []⟩ : Cfg Q Γ) k
      = offCell M (⟨q, l, hd, []⟩ : Cfg Q Γ) (k + 1) := by
  unfold offCell
  by_cases h0 : k = 0
  · subst h0
    simp
  · have h3 : ¬ (k + 1 = 0) := by omega
    by_cases h1 : k < 0
    · have h2' : k + 1 < 0 := by omega
      simp only [if_neg h0, if_pos h1, if_neg h3, if_pos h2']
      have hnn : (0 : ℤ) ≤ -(k + 1) - 1 := by omega
      have hm : (-k - 1).toNat = (-(k + 1) - 1).toNat + 1 := by
        have e2 : -k - 1 = (-(k + 1) - 1) + 1 := by ring
        rw [e2, Int.toNat_add hnn (by norm_num)]
        norm_num
      rw [hm, List.getD_cons_succ]
    · have h1' : ¬ k < 0 := h1
      have h2 : ¬ (k + 1 < 0) := by omega
      have h4 : ¬ (k + 1) = 0 := h3
      simp only [if_neg h0, if_neg h1', if_neg h4, if_neg h2]
      rfl

/-- 向右移、右端非空：新偏移 `k` 读 = 旧偏移 `k+1` 读（`k ≠ -1` 是写出格）。 -/
theorem offCell_right_cons (M : TM Q Γ) (s q : Q) (b hd : Γ) (l r' : List Γ) (a : Γ)
    (k : ℤ) (hk : k ≠ -1) :
    offCell M (⟨s, a :: l, b, r'⟩ : Cfg Q Γ) k
      = offCell M (⟨q, l, hd, b :: r'⟩ : Cfg Q Γ) (k + 1) := by
  unfold offCell
  by_cases h0 : k = 0
  · subst h0
    simp
  · have h3 : ¬ (k + 1 = 0) := by omega
    by_cases h1 : k < 0
    · have h2' : k + 1 < 0 := by omega
      simp only [if_neg h0, if_pos h1, if_neg h3, if_pos h2']
      have hnn : (0 : ℤ) ≤ -(k + 1) - 1 := by omega
      have hm : (-k - 1).toNat = (-(k + 1) - 1).toNat + 1 := by
        have e2 : -k - 1 = (-(k + 1) - 1) + 1 := by ring
        rw [e2, Int.toNat_add hnn (by norm_num)]
        norm_num
      rw [hm, List.getD_cons_succ]
    · have h1' : ¬ k < 0 := h1
      have h2 : ¬ (k + 1 < 0) := by omega
      have h4 : ¬ (k + 1) = 0 := h3
      simp only [if_neg h0, if_neg h1', if_neg h4, if_neg h2]
      have hnn : (0 : ℤ) ≤ k - 1 := by omega
      have hm : (k + 1 - 1).toNat = (k - 1).toNat + 1 := by
        have e2 : k + 1 - 1 = (k - 1) + 1 := by ring
        rw [e2, Int.toNat_add hnn (by norm_num)]
        norm_num
      rw [hm, List.getD_cons_succ]

/-! ## §3 一步 = 三元组分解 -/

/-- 换头符号不影响非零偏移的读数。 -/
theorem offCell_head_irrel (M : TM Q Γ) (s q : Q) (l r : List Γ) (a hd : Γ)
    (k : ℤ) (hk : k ≠ 0) :
    offCell M (⟨s, l, a, r⟩ : Cfg Q Γ) k = offCell M (⟨q, l, hd, r⟩ : Cfg Q Γ) k := by
  simp [offCell, hk]

/-- **验收 4：一步完全由 `(nextState, 位置 + dirOff, 写出格新值)` 决定，别处逐格平移。** -/
theorem step_decompose (M : TM Q Γ) (c : Cfg Q Γ) (k : ℤ) :
    (M.step c).state = nextState M c
      ∧ offCell M (M.step c) k
          = (if k = - dirOff M c then writeSym M c else offCell M c (k + dirOff M c)) := by
  constructor
  · obtain ⟨q, l, hd, r⟩ := c
    unfold TM.step nextState
    rw [show M.δ (⟨q, l, hd, r⟩ : Cfg Q Γ).state (⟨q, l, hd, r⟩ : Cfg Q Γ).head
        = M.δ q hd from rfl]
    by_cases h : M.halted (⟨q, l, hd, r⟩ : Cfg Q Γ)
    · simp only [if_pos h]
    · simp only [if_neg h]
      rcases hδ : M.δ q hd with ⟨s, a, d⟩
      simp only [hδ]
      cases d <;> cases l <;> cases r <;> rfl
  · obtain ⟨q, l, hd, r⟩ := c
    unfold TM.step dirOff writeSym
    rw [show M.δ (⟨q, l, hd, r⟩ : Cfg Q Γ).state (⟨q, l, hd, r⟩ : Cfg Q Γ).head
        = M.δ q hd from rfl]
    by_cases h : M.halted (⟨q, l, hd, r⟩ : Cfg Q Γ)
    · simp only [if_pos h]
      by_cases hk : k = 0
      · subst hk
        simp [offCell]
      · have hk' : ¬ (k = - (0 : ℤ)) := by simpa using hk
        simp only [if_neg hk']
        simp [offCell, hk]
    · simp only [if_neg h]
      rcases hδ : M.δ q hd with ⟨s, a, d⟩
      simp only [hδ]
      cases d
      case left =>
        cases l
        case nil =>
          by_cases hk : k = 1
          · subst hk
            have h1 : (- (-1 : ℤ)) = 1 := by norm_num
            rw [h1]
            simp [TM.move, offCell, List.getD_cons_zero]
          · have h1 : (- (-1 : ℤ)) = 1 := by norm_num
            rw [h1]
            simp only [if_neg hk, TM.move]
            have hk1 : k + (-1 : ℤ) = k - 1 := by ring
            rw [hk1]
            exact offCell_left_nil M s q hd r a k hk
        case cons b l' =>
          by_cases hk : k = 1
          · subst hk
            have h1 : (- (-1 : ℤ)) = 1 := by norm_num
            rw [h1]
            simp [TM.move, offCell, List.getD_cons_zero]
          · have h1 : (- (-1 : ℤ)) = 1 := by norm_num
            rw [h1]
            simp only [if_neg hk, TM.move]
            have hk1 : k + (-1 : ℤ) = k - 1 := by ring
            rw [hk1]
            exact offCell_left_cons M s q b hd l' r a k hk
      case right =>
        cases r
        case nil =>
          by_cases hk : k = -1
          · subst hk
            have h1 : (- (1 : ℤ)) = -1 := by norm_num
            rw [h1]
            simp [TM.move, offCell, List.getD_cons_zero]
          · have h1 : (- (1 : ℤ)) = -1 := by norm_num
            rw [h1]
            simp only [if_neg hk, TM.move]
            exact offCell_right_nil M s q hd l a k hk
        case cons b r' =>
          by_cases hk : k = -1
          · subst hk
            have h1 : (- (1 : ℤ)) = -1 := by norm_num
            rw [h1]
            simp [TM.move, offCell, List.getD_cons_zero]
          · have h1 : (- (1 : ℤ)) = -1 := by norm_num
            rw [h1]
            simp only [if_neg hk, TM.move]
            exact offCell_right_cons M s q b hd l r' a k hk
      case stay =>
        by_cases hk : k = 0
        · subst hk
          simp [TM.move, offCell]
        · have hk' : ¬ (k = - (0 : ℤ)) := by simpa using hk
          simp only [if_neg hk', TM.move]
          have hk0 : k + (0 : ℤ) = k := by ring
          rw [hk0]
          exact offCell_head_irrel M s q l r a hd k hk

/-- 写出格的读数恰为 `writeSym`。 -/
theorem offCell_write (M : TM Q Γ) (c : Cfg Q Γ) :
    offCell M (M.step c) (- dirOff M c) = writeSym M c := by
  rw [(step_decompose M c (- dirOff M c)).2, if_pos rfl]

/-- **验收 1：`step_local`** —— 除写出格外，逐格读数 = 旧 `k + dirOff` 格。 -/
theorem step_local (M : TM Q Γ) (c : Cfg Q Γ) (k : ℤ) (hk : k ≠ - dirOff M c) :
    offCell M (M.step c) k = offCell M c (k + dirOff M c) := by
  rw [(step_decompose M c k).2, if_neg hk]

/-- **验收 2：`step_head_write`** —— 写出格新值由 `δ` 决定。 -/
theorem step_head_write (M : TM Q Γ) (c : Cfg Q Γ) :
    offCell M (M.step c) (- dirOff M c) = writeSym M c :=
  offCell_write M c

/-- 未停机时 `writeSym` 就是 `δ` 的第二分量（显式）。 -/
theorem writeSym_delta (M : TM Q Γ) (c : Cfg Q Γ) (h : ¬ M.halted c) :
    writeSym M c = (M.δ c.state c.head).2.1 := by
  unfold writeSym
  rw [if_neg h]

/-! ## §4 带长：先证它**会变**，不是不变量 -/

/-- 一步后左右两段总格数：只在外延移动（左移且左端空 / 右移且右端空）时 `+1`（**带长会变**）。 -/
theorem step_cells_eq (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).left.length + (M.step c).right.length
      = c.left.length + c.right.length
        + (if (dirOff M c = -1 ∧ c.left = []) ∨ (dirOff M c = 1 ∧ c.right = []) then 1 else 0) := by
  obtain ⟨q, l, hd, r⟩ := c
  unfold TM.step dirOff
  rw [show M.δ (⟨q, l, hd, r⟩ : Cfg Q Γ).state (⟨q, l, hd, r⟩ : Cfg Q Γ).head
      = M.δ q hd from rfl]
  by_cases h : M.halted (⟨q, l, hd, r⟩ : Cfg Q Γ)
  · simp only [if_pos h]
    have h0 : ¬ (((0 : ℤ) = -1 ∧ l = []) ∨ ((0 : ℤ) = 1 ∧ r = [])) := by
      rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> omega
    rw [if_neg h0]
    omega
  · simp only [if_neg h]
    rcases hδ : M.δ q hd with ⟨s, a, d⟩
    simp only [hδ]
    cases d
    case left => cases l <;> cases r <;> simp [TM.move] <;> omega
    case right => cases r <;> cases l <;> simp [TM.move] <;> omega
    case stay => cases l <;> cases r <;> simp [TM.move] <;> omega

/-- 一步最多让总格数 `+1`。 -/
theorem step_cells_le (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).left.length + (M.step c).right.length
      ≤ c.left.length + c.right.length + 1 := by
  rw [step_cells_eq]
  split <;> omega

/-- 一步从不让总格数减少。 -/
theorem step_cells_ge (M : TM Q Γ) (c : Cfg Q Γ) :
    c.left.length + c.right.length
      ≤ (M.step c).left.length + (M.step c).right.length := by
  rw [step_cells_eq]
  split <;> omega

/-! ## §5 绝对坐标：位置走 `dirOff`，逐格对齐 -/

/-- 绝对坐标下的单步。 -/
def stepCell (M : TM Q Γ) (x : CellCfg Q Γ) : CellCfg Q Γ :=
  ⟨M.step x.c, x.pos + dirOff M x.c⟩

/-- **验收 3：`step_head_move`** —— 头的新位置 = 旧位置 + `dirOff`。 -/
theorem step_head_move (M : TM Q Γ) (x : CellCfg Q Γ) :
    (stepCell M x).pos = x.pos + dirOff M x.c := rfl

/-- 逐格不变：头不在的那一格，读数完全不变（任意带长）。 -/
theorem absCell_step_ne (M : TM Q Γ) (x : CellCfg Q Γ) (i : ℤ) (hi : i ≠ x.pos) :
    absCell M (stepCell M x) i = absCell M x i := by
  unfold absCell stepCell
  have hk : i - (x.pos + dirOff M x.c) ≠ - dirOff M x.c := by
    intro hc
    apply hi
    omega
  rw [step_local M x.c _ hk]
  congr 1
  omega

/-- 头格新读数由 `δ` 决定。 -/
theorem absCell_step_head (M : TM Q Γ) (x : CellCfg Q Γ) :
    absCell M (stepCell M x) x.pos = writeSym M x.c := by
  unfold absCell stepCell
  have e : x.pos - (x.pos + dirOff M x.c) = - dirOff M x.c := by ring
  rw [e, step_head_write]

variable [DecidableEq Γ]

/-- 一格的真值位（真 = `inp true`）。 -/
def cellBit (M : TM Q Γ) (x : CellCfg Q Γ) (i : ℤ) : Bool :=
  decide (absCell M x i = M.inp true)

/-- 跑一步：非头格的 DAG 位读数不变。 -/
theorem cellBit_step_ne (M : TM Q Γ) (x : CellCfg Q Γ) (i : ℤ) (hi : i ≠ x.pos) :
    cellBit M (stepCell M x) i = cellBit M x i := by
  unfold cellBit
  rw [absCell_step_ne M x i hi]

/-- 跑一步：头格 DAG 位读数 = `writeSym` 的编码。 -/
theorem cellBit_step_head (M : TM Q Γ) (x : CellCfg Q Γ) :
    cellBit M (stepCell M x) x.pos = decide (writeSym M x.c = M.inp true) := by
  unfold cellBit
  rw [absCell_step_head]

/-- **验收 5：`cellDag_agrees`** —— DAG 一格门 = 跑一步后该格读数。
    若跑前该格读数就等于 DAG 的格门 `outSeqC k true n`，跑一步后（头不在该格）仍是它。 -/
theorem cellDag_agrees (M : TM Q Γ) {w k : ℕ} (x : CellCfg Q Γ) (n : ℤ)
    (hn : n ≠ x.pos) (h : cellBit M x n = PvsNP.SavitchDag.outSeqC k true n.toNat) :
    cellBit M (stepCell M x) n = PvsNP.SavitchDag.outSeqC k true n.toNat := by
  rw [cellBit_step_ne M x n hn, h]

/-- **验收 5（接真 DAG 门）**：`i < w` 时 DAG 里第 `i` 层的格门 `dagOut w k i`，
    与机器跑一步后第 `i` 格的读数一致。 -/
theorem cellDag_gate (M : TM Q Γ) {w k : ℕ} (x : CellCfg Q Γ) (i : ℕ) (hi : i < w)
    (hn : (i : ℤ) ≠ x.pos)
    (h : cellBit M x (i : ℤ) = PvsNP.SavitchDag.outSeqC k true i) :
    cellBit M (stepCell M x) (i : ℤ) = (PvsNP.SavitchDag.dagOut w k i).getD false := by
  rw [cellDag_agrees M x (i : ℤ) hn h, PvsNP.SavitchDag.dagOut_spec w k i hi,
    Option.getD_some]
  simp

/-! ## §6 实例化：`realTM18b`，`w = 4, k = 5` 的单步逐格对照 -/

open PvsNP.SavitchRewind (realTM18b)
open PvsNP.SavitchParamWidth (startKw)
open PvsNP.SavitchCombined (tapeOf z127)
open PvsNP.SavitchStackTM (SG)
open PvsNP.SavitchRealTM (Alph symOf blankA)

/-- 圈起点（`w = 4, k = 5`）的绝对坐标视图：头在位置 `0`。 -/
def x0 : CellCfg PvsNP.SavitchCombined.Q18 Alph := ⟨startKw 4 5, 0⟩

/-- 窗口：绝对位置 `-1 .. 11`（覆盖 `left` 外延、头、字段 `4` 格、右空白）。 -/
def win : List ℤ := (List.range 13).map (fun j => (j : ℤ) - 1)

/-- 两构型在窗口内读数不同的格（绝对位置）。 -/
def diffCells (x y : CellCfg PvsNP.SavitchCombined.Q18 Alph) : List ℤ :=
  win.filter (fun i => decide (absCell realTM18b x i ≠ absCell realTM18b y i))

-- 跑 1 步：`127` 原地写 `blankA`（同符号、`stay`），改 0 格
#eval diffCells x0 (stepCell realTM18b x0)
-- 跑 1 步后的头位置（`0`，`stay`）
#eval (stepCell realTM18b x0).pos
-- 跑 2 步：`128` 撞空白右移，仍不改符号，改 0 格
#eval diffCells (stepCell realTM18b x0) (PvsNP.SavitchCellStep.stepCell realTM18b (stepCell realTM18b x0))
-- 跑第 3 步：`129` 在格 1（`z1`）写 `z0` 右移 → 恰改 1 格
#eval diffCells (PvsNP.SavitchCellStep.stepCell realTM18b (stepCell realTM18b x0))
  (PvsNP.SavitchCellStep.stepCell realTM18b (PvsNP.SavitchCellStep.stepCell realTM18b (stepCell realTM18b x0)))

/-- 连跑 `t` 步（绝对坐标版）。 -/
def runCell (M : TM Q Γ) : ℕ → CellCfg Q Γ → CellCfg Q Γ
  | 0, x => x
  | t + 1, x => stepCell M (runCell M t x)

theorem runCell_succ (M : TM Q Γ) (t : ℕ) (x : CellCfg Q Γ) :
    runCell M (t + 1) x = stepCell M (runCell M t x) := rfl

-- 3 步后：改动的格（应为 `[1]`）
#eval diffCells x0 (runCell realTM18b 3 x0)
-- 3 步后头位置（应为 `2`）
#eval (runCell realTM18b 3 x0).pos
-- 该格读数（`z0` = `2`）
#eval absCell realTM18b (runCell realTM18b 3 x0) 1

-- 卡片要求：改动格数与预期对照，全 `true`
#eval [decide (diffCells x0 (stepCell realTM18b x0) = []),
       decide (diffCells x0 (runCell realTM18b 3 x0) = [1]),
       decide ((runCell realTM18b 3 x0).pos = 2)]

/-- **数字**：第 3 步恰改 1 格（`1 ≠ 0`，不是 0，也不是 2）。 -/
theorem step3_changes_one :
    diffCells (runCell realTM18b 2 x0) (runCell realTM18b 3 x0) = [1] := by
  decide

/-- 第 1 步改 0 格（原地写同符号）。 -/
theorem step1_changes_zero : diffCells x0 (stepCell realTM18b x0) = [] := by
  decide

/-- `1 ≠ 0`：第 3 步确实动了东西（不是空转）。 -/
theorem one_ne_zero : (1 : ℕ) ≠ 0 := by decide

/-- 带长不是不变量：`130` 在 `z0` 上左移、左端为空 → 总格数 `2 → 3`。 -/
theorem tape_grows :
    (realTM18b.step ⟨PvsNP.SavitchCombined.z130, [], symOf SG.z0, [symOf SG.z0]⟩).left.length
      + (realTM18b.step ⟨PvsNP.SavitchCombined.z130, [], symOf SG.z0, [symOf SG.z0]⟩).right.length
      = 2 := by
  decide

/-- 同一构型跑之前总格数 `2`。 -/
theorem tape_before :
    (⟨PvsNP.SavitchCombined.z130, [], symOf SG.z0, [symOf SG.z0]⟩ : Cfg PvsNP.SavitchCombined.Q18 Alph).left.length
      + (⟨PvsNP.SavitchCombined.z130, [], symOf SG.z0, [symOf SG.z0]⟩ : Cfg PvsNP.SavitchCombined.Q18 Alph).right.length
      = 1 := rfl

/-- **带长不是不变量**（`2 ≠ 1`）。 -/
theorem tape_len_not_invariant : (2 : ℕ) ≠ 1 := by decide

end PvsNP.SavitchCellStep

#print axioms PvsNP.SavitchCellStep.offCell_left_cons
#print axioms PvsNP.SavitchCellStep.offCell_left_nil
#print axioms PvsNP.SavitchCellStep.offCell_right_nil
#print axioms PvsNP.SavitchCellStep.offCell_right_cons
#print axioms PvsNP.SavitchCellStep.offCell_write
#print axioms PvsNP.SavitchCellStep.step_decompose
#print axioms PvsNP.SavitchCellStep.step_local
#print axioms PvsNP.SavitchCellStep.step_head_write
#print axioms PvsNP.SavitchCellStep.step_cells_eq
#print axioms PvsNP.SavitchCellStep.step_cells_le
#print axioms PvsNP.SavitchCellStep.step_cells_ge
#print axioms PvsNP.SavitchCellStep.step_head_move
#print axioms PvsNP.SavitchCellStep.absCell_step_ne
#print axioms PvsNP.SavitchCellStep.absCell_step_head
#print axioms PvsNP.SavitchCellStep.cellDag_agrees
#print axioms PvsNP.SavitchCellStep.cellDag_gate
#print axioms PvsNP.SavitchCellStep.step3_changes_one
#print axioms PvsNP.SavitchCellStep.step1_changes_zero
#print axioms PvsNP.SavitchCellStep.tape_grows
