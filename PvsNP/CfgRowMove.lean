import PvsNP.CfgRowCodec

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# S2-N17 · 移动步的格子段对齐（「Γ 内空白」编码）

`CfgRowCodec.toRow` 把「窗口外」写成专用空白位 `blankBit m`（第 `m` 位），
而 `TM.move` 在右带为空、头继续右移时新头填的是**真符号** `M.blank : Fin m`，
两边在 `p = T` 那格不等，格子段逐位对比做不下去。

本文件另立一套编码 `toRowB`：**窗口内每一格永远是 `Fin m` 的真符号**，
窗外一律填 `M.blank`；一热仍用 `m+1` 位，但第 `m` 位恒为 `false`（保留位，不解码成任何东西）。

关键点：这里的窗口是**绝对位置窗口**，头可以不在中心 —— `cfgCellB` / `toRowB` / `ofRowB`
都带一个显式的头位置 `h : Fin (2T+1)`，头位置段就编成 `h` 那一热。
正因为如此，一步移动在窗口里**只改「旧头那一格」和「头位置」两件事**，
`outCellBit`（头在 `p` 就写、否则保持）才逐位对得上 —— 这正是 `toRow` 做不到的。

* §1 `cfgCellB` / `toRowB`：编码、三段取值引理、`toRowB_isOneHot`、第 `m` 位恒 `false`
* §2 `ofRowB`：解码 + `ofRowB_toRowB` 往返恒等
* §3 `cfgCellB_stay` / `cfgCellB_move_left` / `cfgCellB_move_right`：一步的窗口移位（机器侧）
* §4 `toRowB_step_cell_stay` / `_left` / `_right`：格子段逐位对齐 `outCellBit`
* §5 `toRowB_step_stateAt`：状态段对齐 `outStateBit`（`toRowB` 版）

**头位置段不做**：上游 `eval_outHeadBit` 尚未交付，头位置段与 `outHeadBit` 的语义对齐
是已知缺口，本文件不碰。

零 `sorry` / `admit` / 新 `axiom`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace CfgRowMove

open PvsNP.CircuitOneHot
open PvsNP.CfgRow

/-! ## §1 编：`Cfg → 位串`（绝对位置窗口 + 显式头位置） -/

/-- 窗口第 `p` 格的符号：头在 `h`；`p < h` 往左取 `c.left` 的第 `h-1-p` 格，
`p > h` 往右取 `c.right` 的第 `p-h-1` 格，窗外一律 `M.blank`（真符号，不是保留位）。 -/
def cfgCellB {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (h : Fin (2 * T + 1))
    (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) : Fin m :=
  if p.val < h.val then c.left.getD (h.val - 1 - p.val) M.blank
  else if p.val = h.val then c.head
  else c.right.getD (p.val - h.val - 1) M.blank

/-- `Cfg` 编成 one-hot 行位串（格子段 / 状态段 / 头位置段）。 -/
noncomputable def toRowB {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (h : Fin (2 * T + 1))
    (c : Cfg (Fin k) (Fin m)) : Fin (RowW T k m) → Bool := fun i =>
  if h1 : i.val < (2 * T + 1) * (m + 1) then
    ((cfgCellB T M h c ⟨i.val / (m + 1),
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr h1⟩).val == i.val % (m + 1))
  else if h2 : i.val < (2 * T + 1) * (m + 1) + k then
    (c.state.val == i.val - ((2 * T + 1) * (m + 1)))
  else
    (h.val == i.val - ((2 * T + 1) * (m + 1) + k))

/-- 格子段第 `p` 格第 `j` 位。 -/
theorem toRowB_cellAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (h : Fin (2 * T + 1))
    (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) (j : Fin (m + 1)) :
    toRowB T M h c (cellAt T k m p j) = ((cfgCellB T M h c p).val == j.val) := by
  have hlt := cellAt_lt T k m p j
  have hdiv : (cellAt T k m p j).val / (m + 1) = p.val := by
    rw [cellAt_val, Nat.mul_comm p.val (m + 1), Nat.mul_add_div (Nat.succ_pos m),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (cellAt T k m p j).val % (m + 1) = j.val := by
    rw [cellAt_val, Nat.mul_comm p.val (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  unfold toRowB
  rw [dif_pos hlt]
  have hfin : (⟨(cellAt T k m p j).val / (m + 1),
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr hlt⟩ : Fin (2 * T + 1)) = p :=
    Fin.ext hdiv
  rw [hfin, hmod]

/-- 状态段第 `q` 位。 -/
theorem toRowB_stateAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (h : Fin (2 * T + 1))
    (c : Cfg (Fin k) (Fin m)) (q : Fin k) :
    toRowB T M h c (stateAt T k m q) = (c.state.val == q.val) := by
  have hval := stateAt_val T k m q
  have h1 : ¬ (stateAt T k m q).val < (2 * T + 1) * (m + 1) := by rw [hval]; omega
  have h2 : (stateAt T k m q).val < (2 * T + 1) * (m + 1) + k := by rw [hval]; omega
  have hsub : (stateAt T k m q).val - ((2 * T + 1) * (m + 1)) = q.val := by rw [hval]; omega
  unfold toRowB
  rw [dif_neg h1, dif_pos h2, hsub]

/-- 头位置段第 `p` 位：就是「`p` 是不是头位置 `h`」。 -/
theorem toRowB_headAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (h : Fin (2 * T + 1))
    (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    toRowB T M h c (headAt T k m p) = (h.val == p.val) := by
  have hval := headAt_val T k m p
  have h1 : ¬ (headAt T k m p).val < (2 * T + 1) * (m + 1) := by rw [hval]; omega
  have h2 : ¬ (headAt T k m p).val < (2 * T + 1) * (m + 1) + k := by rw [hval]; omega
  have hsub : (headAt T k m p).val - ((2 * T + 1) * (m + 1) + k) = p.val := by rw [hval]; omega
  unfold toRowB
  rw [dif_neg h1, dif_neg h2, hsub]

/-- 状态段只在 `c.state` 那一位为真。 -/
theorem toRowB_stateAt_eq_true {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) (q : Fin k) :
    toRowB T M h c (stateAt T k m q) = true ↔ q = c.state := by
  rw [toRowB_stateAt, beq_iff_eq, Fin.ext_iff]
  exact eq_comm

/-- 头位置段只在 `h` 那一位为真。 -/
theorem toRowB_headAt_eq_true {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    toRowB T M h c (headAt T k m p) = true ↔ p = h := by
  rw [toRowB_headAt, beq_iff_eq]
  constructor
  · intro hv; exact Fin.ext hv.symm
  · intro hp; rw [hp]

/-- 头不在 `p` 时那一位是 `false`。 -/
theorem toRowB_headAt_eq_false {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) (hp : p ≠ h) :
    toRowB T M h c (headAt T k m p) = false := by
  rw [toRowB_headAt, Bool.eq_false_iff]
  intro hbeq
  exact hp (Fin.ext (beq_iff_eq.mp hbeq)).symm

/-- 头格就是 `c.head`。 -/
theorem cfgCellB_center {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) :
    cfgCellB T M h c h = c.head := by
  unfold cfgCellB
  rw [if_neg (by omega : ¬ h.val < h.val), if_pos rfl]

/-- 窗口左边第 `i` 格（`i < h.val`）就是 `c.left` 的第 `i` 格。 -/
theorem cfgCellB_left {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) (i : Fin h.val) :
    cfgCellB T M h c ⟨h.val - 1 - i.val, by have := i.isLt; omega⟩
      = c.left.getD i.val M.blank := by
  have hlt : h.val - 1 - i.val < h.val := by have := i.isLt; omega
  unfold cfgCellB
  rw [if_pos hlt]
  rw [show h.val - 1 - (h.val - 1 - i.val) = i.val by have := i.isLt; omega]

/-- 窗口右边第 `i` 格（`i < 2T-h.val`）就是 `c.right` 的第 `i` 格。 -/
theorem cfgCellB_right {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) (i : Fin (2 * T + 1 - h.val - 1)) :
    cfgCellB T M h c ⟨h.val + 1 + i.val, by have := i.isLt; omega⟩
      = c.right.getD i.val M.blank := by
  have h1 : ¬ (h.val + 1 + i.val < h.val) := by omega
  have h2 : ¬ (h.val + 1 + i.val = h.val) := by omega
  unfold cfgCellB
  rw [if_neg h1, if_neg h2]
  rw [show h.val + 1 + i.val - h.val - 1 = i.val by omega]

/-- 编出来的行在「头位置 `h` + 头下符号 `c.head`」上满足 `headSymbolAt`。 -/
theorem toRowB_headSymbolAt_center {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) :
    headSymbolAt T k m (toRowB T M h c) h c.head := by
  refine ⟨?_, ?_⟩
  · rw [toRowB_headAt]; exact beq_self_eq_true _
  · intro j
    rw [toRowB_cellAt, cfgCellB_center]
    exact nat_beq_comm _ _

/-- **编出来的行一定是 one-hot 行**（头位置段一热在 `h`）。 -/
theorem toRowB_isOneHot {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) :
    IsOneHotRow T k m (toRowB T M h c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨⟨(cfgCellB T M h c p).val, Nat.lt_succ_of_lt (cfgCellB T M h c p).isLt⟩, ?_, ?_⟩
    · show toRowB T M h c (cellAt T k m p ⟨(cfgCellB T M h c p).val,
        Nat.lt_succ_of_lt (cfgCellB T M h c p).isLt⟩) = true
      rw [toRowB_cellAt]; exact beq_self_eq_true _
    · intro j hj
      rw [toRowB_cellAt] at hj
      exact Fin.ext (beq_iff_eq.mp hj).symm
  · refine ⟨c.state, ?_, ?_⟩
    · show toRowB T M h c (stateAt T k m c.state) = true
      rw [toRowB_stateAt]; exact beq_self_eq_true _
    · intro q hq
      rw [toRowB_stateAt] at hq
      exact Fin.ext (beq_iff_eq.mp hq).symm
  · refine ⟨h, ?_, ?_⟩
    · show toRowB T M h c (headAt T k m h) = true
      rw [toRowB_headAt]; exact beq_self_eq_true _
    · intro p hp
      rw [toRowB_headAt] at hp
      exact Fin.ext (beq_iff_eq.mp hp).symm

/-- 第 `m` 位（保留位）恒为 `false`：格子段里没有真符号会落到那一位。 -/
theorem toRowB_blankBit_false {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    toRowB T M h c (cellAt T k m p (blankBit m)) = false := by
  rw [toRowB_cellAt, Bool.eq_false_iff]
  intro hb
  have hv : (cfgCellB T M h c p).val = m := beq_iff_eq.mp hb
  have hlt := (cfgCellB T M h c p).isLt
  omega

/-! ## §2 解：位串 → `Cfg` -/

/-- 一热的一位回到符号：`val < m` 就是那个符号，保留位给默认值。 -/
def ofCellB {m : ℕ} (dflt : Fin m) (a : Fin (m + 1)) : Fin m :=
  if h : a.val < m then ⟨a.val, h⟩ else dflt

@[simp] theorem ofCellB_symFin {m : ℕ} (dflt : Fin m) (a : Fin m) :
    ofCellB dflt (symFin a) = a := by
  unfold ofCellB symFin
  rw [dif_pos a.isLt]

/-- 去掉远端连续的 `dflt`（窗外空白），其余原样。 -/
def decodeCellsB {m : ℕ} (dflt : Fin m) (l : List (Fin m)) : List (Fin m) :=
  (l.reverse.dropWhile (fun a => a == dflt)).reverse

/-- 位串解回配置（头位置由 `h` 给定；远端空白按 `M.blank` 修剪）。 -/
noncomputable def ofRowB {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (x : Fin (RowW T k m) → Bool) : Cfg (Fin k) (Fin m) where
  state := if hh : ∃ q : Fin k, x (stateAt T k m q) = true then hh.choose else M.start
  left := decodeCellsB M.blank (List.ofFn (fun i : Fin h.val =>
    ofCellB M.blank (cellOf T x ⟨h.val - 1 - i.val, by have := i.isLt; omega⟩)))
  head := ofCellB M.blank (cellOf T x h)
  right := decodeCellsB M.blank (List.ofFn (fun i : Fin (2 * T + 1 - h.val - 1) =>
    ofCellB M.blank (cellOf T x ⟨h.val + 1 + i.val, by have := i.isLt; omega⟩)))

/-- `cellOf` 读 `toRowB` 出来的行，读到的是那一格的符号（一热位）。 -/
theorem cellOf_toRowB {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    cellOf T (toRowB T M h c) p = symFin (cfgCellB T M h c p) := by
  have hwit : ∃ j : Fin (m + 1), toRowB T M h c (cellAt T k m p j) = true :=
    ⟨symFin (cfgCellB T M h c p), by rw [toRowB_cellAt]; exact beq_self_eq_true _⟩
  unfold cellOf
  rw [dif_pos hwit]
  refine Fin.ext ?_
  have hspec : toRowB T M h c (cellAt T k m p hwit.choose) = true := hwit.choose_spec
  rw [toRowB_cellAt] at hspec
  have hv : hwit.choose.val = (cfgCellB T M h c p).val := (beq_iff_eq.mp hspec).symm
  simpa [symFin] using hv

/-- `ofFn` 版 `getD`：从左端起 `n` 个格子，正好是 `l` 再接空白（`b`）。 -/
theorem ofFn_getD_self {m : ℕ} (n : ℕ) (b : Fin m) (l : List (Fin m))
    (hl : l.length ≤ n) :
    List.ofFn (fun i : Fin n => l.getD i.val b) = l ++ List.replicate (n - l.length) b := by
  induction n generalizing l with
  | zero =>
      have hl0 : l.length = 0 := Nat.le_zero.mp hl
      have hnil : l = [] := List.length_eq_zero_iff.mp hl0
      subst hnil
      simp
  | succ n ih =>
      rw [List.ofFn_succ]
      cases l with
      | nil => simp [List.ofFn_const, List.replicate_succ]
      | cons a t =>
          have ht : t.length ≤ n := by simpa using hl
          simp only [List.map_cons, List.length_cons, List.getD_cons_zero]
          rw [Nat.succ_sub_succ_eq_sub]
          refine congrArg (fun xs => a :: xs) ?_
          rw [show (fun i : Fin n => (a :: t).getD (i.succ).val b)
              = (fun i : Fin n => t.getD i.val b) from by
            funext i
            rw [Fin.val_succ, List.getD_cons_succ]]
          exact ih t ht

/-- **往返恒等**：合法配置编了再解，还是它自己。

前提说明（都是「窗口装得下 + 远端不是空白」的常识）：
* `hLlen` / `hRlen`：左边不超过头位置 `h.val` 格，右边不超过 `2T-h.val` 格；
* `hLfar` / `hRfar`：最远那格不是 `M.blank`（否则「那是空白」这件事解不回来）。 -/
theorem ofRowB_toRowB {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m))
    (hLlen : c.left.length ≤ h.val) (hRlen : c.right.length ≤ 2 * T + 1 - h.val - 1)
    (hLfar : c.left.reverse.dropWhile (fun a => a == M.blank) = c.left.reverse)
    (hRfar : c.right.reverse.dropWhile (fun a => a == M.blank) = c.right.reverse) :
    ofRowB T M h (toRowB T M h c) = c := by
  have hex : ∃ q : Fin k, toRowB T M h c (stateAt T k m q) = true :=
    ⟨c.state, by rw [toRowB_stateAt]; exact beq_self_eq_true _⟩
  have hstate : (if hh : ∃ q : Fin k, toRowB T M h c (stateAt T k m q) = true then hh.choose
      else M.start) = c.state := by
    rw [dif_pos hex]
    exact (toRowB_stateAt_eq_true T M h c hex.choose).mp hex.choose_spec
  have hleft : decodeCellsB M.blank (List.ofFn (fun i : Fin h.val =>
      ofCellB M.blank (cellOf T (toRowB T M h c)
        ⟨h.val - 1 - i.val, by have := i.isLt; omega⟩))) = c.left := by
    have hcongr : (List.ofFn (fun i : Fin h.val =>
        ofCellB M.blank (cellOf T (toRowB T M h c)
          ⟨h.val - 1 - i.val, by have := i.isLt; omega⟩)))
        = List.ofFn (fun i : Fin h.val => c.left.getD i.val M.blank) := by
      congr 1
      funext i
      rw [cellOf_toRowB, ofCellB_symFin, cfgCellB_left]
    rw [hcongr, ofFn_getD_self h.val M.blank c.left hLlen]
    unfold decodeCellsB
    rw [List.reverse_append, List.reverse_replicate, dropWhile_replicate_append,
      hLfar, List.reverse_reverse]
  have hright : decodeCellsB M.blank (List.ofFn (fun i : Fin (2 * T + 1 - h.val - 1) =>
      ofCellB M.blank (cellOf T (toRowB T M h c)
        ⟨h.val + 1 + i.val, by have := i.isLt; omega⟩))) = c.right := by
    have hcongr : (List.ofFn (fun i : Fin (2 * T + 1 - h.val - 1) =>
        ofCellB M.blank (cellOf T (toRowB T M h c)
          ⟨h.val + 1 + i.val, by have := i.isLt; omega⟩)))
        = List.ofFn (fun i : Fin (2 * T + 1 - h.val - 1) =>
            c.right.getD i.val M.blank) := by
      congr 1
      funext i
      rw [cellOf_toRowB, ofCellB_symFin, cfgCellB_right]
    rw [hcongr, ofFn_getD_self (2 * T + 1 - h.val - 1) M.blank c.right hRlen]
    unfold decodeCellsB
    rw [List.reverse_append, List.reverse_replicate, dropWhile_replicate_append,
      hRfar, List.reverse_reverse]
  have hhead : ofCellB M.blank (cellOf T (toRowB T M h c) h) = c.head := by
    rw [cellOf_toRowB, cfgCellB_center, ofCellB_symFin]
  unfold ofRowB
  rw [hstate, hleft, hright, hhead]

/-! ## §3 一步移动的窗口移位（机器侧） -/

/-- `.stay` 一步只改「头格 + 状态」，其余格子不动。 -/
theorem cfgCellB_stay {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (h : Fin (2 * T + 1))
    (s : Fin k) (a : Fin m) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    cfgCellB T M h (⟨s, c.left, a, c.right⟩ : Cfg (Fin k) (Fin m)) p
      = if p.val = h.val then a else cfgCellB T M h c p := by
  unfold cfgCellB
  by_cases h2 : p.val = h.val
  · simp only [if_neg (by omega : ¬ p.val < h.val), if_pos h2]
  · by_cases h1 : p.val < h.val
    · simp only [if_pos h1, if_neg h2]
    · simp only [if_neg h1, if_neg h2]

/-- **左移一步**：头从 `h` 挪到 `h'`（`h' = h-1`），窗口里只有旧头格 `h` 被写成 `a`。

左带为空也成立：那时新头就是 `M.blank`、旧窗口 `h-1` 格读到的也正是 `M.blank`。 -/
theorem cfgCellB_move_left {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h h' : Fin (2 * T + 1)) (h'v : h'.val = h.val - 1) (hh : 0 < h.val)
    (s : Fin k) (a : Fin m) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    cfgCellB T M h' (M.move s c.left a c.right Dir.left) p
      = if p.val = h.val then a else cfgCellB T M h c p := by
  cases hr : c.left with
  | nil =>
      rw [show M.move s [] a c.right Dir.left = ⟨s, [], M.blank, a :: c.right⟩ from rfl]
      unfold cfgCellB
      rw [hr]
      by_cases hp1 : p.val < h.val - 1
      · rw [if_pos (by omega : p.val < h'.val), if_neg (by omega : ¬ p.val = h.val),
          if_pos (by omega : p.val < h.val)]
        rfl
      · by_cases hp2 : p.val = h.val - 1
        · rw [if_neg (by omega : ¬ p.val < h'.val), if_pos (by omega : p.val = h'.val),
            if_neg (by omega : ¬ p.val = h.val), if_pos (by omega : p.val < h.val)]
          rfl
        · by_cases hp3 : p.val = h.val
          · rw [if_neg (by omega : ¬ p.val < h'.val), if_neg (by omega : ¬ p.val = h'.val),
              if_pos hp3]
            rw [show p.val - h'.val - 1 = 0 by omega, List.getD_cons_zero]
          · rw [if_neg (by omega : ¬ p.val < h'.val), if_neg (by omega : ¬ p.val = h'.val),
              if_neg hp3, if_neg (by omega : ¬ p.val < h.val), if_neg hp3]
            rw [show p.val - h'.val - 1 = p.val - h.val - 1 + 1 by omega,
              List.getD_cons_succ]
  | cons b l' =>
      rw [show M.move s (b :: l') a c.right Dir.left = ⟨s, l', b, a :: c.right⟩ from rfl]
      unfold cfgCellB
      rw [hr]
      by_cases hp1 : p.val < h.val - 1
      · rw [if_pos (by omega : p.val < h'.val), if_neg (by omega : ¬ p.val = h.val),
          if_pos (by omega : p.val < h.val)]
        rw [show h.val - 1 - p.val = (h'.val - 1 - p.val) + 1 by omega,
          List.getD_cons_succ]
      · by_cases hp2 : p.val = h.val - 1
        · rw [if_neg (by omega : ¬ p.val < h'.val), if_pos (by omega : p.val = h'.val),
            if_neg (by omega : ¬ p.val = h.val), if_pos (by omega : p.val < h.val)]
          rw [show h.val - 1 - p.val = 0 by omega, List.getD_cons_zero]
        · by_cases hp3 : p.val = h.val
          · rw [if_neg (by omega : ¬ p.val < h'.val), if_neg (by omega : ¬ p.val = h'.val),
              if_pos hp3]
            rw [show p.val - h'.val - 1 = 0 by omega, List.getD_cons_zero]
          · rw [if_neg (by omega : ¬ p.val < h'.val), if_neg (by omega : ¬ p.val = h'.val),
              if_neg hp3, if_neg (by omega : ¬ p.val < h.val), if_neg hp3]
            rw [show p.val - h'.val - 1 = p.val - h.val - 1 + 1 by omega,
              List.getD_cons_succ]

/-- **右移一步**：头从 `h` 挪到 `h'`（`h' = h+1`），窗口里只有旧头格 `h` 被写成 `a`。

右带为空也成立（这是本文件的关键点）：那时新头是 `M.blank`、新右带是 `[]`，
而旧窗口 `h+1` 格读到的也正是 `M.blank`（`c.right = []` 的 `getD` 默认值），
两边天然相等 —— 不需要假设右带非空。 -/
theorem cfgCellB_move_right {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h h' : Fin (2 * T + 1)) (h'v : h'.val = h.val + 1)
    (s : Fin k) (a : Fin m) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    cfgCellB T M h' (M.move s c.left a c.right Dir.right) p
      = if p.val = h.val then a else cfgCellB T M h c p := by
  cases hr : c.right with
  | nil =>
      rw [show M.move s c.left a [] Dir.right = ⟨s, a :: c.left, M.blank, []⟩ from rfl]
      unfold cfgCellB
      rw [hr]
      by_cases hp1 : p.val < h.val
      · rw [if_pos (by omega : p.val < h'.val), if_neg (by omega : ¬ p.val = h.val),
          if_pos hp1]
        rw [show h'.val - 1 - p.val = h.val - 1 - p.val + 1 by omega,
          List.getD_cons_succ]
      · by_cases hp2 : p.val = h.val
        · rw [if_pos (by omega : p.val < h'.val), if_pos hp2]
          rw [show h'.val - 1 - p.val = 0 by omega, List.getD_cons_zero]
        · by_cases hp3 : p.val = h.val + 1
          · rw [if_neg (by omega : ¬ p.val < h'.val), if_pos (by omega : p.val = h'.val),
              if_neg hp2, if_neg (by omega : ¬ p.val < h.val), if_neg hp2]
            rfl
          · rw [if_neg (by omega : ¬ p.val < h'.val), if_neg (by omega : ¬ p.val = h'.val),
              if_neg hp2, if_neg (by omega : ¬ p.val < h.val), if_neg hp2]
            rfl
  | cons b r' =>
      rw [show M.move s c.left a (b :: r') Dir.right = ⟨s, a :: c.left, b, r'⟩ from rfl]
      unfold cfgCellB
      rw [hr]
      by_cases hp1 : p.val < h.val
      · rw [if_pos (by omega : p.val < h'.val), if_neg (by omega : ¬ p.val = h.val),
          if_pos hp1]
        rw [show h'.val - 1 - p.val = h.val - 1 - p.val + 1 by omega,
          List.getD_cons_succ]
      · by_cases hp2 : p.val = h.val
        · rw [if_pos (by omega : p.val < h'.val), if_pos hp2]
          rw [show h'.val - 1 - p.val = 0 by omega, List.getD_cons_zero]
        · by_cases hp3 : p.val = h.val + 1
          · rw [if_neg (by omega : ¬ p.val < h'.val), if_pos (by omega : p.val = h'.val),
              if_neg hp2, if_neg (by omega : ¬ p.val < h.val), if_neg hp2]
            rw [show p.val - h.val - 1 = 0 by omega, List.getD_cons_zero]
          · rw [if_neg (by omega : ¬ p.val < h'.val), if_neg (by omega : ¬ p.val = h'.val),
              if_neg hp2, if_neg (by omega : ¬ p.val < h.val), if_neg hp2]
            rw [show p.val - h.val - 1 = p.val - h'.val - 1 + 1 by omega,
              List.getD_cons_succ]

/-! ## §4 格子段逐位对齐 `outCellBit` -/

/-- 三种方向共用的核心：只要「新行格子段 = 旧行格子段，旧头格 `h` 换成 `a`」，
`outCellBit` 就逐位算对。 -/
theorem toRowB_step_cell_of_cfg {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) (s : Fin k) (a : Fin m) (d : Dir)
    (hd : M.δ c.state c.head = (s, a, d))
    (h h' : Fin (2 * T + 1))
    (hcfg : ∀ p : Fin (2 * T + 1),
      cfgCellB T M h' (M.step c) p = if p.val = h.val then a else cfgCellB T M h c p)
    (p : Fin (2 * T + 1)) (j : Fin (m + 1)) :
    toRowB T M h' (M.step c) (cellAt T k m p j)
      = (outCellBit T k m M p j).eval (toRowB T M h c) := by
  have hLval : (cfgCellB T M h' (M.step c) p).val
      = if p.val = h.val then a.val else (cfgCellB T M h c p).val := by
    rw [hcfg p]
    by_cases hp : p.val = h.val
    · rw [if_pos hp, if_pos hp]
    · rw [if_neg hp, if_neg hp]
  rw [toRowB_cellAt, hLval, Bool.eq_iff_iff, eval_outCellBit]
  by_cases hp : p.val = h.val
  · rw [if_pos hp]
    constructor
    · intro hbj
      refine Or.inl ⟨?_, ?_⟩
      · exact (toRowB_headAt_eq_true T M h c p).mpr (Fin.ext hp)
      · refine Exists.intro c.state (Exists.intro c.head (Exists.intro h ?_))
        refine ⟨?_, ?_, ?_⟩
        · rw [toRowB_stateAt]; exact beq_self_eq_true _
        · exact toRowB_headSymbolAt_center T M h c
        · rw [hd]; exact hbj
    · rintro (⟨_, q, a', c', hst, hsym, hw⟩ | ⟨hfalse, _⟩)
      · have hq : q = c.state := (toRowB_stateAt_eq_true T M h c q).mp hst
        have hc' : c' = h := (toRowB_headAt_eq_true T M h c c').mp hsym.1
        subst hc'
        have ha' : a' = c.head := by
          have h2 := hsym.2 (symFin a')
          rw [toRowB_cellAt, cfgCellB_center] at h2
          have htr : ((symFin a').val == a'.val) = true := beq_self_eq_true _
          rw [htr] at h2
          exact Fin.ext (beq_iff_eq.mp h2).symm
        subst hq
        subst ha'
        rw [hd] at hw
        exact hw
      · exfalso
        have hp' : p = h := Fin.ext hp
        rw [hp'] at hfalse
        rw [toRowB_headAt] at hfalse
        exact absurd hfalse (by simp)
  · have hpne : p ≠ h := fun hpe => hp (by rw [hpe])
    rw [if_neg hp]
    have hhead_f : toRowB T M h c (headAt T k m p) = false :=
      toRowB_headAt_eq_false T M h c p hpne
    constructor
    · intro hbj
      rw [toRowB_cellAt]
      exact Or.inr ⟨hhead_f, hbj⟩
    · rintro (⟨htrue, _⟩ | ⟨_, hcell⟩)
      · rw [hhead_f] at htrue
        exact absurd htrue (by simp)
      · rw [toRowB_cellAt] at hcell
        exact hcell

/-- **`.stay` 一步之后，格子段每位都等于 `outCellBit` 算出来的那一位。** -/
theorem toRowB_step_cell_stay {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) (s : Fin k) (a : Fin m)
    (hd : M.δ c.state c.head = (s, a, Dir.stay)) (h : Fin (2 * T + 1))
    (p : Fin (2 * T + 1)) (j : Fin (m + 1)) :
    toRowB T M h (M.step c) (cellAt T k m p j) = (outCellBit T k m M p j).eval (toRowB T M h c) := by
  have hstep : M.step c = (⟨s, c.left, a, c.right⟩ : Cfg (Fin k) (Fin m)) := by
    rw [TapeWindow.step_eq_move M c hc s a Dir.stay hd]; rfl
  refine toRowB_step_cell_of_cfg T M c hc s a Dir.stay hd h h ?_ p j
  intro q
  rw [hstep]
  exact cfgCellB_stay T M h s a c q

/-- **左移一步之后，格子段每位都等于 `outCellBit` 算出来的那一位**
（头位置从 `h` 变成 `h-1`；`0 < h` 保证新头还在窗内）。 -/
theorem toRowB_step_cell_left {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) (s : Fin k) (a : Fin m)
    (hd : M.δ c.state c.head = (s, a, Dir.left))
    (h : Fin (2 * T + 1)) (hh : 0 < h.val) (p : Fin (2 * T + 1)) (j : Fin (m + 1)) :
    toRowB T M ⟨h.val - 1, by have := h.isLt; omega⟩ (M.step c) (cellAt T k m p j)
      = (outCellBit T k m M p j).eval (toRowB T M h c) := by
  have hstep : M.step c = M.move s c.left a c.right Dir.left :=
    TapeWindow.step_eq_move M c hc s a Dir.left hd
  refine toRowB_step_cell_of_cfg T M c hc s a Dir.left hd h
    ⟨h.val - 1, by have := h.isLt; omega⟩ ?_ p j
  intro q
  rw [hstep]
  exact cfgCellB_move_left T M h ⟨h.val - 1, by have := h.isLt; omega⟩ rfl hh s a c q

/-- **右移一步之后，格子段每位都等于 `outCellBit` 算出来的那一位**
（头位置从 `h` 变成 `h+1`；`h+1 < 2T+1` 保证新头还在窗内）。
**右带为空 + 右移**这一步在这里被显式处理：新头 = `M.blank`、新右带 = `[]`，
与旧窗口 `h+1` 格的 `getD` 默认值 `M.blank` 相等。 -/
theorem toRowB_step_cell_right {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) (s : Fin k) (a : Fin m)
    (hd : M.δ c.state c.head = (s, a, Dir.right))
    (h : Fin (2 * T + 1)) (hn : h.val + 1 < 2 * T + 1)
    (p : Fin (2 * T + 1)) (j : Fin (m + 1)) :
    toRowB T M ⟨h.val + 1, hn⟩ (M.step c) (cellAt T k m p j)
      = (outCellBit T k m M p j).eval (toRowB T M h c) := by
  have hstep : M.step c = M.move s c.left a c.right Dir.right :=
    TapeWindow.step_eq_move M c hc s a Dir.right hd
  refine toRowB_step_cell_of_cfg T M c hc s a Dir.right hd h ⟨h.val + 1, hn⟩ ?_ p j
  intro q
  rw [hstep]
  exact cfgCellB_move_right T M h ⟨h.val + 1, hn⟩ rfl s a c q

/-! ## §5 状态段对齐 `outStateBit`（`toRowB` 版） -/

/-- 一步（非停机）之后，状态段每位都等于电路 `outStateBit` 算出来的那一位。 -/
theorem toRowB_step_stateAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) (h : Fin (2 * T + 1)) (q' : Fin k) :
    toRowB T M h (M.step c) (stateAt T k m q') = (outStateBit T k m M q').eval (toRowB T M h c) := by
  rcases hd : M.δ c.state c.head with ⟨s, a, d⟩
  have hstep := TapeWindow.step_eq_move M c hc s a d hd
  have hL : toRowB T M h (M.step c) (stateAt T k m q') = (s.val == q'.val) := by
    rw [hstep, toRowB_stateAt]
    cases d with
    | stay => rfl
    | left => cases c.left <;> rfl
    | right => cases c.right <;> rfl
  have hnext : NextStateIs T k m M (toRowB T M h c) q' ↔ s = q' := by
    constructor
    · rintro ⟨q, a', p, hst, ⟨hh, hcell⟩, hδ⟩
      have hq : q = c.state := (toRowB_stateAt_eq_true T M h c q).mp hst
      have hp : p = h := (toRowB_headAt_eq_true T M h c p).mp hh
      have ha' : a' = c.head := by
        subst hp
        have h2 := hcell ⟨a'.val, Nat.lt_succ_of_lt a'.isLt⟩
        rw [toRowB_cellAt, cfgCellB_center] at h2
        have h2' : ((c.head).val == a'.val) = true := by
          simpa [symFin, beq_self_eq_true] using h2
        exact Fin.ext (beq_iff_eq.mp h2').symm
      subst hq
      subst ha'
      rw [hd] at hδ
      exact hδ
    · intro hs
      refine ⟨c.state, c.head, h, ?_, toRowB_headSymbolAt_center T M h c, ?_⟩
      · rw [toRowB_stateAt]; exact beq_self_eq_true _
      · rw [hd]; exact hs
  have hiff : (outStateBit T k m M q').eval (toRowB T M h c) = true ↔ (s.val == q'.val) = true := by
    rw [eval_outStateBit, hnext, beq_iff_eq, Fin.ext_iff]
  rw [hL]
  exact (Bool.eq_iff_iff.mpr hiff).symm

end CfgRowMove
end PvsNP
