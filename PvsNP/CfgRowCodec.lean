import PvsNP.CircuitOneHot
import PvsNP.TapeWindow

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# S2-N15 · `Cfg` ↔ one-hot 行串 的编解码

`CircuitOneHot` 已经证明「三段位函数（格子 `m+1` 一热 / 状态 `k` 一热 / 头位置 `2T+1` 一热）
在 one-hot 行上算对了状态和格子」。本文件把那些**位**接到**机器配置**上：

```
Cfg ──toRow──▶ 位串        ofRow ◀── 位串
```

* §1 `cfgCell` / `toRow`：把窗口（头放中心 `T`，左 `T` 格、右 `T` 格）编成一行位串；
  `toRow_isOneHot`：编出来的行一定是 one-hot 行。
* §2 `cellOf` / `decodeCells` / `ofRow`：位串解回配置。
* §3 `ofRow_toRow`：合法配置的往返恒等（核心）。
* §4 `toRow_step_stateAt`：一步之后的状态段与电路 `outStateBit` **逐位对上**。

窗口约定：位置 `p : Fin (2T+1)`，`p = T` 是头格；`p < T` 往左第 `T-p` 格（`left` 最近端在前），
`p > T` 往右第 `p-T` 格。窗口外的格子一律当空白（`blankBit`）。

零 `sorry` / `admit` / 新 `axiom`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace CfgRow

open PvsNP.CircuitSim
open PvsNP.CircuitOneHot

/-! ## 一、编：`Cfg → 位串` -/

/-- `m+1` 位一热里的空白位。 -/
def blankBit (m : ℕ) : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩

/-- 一热的一位回到符号：`val < m` 就是那个符号，空白位给默认值。 -/
def ofCell {m : ℕ} (dflt : Fin m) (a : Fin (m + 1)) : Fin m :=
  if h : a.val < m then ⟨a.val, h⟩ else dflt

@[simp] theorem ofCell_symFin {m : ℕ} (dflt : Fin m) (a : Fin m) :
    ofCell dflt (symFin a) = a := by
  unfold ofCell symFin
  rw [dif_pos a.isLt]

/-- 窗口第 `p` 格的符号：`p = T` 是头格，`p < T` 往左，`p > T` 往右，窗外空白。 -/
def cfgCell {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) : Fin (m + 1) :=
  if p.val < T then
    (c.left.map symFin).getD (T - 1 - p.val) (blankBit m)
  else if p.val = T then symFin c.head
  else (c.right.map symFin).getD (p.val - T - 1) (blankBit m)

/-- `Cfg` 编成 one-hot 行位串：格子段 `(2T+1)(m+1)` 位、状态段 `k` 位、头位置段 `2T+1` 位。 -/
noncomputable def toRow {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m)) :
    Fin (RowW T k m) → Bool := fun i =>
  if h1 : i.val < (2 * T + 1) * (m + 1) then
    ((cfgCell T c ⟨i.val / (m + 1),
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr h1⟩).val == i.val % (m + 1))
  else if h2 : i.val < (2 * T + 1) * (m + 1) + k then
    (c.state.val == i.val - ((2 * T + 1) * (m + 1)))
  else
    (T == i.val - ((2 * T + 1) * (m + 1) + k))

/-! ### 三段各自的取值 -/

/-- 格子段第 `p` 格第 `j` 位：就是 `cfgCell` 那一热。 -/
theorem toRow_cellAt {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m))
    (p : Fin (2 * T + 1)) (j : Fin (m + 1)) :
    toRow T c (cellAt T k m p j) = ((cfgCell T c p).val == j.val) := by
  have hlt := cellAt_lt T k m p j
  have hdiv : (cellAt T k m p j).val / (m + 1) = p.val := by
    rw [cellAt_val, Nat.mul_comm p.val (m + 1), Nat.mul_add_div (Nat.succ_pos m),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (cellAt T k m p j).val % (m + 1) = j.val := by
    rw [cellAt_val, Nat.mul_comm p.val (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  unfold toRow
  rw [dif_pos hlt]
  have hfin : (⟨(cellAt T k m p j).val / (m + 1),
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr hlt⟩ : Fin (2 * T + 1)) = p :=
    Fin.ext hdiv
  rw [hfin, hmod]

/-- 状态段第 `q` 位。 -/
theorem toRow_stateAt {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m)) (q : Fin k) :
    toRow T c (stateAt T k m q) = (c.state.val == q.val) := by
  have hval := stateAt_val T k m q
  have h1 : ¬ (stateAt T k m q).val < (2 * T + 1) * (m + 1) := by rw [hval]; omega
  have h2 : (stateAt T k m q).val < (2 * T + 1) * (m + 1) + k := by rw [hval]; omega
  have hsub : (stateAt T k m q).val - ((2 * T + 1) * (m + 1)) = q.val := by rw [hval]; omega
  unfold toRow
  rw [dif_neg h1, dif_pos h2, hsub]

/-- 头位置段第 `p` 位。 -/
theorem toRow_headAt {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    toRow T c (headAt T k m p) = (T == p.val) := by
  have hval := headAt_val T k m p
  have h1 : ¬ (headAt T k m p).val < (2 * T + 1) * (m + 1) := by rw [hval]; omega
  have h2 : ¬ (headAt T k m p).val < (2 * T + 1) * (m + 1) + k := by rw [hval]; omega
  have hsub : (headAt T k m p).val - ((2 * T + 1) * (m + 1) + k) = p.val := by rw [hval]; omega
  unfold toRow
  rw [dif_neg h1, dif_neg h2, hsub]

/-- 状态段只在 `c.state` 那一位为真。 -/
theorem toRow_stateAt_eq_true {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m)) (q : Fin k) :
    toRow T c (stateAt T k m q) = true ↔ q = c.state := by
  rw [toRow_stateAt, beq_iff_eq, Fin.ext_iff]
  exact eq_comm

/-- 头位置段只在中心 `T` 那一位为真。 -/
theorem toRow_headAt_eq_true {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m))
    (p : Fin (2 * T + 1)) :
    toRow T c (headAt T k m p) = true ↔ p = ⟨T, by omega⟩ := by
  rw [toRow_headAt, beq_iff_eq, Fin.ext_iff]
  constructor
  · intro h; exact h.symm
  · intro h; exact h.symm

/-- （Nat 上）`beq` 对称。 -/
theorem nat_beq_comm (a b : ℕ) : (a == b) = (b == a) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]

/-- **编出来的行一定是 one-hot 行**（`T` 任意，头总在中心格上，不需要头在窗内的前提）。 -/
theorem toRow_isOneHot {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m)) :
    IsOneHotRow T k m (toRow T c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨⟨(cfgCell T c p).val, (cfgCell T c p).isLt⟩, ?_, ?_⟩
    · show toRow T c (cellAt T k m p ⟨(cfgCell T c p).val, (cfgCell T c p).isLt⟩) = true
      rw [toRow_cellAt]; exact beq_self_eq_true _
    · intro j hj
      rw [toRow_cellAt] at hj
      exact Fin.ext (beq_iff_eq.mp hj).symm
  · refine ⟨c.state, ?_, ?_⟩
    · show toRow T c (stateAt T k m c.state) = true
      rw [toRow_stateAt]; exact beq_self_eq_true _
    · intro q hq
      rw [toRow_stateAt] at hq
      exact Fin.ext (beq_iff_eq.mp hq).symm
  · refine ⟨⟨T, by omega⟩, ?_, ?_⟩
    · show toRow T c (headAt T k m ⟨T, by omega⟩) = true
      rw [toRow_headAt]; exact beq_self_eq_true _
    · intro p hp
      rw [toRow_headAt] at hp
      exact Fin.ext (beq_iff_eq.mp hp).symm

/-! ## 二、解：位串 → `Cfg` -/

/-- 从行位串里读回第 `p` 格的符号（读不到就是空白位）。 -/
noncomputable def cellOf {k m : ℕ} (T : ℕ) (x : Fin (RowW T k m) → Bool)
    (p : Fin (2 * T + 1)) : Fin (m + 1) :=
  if h : ∃ j : Fin (m + 1), x (cellAt T k m p j) = true then h.choose else blankBit m

/-- 去掉列表开头（远端）连续的空白，再把一热位转回符号。 -/
def decodeCells {m : ℕ} (dflt : Fin m) (l : List (Fin (m + 1))) : List (Fin m) :=
  ((l.reverse.dropWhile (fun a => a == blankBit m)).reverse).map (ofCell dflt)

/-- 位串解回配置（空白符号给 `dflt`，解不出状态时取 `q₀`）。 -/
noncomputable def ofRow {k m : ℕ} (T : ℕ) (dflt : Fin m) (q₀ : Fin k)
    (x : Fin (RowW T k m) → Bool) : Cfg (Fin k) (Fin m) where
  state := if h : ∃ q : Fin k, x (stateAt T k m q) = true then h.choose else q₀
  left := decodeCells dflt
    (List.ofFn (fun i : Fin T => cellOf T x ⟨T - 1 - i.val, by have := i.isLt; omega⟩))
  head := ofCell dflt (cellOf T x ⟨T, by omega⟩)
  right := decodeCells dflt
    (List.ofFn (fun i : Fin T => cellOf T x ⟨T + 1 + i.val, by have := i.isLt; omega⟩))

/-! ### 读回单格 / 解码的语义 -/

/-- `cellOf` 读 `toRow` 出来的行，与原配置的格子一致。 -/
theorem cellOf_toRow {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m))
    (p : Fin (2 * T + 1)) :
    cellOf T (toRow T c) p = cfgCell T c p := by
  have hwit : ∃ j : Fin (m + 1), toRow T c (cellAt T k m p j) = true :=
    ⟨⟨(cfgCell T c p).val, (cfgCell T c p).isLt⟩, by
      rw [toRow_cellAt]; exact beq_self_eq_true _⟩
  unfold cellOf
  rw [dif_pos hwit]
  refine Fin.ext ?_
  have hspec : toRow T c (cellAt T k m p hwit.choose) = true := hwit.choose_spec
  rw [toRow_cellAt] at hspec
  exact beq_iff_eq.mp hspec |>.symm

/-- `cellOf` 在 `toRow` 出来的行上，取值落在 `cfgCell` 所在的那一位。 -/
theorem cellOf_toRow_eq_true {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m))
    (p : Fin (2 * T + 1)) :
    toRow T c (cellAt T k m p ⟨(cfgCell T c p).val, (cfgCell T c p).isLt⟩) = true := by
  rw [toRow_cellAt]; exact beq_self_eq_true _

/-! ## 三、往返（核心） -/

/-- 常数 `ofFn` 就是 `replicate`。 -/
theorem ofFn_blank_const (m : ℕ) (T : ℕ) :
    List.ofFn (fun _ : Fin T => blankBit m) = List.replicate T (blankBit m) := by
  induction T with
  | zero => simp
  | succ T ih => rw [List.ofFn_succ, List.replicate_succ]; simp [ih]

/-- `ofFn` 版 `getD`：窗口里从左端起 `T` 个格子，正好是 `l` 再接空白。 -/
theorem ofFn_getD {m : ℕ} (T : ℕ) (l : List (Fin m)) (hl : l.length ≤ T) :
    List.ofFn (fun i : Fin T => (l.map symFin).getD i.val (blankBit m))
      = l.map symFin ++ List.replicate (T - l.length) (blankBit m) := by
  induction T generalizing l with
  | zero =>
      have hl0 : l.length = 0 := Nat.le_zero.mp hl
      have hnil : l = [] := List.length_eq_zero_iff.mp hl0
      subst hnil
      simp only [List.map_nil, List.length_nil, Nat.sub_zero, List.getD_nil]
      simpa using ofFn_blank_const m 0
  | succ T ih =>
      rw [List.ofFn_succ]
      cases l with
      | nil =>
          simp only [List.getD_nil, List.map_nil, List.length_nil, Nat.sub_zero]
          simpa using ofFn_blank_const m (T + 1)
      | cons a t =>
          have ht : t.length ≤ T := by simpa using hl
          simp only [List.map_cons, List.length_cons, List.getD_cons_zero]
          rw [Nat.succ_sub_succ_eq_sub]
          refine congrArg (fun xs => symFin a :: xs) ?_
          rw [show (fun i : Fin T => (symFin a :: t.map symFin).getD (i.succ).val (blankBit m))
              = (fun i : Fin T => (t.map symFin).getD i.val (blankBit m)) from by
            funext i
            rw [Fin.val_succ, List.getD_cons_succ]]
          exact ih t ht

/-- 空白段在前时，`dropWhile` 一下什么都不剩。 -/
theorem dropWhile_replicate_append {α : Type} [DecidableEq α] (b : α) :
    ∀ (n : ℕ) (l : List α),
      (List.replicate n b ++ l).dropWhile (fun a => a == b) = l.dropWhile (fun a => a == b)
  | 0, l => rfl
  | n + 1, l => by
      rw [List.replicate_succ, List.cons_append]
      have hb : (b == b) = true := beq_self_eq_true b
      simp only [List.dropWhile_cons, hb, if_true]
      exact dropWhile_replicate_append b n l

/-- 解码一整段：`l` 接空白，解回来还是 `l`（前提：`l` 的最远格不是空白）。 -/
theorem decodeCells_getD {m : ℕ} (dflt : Fin m) (T : ℕ) (l : List (Fin m))
    (hlen : l.length ≤ T)
    (hfar : (l.map symFin).reverse.dropWhile (fun a => a == blankBit m)
      = (l.map symFin).reverse) :
    decodeCells dflt
      (List.ofFn (fun i : Fin T => (l.map symFin).getD i.val (blankBit m))) = l := by
  unfold decodeCells
  rw [ofFn_getD T l hlen, List.reverse_append, List.reverse_replicate,
    dropWhile_replicate_append, hfar, List.reverse_reverse, List.map_map]
  have hcomp : (ofCell dflt) ∘ symFin = id := funext (fun a => ofCell_symFin dflt a)
  rw [hcomp, List.map_id]

/-- 窗口左边第 `i` 格（`i : Fin T`）就是 `c.left` 的第 `i` 格。 -/
theorem cfgCell_left {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m)) (i : Fin T) :
    cfgCell T c ⟨T - 1 - i.val, by have := i.isLt; omega⟩
      = (c.left.map symFin).getD i.val (blankBit m) := by
  have hlt : T - 1 - i.val < T := by omega
  unfold cfgCell
  rw [if_pos hlt]
  rw [show T - 1 - (T - 1 - i.val) = i.val by omega]

/-- 窗口右边第 `i` 格（`i : Fin T`）就是 `c.right` 的第 `i` 格。 -/
theorem cfgCell_right {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m)) (i : Fin T) :
    cfgCell T c ⟨T + 1 + i.val, by have := i.isLt; omega⟩
      = (c.right.map symFin).getD i.val (blankBit m) := by
  have h1 : ¬ (T + 1 + i.val < T) := by omega
  have h2 : ¬ (T + 1 + i.val = T) := by omega
  unfold cfgCell
  rw [if_neg h1, if_neg h2]
  rw [show T + 1 + i.val - T - 1 = i.val by omega]

/-- 中心格就是头下的符号。 -/
theorem cfgCell_head {k m : ℕ} (T : ℕ) (c : Cfg (Fin k) (Fin m)) (hT : T < 2 * T + 1) :
    cfgCell T c ⟨T, hT⟩ = symFin c.head := by
  have h1 : ¬ (T < T) := lt_irrefl T
  unfold cfgCell
  rw [if_neg h1, if_pos rfl]

/-- **往返恒等**：合法配置编了再解，还是它自己。

前提说明（都是「窗口装得下」的常识）：
* `hLlen` / `hRlen`：左右各不超过 `T` 格；
* `hLfar` / `hRfar`：最远那格不是空白（否则「那是空白」这件事解不回来）。 -/
theorem ofRow_toRow {k m : ℕ} (T : ℕ) (dflt : Fin m) (q₀ : Fin k)
    (c : Cfg (Fin k) (Fin m))
    (hLlen : c.left.length ≤ T) (hRlen : c.right.length ≤ T)
    (hLfar : (c.left.map symFin).reverse.dropWhile (fun a => a == blankBit m)
      = (c.left.map symFin).reverse)
    (hRfar : (c.right.map symFin).reverse.dropWhile (fun a => a == blankBit m)
      = (c.right.map symFin).reverse) :
    ofRow T dflt q₀ (toRow T c) = c := by
  have hex : ∃ q : Fin k, toRow T c (stateAt T k m q) = true :=
    ⟨c.state, by rw [toRow_stateAt]; exact beq_self_eq_true _⟩
  have hstate : (if h : ∃ q : Fin k, toRow T c (stateAt T k m q) = true then h.choose
      else q₀) = c.state := by
    rw [dif_pos hex]
    exact (toRow_stateAt_eq_true T c hex.choose).mp hex.choose_spec
  have hleft : decodeCells dflt (List.ofFn (fun i : Fin T =>
      cellOf T (toRow T c) ⟨T - 1 - i.val, by have := i.isLt; omega⟩)) = c.left := by
    have hcongr : (List.ofFn (fun i : Fin T =>
        cellOf T (toRow T c) ⟨T - 1 - i.val, by have := i.isLt; omega⟩))
        = List.ofFn (fun i : Fin T => (c.left.map symFin).getD i.val (blankBit m)) := by
      congr 1
      funext i
      rw [cellOf_toRow]
      exact cfgCell_left T c i
    rw [hcongr]
    exact decodeCells_getD dflt T c.left hLlen hLfar
  have hright : decodeCells dflt (List.ofFn (fun i : Fin T =>
      cellOf T (toRow T c) ⟨T + 1 + i.val, by have := i.isLt; omega⟩)) = c.right := by
    have hcongr : (List.ofFn (fun i : Fin T =>
        cellOf T (toRow T c) ⟨T + 1 + i.val, by have := i.isLt; omega⟩))
        = List.ofFn (fun i : Fin T => (c.right.map symFin).getD i.val (blankBit m)) := by
      congr 1
      funext i
      rw [cellOf_toRow]
      exact cfgCell_right T c i
    rw [hcongr]
    exact decodeCells_getD dflt T c.right hRlen hRfar
  have hhead : ofCell dflt (cellOf T (toRow T c) ⟨T, by omega⟩) = c.head := by
    rw [cellOf_toRow, cfgCell_head]
    exact ofCell_symFin dflt c.head
  unfold ofRow
  rw [hstate, hleft, hright, hhead]

/-! ## 四、与电路对接：一步之后的状态段 -/

/-- 一步（非停机）之后，状态段每位都等于电路 `outStateBit` 算出来的那一位。 -/
theorem toRow_step_stateAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h : ¬ M.halted c) (q' : Fin k) :
    toRow T (M.step c) (stateAt T k m q') = (outStateBit T k m M q').eval (toRow T c) := by
  rcases hd : M.δ c.state c.head with ⟨s, a, d⟩
  have hstep := TapeWindow.step_eq_move M c h s a d hd
  have hL : toRow T (M.step c) (stateAt T k m q') = (s.val == q'.val) := by
    rw [hstep, toRow_stateAt]
    cases d with
    | stay => rfl
    | left => cases c.left <;> rfl
    | right => cases c.right <;> rfl
  have hnext : NextStateIs T k m M (toRow T c) q' ↔ s = q' := by
    constructor
    · rintro ⟨q, a', p, hst, ⟨hh, hc⟩, hδ⟩
      have hq : q = c.state := (toRow_stateAt_eq_true T c q).mp hst
      have hp : p = ⟨T, by omega⟩ := (toRow_headAt_eq_true T c p).mp hh
      have ha' : a' = c.head := by
        subst hp
        have h2 := hc ⟨a'.val, Nat.lt_succ_of_lt a'.isLt⟩
        rw [toRow_cellAt, cfgCell_head] at h2
        have h2' : ((symFin c.head).val == a'.val) = true := by
          simpa [beq_self_eq_true] using h2
        exact Fin.ext (beq_iff_eq.mp h2').symm
      subst hq
      subst ha'
      rw [hd] at hδ
      exact hδ
    · intro hs
      refine ⟨c.state, c.head, ⟨T, by omega⟩, ?_, ⟨?_, ?_⟩, ?_⟩
      · rw [toRow_stateAt]; exact beq_self_eq_true _
      · rw [toRow_headAt]; exact beq_self_eq_true _
      · intro j
        rw [toRow_cellAt, cfgCell_head]
        exact nat_beq_comm _ _
      · rw [hd]; exact hs
  have hiff : (outStateBit T k m M q').eval (toRow T c) = true ↔ (s.val == q'.val) = true := by
    rw [eval_outStateBit, hnext, beq_iff_eq, Fin.ext_iff]
  rw [hL]
  exact (Bool.eq_iff_iff.mpr hiff).symm

/-! ### 移动步的窗口移位（机器侧） -/

/-- **右移一步**：新窗口第 `p` 格就是旧窗口第 `p+1` 格，只有 `p+1 = T` 那格被写成 `a`。
要求右带非空（否则新头是带外空白 `M.blank`，与窗口的空白位约定不同，另行处理）。 -/
theorem cfgCell_move_right {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (s : Fin k) (a : Fin m)
    (c : Cfg (Fin k) (Fin m)) (hr : c.right ≠ [])
    (p : Fin (2 * T + 1)) (hp : p.val + 1 < 2 * T + 1) :
    cfgCell T (M.move s c.left a c.right Dir.right) p
      = if p.val = T - 1 then symFin a else cfgCell T c ⟨p.val + 1, hp⟩ := by
  cases hr' : c.right with
  | nil => exact absurd hr' hr
  | cons b r' =>
    have hL : M.move s c.left a (b :: r') Dir.right
        = (⟨s, a :: c.left, b, r'⟩ : Cfg (Fin k) (Fin m)) := rfl
    rw [hL]
    unfold cfgCell
    dsimp only
    rw [hr']
    by_cases hc1 : p.val = T - 1
    · have hplt : p.val < T := by omega
      rw [if_pos hplt, if_pos hc1]
      rw [show T - 1 - p.val = 0 by omega, List.map_cons, List.getD_cons_zero]
    · by_cases hlt : p.val < T
      · have hlt' : p.val + 1 < T := by omega
        rw [if_pos hlt, if_neg hc1, if_pos hlt']
        rw [List.map_cons, show T - 1 - p.val = (T - 2 - p.val) + 1 by omega,
          List.getD_cons_succ]
        rw [show T - 1 - (p.val + 1) = T - 2 - p.val by omega]
      · by_cases heq : p.val = T
        · have hb : ¬ p.val + 1 < T := by omega
          have hb' : ¬ p.val + 1 = T := by omega
          rw [if_neg hlt, if_pos heq, if_neg hc1, if_neg hb, if_neg hb']
          rw [show p.val + 1 - T - 1 = 0 by omega, List.map_cons, List.getD_cons_zero]
        · have hb : ¬ p.val + 1 < T := by omega
          have hb' : ¬ p.val + 1 = T := by omega
          rw [if_neg hlt, if_neg heq, if_neg hc1, if_neg hb, if_neg hb']
          rw [show p.val + 1 - T - 1 = (p.val - T - 1) + 1 by omega, List.map_cons,
            List.getD_cons_succ]

/-! ### 格子段：`.stay` 步 -/

/-- `.stay` 一步只改「头格 + 状态」，其余格子不动。 -/
theorem cfgCell_stay {k m : ℕ} (T : ℕ) (s : Fin k) (a : Fin m)
    (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    cfgCell T (⟨s, c.left, a, c.right⟩ : Cfg (Fin k) (Fin m)) p
      = if p.val = T then symFin a else cfgCell T c p := by
  unfold cfgCell
  by_cases h2 : p.val = T
  · simp only [if_neg (by omega : ¬ p.val < T), if_pos h2]
  · by_cases h1 : p.val < T
    · simp only [if_pos h1, if_neg h2]
    · simp only [if_neg h1, if_neg h2]

/-- `.stay` 一步之后，格子段每位都等于电路 `outCellBit` 算出来的那一位。 -/
theorem toRow_step_cell_stay {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h : ¬ M.halted c) (s : Fin k) (a : Fin m)
    (hd : M.δ c.state c.head = (s, a, Dir.stay)) (p : Fin (2 * T + 1)) (j : Fin (m + 1)) :
    toRow T (M.step c) (cellAt T k m p j) = (outCellBit T k m M p j).eval (toRow T c) := by
  have hstep : M.step c = (⟨s, c.left, a, c.right⟩ : Cfg (Fin k) (Fin m)) := by
    rw [TapeWindow.step_eq_move M c h s a Dir.stay hd]; rfl
  have hhead_false : p.val ≠ T → toRow T c (headAt T k m p) = false := by
    intro hp
    rw [toRow_headAt]
    rw [show ((T == p.val)) = false from by
      rw [Bool.eq_false_iff]
      intro hbeq
      exact hp (beq_iff_eq.mp hbeq).symm]
  have hhead_true : p.val = T → toRow T c (headAt T k m p) = true := by
    intro hp
    rw [toRow_headAt]
    exact beq_iff_eq.mpr hp.symm
  have hval : (if p.val = T then symFin a else cfgCell T c p).val
      = if p.val = T then a.val else (cfgCell T c p).val := by
    by_cases hp : p.val = T <;> simp [hp, symFin]
  rw [hstep, toRow_cellAt, cfgCell_stay, hval, Bool.eq_iff_iff, eval_outCellBit,
    toRow_cellAt]
  by_cases hp : p.val = T
  · have hpT : p = ⟨T, by omega⟩ := Fin.ext hp
    rw [if_pos hp, hpT] at *
    constructor
    · intro hbj
      refine Or.inl ⟨hhead_true hp, c.state, c.head, ⟨T, by omega⟩, ?_, ⟨?_, ?_⟩, ?_⟩
      · rw [toRow_stateAt]; exact beq_self_eq_true _
      · exact hhead_true hp
      · intro jj
        rw [toRow_cellAt, cfgCell_head]
        exact nat_beq_comm _ _
      · rw [hd]; exact hbj
    · rintro (⟨_, q, a', c', hst, ⟨hh', hc⟩, hδ⟩ | ⟨hfalse, _⟩)
      · have hq : q = c.state := (toRow_stateAt_eq_true T c q).mp hst
        have hc' : c' = ⟨T, by omega⟩ := (toRow_headAt_eq_true T c c').mp hh'
        subst hc'
        have ha' : a' = c.head := by
          have h2 := hc ⟨a'.val, Nat.lt_succ_of_lt a'.isLt⟩
          rw [toRow_cellAt, cfgCell_head] at h2
          have h2' : ((symFin c.head).val == a'.val) = true := by
            simpa [beq_self_eq_true] using h2
          exact Fin.ext (beq_iff_eq.mp h2').symm
        subst hq
        subst ha'
        rw [hd] at hδ
        exact hδ
      · exact absurd (hhead_true hp) (by rw [hfalse]; simp)
  · rw [if_neg hp]
    constructor
    · intro hbj
      exact Or.inr ⟨hhead_false hp, hbj⟩
    · rintro (⟨htrue, _⟩ | ⟨_, hcell⟩)
      · exact absurd (hhead_false hp) (by rw [htrue]; simp)
      · exact hcell

end CfgRow
end PvsNP
