import PvsNP.CfgRowMove

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# S2-N22 · 头位置段的语义（`outHeadBit`）

`CircuitOneHot` 交了状态段 `eval_outStateBit` 与格子段 `eval_outCellBit`，
本文件补最后一块：头位置段 `eval_outHeadBit`。

N17 之后窗口是「绝对位置 + 显式头位置 `h`」，头段的语义因此是干净的：
**输入行里头在 `h`、方向 `d`，输出行里头在 `h+d`。**

* §0 `headGuard` / `eval_outHeadBit`（语义刻画）/ `eval_outHeadBit_toRowB`
  （`toRowB` 行上的坍缩：`outHeadBit p` 为真 ⟺ `prevHead p d = some h`）/
  三个 `prevHead_*_eq_some` / `prevHead_inj` / `prevHead_eq_some_of_stepHead` /
  `stepHead_*_eq`（`stepHead` 与 `prevHead` 互为反函数）。
* §1 `eval_outHeadBit_atMostOne`：one-hot 行上至多一个 `p` 为真。
  ⚠️ 卡上写「无条件成立」，**这是错的**：若一行的状态段有两个位同时为真
  且两条转移的方向不同，则 `p`（stay 支）与 `p±1` 可以同时为真。
  下面给的就是正确的口径（`IsOneHotRow`），并在 §1 末尾注明反例。
* §2 `eval_outHeadBit_exists`：one-hot 行 + 头下是真符号 `a` + 头不出窗 ⇒ 至少一个为真。
* §3 `eval_outHeadBit_eq_stepHead`：电路算出来的头位置 = 真机 `step` 之后的头位置
  （`CircuitSim.stepHead`，窗口坐标）；以及逐位版 `toRowB_step_headAt`
  （与 `CfgRowMove.toRowB_step_cell_*` / `toRowB_step_stateAt` 配套的「一步对齐」）。

零 `sorry` / `admit` / 新 `axiom`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace HeadBitEval

open PvsNP.Natural PvsNP.CircuitOneHot
open PvsNP.CfgRowMove

/-! ## §0 头段的语义 + 两个方向函数互为反函数 -/

/-- 一步之后头仍在窗内（`stepHead` 的夹取不触发）：
左移要求头不在最左格，右移要求头不在最右格，不动无条件。 -/
def headGuard (W : ℕ) (h : Fin W) : Dir → Prop
  | .left => h.val ≠ 0
  | .right => h.val + 1 < W
  | .stay => True

/-- 单个分支的语义（`prevHead` 的 `match` 拆开）：为真 ⟺ 存在 `hc` 使
`prevHead p d = some hc` 且「状态位 / 头下符号 / 旧头位」三个都真。 -/
theorem eval_outHeadBit_branch (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (p : Fin (2 * T + 1)) (q : Fin k) (a : Fin m) :
    (match prevHead T p (M.δ q a).2.2 with
      | none => (Circuit.const false : Circuit (RowW T k m))
      | some h => ((Circuit.and (Circuit.and (Circuit.var (stateAt T k m q))
            (headSymEq T k m (symFin a))) (Circuit.var (headAt T k m h))) :
          Circuit (RowW T k m))).eval x = true ↔
      ∃ hc : Fin (2 * T + 1), prevHead T p (M.δ q a).2.2 = some hc ∧
        x (stateAt T k m q) = true ∧ (headSymEq T k m (symFin a)).eval x = true ∧
          x (headAt T k m hc) = true := by
  cases hv : prevHead T p (M.δ q a).2.2 with
  | none => simp [Circuit.eval]
  | some hc =>
      constructor
      · intro h
        simp only [Circuit.eval, Bool.and_eq_true] at h
        obtain ⟨⟨hst, hsym⟩, hhead⟩ := h
        exact ⟨hc, rfl, hst, hsym, hhead⟩
      · rintro ⟨hc', hc'e, hst, hsym, hhead⟩
        have hhce : hc' = hc := (Option.some.inj hc'e).symm
        rw [hhce] at hhead
        simp only [Circuit.eval, Bool.and_eq_true]
        exact ⟨⟨hst, hsym⟩, hhead⟩

/-- **`outHeadBit` 的语义刻画**（任意输入行）：
为真 ⟺ 存在状态 `q`、头下符号 `a`、头位置 `c`（`headSymEq a` 的见证）
和一个 `hc`（`prevHead` 给出的旧头位置，该位也为真），使这一分支成立。 -/
theorem eval_outHeadBit (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (p : Fin (2 * T + 1)) :
    (outHeadBit T k m M p).eval x = true ↔
      ∃ (q : Fin k) (a : Fin m) (c hc : Fin (2 * T + 1)),
        x (stateAt T k m q) = true ∧ headSymbolAt T k m x c a ∧
        prevHead T p (M.δ q a).2.2 = some hc ∧ x (headAt T k m hc) = true := by
  unfold outHeadBit
  rw [eval_bigOr_pairIdx_eq_true]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hc, hprev, hst, hsym, hhead⟩ :=
      (eval_outHeadBit_branch T k m M x p t.1 t.2).mp ht
    obtain ⟨c, hhc, hcell⟩ := (eval_headSymEq T k m (symFin t.2) x).mp hsym
    exact ⟨t.1, t.2, c, hc, hst, ⟨hhc, fun j => by simpa [symFin] using hcell j⟩,
      hprev, hhead⟩
  · rintro ⟨q, a, c, hc, hst, hsym, hprev, hhead⟩
    exact ⟨(q, a), (eval_outHeadBit_branch T k m M x p q a).mpr
      ⟨hc, hprev, hst, (eval_headSymEq T k m (symFin a) x).mpr
        ⟨c, hsym.1, fun j => by simpa [symFin] using hsym.2 j⟩, hhead⟩⟩

/-- **`toRowB` 行上头段完全坍缩**：为真 ⟺ `prevHead p (δ c.state c.head) = some h`。
（`toRowB` 行是 one-hot 的，状态 / 头下的符号 / 头位置全被钉死成 `c` 与 `h`。） -/
theorem eval_outHeadBit_toRowB {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    (outHeadBit T k m M p).eval (toRowB T M h c) = true ↔
      prevHead T p (M.δ c.state c.head).2.2 = some h := by
  rw [eval_outHeadBit]
  constructor
  · rintro ⟨q, a, c', hc', hst, hsym, hprev, hhead⟩
    have hq : q = c.state := (toRowB_stateAt_eq_true T M h c q).mp hst
    have hc'h : c' = h := (toRowB_headAt_eq_true T M h c c').mp hsym.1
    have hhch : hc' = h := (toRowB_headAt_eq_true T M h c hc').mp hhead
    have ha : a = c.head := by
      have h2 : (c.head.val == a.val) = true := by
        have h3 := hsym.2 (symFin a)
        rw [hc'h, toRowB_cellAt, cfgCellB_center] at h3
        simpa [symFin] using h3
      exact Fin.ext (beq_iff_eq.mp h2).symm
    rw [hq, ha, hhch] at hprev
    exact hprev
  · intro hprev
    refine ⟨c.state, c.head, h, h, ?_, toRowB_headSymbolAt_center T M h c, hprev, ?_⟩
    · rw [toRowB_stateAt]; exact beq_self_eq_true _
    · rw [toRowB_headAt]; exact beq_self_eq_true _

/-- `prevHead p .stay = some h ⟺ p = h`。 -/
theorem prevHead_stay_eq_some {T : ℕ} (p h : Fin (2 * T + 1)) :
    prevHead T p Dir.stay = some h ↔ p = h :=
  Iff.of_eq (Option.some.injEq p h)

/-- `prevHead p .left = some h ⟺ p = h - 1`（头不在最左格时才可能是 `some`，
两侧的条件被 `omega` 一起收掉）。 -/
theorem prevHead_left_eq_some {T : ℕ} (p h : Fin (2 * T + 1)) (hh : 0 < h.val) :
    prevHead T p Dir.left = some h ↔ p.val = h.val - 1 := by
  unfold prevHead
  by_cases hp : p.val + 1 < 2 * T + 1
  · rw [dif_pos hp, Option.some.injEq, Fin.ext_iff, Fin.val_mk]
    constructor <;> intro hv <;> omega
  · rw [dif_neg hp]
    constructor
    · intro hc; exact absurd hc (by simp)
    · intro hv; exfalso; omega

/-- `prevHead p .right = some h ⟺ p = h + 1`。 -/
theorem prevHead_right_eq_some {T : ℕ} (p h : Fin (2 * T + 1)) :
    prevHead T p Dir.right = some h ↔ p.val = h.val + 1 := by
  unfold prevHead
  by_cases hp : p.val = 0
  · rw [dif_pos hp]
    constructor
    · intro hc; exact absurd hc (by simp)
    · intro hv; exfalso; omega
  · rw [dif_neg hp, Option.some.injEq, Fin.ext_iff, Fin.val_mk]
    constructor <;> intro hv <;> omega

/-- **`prevHead` 对目标位置是单射**（给定方向）：同一个 `d` 下，两个不同的新头位置
不可能来自同一个旧头位置。 -/
theorem prevHead_inj {T : ℕ} (d : Dir) {p q : Fin (2 * T + 1)}
    (he : prevHead T p d = prevHead T q d) : p = q := by
  cases d with
  | stay =>
      have hv : p.val = q.val := congrArg Fin.val (Option.some.inj he)
      exact Fin.ext hv
  | left =>
      unfold prevHead at he
      by_cases hp : p.val + 1 < 2 * T + 1
      · by_cases hq : q.val + 1 < 2 * T + 1
        · rw [dif_pos hp, dif_pos hq] at he
          have hv : p.val + 1 = q.val + 1 :=
            congrArg Fin.val (Option.some.inj he)
          exact Fin.ext (by omega)
        · rw [dif_pos hp, dif_neg hq] at he
          exact absurd he (by simp)
      · by_cases hq : q.val + 1 < 2 * T + 1
        · rw [dif_neg hp, dif_pos hq] at he
          exact absurd he (by simp)
        · exact Fin.ext (by omega)
  | right =>
      unfold prevHead at he
      by_cases hp : p.val = 0
      · by_cases hq : q.val = 0
        · exact Fin.ext (by omega)
        · rw [dif_pos hp, dif_neg hq] at he
          exact absurd he (by simp)
      · by_cases hq : q.val = 0
        · rw [dif_neg hp, dif_pos hq] at he
          exact absurd he (by simp)
        · rw [dif_neg hp, dif_neg hq] at he
          have hv : p.val - 1 = q.val - 1 :=
            congrArg Fin.val (Option.some.inj he)
          exact Fin.ext (by omega)

/-- `stepHead h .stay = p ⟺ p = h`。 -/
theorem stepHead_stay_eq (W : ℕ) (h : Fin W) (p : Fin W) :
    CircuitSim.stepHead W h Dir.stay = p ↔ p = h := by
  simp only [CircuitSim.stepHead]
  exact eq_comm

/-- `stepHead h .left = p ⟺ p = h - 1`（`h.val ≠ 0` 时夹取不触发）。 -/
theorem stepHead_left_eq (W : ℕ) (h : Fin W) (hh : h.val ≠ 0) (p : Fin W) :
    CircuitSim.stepHead W h Dir.left = p ↔ p.val = h.val - 1 := by
  simp only [CircuitSim.stepHead, dif_neg hh, Fin.ext_iff, Fin.val_mk]
  exact eq_comm

/-- `stepHead h .right = p ⟺ p = h + 1`（`h.val + 1 < W` 时夹取不触发）。 -/
theorem stepHead_right_eq (W : ℕ) (h : Fin W) (hn : h.val + 1 < W) (p : Fin W) :
    CircuitSim.stepHead W h Dir.right = p ↔ p.val = h.val + 1 := by
  simp only [CircuitSim.stepHead, dif_pos hn, Fin.ext_iff, Fin.val_mk]
  exact eq_comm

/-- **`prevHead` 与 `stepHead` 互逆（安全方向）**：只要这一步不触发夹取
（`headGuard`），`stepHead` 算出来的新头位置，其 `prevHead` 正是旧头位置 `h`。 -/
theorem prevHead_eq_some_of_stepHead (T : ℕ) {h p : Fin (2 * T + 1)} {d : Dir}
    (hg : headGuard (2 * T + 1) h d)
    (hs : CircuitSim.stepHead (2 * T + 1) h d = p) :
    prevHead T p d = some h := by
  cases d with
  | stay =>
      exact (prevHead_stay_eq_some p h).mpr ((stepHead_stay_eq _ h p).mp hs)
  | left =>
      have hh : h.val ≠ 0 := hg
      exact (prevHead_left_eq_some p h (by omega)).mpr
        ((stepHead_left_eq _ h hh p).mp hs)
  | right =>
      have hn : h.val + 1 < 2 * T + 1 := hg
      exact (prevHead_right_eq_some p h).mpr ((stepHead_right_eq _ h hn p).mp hs)

/-! ## §1 one-hot 行上至多一个为真 -/

/-- **头段在 one-hot 行上至多一个 `p` 为真。**

⚠️ 卡上原陈述是「不需要 `IsOneHotRow`」，**这不成立**：取 `x` 使状态段两个位
`q₁ q₂` 同为真、头段只有 `h` 一位为真、`h` 那格的符号位一致，若
`(M.δ q₁ a).2.2 = .stay`、`(M.δ q₂ a).2.2 = .left`，则 `p = h` 与 `p = h-1`
两位同时为真。真正需要的正是三段的一热性，即 `IsOneHotRow`。 -/
theorem eval_outHeadBit_atMostOne (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (hx : IsOneHotRow T k m x)
    {p q : Fin (2 * T + 1)}
    (hp : (outHeadBit T k m M p).eval x = true)
    (hq : (outHeadBit T k m M q).eval x = true) : p = q := by
  obtain ⟨q₁, a₁, c₁, hc₁, hst₁, ⟨hh₁, hcell₁⟩, hprev₁, hhead₁⟩ :=
    (eval_outHeadBit T k m M x p).mp hp
  obtain ⟨q₂, a₂, c₂, hc₂, hst₂, ⟨hh₂, hcell₂⟩, hprev₂, hhead₂⟩ :=
    (eval_outHeadBit T k m M x q).mp hq
  obtain ⟨_, _, huniqS⟩ := hx.2.1
  obtain ⟨_, _, huniqP⟩ := hx.2.2
  have hqeq : q₁ = q₂ := (huniqS q₁ hst₁).trans (huniqS q₂ hst₂).symm
  have hceq : c₁ = c₂ := (huniqP c₁ hh₁).trans (huniqP c₂ hh₂).symm
  have hheq : hc₁ = hc₂ := (huniqP hc₁ hhead₁).trans (huniqP hc₂ hhead₂).symm
  have haeq : a₁ = a₂ := by
    obtain ⟨_, _, huniqC⟩ := hx.1 c₁
    have h1 : x (cellAt T k m c₁ (symFin a₁)) = true := by
      have := hcell₁ (symFin a₁)
      simpa [symFin] using this
    have h2 : x (cellAt T k m c₁ (symFin a₂)) = true := by
      have := hcell₂ (symFin a₂)
      rw [← hceq] at this
      simpa [symFin] using this
    have e1 := huniqC (symFin a₁) h1
    have e2 := huniqC (symFin a₂) h2
    exact Fin.ext (by
      have := congrArg Fin.val (e1.trans e2.symm)
      simpa [symFin] using this)
  have hprev₂' : prevHead T q (M.δ q₂ a₂).2.2 = some hc₂ := hprev₂
  have e1 : prevHead T p (M.δ q₂ a₂).2.2 = some hc₂ := by
    rw [← hqeq, ← haeq, hprev₁, hheq]
  exact prevHead_inj _ (e1.trans hprev₂'.symm)

/-! ## §2 one-hot 行上至少一个为真 -/

/-- **头段在 one-hot 行上至少一个 `p` 为真**（头下是真符号 `a`、这一步头不出窗）。

`IsOneHotRow` 本身不足以给出这条：头下那一格唯一的 `1` 可能落在保留位 `m` 上
（那是「窗口外空白」的写法，电路在上面保守取 `false`），所以显式给出
「头在 `h`、头下是真符号 `a`」（`hh` / `hsym`）。`hx` 保留在陈述里，
因为真实用法里它由 `toRowB_isOneHot` 提供、且 §1 要用同一条行。 -/
theorem eval_outHeadBit_exists (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (hx : IsOneHotRow T k m x)
    {h : Fin (2 * T + 1)} {a : Fin m} {q : Fin k}
    (hst : x (stateAt T k m q) = true)
    (hh : x (headAt T k m h) = true)
    (hsym : ∀ j : Fin (m + 1), x (cellAt T k m h j) = (j.val == a.val))
    (hg : headGuard (2 * T + 1) h (M.δ q a).2.2) :
    ∃ p, (outHeadBit T k m M p).eval x = true := by
  refine ⟨CircuitSim.stepHead (2 * T + 1) h (M.δ q a).2.2, ?_⟩
  rw [eval_outHeadBit]
  exact ⟨q, a, h, h, hst, ⟨hh, hsym⟩,
    prevHead_eq_some_of_stepHead T hg rfl, hh⟩

/-! ## §3 与真机 `step` 对齐（最重要） -/

/-- **电路算出来的头位置 = 真机 `step` 之后的头位置**（窗口坐标下）。
「真机 `step` 之后的头位置」用 `CircuitSim.stepHead`，即 N13 与 `TapeWindow`
共用的那个函数（夹取只在头出窗时发生，而 `hg` 排除了那种情形）。 -/
theorem eval_outHeadBit_eq_stepHead (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) (h : Fin (2 * T + 1))
    (s : Fin k) (a : Fin m) (d : Dir) (hd : M.δ c.state c.head = (s, a, d))
    (hg : headGuard (2 * T + 1) h d) (p : Fin (2 * T + 1)) :
    (outHeadBit T k m M p).eval (toRowB T M h c) = true ↔
      CircuitSim.stepHead (2 * T + 1) h d = p := by
  cases d with
  | stay =>
      rw [eval_outHeadBit_toRowB, hd]
      show prevHead T p Dir.stay = some h ↔
        CircuitSim.stepHead (2 * T + 1) h Dir.stay = p
      rw [prevHead_stay_eq_some, stepHead_stay_eq]
  | left =>
      have hh : h.val ≠ 0 := hg
      rw [eval_outHeadBit_toRowB, hd]
      show prevHead T p Dir.left = some h ↔
        CircuitSim.stepHead (2 * T + 1) h Dir.left = p
      rw [prevHead_left_eq_some p h (by omega), stepHead_left_eq _ h hh p]
  | right =>
      have hn : h.val + 1 < 2 * T + 1 := hg
      rw [eval_outHeadBit_toRowB, hd]
      show prevHead T p Dir.right = some h ↔
        CircuitSim.stepHead (2 * T + 1) h Dir.right = p
      rw [prevHead_right_eq_some p h, stepHead_right_eq _ h hn p]

/-- **逐位版「一步对齐」**：一步之后新行头段第 `p` 位 = 电路 `outHeadBit p` 算出来的那一位。
与 `CfgRowMove.toRowB_step_cell_*` / `toRowB_step_stateAt` 同口径，三段合起来就是
「一层电路 = 真机一步」。 -/
theorem toRowB_step_headAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) (h : Fin (2 * T + 1))
    (s : Fin k) (a : Fin m) (d : Dir) (hd : M.δ c.state c.head = (s, a, d))
    (hg : headGuard (2 * T + 1) h d) (p : Fin (2 * T + 1)) :
    toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c) (headAt T k m p)
      = (outHeadBit T k m M p).eval (toRowB T M h c) := by
  rw [toRowB_headAt]
  apply Bool.eq_iff_iff.mpr
  rw [eval_outHeadBit_eq_stepHead T k m M c hc h s a d hd hg p, beq_iff_eq, Fin.ext_iff]

end HeadBitEval
end PvsNP

#print axioms PvsNP.HeadBitEval.eval_outHeadBit_branch
#print axioms PvsNP.HeadBitEval.eval_outHeadBit
#print axioms PvsNP.HeadBitEval.eval_outHeadBit_toRowB
#print axioms PvsNP.HeadBitEval.prevHead_inj
#print axioms PvsNP.HeadBitEval.prevHead_eq_some_of_stepHead
#print axioms PvsNP.HeadBitEval.eval_outHeadBit_atMostOne
#print axioms PvsNP.HeadBitEval.eval_outHeadBit_exists
#print axioms PvsNP.HeadBitEval.eval_outHeadBit_eq_stepHead
#print axioms PvsNP.HeadBitEval.toRowB_step_headAt
