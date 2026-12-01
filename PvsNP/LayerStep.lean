import PvsNP.DagLayer
import PvsNP.CfgRowMove
import PvsNP.HeadBitEval
import PvsNP.CircuitLayer

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

/-!
# S2-N24 · 一层电路 = 真机一步（整行对齐）

上游三段「逐位对齐」已经齐了，口径完全一样（新行这位 = 这个电路的求值）：

* 状态段：`CfgRowMove.toRowB_step_stateAt`
* 格子段：`CfgRowMove.toRowB_step_cell_stay` / `_left` / `_right`
* 头位置段：`HeadBitEval.toRowB_step_headAt`

本文件把它们拼成**整行**：

`(dagStepRow T k m M).eval (toRowB T M h c) = some (toRowB T M (stepHead (2T+1) h d) (M.step c))`

结构：
* §0 `dagFamily_eval_of_bits`：整层求值成功 ⟺ 每位都成功且对（`eval` 定义展开）。
* §1 `eval_dagStepRow_bit`：逐位版（把位下标拆到三段之一）。
* §2 `eval_dagStepRow`：整行版。
* §3 `stepHead` 三个分支的显式形状（`rw` 用）。

零 `sorry` / `admit` / 新 `axiom`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace LayerStep

open PvsNP.CircuitOneHot
open PvsNP.CircuitLayer
open PvsNP.CfgRowMove
open PvsNP.HeadBitEval
open PvsNP.DagModel

/-! ## §0 整层求值：逐位

`DagFamily.eval` 的定义是「所有位都 `isSome` 就返回逐位 `getD false`」。
所以「每位求值都成功且等于 `y i`」直接给出整层 = `some y`。 -/

/-- 逐位求值成功 ⇒ 整层求值成功且等于拼起来的位串。 -/
theorem dagFamily_eval_of_bits {N : ℕ} (F : DagLayer.DagFamily N) (x y : Fin N → Bool)
    (h : ∀ i, (F.bits i).evalFin x = some (y i)) : F.eval x = some y := by
  unfold DagLayer.DagFamily.eval
  have hall : (F.toList.map (fun D => D.eval (Dag.extend x))).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi⟩ : ∃ i, F.bits i = D := by
      rw [DagLayer.DagFamily.toList] at hD
      exact List.mem_ofFn.mp hD
    subst hi
    show Option.isSome ((F.bits i).eval (Dag.extend x)) = true
    have hi' : (F.bits i).eval (Dag.extend x) = some (y i) := h i
    rw [hi']
    rfl
  rw [hall]
  simp only [↓reduceIte]
  congr 1
  funext i
  unfold DagLayer.DagFamily.evalBit
  rw [h i]
  rfl

/-! ## §1 `stepHead` 三个分支的显式形状 -/

theorem stepHead_stay (W : ℕ) (h : Fin W) : CircuitSim.stepHead W h Dir.stay = h := rfl

theorem stepHead_left_val {W : ℕ} (h : Fin W) (hh : h.val ≠ 0) :
    (CircuitSim.stepHead W h Dir.left).val = h.val - 1 := by
  simp [CircuitSim.stepHead, hh]

theorem stepHead_right_val {W : ℕ} (h : Fin W) (hn : h.val + 1 < W) :
    (CircuitSim.stepHead W h Dir.right).val = h.val + 1 := by
  simp [CircuitSim.stepHead, hn]

/-- 状态段的位与头位置参数无关（`toRowB_stateAt` 两边都坍缩成状态位）。 -/
theorem toRowB_stateAt_head_irrel (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (h h' : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) (q : Fin k) :
    toRowB T M h c (stateAt T k m q) = toRowB T M h' c (stateAt T k m q) := by
  rw [toRowB_stateAt, toRowB_stateAt]

/-! ## §2 逐位版：一层电路的每个输出位 = 真机一步之后新行的这一位 -/

/-- **逐位版「一层 = 一步」**：对任意位下标 `i`，新行这一位就是电路这一位的求值。 -/
theorem eval_dagStepRow_bit (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) (h : Fin (2 * T + 1))
    (s : Fin k) (a : Fin m) (d : Dir) (hd : M.δ c.state c.head = (s, a, d))
    (hg : headGuard (2 * T + 1) h d) (i : Fin (RowW T k m)) :
    ((DagLayer.dagStepRow T k m M).bits i).evalFin (toRowB T M h c)
      = some (toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c) i) := by
  show (DagBridge.ofCircuit ((stepRowCirc T k m M).bitCirc i)).evalFin (toRowB T M h c)
      = some (toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c) i)
  rw [DagBridge.eval_ofCircuit]
  congr 1
  rw [RowCirc.bitCirc_eval]
  by_cases h1 : i.val < cellW T m
  · -- 格子段
    unfold RowCirc.evalAt
    rw [dif_pos h1]
    change (outCellBit T k m M (cellFst T k m i h1) (cellSnd T k m i h1)).eval (toRowB T M h c)
      = toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c) i
    have hcu : cellAt T k m (cellFst T k m i h1) (cellSnd T k m i h1) = i :=
      cellAt_unpack T k m i h1
    cases d with
    | stay =>
        rw [stepHead_stay]
        calc (outCellBit T k m M (cellFst T k m i h1) (cellSnd T k m i h1)).eval
              (toRowB T M h c)
            = toRowB T M h (M.step c)
                (cellAt T k m (cellFst T k m i h1) (cellSnd T k m i h1)) :=
              (toRowB_step_cell_stay T M c hc s a hd h
                (cellFst T k m i h1) (cellSnd T k m i h1)).symm
          _ = toRowB T M h (M.step c) i := by rw [hcu]
    | left =>
        have hh : h.val ≠ 0 := hg
        rw [show CircuitSim.stepHead (2 * T + 1) h Dir.left
              = ⟨h.val - 1, by have := h.isLt; omega⟩ from
            Fin.ext (stepHead_left_val h hh)]
        calc (outCellBit T k m M (cellFst T k m i h1) (cellSnd T k m i h1)).eval
              (toRowB T M h c)
            = toRowB T M ⟨h.val - 1, by have := h.isLt; omega⟩ (M.step c)
                (cellAt T k m (cellFst T k m i h1) (cellSnd T k m i h1)) :=
              (toRowB_step_cell_left T M c hc s a hd h (by omega)
                (cellFst T k m i h1) (cellSnd T k m i h1)).symm
          _ = toRowB T M ⟨h.val - 1, by have := h.isLt; omega⟩ (M.step c) i := by rw [hcu]
    | right =>
        have hn : h.val + 1 < 2 * T + 1 := hg
        rw [show CircuitSim.stepHead (2 * T + 1) h Dir.right
              = ⟨h.val + 1, hn⟩ from
            Fin.ext (stepHead_right_val h hn)]
        calc (outCellBit T k m M (cellFst T k m i h1) (cellSnd T k m i h1)).eval
              (toRowB T M h c)
            = toRowB T M ⟨h.val + 1, hn⟩ (M.step c)
                (cellAt T k m (cellFst T k m i h1) (cellSnd T k m i h1)) :=
              (toRowB_step_cell_right T M c hc s a hd h hn
                (cellFst T k m i h1) (cellSnd T k m i h1)).symm
          _ = toRowB T M ⟨h.val + 1, hn⟩ (M.step c) i := by rw [hcu]
  · by_cases h2 : i.val < cellW T m + k
    · -- 状态段
      unfold RowCirc.evalAt
      rw [dif_neg h1, dif_pos h2]
      change (outStateBit T k m M (stateIdx T k m i h1 h2)).eval (toRowB T M h c)
        = toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c) i
      have hsu : stateAt T k m (stateIdx T k m i h1 h2) = i := stateAt_unpack T k m i h1 h2
      calc (outStateBit T k m M (stateIdx T k m i h1 h2)).eval (toRowB T M h c)
          = toRowB T M h (M.step c) (stateAt T k m (stateIdx T k m i h1 h2)) :=
            (toRowB_step_stateAt T M c hc h (stateIdx T k m i h1 h2)).symm
        _ = toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c)
              (stateAt T k m (stateIdx T k m i h1 h2)) :=
            toRowB_stateAt_head_irrel T k m M h (CircuitSim.stepHead (2 * T + 1) h d)
              (M.step c) (stateIdx T k m i h1 h2)
        _ = toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c) i := by rw [hsu]
    · -- 头位置段
      unfold RowCirc.evalAt
      rw [dif_neg h1, dif_neg h2]
      change (outHeadBit T k m M (headIdx T k m i h1 h2)).eval (toRowB T M h c)
        = toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c) i
      have hhu : headAt T k m (headIdx T k m i h1 h2) = i := headAt_unpack T k m i h1 h2
      calc (outHeadBit T k m M (headIdx T k m i h1 h2)).eval (toRowB T M h c)
          = toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c)
              (headAt T k m (headIdx T k m i h1 h2)) :=
            (toRowB_step_headAt T M c hc h s a d hd hg (headIdx T k m i h1 h2)).symm
        _ = toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c) i := by rw [hhu]

/-! ## §3 整行版：一层电路 = 真机一步 -/

/-- **一层的语义：电路算出来的就是 `M` 的一步（窗口坐标）。** -/
theorem eval_dagStepRow (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) (h : Fin (2 * T + 1))
    (s : Fin k) (a : Fin m) (d : Dir) (hd : M.δ c.state c.head = (s, a, d))
    (hg : headGuard (2 * T + 1) h d) :
    (DagLayer.dagStepRow T k m M).eval (toRowB T M h c)
      = some (toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c)) := by
  exact dagFamily_eval_of_bits (DagLayer.dagStepRow T k m M) (toRowB T M h c)
    (toRowB T M (CircuitSim.stepHead (2 * T + 1) h d) (M.step c))
    (fun i => eval_dagStepRow_bit T k m M c hc h s a d hd hg i)

/-! ## §4 公理审计 -/

#print axioms PvsNP.LayerStep.dagFamily_eval_of_bits
#print axioms PvsNP.LayerStep.eval_dagStepRow_bit
#print axioms PvsNP.LayerStep.eval_dagStepRow

end PvsNP.LayerStep
