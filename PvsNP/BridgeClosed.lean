/-
S2-N35 · 桥（`P ⊆ P/poly`）收口：`PolyTimeBridge` 证出来（`hno` 已消，`hK` 由 N34 交）

## 这个文件干什么

N31 的总装（`BridgeAssembly.bridgeDag` /`polyTimeBridge_of_steps`）能用了，但带两条假设：

* `hno`：跑到时界之前没停机；—— N33 已**无条件**消掉（`HaltHold.stepsSimulatesH_holds`，
  保持层 `dagStepRowH` 停机即恒等）；
* `hK`：纯算术 —— N34 已证掉（`PolyGrowth.hK_holds`，显式 `K`）。

所以这里只把 N31 的接线**换一层**：

* 入口用窗中心版 `RowCenter.initFamC`（头在 `T`，配 `StepsSimulatesH` 的形状）；
* T 层用保持层 `HaltHold.dagStepRowH`；
* 出口仍 `RowIO.acceptDag`（只读状态段，与头位置无关，`RowCenter.acceptDag_eval_rowC`）。

结构：
* §1 `dagStepRowH` 的规模界 `≤ 2550 X⁴`（常数按上游实际式子重算）。
* §2 `closedLayer` / `closedDag`（两级 `Dag.compose`）+ 语义 `closedDag_eval` / `closedDag_eval_state`
     + 规模 `closedDag_size` / `closedDag_size_le`。
* §3 **`polyTimeBridge_closed`**：`DecidesInTime` + `Constructive` 的 `hC`（+ 显式 `K, hK`）⇒
     `PolyTimeBridge C K`；**签名里没有 `hno`**。另给 `polyTimeBridge_closed_exists`
     （`K` 由 `PolyGrowth.hK_holds` 提供，**零假设**）。
* §4 机器重标号：任意有限 `Q, Γ` → `TM (Fin k) (Fin m)`（字母表 `Γ ≃ Fin m`、
     状态 `Q ≃ Fin k`），`DecidesInTime` 原样搬过去。
* §5 端到端 **`no_natural_property_dag_closed`**：`NaturalAgainstPPoly` + 尺寸敏感安全 ⇒ `False`。

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.BridgeAssembly
import PvsNP.HaltHold
import PvsNP.RowCenter
import PvsNP.PolyGrowth
import PvsNP.Reindex

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false

namespace PvsNP.BridgeClosed

open PvsNP.DagModel
open PvsNP.DagLayer
open PvsNP.DagLayer2
open PvsNP.RowIO
open PvsNP.RowCenter
open PvsNP.HaltHold
open PvsNP.CfgRowMove
open PvsNP.CircuitLayer
open PvsNP.CircuitOneHot
open PvsNP.TapeWindow
open PvsNP.DagBridge
open PvsNP.Natural
open PvsNP.CircuitSim
open Classical
open Polynomial

/-! ## §1 保持层的规模 -/

/-- 保持层每一位的规模：`mux` 把 `haltBit`（`≤ 10(k+1)`）与一层位电路拼起来。 -/
theorem size_dagStepRowH_bit_le (T k m : ℕ) (M : TM (Fin k) (Fin m))
    (i : Fin (RowW T k m)) :
    ((dagStepRowH T k m M).bits i).size
      ≤ 400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1)
          + 20 * (k + 1) + 5 := by
  show (ofCircuit (mux (haltBit T M) (.var i) ((stepRowCirc T k m M).bitCirc i))).size ≤ _
  rw [size_ofCircuit, size_mux]
  have hq : (haltBit T M).size ≤ 10 * (k + 1) := haltBit_size_le T M
  have hb : ((stepRowCirc T k m M).bitCirc i).size
      ≤ 400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1) :=
    le_trans (RowCirc.bitCirc_size_le (stepRowCirc T k m M) i) (stepRowCirc_size_le T k m M)
  simp only [Circuit.size]
  omega

/-- **保持层的规模界**：`≤ 2550 X⁴`，`X = (T+1)(k+1)(m+1)`。 -/
theorem size_dagStepRowH_le (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    (dagStepRowH T k m M).size ≤ 2550 * ((T + 1) * (k + 1) * (m + 1)) ^ 4 := by
  set X : ℕ := (T + 1) * (k + 1) * (m + 1) with hXdef
  set B : ℕ := 400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1)
    with hBdef
  have hX : 1 ≤ X := PvsNP.BridgeAssembly.one_le_X T k m
  have hbit := size_dagStepRowH_bit_le (T := T) (k := k) (m := m) M
  have hsum : (∑ i : Fin (RowW T k m), ((dagStepRowH T k m M).bits i).size)
      ≤ RowW T k m * (B + 20 * (k + 1) + 5) := by
    calc (∑ i : Fin (RowW T k m), ((dagStepRowH T k m M).bits i).size)
        ≤ ∑ _i : Fin (RowW T k m), (B + 20 * (k + 1) + 5) :=
          Finset.sum_le_sum (fun i _ => hbit i)
      _ = RowW T k m * (B + 20 * (k + 1) + 5) := PvsNP.CircuitLayer.sum_const_fin _
  have hrowW : RowW T k m ≤ 5 * X := PvsNP.BridgeAssembly.rowW_le T k m
  have hB : B ≤ 400 * X ^ 3 := by
    rw [hBdef, hXdef, PvsNP.BridgeAssembly.pow3_expand]
    calc 400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1)
        = 400 * ((T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1)) := by
          ring
      _ ≤ 400 * ((T + 1) ^ 3 * (k + 1) ^ 3 * (m + 1) ^ 3) := by
          refine Nat.mul_le_mul_left 400 ?_
          calc (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1)
              = (T + 1) ^ 2 * (k + 1) ^ 2 * (m + 1) ^ 3 := by ring
            _ ≤ (T + 1) ^ 3 * (k + 1) ^ 3 * (m + 1) ^ 3 := by
                refine Nat.mul_le_mul ?_ ?_
                · exact Nat.mul_le_mul
                    (pow_le_pow_right' (by omega) (by omega))
                    (pow_le_pow_right' (by omega) (by omega))
                · exact pow_le_pow_right' (by omega) (by omega)
  have hkl : k + 1 ≤ X := by
    rw [hXdef]
    calc k + 1 = (k + 1) * 1 * 1 := by ring
      _ ≤ (k + 1) * (T + 1) * (m + 1) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = (T + 1) * (k + 1) * (m + 1) := by ring
  have hX3 : X ≤ X ^ 3 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 3 := pow_le_pow_right' hX (by norm_num)
  have hkX3 : k + 1 ≤ X ^ 3 := le_trans hkl hX3
  have hlin : 20 * (k + 1) + 5 ≤ 25 * X ^ 3 := by
    have h1 : 20 * (k + 1) ≤ 20 * X ^ 3 := Nat.mul_le_mul_left 20 hkX3
    have h2 : 5 ≤ 5 * X ^ 3 := by
      have hX3' : 1 ≤ X ^ 3 := by
        calc (1 : ℕ) = X ^ 0 := (pow_zero X).symm
          _ ≤ X ^ 3 := pow_le_pow_right' hX (by norm_num)
      calc (5 : ℕ) = 5 * 1 := by ring
        _ ≤ 5 * X ^ 3 := Nat.mul_le_mul_left 5 hX3'
    refine le_trans (Nat.add_le_add h1 h2) (le_of_eq ?_)
    ring
  have hBlin : B + 20 * (k + 1) + 5 ≤ 425 * X ^ 3 := by
    have h := Nat.add_le_add hB hlin
    calc B + 20 * (k + 1) + 5 = B + (20 * (k + 1) + 5) := by ring
      _ ≤ 400 * X ^ 3 + 25 * X ^ 3 := h
      _ = 425 * X ^ 3 := by ring
  rw [DagFamily.size]
  calc (∑ i : Fin (RowW T k m), ((dagStepRowH T k m M).bits i).size)
      ≤ RowW T k m * (B + 20 * (k + 1) + 5) := hsum
    _ ≤ (5 * X) * (425 * X ^ 3) := Nat.mul_le_mul hrowW hBlin
    _ = 2125 * X ^ 4 := by ring
    _ ≤ 2550 * X ^ 4 := Nat.mul_le_mul_right _ (by norm_num)

/-- `TB` 层保持层的规模：`≤ 5X + TB·(12750 X⁵)`。 -/
theorem size_layerH_le (k m TB T : ℕ) (M : TM (Fin k) (Fin m)) :
    (iterateS (dagStepRowH T k m M) TB).size
      ≤ 5 * ((T + 1) * (k + 1) * (m + 1))
          + TB * (12750 * ((T + 1) * (k + 1) * (m + 1)) ^ 5) := by
  set X : ℕ := (T + 1) * (k + 1) * (m + 1) with hXdef
  have h1 : RowW T k m ≤ 5 * X := PvsNP.BridgeAssembly.rowW_le T k m
  have h2 : RowW T k m * (dagStepRowH T k m M).size ≤ 12750 * X ^ 5 := by
    calc RowW T k m * (dagStepRowH T k m M).size
        ≤ (5 * X) * (2550 * X ^ 4) :=
          Nat.mul_le_mul h1 (size_dagStepRowH_le T k m M)
      _ = 12750 * X ^ 5 := by ring
  refine le_trans (PvsNP.BridgeAssembly.size_iterateS_le (dagStepRowH T k m M) TB) ?_
  exact Nat.add_le_add h1 (Nat.mul_le_mul_left TB h2)

/-- 总装算术（`Y ≥ 1`）：`50Y² + (5Y + TB·12750Y⁵) + 10Y ≤ 20000 Y⁵ (TB+1)`。 -/
theorem arith_H (Y TB : ℕ) (hY : 1 ≤ Y) :
    50 * Y ^ 2 + (5 * Y + TB * (12750 * Y ^ 5)) + 10 * Y
      ≤ 20000 * Y ^ 5 * (TB + 1) := by
  have hY25 : Y ^ 2 ≤ Y ^ 5 := pow_le_pow_right' hY (by omega)
  have hY15 : Y ≤ Y ^ 5 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 5 := pow_le_pow_right' hY (by omega)
  have h1 : 50 * Y ^ 2 ≤ 50 * Y ^ 5 := Nat.mul_le_mul_left 50 hY25
  have h2 : 5 * Y ≤ 5 * Y ^ 5 := Nat.mul_le_mul_left 5 hY15
  have h3 : 10 * Y ≤ 10 * Y ^ 5 := Nat.mul_le_mul_left 10 hY15
  have hs1 : 50 * Y ^ 2 + (5 * Y + TB * (12750 * Y ^ 5)) + 10 * Y
      ≤ 50 * Y ^ 5 + (5 * Y ^ 5 + TB * (12750 * Y ^ 5)) + 10 * Y ^ 5 :=
    Nat.add_le_add (Nat.add_le_add h1 (Nat.add_le_add_right h2 _)) h3
  refine le_trans hs1 ?_
  have hcoef : 65 + 12750 * TB ≤ 20000 * (TB + 1) := by omega
  calc 50 * Y ^ 5 + (5 * Y ^ 5 + TB * (12750 * Y ^ 5)) + 10 * Y ^ 5
      = (65 + 12750 * TB) * Y ^ 5 := by ring
    _ ≤ (20000 * (TB + 1)) * Y ^ 5 := Nat.mul_le_mul_right _ hcoef
    _ = 20000 * Y ^ 5 * (TB + 1) := by ring

/-- 入口（窗中心版，乘输出位数形式不需要）：规模 `≤ 50 X²`。 -/
theorem size_initFamC_le (k m : ℕ) (M : TM (Fin k) (Fin m)) (T n : ℕ) :
    (initFamC T M n).size ≤ 50 * ((T + 1) * (k + 1) * (m + 1)) ^ 2 := by
  set X : ℕ := (T + 1) * (k + 1) * (m + 1) with hXdef
  have hX : 1 ≤ X := PvsNP.BridgeAssembly.one_le_X T k m
  have hkm : (T + 1) * (m + 1) ≤ X := by
    calc (T + 1) * (m + 1) = (T + 1) * (m + 1) * 1 := by ring
      _ ≤ (T + 1) * (m + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (T + 1) * (k + 1) * (m + 1) := by ring
  calc (initFamC T M n).size
      ≤ RowW T k m * (10 * (T + 1) * (m + 1)) := initFamC_size_le T M n
    _ ≤ (5 * X) * (10 * (T + 1) * (m + 1)) :=
        Nat.mul_le_mul_right _ (PvsNP.BridgeAssembly.rowW_le T k m)
    _ = 50 * (X * ((T + 1) * (m + 1))) := by ring
    _ ≤ 50 * (X * X) := Nat.mul_le_mul_left 50 (Nat.mul_le_mul_left _ hkm)
    _ = 50 * X ^ 2 := by ring

/-- 出口：`≤ 10X`。 -/
theorem size_acceptDag_le (k m : ℕ) (M : TM (Fin k) (Fin m)) (T : ℕ) :
    (acceptDag T M).size ≤ 10 * ((T + 1) * (k + 1) * (m + 1)) :=
  PvsNP.BridgeAssembly.size_accept_le k m M T

/-- 入口每一位电路的规模是正的（复合时 `resCat` 要用）。 -/
theorem size_initFamC_bits_pos (k m : ℕ) (M : TM (Fin k) (Fin m)) (T n : ℕ)
    (i : Fin (RowW T k m)) : 0 < ((initFamC T M n).bits i).size := by
  show 0 < (ofCircuit (initRowCircC T M n i)).size
  rw [size_ofCircuit]
  exact Circuit.size_pos _

/-! ## §2 单 `Dag` 总装：窗中心入口 → 保持层 → 出口 -/

/-- 出口 + `T` 层（保持层版）：以 `RowW` 为输入宽度。 -/
noncomputable def closedLayer (k m : ℕ) (M : TM (Fin k) (Fin m)) (T : ℕ) : Dag :=
  Dag.compose
    (toDagS (iterateS (dagStepRowH T k m M) T))
    (compSrcS (iterateS (dagStepRowH T k m M) T))
    (acceptDag T M)

/-- **收口 DAG**：窗中心入口 → `T` 层保持层 → 出口（`T = p.eval (2^m)`）。 -/
noncomputable def closedDag (p : ℕ[X]) (k m : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ) : Dag :=
  let T := p.eval (2 ^ n)
  Dag.compose (toDagS (initFamC T M (2 ^ n))) (compSrcS (initFamC T M (2 ^ n)))
    (closedLayer k m M T)

/-- **收口 DAG 的语义（状态版）**：输出 = 「跑 `T` 步之后状态是接受态」。 -/
theorem closedDag_eval_state (p : ℕ[X]) (k m : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ)
    (v : Fin (2 ^ n) → Bool) :
    (closedDag p k m M n).eval (Dag.extend v)
      = some ((M.run (p.eval (2 ^ n)) (M.init (List.ofFn v))).state == M.accept) := by
  dsimp only [closedDag]
  set T : ℕ := p.eval (2 ^ n) with hT
  set c : Cfg (Fin k) (Fin m) := M.init (List.ofFn v) with hc
  have hWF : WF (dagStepRowH T k m M) := WF_dagStepRowH T k m M
  have hWFmid : WF (iterateS (dagStepRowH T k m M) T) := WF_iterateS _ hWF T
  -- ① 入口
  have hentry : ∀ i, ((initFamC T M (2 ^ n)).bits i).eval (Dag.extend v)
      = some (initRowC T M (List.ofFn v) i) := by
    intro i
    simpa [Dag.evalFin] using initFamC_evalBit T M (2 ^ n) v i
  obtain ⟨v₁, hV₁, hlen₁, hlast₁⟩ :=
    PvsNP.BridgeAssembly.evalList_toDagS_of_bits (initFamC T M (2 ^ n)) (Dag.extend v)
      (initRowC T M (List.ofFn v)) hentry
  have hir₁ : ∀ i, i < RowW T k m →
      (resCat (List.ofFn v₁))[compSrcS (initFamC T M (2 ^ n)) i]?
        = some (Dag.extend (initRowC T M (List.ofFn v)) i) := by
    intro i hi
    have hcs : compSrcS (initFamC T M (2 ^ n)) i
        = outIdxS (initFamC T M (2 ^ n)) ⟨i, hi⟩ := by simp [compSrcS, hi]
    rw [hcs]
    have hpos : 0 < (v₁ ⟨i, hi⟩).length := by
      rw [hlen₁ ⟨i, hi⟩]
      exact size_initFamC_bits_pos k m M T (2 ^ n) ⟨i, hi⟩
    rw [resCat_outIdxS _ v₁ (initRowC T M (List.ofFn v)) hlen₁ hlast₁ ⟨i, hi⟩ hpos]
    congr 1
    simp [Dag.extend, hi]
  -- ② T 层：保持层迭代（无条件）
  have hmid : (iterateS (dagStepRowH T k m M) T).eval (initRowC T M (List.ofFn v))
      = some (toRowB T M (headTraj (2 * T + 1) (dirsOfH M c) ⟨T, by omega⟩ T) (M.run T c)) :=
    stepsSimulatesH_holds k m T M T c (le_refl T)
  have hbits₂ : ∀ i, ((iterateS (dagStepRowH T k m M) T).bits i).eval
      (Dag.extend (initRowC T M (List.ofFn v)))
      = some ((toRowB T M (headTraj (2 * T + 1) (dirsOfH M c) ⟨T, by omega⟩ T) (M.run T c)) i) := by
    intro i
    exact (DagFamily.eval_eq_some_iff _ _ _).mp hmid i
  obtain ⟨v₂, hV₂, hlen₂, hlast₂⟩ :=
    PvsNP.BridgeAssembly.evalList_toDagS_of_bits (iterateS (dagStepRowH T k m M) T)
      (Dag.extend (initRowC T M (List.ofFn v)))
      (toRowB T M (headTraj (2 * T + 1) (dirsOfH M c) ⟨T, by omega⟩ T) (M.run T c)) hbits₂
  have hir₂ : ∀ i, i < RowW T k m →
      (resCat (List.ofFn v₂))[compSrcS (iterateS (dagStepRowH T k m M) T) i]?
        = some (Dag.extend
            (toRowB T M (headTraj (2 * T + 1) (dirsOfH M c) ⟨T, by omega⟩ T) (M.run T c)) i) := by
    intro i hi
    have hcs : compSrcS (iterateS (dagStepRowH T k m M) T) i
        = outIdxS (iterateS (dagStepRowH T k m M) T) ⟨i, hi⟩ := by simp [compSrcS, hi]
    rw [hcs]
    have hpos : 0 < (v₂ ⟨i, hi⟩).length := by
      rw [hlen₂ ⟨i, hi⟩]
      exact (hWFmid ⟨i, hi⟩).1
    rw [resCat_outIdxS _ v₂ _ hlen₂ hlast₂ ⟨i, hi⟩ hpos]
    congr 1
    simp [Dag.extend, hi]
  -- ③ 出口
  have hb₂ : GatesVarOK (RowW T k m) (acceptDag T M).gates :=
    PvsNP.BridgeAssembly.gatesVarOK_ofCircuit (acceptBit T M) (by unfold RowW; omega)
  have hne₂ : 0 < (acceptDag T M).size :=
    Dag.eval_pos (acceptDag T M) (Dag.extend
      (toRowB T M (headTraj (2 * T + 1) (dirsOfH M c) ⟨T, by omega⟩ T) (M.run T c)))
      (acceptDag_eval_toRowB T M _ (M.run T c))
  -- ④ 层 + 出口
  have hinner : (closedLayer k m M T).eval (Dag.extend (initRowC T M (List.ofFn v)))
      = some ((M.run T c).state == M.accept) := by
    rw [closedLayer,
      eval_compose_eq (toDagS (iterateS (dagStepRowH T k m M) T)) (acceptDag T M)
        (compSrcS (iterateS (dagStepRowH T k m M) T)) (RowW T k m)
        (Dag.extend (initRowC T M (List.ofFn v)))
        (Dag.extend (toRowB T M (headTraj (2 * T + 1) (dirsOfH M c) ⟨T, by omega⟩ T) (M.run T c)))
        (resCat (List.ofFn v₂)) hV₂ hir₂ hb₂ hne₂]
    exact acceptDag_eval_toRowB T M _ (M.run T c)
  -- ⑤ 入口 + (层 + 出口)
  have hbInner : GatesVarOK (RowW T k m) (closedLayer k m M T).gates := by
    rw [closedLayer]
    exact PvsNP.BridgeAssembly.gatesVarOK_composeDag
      (PvsNP.BridgeAssembly.gatesVarOK_toDagS hWFmid) hb₂
  have hneInner : 0 < (closedLayer k m M T).size := by
    rw [closedLayer, Dag.size_compose]
    omega
  rw [eval_compose_eq (toDagS (initFamC T M (2 ^ n))) (closedLayer k m M T)
    (compSrcS (initFamC T M (2 ^ n))) (RowW T k m) (Dag.extend v)
    (Dag.extend (initRowC T M (List.ofFn v))) (resCat (List.ofFn v₁)) hV₁ hir₁ hbInner hneInner]
  rw [show Dag.extend (initRowC T M (List.ofFn v))
      = Dag.extend (toRowB T M ⟨T, by omega⟩ c) from by
        rw [initRowC_eq_toRowB, hc]]
  exact hinner

/-- **收口 DAG 的语义（真值版）**：`= decide (List.ofFn v ∈ L)`。 -/
theorem closedDag_eval (p : ℕ[X]) (k m : ℕ) (M : TM (Fin k) (Fin m)) (L : Language)
    (hdec : DecidesInTime M L (fun n => p.eval n)) (n : ℕ) (v : Fin (2 ^ n) → Bool) :
    (closedDag p k m M n).eval (Dag.extend v) = some (decide (List.ofFn v ∈ L)) := by
  classical
  rw [closedDag_eval_state]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_iff]
  have hlen : (List.ofFn v).length = 2 ^ n := by simp
  have hmem := (hdec (List.ofFn v)).2
  rw [hlen] at hmem
  exact hmem

/-- 总装 DAG 的规模（精确式）。 -/
theorem closedDag_size (p : ℕ[X]) (k m : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ) :
    (closedDag p k m M n).size
      = (initFamC (p.eval (2 ^ n)) M (2 ^ n)).size
          + (iterateS (dagStepRowH (p.eval (2 ^ n)) k m M) (p.eval (2 ^ n))).size
          + (acceptDag (p.eval (2 ^ n)) M).size := by
  simp only [closedDag, closedLayer]
  rw [Dag.size_compose, Dag.size_compose, toDagS_size, toDagS_size]
  omega

/-- **收口 DAG 的规模界**：`≤ 20000 X⁵ (T+1)`，`X = (T+1)(k+1)(m+1)`，`T = p.eval (2^n)`。 -/
theorem closedDag_size_le (p : ℕ[X]) (k m : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ) :
    (closedDag p k m M n).size
      ≤ 20000 * (((p.eval (2 ^ n) + 1) * (k + 1) * (m + 1)) ^ 5)
          * (p.eval (2 ^ n) + 1) := by
  set T : ℕ := p.eval (2 ^ n) with hT
  set X : ℕ := (T + 1) * (k + 1) * (m + 1) with hXdef
  have hX : 1 ≤ X := PvsNP.BridgeAssembly.one_le_X T k m
  have hinit : (initFamC T M (2 ^ n)).size ≤ 50 * X ^ 2 := size_initFamC_le k m M T (2 ^ n)
  have hstep : (iterateS (dagStepRowH T k m M) T).size
      ≤ 5 * X + T * (12750 * X ^ 5) := size_layerH_le k m T T M
  have hacc : (acceptDag T M).size ≤ 10 * X := size_acceptDag_le k m M T
  rw [closedDag_size]
  calc (initFamC T M (2 ^ n)).size
        + (iterateS (dagStepRowH T k m M) T).size
        + (acceptDag T M).size
      ≤ 50 * X ^ 2 + (5 * X + T * (12750 * X ^ 5)) + 10 * X :=
        Nat.add_le_add (Nat.add_le_add hinit hstep) hacc
    _ ≤ 20000 * X ^ 5 * (T + 1) := arith_H X T hX

/-! ## §3 桥收口：`PolyTimeBridge` -/

/-- **桥（DAG 版，机检）**：`Constructive` 给的语言在 P 里 ⇒ `testFn` 有 `(2^m)^K + K` 规模 DAG。

`K` / `hK` 是纯算术缺口（`PolyGrowth.hK_holds` 已给出显式 `K`，见下一条）；
**签名里没有 `hno`** —— 停机之后由保持层 `dagStepRowH` 自己保持（`stepsSimulatesH_holds` 无条件）。 -/
theorem polyTimeBridge_closed (C : Property) (L : Language) (k m : ℕ)
    (M : TM (Fin k) (Fin m)) (p : ℕ[X])
    (hdec : DecidesInTime M L (fun n => p.eval n))
    (hC : ∀ n (f : PvsNP.Natural.BoolFn n), truthTable f ∈ L ↔ f ∈ C n)
    (K : ℕ)
    (hK : ∀ n, 20000 * (((p.eval (2 ^ n) + 1) * (k + 1) * (m + 1)) ^ 5)
        * (p.eval (2 ^ n) + 1) ≤ (2 ^ n) ^ K + K) :
    PolyTimeBridge C K := by
  intro n
  classical
  refine ⟨closedDag p k m M n, ?_, ?_⟩
  · exact le_trans (closedDag_size_le p k m M n) (hK n)
  · intro v
    show (closedDag p k m M n).evalFin v = some (testFn C n v)
    rw [Dag.evalFin, closedDag_eval p k m M L hdec n v]
    congr 1
    rw [PvsNP.Natural.testFn_eq_decider_list hC n v]

/-- **桥（零假设版）**：`K` 由 `PolyGrowth.hK_holds` 显式给出（N34）。 -/
theorem polyTimeBridge_closed_exists (C : Property) (L : Language) (k m : ℕ)
    (M : TM (Fin k) (Fin m)) (p : ℕ[X])
    (hdec : DecidesInTime M L (fun n => p.eval n))
    (hC : ∀ n (f : PvsNP.Natural.BoolFn n), truthTable f ∈ L ↔ f ∈ C n) :
    ∃ K : ℕ, PolyTimeBridge C K := by
  obtain ⟨K, hK⟩ := PvsNP.PolyGrowth.hK_holds p k m
  exact ⟨K, polyTimeBridge_closed C L k m M p hdec hC K hK⟩

/-! ## §4 机器重标号：任意有限 `Q, Γ` → `TM (Fin k) (Fin m)`

`P` 的定义里机器长在任意有限 `Q, Γ` 上，而 DAG 总装只吃 `TM (Fin k) (Fin m)`。
这里把「换字母表名字」和上游 `Reindex` 的「换状态名字」拼起来，`DecidesInTime` 原样搬运。 -/

section Reindex

variable {Q Γ Γ' : Type}

/-- 配置随字母表等价换名字（状态原样不动）。 -/
def amapCfg (e : Γ ≃ Γ') (c : Cfg Q Γ) : Cfg Q Γ' :=
  ⟨c.state, c.left.map e, e c.head, c.right.map e⟩

/-- 机器随字母表等价换名字：`δ` 先换回来、跑原来的 `δ`、再把符号换过去。 -/
def amapTM (e : Γ ≃ Γ') (M : TM Q Γ) : TM Q Γ' where
  start := M.start
  accept := M.accept
  reject := M.reject
  blank := e M.blank
  inp := fun b => e (M.inp b)
  δ := fun q a' =>
    let t := M.δ q (e.symm a')
    (t.1, e t.2.1, t.2.2)

/-- `move` 与换名字交换。 -/
theorem amapCfg_move [DecidableEq Q] (M : TM Q Γ) (e : Γ ≃ Γ') (s : Q)
    (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    amapCfg e (M.move s l a r d)
      = (amapTM e M).move s (l.map e) (e a) (r.map e) d := by
  cases d with
  | stay => rfl
  | left =>
      cases l with
      | nil => rfl
      | cons b l' => rfl
  | right =>
      cases r with
      | nil => rfl
      | cons b r' => rfl

theorem amapEquiv_halted_iff [DecidableEq Q] (M : TM Q Γ) (e : Γ ≃ Γ') (c : Cfg Q Γ) :
    (amapTM e M).halted (amapCfg e c) ↔ M.halted c := Iff.rfl

/-- 单步交换图。 -/
theorem amapEquiv_step [DecidableEq Q] (M : TM Q Γ) (e : Γ ≃ Γ') (c : Cfg Q Γ) :
    (amapTM e M).step (amapCfg e c) = amapCfg e (M.step c) := by
  by_cases hh : M.halted c
  · rw [TM.step, if_pos ((amapEquiv_halted_iff M e c).2 hh), TM.step, if_pos hh]
  · have hh' : ¬ (amapTM e M).halted (amapCfg e c) :=
      fun h => hh ((amapEquiv_halted_iff M e c).1 h)
    obtain ⟨q, g, d, hδ⟩ : ∃ (q : Q) (g : Γ) (d : Dir), M.δ c.state c.head = (q, g, d) :=
      ⟨_, _, _, rfl⟩
    have hstep : M.step c = M.move q c.left g c.right d := by
      simp only [TM.step, if_neg hh, hδ]
    rw [hstep]
    show (amapTM e M).step (amapCfg e c) = amapCfg e (M.move q c.left g c.right d)
    rw [TM.step, if_neg hh']
    simp only [amapTM, amapCfg, Equiv.symm_apply_apply, hδ]
    exact (amapCfg_move M e q c.left g c.right d).symm

theorem amapEquiv_run [DecidableEq Q] (M : TM Q Γ) (e : Γ ≃ Γ') :
    ∀ (n : ℕ) (c : Cfg Q Γ), (amapTM e M).run n (amapCfg e c)
      = amapCfg e (M.run n c) := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
      intro c
      show (amapTM e M).run n ((amapTM e M).step (amapCfg e c))
        = amapCfg e (M.run n (M.step c))
      rw [amapEquiv_step, ih]

theorem amapEquiv_init [DecidableEq Q] (M : TM Q Γ) (e : Γ ≃ Γ') (x : List Bool) :
    (amapTM e M).init x = amapCfg e (M.init x) := by
  cases x <;> simp [amapTM, amapCfg, TM.init]

/-- `DecidesInTime` 在字母表换名字下不变。 -/
theorem decidesInTime_amapEquiv [DecidableEq Q] (M : TM Q Γ) (e : Γ ≃ Γ')
    (L : Language) (T : ℕ → ℕ) (h : DecidesInTime M L T) :
    DecidesInTime (amapTM e M) L T := by
  intro x
  obtain ⟨h1, h2⟩ := h x
  constructor
  · unfold TM.haltsWithin at *
    rw [amapEquiv_init, amapEquiv_run]
    exact (amapEquiv_halted_iff M e (M.run (T x.length) (M.init x))).2 h1
  · unfold TM.acceptsAt at *
    rw [amapEquiv_init, amapEquiv_run]
    exact h2

/-- `DecidesInTime` 在状态换名字下不变（上游 `Reindex`）。 -/
theorem decidesInTime_reindex {Q' : Type} [DecidableEq Q] [DecidableEq Q']
    (e : Q ≃ Q') (M : TM Q Γ) (L : Language) (T : ℕ → ℕ)
    (h : DecidesInTime M L T) : DecidesInTime (M.reindex e) L T := by
  intro x
  obtain ⟨h1, h2⟩ := h x
  constructor
  · unfold TM.haltsWithin at *
    rw [TM.reindex_init, TM.reindex_run]
    exact (TM.reindex_halted_iff e M (M.run (T x.length) (M.init x))).2 h1
  · have heq : (M.reindex e).acceptsAt x (T x.length)
        ↔ M.acceptsAt x (T x.length) := by
      unfold TM.acceptsAt
      rw [TM.reindex_init, TM.reindex_run]
      show e ((M.run (T x.length) (M.init x)).state) = e M.accept
        ↔ (M.run (T x.length) (M.init x)).state = M.accept
      exact e.injective.eq_iff
    exact heq.trans h2

/-- 任意有限状态/字母表的机器 → `TM (Fin k) (Fin m)`。 -/
noncomputable def finMachine {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : TM Q Γ) : TM (Fin (Fintype.card Q)) (Fin (Fintype.card Γ)) :=
  (amapTM (Fintype.equivFin Γ) M).reindex (Fintype.equivFin Q)

/-- `DecidesInTime` 搬进 `TM (Fin k) (Fin m)`。 -/
theorem decidesInTime_finMachine {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q]
    (M : TM Q Γ) (L : Language) (T : ℕ → ℕ) (h : DecidesInTime M L T) :
    DecidesInTime (finMachine M) L T :=
  decidesInTime_reindex (Fintype.equivFin Q) (amapTM (Fintype.equivFin Γ) M) L T
    (decidesInTime_amapEquiv M (Fintype.equivFin Γ) L T h)

end Reindex

/-! ## §4.5 `m = 0` 层补丁：`testFn C 0` 是 `BoolFn 1`，任何一元布尔函数都有一个门的 DAG

`PolyTimeBridge` 在 `m = 0` 只承诺 `1 + K` 规模，而屏障要 `2^((K+1)·0) = 1`。
差的那一截在这里补：`Fin 1` 只有两个输入，4 个布尔函数分别由 `const` / `var` / `not` 单门实现。 -/

/-- 单门 `not`（直接引用 `var`）：一个门算 `!x i`。 -/
theorem eval_notVar (i : ℕ) (x : ℕ → Bool) :
    (⟨[{ kind := .not, l := .var i, r := .var i }]⟩ : Dag).eval x = some (!(x i)) := by
  have h := Dag.eval_push (⟨[]⟩ : Dag) { kind := .not, l := .var i, r := .var i } x [] (!(x i))
    rfl (by simp [gateEval, srcEval])
  simpa [Dag.push] using h

theorem extend_fin {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Dag.extend x i = x i := by
  show (if h : i.val < n then x ⟨i.val, h⟩ else false) = x i
  rw [dif_pos i.isLt]

theorem hasDag_notVar (i : Fin 1) :
    HasDagCircuitOfSize (fun x : Fin 1 → Bool => !(x i)) 1 := by
  refine ⟨⟨[{ kind := .not, l := .var i.val, r := .var i.val }]⟩, ?_, ?_⟩
  · simp [Dag.size]
  · intro x
    rw [Dag.evalFin, eval_notVar]
    show some (!(Dag.extend x i)) = some (!(x i))
    rw [extend_fin]

/-- **任何一元布尔函数都有规模 1 的 DAG**。 -/
theorem hasDag_one (f : PvsNP.Natural.BoolFn 1) : HasDagCircuitOfSize f 1 := by
  set a := f (fun _ => false) with ha
  set b := f (fun _ => true) with hb
  have hsingle : ∀ i : Fin 1, i = ⟨0, by omega⟩ := fun i =>
    Fin.ext (a := i) (b := ⟨0, by omega⟩) (Nat.lt_one_iff.mp i.isLt)
  have hpoint : ∀ (x : Fin 1 → Bool) (c : Bool), x ⟨0, by omega⟩ = c →
      f x = (if c then b else a) := by
    intro x c hc
    have hx : x = (fun _ => c) := by funext i; rw [hsingle i]; exact hc
    rw [hx]
    cases c with
    | false => simp [ha]
    | true => simp [hb]
  have hmain : ∀ x : Fin 1 → Bool, f x = if x ⟨0, by omega⟩ then b else a :=
    fun x => hpoint x _ rfl
  cases hA : a with
  | false =>
    cases hB : b with
    | false =>
      have hf : f = fun _ => false := by
        funext x
        rw [hmain x]
        cases hx : x ⟨0, by omega⟩ <;> simp [hA, hB, hx]
      rw [hf]
      exact hasDag_const (n := 1) false
    | true =>
      have hf : f = fun x : Fin 1 → Bool => x ⟨0, by omega⟩ := by
        funext x
        rw [hmain x]
        cases hx : x ⟨0, by omega⟩ <;> simp [hA, hB, hx]
      rw [hf]
      exact hasDag_var ⟨0, by omega⟩
  | true =>
    cases hB : b with
    | false =>
      have hf : f = fun x : Fin 1 → Bool => !(x ⟨0, by omega⟩) := by
        funext x
        rw [hmain x]
        cases hx : x ⟨0, by omega⟩ <;> simp [hA, hB, hx]
      rw [hf]
      exact hasDag_notVar ⟨0, by omega⟩
    | true =>
      have hf : f = fun _ => true := by
        funext x
        rw [hmain x]
        cases hx : x ⟨0, by omega⟩ <;> simp [hA, hB, hx]
      rw [hf]
      exact hasDag_const (n := 1) true

/-- `m = 0` 层补丁：`testFn C 0` 有规模 1 的 DAG（`2^0 = 1`，一元布尔函数）。 -/
theorem hasDagCircuitOfSize_testFn_zero (C : Property) :
    HasDagCircuitOfSize (testFn C 0) 1 :=
  hasDag_one _

/-! ## §5 端到端：自然证明屏障（桥已闭合） -/

/-- **自然证明屏障，桥已闭合**：`NaturalAgainstPPoly` + 尺寸敏感安全假设（统一形式）⇒ `False`。

内部：从 `hNat.1 : Constructive C` 拆出 `L, hL, hC`；从 `hL : L ∈ P` 拆出机器 `M` 与 `p, hdec`；
`§4` 把 `M` 搬成 `TM (Fin k) (Fin m)`；`§3` 拿 `∃ K, PolyTimeBridge C K`（算术由 N34 提供）；
最后 `NaturalFinal.natural_barrier_dag_closed` 收口。 -/
theorem no_natural_property_dag_closed (C : Property) (hNat : NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 0) (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  obtain ⟨L, hLP, hC⟩ := hNat.1
  obtain ⟨Q, Γ, hQfin, hQdec, hΓfin, M, hPM⟩ := hLP
  letI := hQfin
  letI := hQdec
  letI := hΓfin
  obtain ⟨p, hdec⟩ := hPM
  obtain ⟨K, hbridge⟩ :=
    polyTimeBridge_closed_exists C L (Fintype.card Q) (Fintype.card Γ) (finMachine M) p
      (decidesInTime_finMachine M L (fun n => p.eval n) hdec) hC
  exact PvsNP.Natural.natural_barrier_dag_closed C hNat K hbridge
    (hasDagCircuitOfSize_testFn_zero C) hsec F hF

/-! ## 公理审计 -/

#print axioms PvsNP.BridgeClosed.size_dagStepRowH_bit_le
#print axioms PvsNP.BridgeClosed.size_dagStepRowH_le
#print axioms PvsNP.BridgeClosed.size_layerH_le
#print axioms PvsNP.BridgeClosed.arith_H
#print axioms PvsNP.BridgeClosed.size_initFamC_le
#print axioms PvsNP.BridgeClosed.size_initFamC_bits_pos
#print axioms PvsNP.BridgeClosed.closedDag_eval_state
#print axioms PvsNP.BridgeClosed.closedDag_eval
#print axioms PvsNP.BridgeClosed.closedDag_size
#print axioms PvsNP.BridgeClosed.closedDag_size_le
#print axioms PvsNP.BridgeClosed.polyTimeBridge_closed
#print axioms PvsNP.BridgeClosed.polyTimeBridge_closed_exists
#print axioms PvsNP.BridgeClosed.amapCfg_move
#print axioms PvsNP.BridgeClosed.amapEquiv_step
#print axioms PvsNP.BridgeClosed.amapEquiv_run
#print axioms PvsNP.BridgeClosed.decidesInTime_amapEquiv
#print axioms PvsNP.BridgeClosed.decidesInTime_reindex
#print axioms PvsNP.BridgeClosed.decidesInTime_finMachine
#print axioms PvsNP.BridgeClosed.no_natural_property_dag_closed

end PvsNP.BridgeClosed
