/-
S2-N21 · DAG 层电路：把 `RowCirc` 搬进 DAG（规模**加法**记账）

## 动机

`PvsNP/CircuitLayer.lean` 的 `RowCirc` 是**公式**口径：`Circuit.comp` 把内层电路复制到每个
读取点，`size_comp_le` 是**乘积**，`T` 层叠起来就是 `S^T`（指数）。
`PvsNP/DagModel.lean` 的 `Dag` 是带共享的 DAG，`size_compose` 是**精确加法**。

本卡把「一行电路」搬到 DAG 口径：每层存成 `DagFamily N`（`N = RowW T k m`，每个输出位一个
`Dag`）。复合时把内层的**全部门表拼成一个大 `Dag`** 作前缀（`Dag.compose` 只吃一个 `Dag`
当 `D₁`），再逐位接外层；规模记账里 `N` 是输出位数（常数级放大），没有 `size₁ ^ size₂`
也没有 `2 ^ size₁`，所以 `n` 层叠加是 `n` 的**一次方乘多项式**。

只做结构与规模，**语义（`eval_comp` / `eval_iterate` 与真机 `T` 步的对应）留到下一张卡**
（依赖 N17 的格子对齐）。

## 公理

零 `sorry` / `admit` / 新 `axiom`；结尾 `#print axioms` 审计。
-/
import PvsNP.DagModel
import PvsNP.DagBridge
import PvsNP.CircuitLayer

namespace PvsNP.DagLayer

open PvsNP.DagModel
open PvsNP.DagBridge
open PvsNP.CircuitLayer
open PvsNP.CircuitOneHot

/-! ## §2 `DagFamily`：一层 = 每个输出位一个 `Dag` -/

/-- 一层 DAG 电路：`N` 个输入位、`N` 个输出位，每位给一个 `Dag`。
（本层取 `N = RowW T k m`，输入位 = 输出位 = 一整行的位宽。） -/
structure DagFamily (N : ℕ) where
  /-- 第 `i` 个输出位的电路（用 `Dag.evalFin` 在 `Fin N` 赋值上求值）。 -/
  bits : Fin N → Dag

namespace DagFamily

variable {N : ℕ}

/-- 位表（`Fin N → Dag` 摊平成列表）。 -/
def toList (F : DagFamily N) : List Dag := List.ofFn F.bits

/-- **总规模** = 各输出位 `Dag` 的规模之和。 -/
def size (F : DagFamily N) : ℕ := ∑ i : Fin N, (F.bits i).size

/-- 单输出位的求值。 -/
def evalBit (F : DagFamily N) (x : Fin N → Bool) (i : Fin N) : Option Bool :=
  (F.bits i).evalFin x

/-- 整层求值：把所有输出位拼成一整条位；**任一位 `none` 就 `none`**。 -/
def eval (F : DagFamily N) (x : Fin N → Bool) : Option (Fin N → Bool) :=
  if (F.toList.map (fun D => D.eval (Dag.extend x))).all Option.isSome then
    some (fun i => (F.evalBit x i).getD false)
  else none

/-! ### §2.1 规模的基本账 -/

theorem size_eq_sum (F : DagFamily N) : F.size = ∑ i : Fin N, (F.bits i).size := rfl

/-- 规模是单调的（逐位放大）。 -/
theorem size_mono {F G : DagFamily N} (h : ∀ i, (F.bits i).size ≤ (G.bits i).size) :
    F.size ≤ G.size :=
  Finset.sum_le_sum (fun i _ => h i)

end DagFamily

/-! ## §3 从公式层搬过来：`dagStepRow`

`CircuitLayer.stepRowCirc` 的每个位电路用 `DagBridge.ofCircuit` 逐门嵌成 `Dag`。
`size_ofCircuit` 是**等式**，所以总规模逐位不变。
-/

/-- `stepRowCirc` 的每个输出位电路 `ofCircuit` 成一个 `Dag`。 -/
noncomputable def dagStepRow (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    DagFamily (RowW T k m) where
  bits i := PvsNP.DagBridge.ofCircuit ((stepRowCirc T k m M).bitCirc i)

/-- 嵌入不改变规模（逐位）。 -/
theorem dagStepRow_size (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    (dagStepRow T k m M).size
      = ∑ i : Fin (RowW T k m), ((stepRowCirc T k m M).bitCirc i).size := by
  simp [DagFamily.size, dagStepRow, PvsNP.DagBridge.size_ofCircuit]

/-- **单层规模界**（DAG 口径）：位数 × 单位电路的上界，仍是多项式。 -/
theorem dagStepRow_size_le (T k m : ℕ) (M : TM (Fin k) (Fin m)) :
    (dagStepRow T k m M).size
      ≤ (RowW T k m + 1) *
          (400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1)) := by
  rw [dagStepRow_size]
  set B : ℕ := 400 * (T + 1) * (T + 1) * (k + 1) * (k + 1) * (m + 1) * (m + 1) * (m + 1)
    with hB
  have hR : (stepRowCirc T k m M).size ≤ B := stepRowCirc_size_le T k m M
  have hbit : ∀ i : Fin (RowW T k m), ((stepRowCirc T k m M).bitCirc i).size ≤ B :=
    fun i => le_trans (RowCirc.bitCirc_size_le (stepRowCirc T k m M) i) hR
  calc ∑ i : Fin (RowW T k m), ((stepRowCirc T k m M).bitCirc i).size
      ≤ ∑ _i : Fin (RowW T k m), B := Finset.sum_le_sum (fun i _ => hbit i)
    _ = RowW T k m * B := sum_const_fin B
    _ ≤ (RowW T k m + 1) * B := Nat.mul_le_mul_right _ (by omega)

/-- 位宽 `RowW` 的正性（`comp` 里要用 `(RowW+1) ≥ 1`）。 -/
theorem rowW_succ_pos (T k m : ℕ) : 0 < RowW T k m + 1 := Nat.succ_pos _

namespace DagFamily

/-! ## §4 复合（核心：规模**加法**）

`Dag.compose` 只接受**一个** `Dag` 作 `D₁`，所以先把 `F₁` 的所有门表按位序拼成一个大
`Dag`（`toDag`，门下标 `0 .. F₁.size-1`），再把 `F₂` 的每个位电路接在后面，
`var i` 重定向到「算出 `F₁` 第 `i` 位」的那个门（`outIdx`）。

总规模 = `N * F₁.size + F₂.size`：内层每份的整张门表被每个输出位各用一次（`N` 是位数，
常数级放大），外层各位只算一次。**没有指数。**
-/

/-- 把 `F` 的所有门表按位序拼成一个大 `Dag`（第 `i` 位的门从 `offset i` 开始）。 -/
def toDag (F : DagFamily N) : Dag := ⟨F.toList.flatMap (fun D => D.gates)⟩

/-- 拼接后的门数与总规模一致（逐位长度相加）。 -/
theorem toDag_size (F : DagFamily N) : (toDag F).size = F.size := by
  have h : (toDag F).size = (F.toList.map (fun D => D.gates.length)).sum := by
    simp [toDag, Dag.size, List.length_flatMap]
  rw [h, toList, List.map_ofFn, List.sum_ofFn, DagFamily.size]
  exact Finset.sum_congr rfl (fun i _ => rfl)

/-- 第 `i` 位门表在大 `Dag` 里的起始门下标 = 前面各位规模之和。 -/
def offset (F : DagFamily N) (i : Fin N) : ℕ :=
  ∑ j : Fin N, if j.val < i.val then (F.bits j).size else 0

/-- 第 `i` 位的输出门下标（该位门表的最后一个门）。 -/
def outIdx (F : DagFamily N) (i : Fin N) : ℕ := F.offset i + (F.bits i).size - 1

/-- **复合**：`F₁` 算出的位喂给 `F₂`（`F₂ ∘ F₁`）。
实现：`F₂` 的第 `j` 个位电路，接在「`F₁` 全部门表拼成的大 `Dag`」后面，
`var i` 重定向到 `F₁` 第 `i` 位的输出门。 -/
noncomputable def comp (F₂ F₁ : DagFamily N) : DagFamily N where
  bits j :=
    Dag.compose (toDag F₁)
      (fun i : ℕ => if h : i < N then F₁.outIdx ⟨i, h⟩ else 0) (F₂.bits j)

/-- **复合的规模（精确等式）**：`N * F₁.size + F₂.size`。 -/
theorem size_comp_eq (F₂ F₁ : DagFamily N) :
    (F₂.comp F₁).size = N * F₁.size + F₂.size := by
  have hterm : ∀ j : Fin N, ((F₂.comp F₁).bits j).size = F₁.size + (F₂.bits j).size := by
    intro j
    simp only [comp]
    rw [Dag.size_compose, toDag_size]
  calc (F₂.comp F₁).size = ∑ j : Fin N, (F₁.size + (F₂.bits j).size) := by
        simp only [DagFamily.size, hterm]
    _ = (∑ _j : Fin N, F₁.size) + ∑ j : Fin N, (F₂.bits j).size := Finset.sum_add_distrib
    _ = N * F₁.size + F₂.size := by
        rw [sum_const_fin]
        simp [DagFamily.size]

/-- **核心定理：复合是加法型**：`size (F₂.comp F₁) ≤ N * F₁.size + F₂.size`。 -/
theorem size_comp_le (F₂ F₁ : DagFamily N) :
    (F₂.comp F₁).size ≤ N * F₁.size + F₂.size :=
  le_of_eq (size_comp_eq F₂ F₁)

/-- 卡面字面形状（参数交换）：`size (F₁.comp F₂) ≤ F₁.size + N * F₂.size`。

`comp` 是「内层整张门表被每个输出位各用一次、外层各位一次」，所以**内层**（`comp` 的第二个
参数）带系数 `N`、外层带系数 1。两条式子同一句话，只是把哪个族写成 `F₁` 不同。 -/
theorem size_comp_le_swap (F₂ F₁ : DagFamily N) :
    (F₁.comp F₂).size ≤ F₁.size + N * F₂.size := by
  rw [size_comp_eq F₁ F₂]
  omega

/-! ## §5 `n` 层叠加：**线性**记账

`iterate (n+1) = (iterate n).comp F`，即把这一层的步电路 `F` 接在最前面（`F₁ = F`）。
由 §4：`size_{n+1} ≤ N * F.size + size_n`，于是 `size_n ≤ (n+1)(N+1)(F.size+1)`。
-/

/-- 恒等层：每位一个 `Dag.var 0`（`Dag.var` 规模 1，语义是读第 0 位）。 -/
def idFam (N : ℕ) : DagFamily N where
  bits _ := Dag.var 0

/-- 恒等层规模恰为 `N`。 -/
theorem size_idFam (N : ℕ) : (idFam N).size = N := by
  unfold DagFamily.size idFam
  simp [Dag.size_var]

/-- `n` 层：`F` 的 `n` 次迭代（`n = 0` 时是恒等层）。 -/
noncomputable def iterate (F : DagFamily N) : ℕ → DagFamily N
  | 0 => idFam N
  | n + 1 => (iterate F n).comp F

/-- **`n` 层规模界：`n` 的一次方乘多项式**（`(n+1) * (N+1) * (F.size+1)`）。 -/
theorem size_iterate_le (F : DagFamily N) (n : ℕ) :
    (F.iterate n).size ≤ (n + 1) * (N + 1) * (F.size + 1) := by
  induction n with
  | zero =>
      show (idFam N).size ≤ (0 + 1) * (N + 1) * (F.size + 1)
      rw [size_idFam]
      have e : (0 + 1) * (N + 1) * (F.size + 1) = (N + 1) * (F.size + 1) := by simp
      rw [e]
      calc N ≤ N + 1 := Nat.le_succ N
        _ ≤ (N + 1) * (F.size + 1) := Nat.le_mul_of_pos_right _ (by omega)
  | succ n ih =>
      show ((F.iterate n).comp F).size ≤ ((n + 1) + 1) * (N + 1) * (F.size + 1)
      have hstep : ((F.iterate n).comp F).size ≤ N * F.size + (F.iterate n).size :=
        size_comp_le (F.iterate n) F
      have hkey : N * F.size ≤ (N + 1) * (F.size + 1) := by
        calc N * F.size ≤ (N + 1) * F.size := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (N + 1) * (F.size + 1) := Nat.mul_le_mul_left _ (by omega)
      calc ((F.iterate n).comp F).size
          ≤ N * F.size + (F.iterate n).size := hstep
        _ ≤ N * F.size + (n + 1) * (N + 1) * (F.size + 1) := Nat.add_le_add_left ih _
        _ ≤ (N + 1) * (F.size + 1) + (n + 1) * (N + 1) * (F.size + 1) :=
            Nat.add_le_add_right hkey _
        _ = (((n + 1) + 1) * (N + 1)) * (F.size + 1) := by ring

end DagFamily

/-! ## §6 公理审计 -/

#print axioms PvsNP.DagLayer.dagStepRow_size_le
#print axioms PvsNP.DagLayer.DagFamily.size_comp_eq
#print axioms PvsNP.DagLayer.DagFamily.size_comp_le
#print axioms PvsNP.DagLayer.DagFamily.size_comp_le_swap
#print axioms PvsNP.DagLayer.DagFamily.size_idFam
#print axioms PvsNP.DagLayer.DagFamily.size_iterate_le

end PvsNP.DagLayer
