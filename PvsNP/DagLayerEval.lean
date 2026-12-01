/-
S2-N23 · `DagFamily` 复合与迭代的**语义**

## 本卡结论（先说最重要的）

N21 的 `DagFamily` 有结构、`comp`、`iterate` 和全套规模界，但没有一条语义。
本卡补语义，结果分三类：

1. **可证且真的层语义**：`eval_eq_some_iff`（层求值 ⟺ 每位求值都对）、
   `eval_some_of_all_bits`、`eval_none_of_bit_none`。
2. **`comp` 的语义只能给「接线正确」条件式**（`eval_comp_apply` / `eval_comp_of_wires`）：
   给定 `toDag F₁` 的门表求值结果 `v₁s` 和重定向表 `hf`，`comp` 就是函数复合。
   **完整的 `eval_comp`（`F₁.eval x = some y → ...`）是假的**，有两处独立的硬伤：
   - **(a) `toDag` 不后移**：`toDag F = ⟨F.toList.flatMap (·.gates)⟩` 把各位门表直接拼接，
     没有把第 `i` 位的门按 `offset i` 后移。第 `i` 位内部的 `.gate j` 引用因此指到前面几位的
     输出上，而不是本位的输出。`eval_comp_counterexample` 是机器核验的反例（N = 2）。
   - **(b) `F₂` 无良构约束**：复合门的输入表比 `F₂` 单独求值时更长，`F₂` 某位里一个越界的
     `.gate j` 在复合后可能落到前缀门上「求值成功」，返回值是垃圾。所以「两边同时 none」
     也不无条件成立。
3. **`idFam` 不是 N ≥ 2 的恒等层**：`idFam N` 的每位都是 `Dag.var 0`（N21 的定义），
   所以 `eval_idFam` 的结论是「全部输出 = 第 0 位输入」，只有 `N = 1` 时才是 `some x`
   （`eval_idFam_one`）。`iterate 0 = idFam N`，所以 §3 的完整 `eval_iterate` 也挂在这上面。

后续修法（下一张卡）：`toDag` 改成逐位 `DGate.shift (offset i)`；`idFam` 的位改成 `Dag.var i.val`；
再补一个良构谓词（门表里 `.gate j` 的 `j < 已算门数`）就能拿到完整 `eval_comp` / `eval_iterate`。
本卡只补语义，**不改 `DagLayer.lean` / `DagModel.lean`**。

## 公理

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.DagLayer

namespace PvsNP.DagLayer

open PvsNP.DagModel

namespace DagFamily

variable {N : ℕ}

/-! ## §0 层的求值：拆成「每位」 -/

/-- `evalBit` 就是该位的 `Dag.evalFin`。 -/
theorem evalBit_def (F : DagFamily N) (x : Fin N → Bool) (i : Fin N) :
    F.evalBit x i = (F.bits i).evalFin x := rfl

/-- `eval` 的定义展开（后面 `rw` 用）。 -/
theorem eval_def (F : DagFamily N) (x : Fin N → Bool) :
    F.eval x =
      (if (F.toList.map (fun D => D.eval (Dag.extend x))).all Option.isSome then
        some (fun i => (F.evalBit x i).getD false) else none) := rfl

/-- `o.isSome` 为真时 `o` 就是 `some (o.getD false)`。 -/
theorem option_eq_some_getD_false {o : Option Bool} (h : o.isSome = true) :
    o = some (o.getD false) := by
  cases o with
  | none => simp at h
  | some a => rfl

/-- **核心层语义**：整层求值成功且等于 `y`，当且仅当每一位都求值成功且等于 `y i`。 -/
theorem eval_eq_some_iff (F : DagFamily N) (x : Fin N → Bool) (y : Fin N → Bool) :
    F.eval x = some y ↔ ∀ i, F.evalBit x i = some (y i) := by
  constructor
  · intro h i
    by_cases hc : (F.toList.map (fun D => D.eval (Dag.extend x))).all Option.isSome = true
    · rw [eval_def, if_pos hc] at h
      have hy : (fun i => (F.evalBit x i).getD false) = y := by injection h
      have hmem : F.bits i ∈ F.toList := by
        rw [toList]; exact List.mem_ofFn.mpr ⟨i, rfl⟩
      have his : ((F.bits i).evalFin x).isSome = true := by
        simpa [evalBit_def, Dag.evalFin] using
          List.all_eq_true.mp hc _ (List.mem_map_of_mem hmem)
      have hyi : y i = ((F.bits i).evalFin x).getD false := by
        have h' := congrFun hy i
        simpa [evalBit_def, Dag.evalFin] using h'.symm
      rw [evalBit_def, hyi]
      exact option_eq_some_getD_false his
    · rw [eval_def, if_neg hc] at h
      exact absurd h (by simp)
  · intro hbits
    rw [eval_def, if_pos ?hc]
    · congr 1
      funext i
      rw [hbits i]
      rfl
    · apply List.all_eq_true.mpr
      intro a ha
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, rfl⟩ : ∃ i, F.bits i = D := by
        rw [toList] at hD
        exact List.mem_ofFn.mp hD
      show Option.isSome ((F.bits i).eval (Dag.extend x)) = true
      change (F.evalBit x i).isSome = true
      rw [hbits i]
      rfl

/-- 逐位都对 ⇒ 整层求值成功。 -/
theorem eval_some_of_all_bits (F : DagFamily N) (x y : Fin N → Bool)
    (h : ∀ i, F.evalBit x i = some (y i)) : F.eval x = some y :=
  (eval_eq_some_iff F x y).mpr h

/-- 某一位求值失败 ⇒ 整层失败（「任一位 `none` 就 `none`」的真正含义）。 -/
theorem eval_none_of_bit_none (F : DagFamily N) (x : Fin N → Bool) (i : Fin N)
    (h : F.evalBit x i = none) : F.eval x = none := by
  cases he : F.eval x with
  | none => rfl
  | some y =>
      have h' := (eval_eq_some_iff F x y).mp he i
      rw [h] at h'
      exact absurd h' (by simp)

/-! ## §1 `comp` 的语义（条件式；完整版是假的，见文件头与本节末反例）

`DagModel.eval_compose` 的形状是：给定 `D₁` 整条门表的求值结果 `v₁s` 与重定向表
`hf : ∀ i, v₁s[f i]? = some (xs i)`，则 `compose D₁ f D₂` 求值 = `D₂` 在 `xs` 上的求值。
`comp` 正是 `compose (toDag F₁) (compSrc F₁) (F₂.bits j)`，照这个形状喂。 -/

/-- `comp` 里的变量重定向函数：`var i ↦ F₁` 第 `i` 位的输出门；越界给 0。
（与 `comp` 内部的匿名函数逐字一致，展开即 `rfl`。） -/
def compSrc (F : DagFamily N) : ℕ → ℕ :=
  fun i => if h : i < N then F.outIdx ⟨i, h⟩ else 0

/-- `comp` 的第 `j` 位就是 `Dag.compose`。 -/
theorem comp_bits_eq (F₂ F₁ : DagFamily N) (j : Fin N) :
    (F₂.comp F₁).bits j = Dag.compose (toDag F₁) (compSrc F₁) (F₂.bits j) := rfl

/-- **§1（降级后的正确形状，逐位）**：给定 `toDag F₁` 的门表求值 `v₁s` 和接线表 `hf`，
`comp` 的第 `j` 位在外层输入 `xs` 上求得 `b`，则整位求得 `b`。

卡点：这里的 `hV` / `hf` 就是「接线账」，也正是 `toDag` 缺后移、`F₂` 缺良构时**证不出来**
的两条前提（见文件头的 (a)(b)）。 -/
theorem eval_comp_apply (F₂ F₁ : DagFamily N)
    (x xs : ℕ → Bool) (v₁s : List Bool)
    (hV : evalList x [] (toDag F₁).gates = some v₁s)
    (hf : ∀ i, v₁s[compSrc F₁ i]? = some (xs i))
    (j : Fin N) {b : Bool} (h₂ : (F₂.bits j).eval xs = some b) :
    ((F₂.comp F₁).bits j).eval x = some b := by
  rw [comp_bits_eq]
  exact Dag.eval_compose (toDag F₁) (F₂.bits j) (compSrc F₁) x xs v₁s hV hf h₂

/-- **§1（降级后的正确形状，整层）**：若 `F₁` 的门表在 `x` 上给出接线表 `v₁s`、
`v₁s` 按 `compSrc` 读到 `y`、且 `F₂` 在 `y` 上求值为 `z`，则 `F₂.comp F₁` 在 `x` 上求值为 `z`。
这是「复合 = 函数复合」在能证明的最强形式。 -/
theorem eval_comp_of_wires (F₂ F₁ : DagFamily N)
    (x : Fin N → Bool) (v₁s : List Bool) (y z : Fin N → Bool)
    (hV : evalList (Dag.extend x) [] (toDag F₁).gates = some v₁s)
    (hf : ∀ i : ℕ, v₁s[compSrc F₁ i]? = some (Dag.extend y i))
    (h₂ : F₂.eval y = some z) :
    (F₂.comp F₁).eval x = some z := by
  refine (eval_eq_some_iff (F₂.comp F₁) x z).mpr ?_
  intro j
  rw [evalBit_def]
  have h2j : (F₂.bits j).eval (Dag.extend y) = some (z j) :=
    (eval_eq_some_iff F₂ y z).mp h₂ j
  exact eval_comp_apply F₂ F₁ (Dag.extend x) (Dag.extend y) v₁s hV hf j h2j

/-- **反例（机器核验）**：`toDag` 不后移 ⇒ 完整 `eval_comp` 假。

`F₁`：第 0 位 `const false`（1 门），第 1 位 `not (var 0)`（2 门，含内部 `.gate 0`）。
拼接后门表是 `[const false, and(var0,var0), not(.gate 0)]`，`not` 读的是第 0 个门（`false`）
而不是第 1 位的 `and(var0,var0)`，于是第 1 位输出变 `true`（应为 `!true = false`）。
`F₂` 是逐位投影（`var i.val`），所以 `F₂.eval (F₁.eval x) = F₁.eval x`，两边立刻分叉。 -/
theorem eval_comp_counterexample :
    ∃ (F₂ F₁ : DagFamily 2) (x : Fin 2 → Bool),
      F₁.eval x = some (fun _ => false) ∧
      F₂.eval (fun _ => false) = some (fun _ => false) ∧
      ((F₂.comp F₁).eval x).map (fun z : Fin 2 → Bool => z ⟨1, by omega⟩) = some true := by
  exact ⟨⟨fun i => Dag.var i.val⟩,
    ⟨fun i => if i.val = 0 then Dag.const false else Dag.not (Dag.var 0)⟩,
    (fun _ => true), by decide, by decide, by decide⟩

/-- **完整的 `eval_comp` 在 N = 2 就已经是假的**（由上一条反例推出）。 -/
theorem eval_comp_general_false :
    ¬ ∀ (F₂ F₁ : DagFamily 2) (x y : Fin 2 → Bool),
        F₁.eval x = some y → (F₂.comp F₁).eval x = F₂.eval y := by
  intro h
  obtain ⟨F₂, F₁, x, h1, h2, h3⟩ := eval_comp_counterexample
  have hh := h F₂ F₁ x (fun _ => false) h1
  rw [h2] at hh
  have hc := congrArg (Option.map (fun z : Fin 2 → Bool => z ⟨1, by omega⟩)) hh
  rw [h3] at hc
  simp at hc

/-! ## §2 恒等层：`idFam` 的每位都是 `Dag.var 0` -/

/-- `idFam N` 的每位求的是第 0 位输入（N21 的定义），所以 `eval` 给出常函数。 -/
theorem eval_idFam (hN : 0 < N) (x : Fin N → Bool) :
    (idFam N).eval x = some (fun _ : Fin N => x ⟨0, hN⟩) := by
  refine (eval_eq_some_iff (idFam N) x (fun _ => x ⟨0, hN⟩)).mpr ?_
  intro i
  rw [evalBit_def]
  show (Dag.var 0).evalFin x = some (x ⟨0, hN⟩)
  rw [Dag.evalFin, Dag.eval_var]
  congr 1
  simp [Dag.extend, hN]

/-- 只有一位时 `idFam 1` 才是真的恒等层（此时「第 0 位」就是全部输入）。 -/
theorem eval_idFam_one (x : Fin 1 → Bool) : (idFam 1).eval x = some x := by
  rw [eval_idFam (N := 1) (by omega)]
  congr 1
  funext i
  congr 1
  exact Fin.ext (by have := i.isLt; omega)

/-! ## §3 迭代：结构骨架（完整语义挂在 §1 与 `idFam` 上） -/

theorem iterate_zero (F : DagFamily N) : F.iterate 0 = idFam N := rfl

theorem iterate_succ (F : DagFamily N) (n : ℕ) :
    F.iterate (n + 1) = (F.iterate n).comp F := rfl

/-- `n+1` 层的语义 = 「`n` 层再复合一层」的语义（纯展开；真正的前进要靠 §1 条件式喂线）。 -/
theorem eval_iterate_succ (F : DagFamily N) (n : ℕ) (x : Fin N → Bool) :
    (F.iterate (n + 1)).eval x = ((F.iterate n).comp F).eval x := rfl

/-- 0 层的语义就是 `idFam` 的语义（即 §2；N ≥ 2 时不是恒等）。 -/
theorem eval_iterate_zero (F : DagFamily N) (x : Fin N → Bool) :
    (F.iterate 0).eval x = (idFam N).eval x := rfl

/-! ## §4 规模与逐位之和 -/

/-- 总规模 = 各位规模之和（定义即此）。 -/
theorem size_eq_sum_bits (F : DagFamily N) :
    F.size = ∑ j : Fin N, (F.bits j).size := rfl

/-- 总规模也等于摊平列表的规模之和（与 `toDag` 的门数一致）。 -/
theorem size_eq_toList_sum (F : DagFamily N) :
    F.size = (F.toList.map Dag.size).sum := by
  rw [toList, List.map_ofFn, List.sum_ofFn, DagFamily.size]
  rfl

end DagFamily

/-! ## §5 公理审计 -/

#print axioms PvsNP.DagLayer.DagFamily.eval_eq_some_iff
#print axioms PvsNP.DagLayer.DagFamily.eval_some_of_all_bits
#print axioms PvsNP.DagLayer.DagFamily.eval_none_of_bit_none
#print axioms PvsNP.DagLayer.DagFamily.eval_comp_apply
#print axioms PvsNP.DagLayer.DagFamily.eval_comp_of_wires
#print axioms PvsNP.DagLayer.DagFamily.eval_comp_counterexample
#print axioms PvsNP.DagLayer.DagFamily.eval_comp_general_false
#print axioms PvsNP.DagLayer.DagFamily.eval_idFam
#print axioms PvsNP.DagLayer.DagFamily.eval_idFam_one
#print axioms PvsNP.DagLayer.DagFamily.eval_iterate_succ
#print axioms PvsNP.DagLayer.DagFamily.size_eq_sum_bits
#print axioms PvsNP.DagLayer.DagFamily.size_eq_toList_sum

end PvsNP.DagLayer
