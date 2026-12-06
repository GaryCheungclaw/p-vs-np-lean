/-
  PvsNP/ACC0BinaryXor.lean — 计划 S2：门集扩到「二元 XOR」后层次数界仍成立

  ## 价值诚实条款（先读这段）

  **本文件不产生任何新的下界。** 它证明：把门集从 `ModTrivial`（AND / OR / NOT
  + 平凡 `MOD₁`）扩张到「再加一个二元 XOR 门」之后，E15 的次数上界 `2 ^ depth`
  仍然成立。XOR 的多线性多项式次数是 2（与 AND 同阶），文献里平凡；本卡唯一
  的价值是**机检背书**——整条 `polyVals` 归纳在新门集上重跑了一遍，零 sorry、
  零新 axiom。它是「门集扩张的回归测试」，不是定理。

  ## 三条口径（引用按这个，别扩写）

  1. **不是「PARITY ∉ ACC⁰[2]」**。无界扇入的 ACC⁰[2] 里一个 `MOD₂` 门（扇入 n）
     就够算 PARITY。这里的 `n ≤ 2 ^ depth` 来自**扇入 ≤ 2**：深度 d 的二元门
     电路最多读 `2 ^ d` 个输入；`2 ^ d < n` 时不是「次数法打败 MOD₂」，是「读不到」。
  2. **XOR 语义是本文件自己给的**（`Gate.evalX`）。`Gate` 是共享类型：
     `ACC0ModBinary` 把 `Gate.mod 2 [a,b]` 读成**偶校验**；这里把同一构造子在
     `evalX` 下读成**奇校验（XOR）**，多项式取 `x + y - 2xy`（`bit_xor` 的形状）。
     两份语义都有机检文件，别混用（§7 有具体点上的 `≠`）。
  3. **`(2 : F) ≠ 0` 只在装配（下界侧）需要**。次数上界在任意域成立；XOR 门对
     次数是**相加**不是相乘（`totalDegree_xor_pair_add`：`D₁ + D₂`）——这正是
     XOR 与 AND 的区别，也是标题里「相加」二字的含义。

  零 sorry / 零 admit / 零新 axiom。编译：`lake env lean PvsNP/ACC0BinaryXor.lean`
-/

import PvsNP.ACC0ModBinary
import PvsNP.ACC0NoParity

set_option autoImplicit false

namespace PvsNP

open PvsNP.ACC0Syntax PvsNP.ACC0Algebraize PvsNP.ACC0NoParity

variable {F : Type*} [Field F]

/-! ## §1 门集：`ModTrivial` + 二元 XOR 的语法形状 -/
namespace ACC0Syntax
/-- 扩张门集：`mod 2 args` 只收 `args.length = 2`（变长 MOD₂ 次数 = arity，会破坏
`2 * D` 界）；其余 MOD 门仍要求 `k = 1`（`MOD₁` 恒真，可精确代数化）。
与 `ACC0ModBinary.Gate.ModBinary` 同形——差别只在语义与多项式。 -/
def Gate.BinXorSet : Gate → Prop
  | .mod 2 args => args.length = 2
  | .mod k _ => k = 1
  | _ => True
/-- 电路里所有门都在扩张片段内。 -/
def Circuit.BinXorSet (C : Circuit) : Prop := ∀ nd ∈ C.nodes, nd.gate.BinXorSet
/-- `BinXorSet` 在 MOD 门上的完整判别式。 -/
theorem Gate.binXorSet_mod_iff (k : Nat) (args : List Nat) :
    (Gate.mod k args).BinXorSet ↔ (k = 2 ∧ args.length = 2) ∨ k = 1 := by
  rcases k with _ | _ | _ | k <;> simp [Gate.BinXorSet]
end ACC0Syntax

/-! ## §2 XOR 语义：`Gate.evalX` / `Circuit.evalX` -/
namespace ACC0Syntax
/-- **XOR 语义**：`mod 2 [a, b]` 读成 `vals a ≠ vals b`（奇校验）；其余门委托
`Gate.eval`（AND / OR / NOT / inp / const / `MOD₁`）。 -/
def Gate.evalX (x vals : List Bool) : Gate → Bool
  | .mod 2 [a, b] => vals.getD a false != vals.getD b false
  | g => g.eval x vals
/-- 二元分支的定义方程（`rfl` 级）。 -/
@[simp] theorem Gate.evalX_mod_two_pair (x vals : List Bool) (a b : Nat) :
    Gate.evalX x vals (Gate.mod 2 [a, b]) = (vals.getD a false != vals.getD b false) := rfl
/-- `k ≠ 2` 时 `evalX` 退到 `Gate.eval`（定义里的兜底分支）。 -/
theorem Gate.evalX_mod_of_ne_two {k : Nat} (hk : k ≠ 2) (x vals : List Bool)
    (args : List Nat) : Gate.evalX x vals (Gate.mod k args) = (Gate.mod k args).eval x vals := by
  rcases k with _ | _ | _ | k
  exacts [rfl, rfl, absurd rfl hk, rfl]
namespace Circuit
def stepX (x vals : List Bool) (nd : Node) : List Bool := vals ++ [nd.gate.evalX x vals]
def valsX (C : Circuit) (x : List Bool) : List Bool := C.nodes.foldl (stepX x) []
def evalX (C : Circuit) (x : List Bool) : Bool := (C.valsX x).getD ((C.valsX x).length - 1) false
end Circuit
theorem foldl_stepX_length (x : List Bool) (ns : List Node) (acc : List Bool) :
    (ns.foldl (Circuit.stepX x) acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => simp
  | cons nd rest ih =>
      rw [List.foldl_cons, ih, Circuit.stepX, List.length_append, List.length_singleton]
      simp only [List.length_cons]; omega
theorem valsX_length (C : Circuit) (x : List Bool) : (C.valsX x).length = C.size := by
  show (C.nodes.foldl (Circuit.stepX x) []).length = C.nodes.length
  rw [foldl_stepX_length]; simp
end ACC0Syntax

/-! ## §3 门多项式 `polyOfGateX`：门级语义与门级次数 -/
/-- **XOR 门多项式**：`mod 2 [a, b]` 取 `p + q - 2pq`（`bit_xor` 的形状，奇校验）；
其余门委托 `polyOfGate`（`ModTrivial` 路径，`MOD₁ ↦ 常数 1`）。 -/
noncomputable def polyOfGateX (n : Nat) (P : List (MvPolynomial (Fin n) F)) :
    Gate → MvPolynomial (Fin n) F
  | .mod 2 [a, b] => P.getD a 0 + P.getD b 0 - 2 * (P.getD a 0 * P.getD b 0)
  | g => polyOfGate F n P g
theorem polyOfGateX_mod_of_ne_two {k : Nat} (hk : k ≠ 2) (n : Nat)
    (P : List (MvPolynomial (Fin n) F)) (args : List Nat) :
    polyOfGateX n P (Gate.mod k args) = polyOfGate F n P (Gate.mod k args) := by
  rcases k with _ | _ | _ | k
  exacts [rfl, rfl, absurd rfl hk, rfl]
/-- **门级语义**：`BinXorSet` 门上，多项式求值 = `bit` 嵌入的 `evalX` 真值。 -/
theorem EvalPolyOfGateX (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (x vals : List Bool) (v : Fin n → F) (g : Gate) (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false))
    (hg : g.BinXorSet) : MvPolynomial.eval v (polyOfGateX n P g) = bit (g.evalX x vals) := by
  cases g with
  | inp i => simpa [polyOfGateX, Gate.evalX] using eval_polyOfGate (F := F) n P x vals v (Gate.inp i) hx hv hP trivial
  | const b => simpa [polyOfGateX, Gate.evalX] using eval_polyOfGate (F := F) n P x vals v (Gate.const b) hx hv hP trivial
  | and a b => simpa [polyOfGateX, Gate.evalX] using eval_polyOfGate (F := F) n P x vals v (Gate.and a b) hx hv hP trivial
  | or a b => simpa [polyOfGateX, Gate.evalX] using eval_polyOfGate (F := F) n P x vals v (Gate.or a b) hx hv hP trivial
  | not a => simpa [polyOfGateX, Gate.evalX] using eval_polyOfGate (F := F) n P x vals v (Gate.not a) hx hv hP trivial
  | mod k args =>
      by_cases hk2 : k = 2
      · subst hk2
        obtain ⟨a, b, rfl⟩ := eq_pair_of_length_two (hg : args.length = 2)
        rw [polyOfGateX, Gate.evalX_mod_two_pair]
        simp only [MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_mul,
          MvPolynomial.eval_ofNat, hP a, hP b]
        exact (bit_xor (F := F) (vals.getD a false) (vals.getD b false)).symm
      · have hk1 : k = 1 := by
          rcases (Gate.binXorSet_mod_iff k args).mp hg with ⟨h, -⟩ | h
          · exact absurd h hk2
          · exact h
        rw [Gate.evalX_mod_of_ne_two hk2, polyOfGateX_mod_of_ne_two hk2]
        exact eval_polyOfGate (F := F) n P x vals v (Gate.mod k args) hx hv hP
          (show (Gate.mod k args).ModTrivial from hk1)
/-- **XOR 的次数是相加不是相乘**：`deg(p ⊕ q) ≤ D₁ + D₂`（`p + q` 取 max、`2pq`
取和，两段都 ≤ `D₁ + D₂`）。 -/
theorem totalDegree_xor_pair_add {n : Nat} (p q : MvPolynomial (Fin n) F)
    (D₁ D₂ : Nat) (hp : p.totalDegree ≤ D₁) (hq : q.totalDegree ≤ D₂) :
    (p + q - 2 * (p * q)).totalDegree ≤ D₁ + D₂ := by
  have hpq : (p * q).totalDegree ≤ D₁ + D₂ :=
    Nat.le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hp hq)
  have h2 : (2 * (p * q)).totalDegree ≤ D₁ + D₂ := Nat.le_trans (totalDegree_two_mul_le (p * q)) hpq
  have hsum : (p + q).totalDegree ≤ D₁ + D₂ := Nat.le_trans (MvPolynomial.totalDegree_add _ _)
    (Nat.max_le.mpr ⟨Nat.le_trans hp (Nat.le_add_right _ _), Nat.le_trans hq (Nat.le_add_left _ _)⟩)
  exact Nat.le_trans (MvPolynomial.totalDegree_sub _ _) (Nat.max_le.mpr ⟨hsum, h2⟩)
/-- **门级次数**：被引用多项式次数 ≤ D（`1 ≤ D`）时，`BinXorSet` 门的次数 ≤ 2D。
应用时取 D = 2^(ℓ-1)（见 `degree_stepX`）。 -/
theorem GateDegreeX (n D : Nat) (P : List (MvPolynomial (Fin n) F)) (g : Gate)
    (hD : 1 ≤ D) (hg : g.BinXorSet)
    (hP : ∀ i ∈ g.refs, (P.getD i 0).totalDegree ≤ D) :
    (polyOfGateX n P g).totalDegree ≤ 2 * D := by
  cases g with
  | inp i => simpa [polyOfGateX] using totalDegree_polyOfGate_le (F := F) n P (Gate.inp i) trivial D hD hP
  | const b => simpa [polyOfGateX] using totalDegree_polyOfGate_le (F := F) n P (Gate.const b) trivial D hD hP
  | and a b => simpa [polyOfGateX] using totalDegree_polyOfGate_le (F := F) n P (Gate.and a b) trivial D hD hP
  | or a b => simpa [polyOfGateX] using totalDegree_polyOfGate_le (F := F) n P (Gate.or a b) trivial D hD hP
  | not a => simpa [polyOfGateX] using totalDegree_polyOfGate_le (F := F) n P (Gate.not a) trivial D hD hP
  | mod k args =>
      by_cases hk2 : k = 2
      · subst hk2
        obtain ⟨a, b, rfl⟩ := eq_pair_of_length_two (hg : args.length = 2)
        rw [polyOfGateX]
        refine Nat.le_trans (totalDegree_xor_pair_add (P.getD a 0) (P.getD b 0) D D
          (hP a (by simp [Gate.refs])) (hP b (by simp [Gate.refs]))) ?_
        omega
      · have hk1 : k = 1 := by
          rcases (Gate.binXorSet_mod_iff k args).mp hg with ⟨h, -⟩ | h
          · exact absurd h hk2
          · exact h
        rw [polyOfGateX_mod_of_ne_two hk2]
        exact totalDegree_polyOfGate_le (F := F) n P (Gate.mod k args)
          (show (Gate.mod k args).ModTrivial from hk1) D hD hP

/-! ## §4 值表与立方体语义桥 -/
/-- 多项式值表（`polyOfGateX` 版）、输出、前 k 前缀。 -/
noncomputable def polyStepX (F : Type*) [Field F] (n : Nat)
    (acc : List (MvPolynomial (Fin n) F)) (nd : Node) : List (MvPolynomial (Fin n) F) :=
  acc ++ [polyOfGateX n acc nd.gate]
noncomputable def polyValsX (F : Type*) [Field F] (n : Nat) (C : Circuit) :
    List (MvPolynomial (Fin n) F) := C.nodes.foldl (polyStepX F n) []
noncomputable def polyEvalX (F : Type*) [Field F] (n : Nat) (C : Circuit) :
    MvPolynomial (Fin n) F := (polyValsX F n C).getD ((polyValsX F n C).length - 1) 0
noncomputable def polyUptoX (F : Type*) [Field F] (n : Nat) (C : Circuit) (k : Nat) :
    List (MvPolynomial (Fin n) F) := (C.nodes.take k).foldl (polyStepX F n) []
theorem foldl_polyStepX_length (n : Nat) (ns : List Node)
    (acc : List (MvPolynomial (Fin n) F)) :
    (ns.foldl (polyStepX F n) acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => simp
  | cons nd rest ih =>
      rw [List.foldl_cons, ih, polyStepX, List.length_append, List.length_singleton]
      simp only [List.length_cons]; omega
theorem polyValsX_length (n : Nat) (C : Circuit) : (polyValsX F n C).length = C.size := by
  rw [polyValsX, foldl_polyStepX_length]; simp [Circuit.size]
theorem polyUptoX_length (n : Nat) (C : Circuit) (k : Nat) : (polyUptoX F n C k).length = min k C.nodes.length := by
  rw [polyUptoX, foldl_polyStepX_length, List.length_take]; simp
theorem polyUptoX_full (n : Nat) (C : Circuit) : polyUptoX F n C C.nodes.length = polyValsX F n C := by
  rw [polyUptoX, polyValsX, List.take_of_length_le (le_refl _)]
theorem polyUptoX_succ (n : Nat) (C : Circuit) {k : Nat} (hk : k < C.nodes.length) :
    polyUptoX F n C (k + 1) = polyUptoX F n C k ++ [polyOfGateX n (polyUptoX F n C k) (C.nodes.get ⟨k, hk⟩).gate] := by
  have htake : C.nodes.take (k + 1) = C.nodes.take k ++ [C.nodes.get ⟨k, hk⟩] := by
    have h := List.take_concat_get hk; simpa [List.concat_eq_append] using h.symm
  rw [polyUptoX, polyUptoX, htake, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]; rfl
/-- 折出值表：多项式值表逐点求值 = 布尔值表的 `bit` 嵌入（`BinXorSet` 前提）。 -/
theorem foldl_polyStepX_map (n : Nat) (ns : List Node) (xs : List Bool) (v : Fin n → F)
    (hx : xs.length = n) (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (xs.getD i false))
    (hmod : ∀ nd ∈ ns, nd.gate.BinXorSet) :
    ∀ (acc : List (MvPolynomial (Fin n) F)) (vals : List Bool),
      acc.map (MvPolynomial.eval v) = vals.map bit →
      (ns.foldl (polyStepX F n) acc).map (MvPolynomial.eval v)
        = (ns.foldl (Circuit.stepX xs) vals).map bit := by
  induction ns with
  | nil => intro acc vals h; simpa using h
  | cons nd rest ih =>
      intro acc vals hacc
      have hnd : nd.gate.BinXorSet := hmod nd (by simp)
      have hrest : ∀ m ∈ rest, m.gate.BinXorSet := fun m hm => hmod m (by simp [hm])
      have hP : ∀ j, MvPolynomial.eval v (acc.getD j 0) = bit (vals.getD j false) := by
        intro j
        have h1 : (acc.map (MvPolynomial.eval v)).getD j (0 : F) = MvPolynomial.eval v (acc.getD j 0) := by
          rw [getD_map_g' (f := MvPolynomial.eval v) (l := acc)
            (d := (0 : MvPolynomial (Fin n) F)) (d' := (0 : F)) (map_zero _)]
        have h2 : (vals.map (bit (F := F))).getD j (0 : F) = bit (vals.getD j false) := by
          rw [getD_map_g' (f := bit (F := F)) (l := vals) (d := false) (d' := (0 : F)) rfl]
        rw [← h1, ← h2, hacc]
      have hstep : (polyStepX F n acc nd).map (MvPolynomial.eval v)
          = (Circuit.stepX xs vals nd).map bit := by
        have hdef : polyStepX F n acc nd = acc ++ [polyOfGateX n acc nd.gate] := rfl
        have hcs : Circuit.stepX xs vals nd = vals ++ [nd.gate.evalX xs vals] := rfl
        rw [hdef, hcs, List.map_append, List.map_singleton, List.map_append,
          List.map_singleton, EvalPolyOfGateX n acc xs vals v nd.gate hx hv hP hnd, hacc]
      simp only [List.foldl_cons]
      exact ih hrest (polyStepX F n acc nd) (Circuit.stepX xs vals nd) hstep
/-- **输出级语义桥**：立方体上 `polyEvalX` 的求值 = `bit (C.evalX (ofFn x))`。 -/
theorem eval_polyEvalX_on_cube (n : Nat) (C : Circuit) (hmod : C.BinXorSet)
    (x : Fin n → Bool) :
    MvPolynomial.eval (fun i => bit (F := F) (x i)) (polyEvalX F n C)
      = bit (F := F) (C.evalX (List.ofFn x)) := by
  have hmap : (polyValsX F n C).map (MvPolynomial.eval (fun i => bit (x i)))
      = (C.valsX (List.ofFn x)).map (bit (F := F)) := by
    have h := foldl_polyStepX_map n C.nodes (List.ofFn x) (fun i => bit (x i))
      List.length_ofFn
      (fun i h => by rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos h]; rfl) hmod
      ([] : List (MvPolynomial (Fin n) F)) ([] : List Bool) (by simp)
    simpa [polyValsX, Circuit.valsX] using h
  have hlen : (polyValsX F n C).length = (C.valsX (List.ofFn x)).length := by
    rw [polyValsX_length, Circuit.size, valsX_length, Circuit.size]
  have hlast : ((polyValsX F n C).map (MvPolynomial.eval (fun i => bit (x i)))).getD
      ((C.valsX (List.ofFn x)).length - 1) 0
      = MvPolynomial.eval (fun i => bit (x i))
          ((polyValsX F n C).getD ((C.valsX (List.ofFn x)).length - 1) 0) := by
    rw [getD_map_g' (f := MvPolynomial.eval (fun i => bit (F := F) (x i)))
      (l := polyValsX F n C) (d := (0 : MvPolynomial (Fin n) F)) (d' := (0 : F)) (map_zero _)]
  have hg1 := getD_map_g' (f := bit (F := F)) (l := C.valsX (List.ofFn x))
    (d := false) (d' := (0 : F)) (bit_false : bit (F := F) false = (0 : F))
  calc MvPolynomial.eval (fun i => bit (F := F) (x i)) (polyEvalX F n C)
      = MvPolynomial.eval (fun i => bit (x i))
          ((polyValsX F n C).getD ((C.valsX (List.ofFn x)).length - 1) 0) := by simp [polyEvalX, hlen]
    _ = ((polyValsX F n C).map (MvPolynomial.eval (fun i => bit (x i)))).getD
          ((C.valsX (List.ofFn x)).length - 1) 0 := hlast.symm
    _ = ((C.valsX (List.ofFn x)).map (bit (F := F))).getD
          ((C.valsX (List.ofFn x)).length - 1) 0 := by rw [hmap]
    _ = bit ((C.valsX (List.ofFn x)).getD ((C.valsX (List.ofFn x)).length - 1) false) := hg1 _
    _ = bit (C.evalX (List.ofFn x)) := by rw [Circuit.evalX]

/-! ## §5 归纳：深度 d ⇒ 次数 ≤ 2^d -/
/-- **单步**：第 k 个节点的多项式次数 ≤ 2^(它的 level)。 -/
theorem degree_stepX (n : Nat) (C : Circuit) (hWF : C.WellFormed) (hmod : C.BinXorSet)
    (k : Nat) (hk : k < C.nodes.length)
    (hprev : ∀ j, j < (polyUptoX F n C k).length →
        ((polyUptoX F n C k).getD j 0).totalDegree
          ≤ 2 ^ ((C.nodes.getD j defaultNode).level)) :
    (polyOfGateX n (polyUptoX F n C k) (C.nodes[k]'hk).gate).totalDegree
      ≤ 2 ^ (C.nodes[k]'hk).level := by
  generalize hnode : C.nodes[k]'hk = nd
  obtain ⟨g, ℓ⟩ := nd
  have hnd : C.nodes[k]? = some (⟨g, ℓ⟩ : Node) := by rw [← hnode]; simpa using (List.getElem?_eq_getElem hk)
  have hmem : (⟨g, ℓ⟩ : Node) ∈ C.nodes := by rw [← hnode]; exact List.getElem_mem hk
  have hWFk : ∀ i ∈ g.refs, i < k ∧ ∃ m, C.nodes[i]? = some m ∧ m.level < ℓ :=
    fun i hi => hWF.2.2 k ⟨g, ℓ⟩ hnd i hi
  have hg : g.BinXorSet := hmod ⟨g, ℓ⟩ hmem
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓpos
  · -- level 0：无引用；`mod` 只能是 `k = 1`（`mod 2 [a,b]` 有两支引用，矛盾）
    subst hℓ
    have hno : ∀ i ∈ g.refs, False := by intro i hi; obtain ⟨-, m, -, hm⟩ := hWFk i hi; omega
    have hrefs : g.refs = [] := List.eq_nil_iff_forall_not_mem.mpr hno
    cases g with
    | inp i => by_cases hi : i < n <;> simp [polyOfGateX, polyOfGate, hi]
    | const b => simp [polyOfGateX, polyOfGate]
    | and a b | or a b | not a => simp [Gate.refs] at hrefs
    | mod k' args =>
        have hargs : args = [] := by simpa [Gate.refs] using hrefs
        have hk1 : k' = 1 := by
          rcases (Gate.binXorSet_mod_iff k' args).mp hg with ⟨-, h2⟩ | h
          · rw [hargs] at h2; simp at h2
          · exact h
        subst hk1
        rw [polyOfGateX_mod_of_ne_two (n := n) (P := polyUptoX F n C k) (args := args)
          (by norm_num : (1 : Nat) ≠ 2)]
        have hpoly : polyOfGate F n (polyUptoX F n C k) (Gate.mod 1 args) = 1 := by simp [polyOfGate]
        simp only [hpoly, MvPolynomial.totalDegree_one]; norm_num
  · -- level ≥ 1：引用次数 ≤ 2^(ℓ-1)；XOR 门把它加成 2^(ℓ-1) + 2^(ℓ-1) = 2^ℓ
    have hD : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_pow _ _ (by norm_num)
    have href : ∀ i ∈ g.refs, ((polyUptoX F n C k).getD i 0).totalDegree ≤ 2 ^ (ℓ - 1) := by
      intro i hi
      obtain ⟨hik, m, hm, hml⟩ := hWFk i hi
      have hlt : i < (polyUptoX F n C k).length := by rw [polyUptoX_length]; omega
      have hdeg := hprev i hlt
      have hgd : C.nodes.getD i defaultNode = m := by rw [List.getD_eq_getElem?_getD, hm]; rfl
      rw [hgd] at hdeg; exact Nat.le_trans hdeg (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmain := GateDegreeX n (2 ^ (ℓ - 1)) (polyUptoX F n C k) g hD hg href
    calc (polyOfGateX n (polyUptoX F n C k) g).totalDegree ≤ 2 * 2 ^ (ℓ - 1) := hmain
      _ = 2 ^ ℓ := by conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
/-- **前缀不变量**：每个节点的多项式次数 ≤ 2^(该节点 level)。 -/
theorem polyUptoX_degree_le (n : Nat) (C : Circuit) (hWF : C.WellFormed) (hmod : C.BinXorSet) :
    ∀ (k : Nat), k ≤ C.nodes.length → ∀ j, j < (polyUptoX F n C k).length →
      ((polyUptoX F n C k).getD j 0).totalDegree ≤ 2 ^ ((C.nodes.getD j defaultNode).level) := by
  intro k
  induction k with
  | zero => intro _ j hj; simp [polyUptoX] at hj
  | succ m ih =>
      intro hk idx hidx
      have hklt : m < C.nodes.length := by omega
      rw [polyUptoX_succ (F := F) n C hklt] at hidx ⊢
      by_cases hjold : idx < (polyUptoX F n C m).length
      · rw [getD_append_left_g _ _ _ hjold]; exact ih (by omega) idx hjold
      · have hidxeq : idx = (polyUptoX F n C m).length := by
          simp only [List.length_append, List.length_singleton] at hidx; omega
        have hidxm : idx = m := by rw [polyUptoX_length] at hidxeq; omega
        rw [hidxm, getD_concat_of_eq (polyUptoX F n C m) _ 0 (by rw [polyUptoX_length]; omega)]
        have hgd : C.nodes.getD m defaultNode = C.nodes[m]'hklt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]; rfl
        rw [hgd]; exact degree_stepX n C hWF hmod m hklt (fun i hi => ih (by omega) i hi)
/-- **交付 2：低次性**。`BinXorSet` 电路：`totalDegree (polyEvalX) ≤ 2 ^ C.depth`，
与 n 无关；XOR 门按 `2 * 2^(ℓ-1) = 2^ℓ` 走，不越界。 -/
theorem degree_le_of_depth_binXor (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.BinXorSet) :
    (polyEvalX F n C).totalDegree ≤ 2 ^ C.depth := by
  rcases Nat.eq_zero_or_pos C.nodes.length with h0 | hpos
  · simp [polyEvalX, polyValsX, List.eq_nil_of_length_eq_zero h0]
  · have hk : C.nodes.length - 1 < C.nodes.length := by omega
    have hmain := polyUptoX_degree_le (F := F) n C hWF hmod C.nodes.length (le_refl _)
      (C.nodes.length - 1) (by rw [polyUptoX_length]; omega)
    rw [polyUptoX_full] at hmain
    have hlevel : (C.nodes.getD (C.nodes.length - 1) defaultNode).level < C.depth := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact hWF.2.1 _ (List.getElem_mem hk)
    have hpow : 2 ^ (C.nodes.getD (C.nodes.length - 1) defaultNode).level ≤ 2 ^ C.depth :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hlevel)
    calc (polyEvalX F n C).totalDegree
        = ((polyValsX F n C).getD (C.nodes.length - 1) 0).totalDegree := by
          simp [polyEvalX, polyValsX_length, Circuit.size]
      _ ≤ 2 ^ C.depth := Nat.le_trans hmain hpow

/-! ## §6 装配：二元 XOR 片段算不出 PARITY -/
/-- **主定理（电路层）**：`(2 : F) ≠ 0`、`C` 良形、全部门在 `BinXorSet` 内、且
`C` 在 `{0,1}^n` 上（XOR 语义）算出 PARITY ⇒ **`n ≤ 2 ^ C.depth`**。两条界夹
同一个 `polyEvalX`。 -/
theorem binXor_parity_needs_depth (h2 : (2 : F) ≠ 0) (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.BinXorSet)
    (hcomp : ∀ x : Fin n → Bool, C.evalX (List.ofFn x) = parityBool n x) :
    n ≤ 2 ^ C.depth := by
  have hlower : n ≤ (polyEvalX F n C).totalDegree := by
    refine ModTwoDegree.modTwo_degree_lower_bound (F := F) h2 n (polyEvalX F n C) ?_
    intro x
    rw [eval_polyEvalX_on_cube n C hmod x, hcomp x]; exact bit_parityBool (F := F) n x
  exact Nat.le_trans hlower (degree_le_of_depth_binXor n C hWF hmod)
/-- **推论（存在性否定）**：`1 ≤ n` 且 `2 ^ d < n` 时，不存在深度 ≤ d 的
`BinXorSet` 良形电路（XOR 语义）在 `{0,1}^n` 上算 PARITY。 -/
theorem acc0_binXor_no_parity_of_depth (h2 : (2 : F) ≠ 0) (n d : Nat) (_hn : 1 ≤ n)
    (hnd : 2 ^ d < n) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.BinXorSet ∧ C.depth ≤ d ∧
      ∀ x : Fin n → Bool, C.evalX (List.ofFn x) = parityBool n x := by
  rintro ⟨C, hWF, hmod, hd, hcomp⟩
  have hmain : n ≤ 2 ^ C.depth := binXor_parity_needs_depth h2 n C hWF hmod hcomp
  have hpow : 2 ^ C.depth ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  omega
/-- **完全封闭的实例**：`n = 1025, d = 10, F = ℚ`，无任何假设。 -/
theorem binXor_no_parity_at_1025 :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.BinXorSet ∧ C.depth ≤ 10 ∧
      ∀ x : Fin 1025 → Bool, C.evalX (List.ofFn x) = parityBool 1025 x := by
  refine acc0_binXor_no_parity_of_depth (F := ℚ) (by norm_num) 1025 10 (by omega) ?_
  rw [show (2 : Nat) ^ 10 = 1024 by norm_num]; omega

/-! ## §7 数值护栏与边界 -/
/-- 收二元 `mod 2`（XOR 门）、收 `mod 1 []`、拒三元。 -/
example : Gate.BinXorSet (Gate.mod 2 [0, 1]) ∧ Gate.BinXorSet (Gate.mod 1 []) ∧
    ¬ Gate.BinXorSet (Gate.mod 2 [0, 1, 2]) := by
  exact ⟨rfl, rfl, by simp [Gate.BinXorSet]⟩
/-- 真电路 `[x₀, XOR(x₀,x₀)]`：`Circuit.BinXorSet` 非空（门集可居住），
读数 `(1,1) ↦ 0`（`xorCircuit` 本身未证 `WellFormed`，故不声称满足主定理）。 -/
def xorCircuit : Circuit := ⟨[⟨Gate.inp 0, 0⟩, ⟨Gate.mod 2 [0, 0], 1⟩], 2, 2⟩
example : xorCircuit.BinXorSet := by simp [Circuit.BinXorSet, xorCircuit, Gate.BinXorSet]
example : xorCircuit.evalX [true, true] = false := by decide
/-- **语义之差（同一门、同一组值 `(true,true)`）**：XOR 给 `false`（2 个真值 ⇒
奇校验假），原语义（偶校验）给 `true`——`MOD₂` 两种口径不能混用。 -/
example : Gate.evalX [] [true, true] (Gate.mod 2 [0, 1])
    ≠ (Gate.mod 2 [0, 1]).eval [] [true, true] := by decide
/- **范围（注释，非定理）**：扇入一放开，一个 `MOD₂` 门（扇入 n）就能算偶校验，再加
   一个 NOT 就是 PARITY——所以 `n ≤ 2^depth` 的全部内容来自「二元扇入下读不到 `2^d`
   以外的输入」，与「次数法打败 MOD₂」无关。无界扇入的真正下界（Razborov–Smolensky
   等）不在本仓库的机检范围内。 -/

/-! ## §8 公理足迹自检 -/
#print axioms EvalPolyOfGateX
#print axioms degree_le_of_depth_binXor
#print axioms acc0_binXor_no_parity_of_depth
#print axioms binXor_no_parity_at_1025
end PvsNP