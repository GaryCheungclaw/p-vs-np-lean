/-
  PvsNP/ACC0ModThreeSmallCircuit.lean  —  E39

  E34 的电路下界只覆盖 `C.ModTrivial`（即所有 MOD 门的模数都是 1 —— 没有真
  MOD 门）。E37 把门级语义一致扩到「k = 3 且元数 ≤ 2」，因为在元数 ≤ 2 上
  MOD_3 恰好就是 NOR，多项式与 k = 0 完全同一份 `norPoly`。

  本文件把这个门级扩展**搬进电路层**：把 E34 的整条证明骨架（值表 → 语义一致
  → 次数账本 → 夹逼）原样复制，只把门多项式换成 E37 的 `polyOfGate3`，
  把 `ModTrivial` 换成 `SmallExactOK = (k = 1) ∨ (k = 3 ∧ arity ≤ 2)`。

  ## 为什么这是「合法偷懒」

  * E37 `eval_polyOfGate3` 的前提与 E15 `eval_polyOfGate` 同形，只是把
    `ModTrivial` 放宽成 `ModThreeSmallExact`；
  * E37 已证 k = 3、arity ≤ 2 时门多项式就是 `norPoly`，次数增长仍是
    `len(args) * D ≤ 2D`；
  * 于是 E34 的每一行证明都能逐字搬运，不需要重新发明数学。

  ## 范围（诚实声明）

  * `SmallExactOK` **只**允许 k = 1 与 k = 3 ∧ arity ≤ 2；
    k = 0 与 arity ≥ 3 的 MOD_3 **不在**片段内（`modThree_arity3_not_small`）；
  * `n % 6 ≠ 3` 的方法边界原样继承（E31/E32）。

  ## 定理清单

  * `Circuit.SmallGateOK` / `Gate.SmallExactOK`：片段谓词；
  * `polyEvalSmall`：片段上的多项式求值；
  * `eval_polyEvalSmall_on_cube`：`{0,1}^n` 上与电路求值一致；
  * `degree_le_of_depth_small`：`totalDegree ≤ 2 ^ depth`；
  * `acc0_no_modthree_small_gates`：主定理 `n ≤ 2 ^ C.depth`；
  * `modThree_arity3_not_small`：arity ≥ 3 的 MOD_3 不在片段内。
-/

import PvsNP.ACC0ModThreeCircuit
import PvsNP.ACC0ModThreeSmall

set_option autoImplicit false

namespace PvsNP

namespace ACC0Syntax

/-- 「这个门在可精确代数化的小元数片段内」：k = 1（恒真，即 E15 的
    `ModTrivial`），或 k = 3 且元数 ≤ 2（此时 MOD_3 恰好是 NOR）。
    注意 **k = 0 不在内**：`polyOfGate3` 虽给 `norPoly`，但其元数无界，
    次数账本 `2 * D` 会失效。 -/
def Gate.SmallExactOK : Gate → Prop
  | .mod k args => k = 1 ∨ (k = 3 ∧ args.length ≤ 2)
  | _ => True

/-- 电路里所有门都在 `SmallExactOK` 片段内。 -/
def Circuit.SmallGateOK (C : Circuit) : Prop :=
  ∀ nd ∈ C.nodes, nd.gate.SmallExactOK

/-- 片段包含 E15 的 `ModTrivial` 片段（k = 1 是其中一支）。 -/
theorem Gate.smallExactOK_of_modTrivial {g : Gate} (h : g.ModTrivial) :
    g.SmallExactOK := by
  cases g with
  | inp i => trivial
  | const b => trivial
  | and a b => trivial
  | or a b => trivial
  | not a => trivial
  | mod k args => exact Or.inl h

/-- 片段落在 E37 的 `ModThreeSmallExact` 内（供门级语义定理使用）。 -/
theorem Gate.modThreeSmallExact_of_smallExactOK {g : Gate} (h : g.SmallExactOK) :
    g.ModThreeSmallExact := by
  cases g with
  | inp i => trivial
  | const b => trivial
  | and a b => trivial
  | or a b => trivial
  | not a => trivial
  | mod k args =>
      rcases h with h1 | ⟨h3, hlen⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h3, hlen⟩)

end ACC0Syntax

namespace ACC0ModThreeSmallCircuit

open ACC0Syntax
open ACC0Algebraize
open ACC0ModThree
open ACC0ModThreeSmall
open ACC0ModExact

variable {F : Type*} [Field F]

/-! ## §1 片段上的多项式值表与输出 -/

/-- 片段上的单步：把 `polyOfGate3` 追加到值表末尾。 -/
noncomputable def polyStepSmall (n : Nat)
    (acc : List (MvPolynomial (Fin n) F)) (nd : Node) :
    List (MvPolynomial (Fin n) F) :=
  acc ++ [polyOfGate3 (F := F) n acc nd.gate]

/-- 片段上的多项式值表（与 `Circuit.vals` 同构）。 -/
noncomputable def polyValsSmall (n : Nat) (C : Circuit) :
    List (MvPolynomial (Fin n) F) :=
  C.nodes.foldl (polyStepSmall (F := F) n) []

/-- 片段上的电路输出多项式。 -/
noncomputable def polyEvalSmall (n : Nat) (C : Circuit) : MvPolynomial (Fin n) F :=
  (polyValsSmall (F := F) n C).getD
    ((polyValsSmall (F := F) n C).length - 1) 0

/-! ## §2 语义一致：沿值表折 -/

/-- 门级语义一致（直接引用 E37，只把前提从 `ModThreeSmallExact` 收窄）。 -/
theorem eval_polyOfGateSmall (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (x vals : List Bool) (v : Fin n → F) (g : Gate)
    (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false))
    (hg : g.SmallExactOK) :
    MvPolynomial.eval v (polyOfGate3 (F := F) n P g) = bit (g.eval x vals) :=
  eval_polyOfGate3 (F := F) n P x vals v g hx hv hP
    (Gate.modThreeSmallExact_of_smallExactOK hg)

/-- 折叠的语义一致（E15 `foldl_polyStep_map` 的片段版，逐字搬运）。 -/
theorem foldl_polyStepSmall_map (n : Nat) (ns : List Node) (x : List Bool)
    (v : Fin n → F)
    (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hmod : ∀ nd ∈ ns, nd.gate.SmallExactOK) :
    ∀ (acc : List (MvPolynomial (Fin n) F)) (vals : List Bool),
      acc.map (MvPolynomial.eval v) = vals.map bit →
      (ns.foldl (polyStepSmall (F := F) n) acc).map (MvPolynomial.eval v)
        = (ns.foldl (Circuit.step x) vals).map bit := by
  induction ns with
  | nil => intro acc vals h; simpa using h
  | cons nd rest ih =>
      intro acc vals hacc
      have hnd : nd.gate.SmallExactOK := hmod nd (by simp)
      have hrest : ∀ m ∈ rest, m.gate.SmallExactOK := fun m hm => hmod m (by simp [hm])
      have hP : ∀ j, MvPolynomial.eval v (acc.getD j 0) = bit (vals.getD j false) := by
        intro j
        have h1 : (acc.map (MvPolynomial.eval v)).getD j (0 : F)
            = MvPolynomial.eval v (acc.getD j 0) := by
          rw [getD_map_g' (f := MvPolynomial.eval v) (l := acc)
            (d := (0 : MvPolynomial (Fin n) F)) (d' := (0 : F)) (map_zero _)]
        have h2 : (vals.map (bit (F := F))).getD j (0 : F)
            = bit (vals.getD j false) := by
          rw [getD_map_g' (f := bit (F := F)) (l := vals) (d := false) (d' := (0 : F)) rfl]
        rw [← h1, ← h2, hacc]
      have hstep : (polyStepSmall (F := F) n acc nd).map (MvPolynomial.eval v)
          = (Circuit.step x vals nd).map bit := by
        have hdef : polyStepSmall (F := F) n acc nd
            = acc ++ [polyOfGate3 (F := F) n acc nd.gate] := rfl
        have hcs : Circuit.step x vals nd = vals ++ [nd.gate.eval x vals] := rfl
        rw [hdef, hcs, List.map_append, List.map_singleton, List.map_append,
          List.map_singleton,
          eval_polyOfGateSmall (F := F) n acc x vals v nd.gate hx hv hP hnd, hacc]
      simp only [List.foldl_cons]
      exact ih hrest (polyStepSmall (F := F) n acc nd) (Circuit.step x vals nd) hstep

/-- **电路级语义一致**。 -/
theorem eval_polyValsSmall (n : Nat) (C : Circuit) (x : List Bool) (v : Fin n → F)
    (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hmod : C.SmallGateOK) :
    (polyValsSmall (F := F) n C).map (MvPolynomial.eval v) = (C.vals x).map bit := by
  have h := foldl_polyStepSmall_map (F := F) n C.nodes x v hx hv hmod
    ([] : List (MvPolynomial (Fin n) F)) ([] : List Bool) (by simp)
  simpa [polyValsSmall, Circuit.vals] using h

theorem foldl_polyStepSmall_length (n : Nat) (ns : List Node)
    (acc : List (MvPolynomial (Fin n) F)) :
    (ns.foldl (polyStepSmall (F := F) n) acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => simp
  | cons nd rest ih =>
      rw [List.foldl_cons, ih, polyStepSmall, List.length_append, List.length_singleton]
      simp
      omega

theorem polyValsSmall_length (n : Nat) (C : Circuit) :
    (polyValsSmall (F := F) n C).length = C.size := by
  rw [polyValsSmall, foldl_polyStepSmall_length]
  simp [Circuit.size]

/-- **输出级语义一致**。 -/
theorem eval_polyEvalSmall (n : Nat) (C : Circuit) (x : List Bool) (v : Fin n → F)
    (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hmod : C.SmallGateOK) :
    MvPolynomial.eval v (polyEvalSmall (F := F) n C) = bit (C.eval x) := by
  have hmap := eval_polyValsSmall (F := F) n C x v hx hv hmod
  have hlen : (polyValsSmall (F := F) n C).length = (C.vals x).length := by
    rw [polyValsSmall_length, Circuit.size, vals_length, Circuit.size]
  calc MvPolynomial.eval v (polyEvalSmall (F := F) n C)
      = MvPolynomial.eval v ((polyValsSmall (F := F) n C).getD
          ((C.vals x).length - 1) 0) := by
          simp [polyEvalSmall, hlen]
    _ = ((polyValsSmall (F := F) n C).map (MvPolynomial.eval v)).getD
          ((C.vals x).length - 1) 0 := by
          rw [← getD_map_g' (f := MvPolynomial.eval v) (l := polyValsSmall (F := F) n C)
            (d := (0 : MvPolynomial (Fin n) F)) (d' := (0 : F)) (map_zero _)]
    _ = ((C.vals x).map (bit (F := F))).getD ((C.vals x).length - 1) 0 := by rw [hmap]
    _ = bit ((C.vals x).getD ((C.vals x).length - 1) false) := by
          rw [← getD_map_g' (f := bit (F := F)) (l := C.vals x) (d := false)
            (d' := (0 : F)) (bit_false : bit (F := F) false = (0 : F))]
    _ = bit (C.eval x) := rfl

/-- **`{0,1}^n` 上与电路求值一致**（E27 `eval_polyEval_on_cube` 的片段版）。 -/
theorem eval_polyEvalSmall_on_cube (n : Nat) (C : Circuit) (hmod : C.SmallGateOK)
    (x : Fin n → Bool) :
    MvPolynomial.eval (fun i => bit (F := F) (x i)) (polyEvalSmall (F := F) n C)
      = bit (F := F) (C.eval (List.ofFn x)) := by
  refine eval_polyEvalSmall (F := F) n C (List.ofFn x) (fun i => bit (F := F) (x i))
    List.length_ofFn ?_ hmod
  intro i hi
  show bit (F := F) (x ⟨i, hi⟩) = bit (F := F) ((List.ofFn x).getD i false)
  rw [getD_ofFn]
  simp [hi]

/-! ## §3 次数账本：`totalDegree ≤ 2 ^ depth` -/

/-- **门级次数增长**（E15 `totalDegree_polyOfGate_le` 的片段版）：
    每路次数 ≤ D（D ≥ 1）⇒ 门多项式次数 ≤ 2D。
    新增的 k = 3、arity ≤ 2 分支用 `totalDegree_norPoly_le`：
    次数 ≤ `len(args) * D ≤ 2 * D`。 -/
theorem totalDegree_polyOfGateSmall_le (n : Nat)
    (P : List (MvPolynomial (Fin n) F)) (g : Gate)
    (hg : g.SmallExactOK) (D : Nat) (hD : 1 ≤ D)
    (hP : ∀ i ∈ g.refs, (P.getD i 0).totalDegree ≤ D) :
    (polyOfGate3 (F := F) n P g).totalDegree ≤ 2 * D := by
  cases g with
  | inp i =>
      by_cases hi : i < n
      · simp only [polyOfGate3, polyOfGate', dif_pos hi, MvPolynomial.totalDegree_X]
        omega
      · simp only [polyOfGate3, polyOfGate', dif_neg hi, MvPolynomial.totalDegree_zero]
        omega
  | const b =>
      simp only [polyOfGate3, polyOfGate', MvPolynomial.totalDegree_C]
      omega
  | and a b =>
      simp only [polyOfGate3, polyOfGate']
      have ha : (P.getD a 0).totalDegree ≤ D := hP a (by simp [Gate.refs])
      have hb : (P.getD b 0).totalDegree ≤ D := hP b (by simp [Gate.refs])
      calc (P.getD a 0 * P.getD b 0).totalDegree
          ≤ (P.getD a 0).totalDegree + (P.getD b 0).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ D + D := Nat.add_le_add ha hb
        _ = 2 * D := by omega
  | or a b =>
      simp only [polyOfGate3, polyOfGate']
      have ha : (1 - P.getD a 0).totalDegree ≤ D := by
        calc (1 - P.getD a 0).totalDegree
            ≤ max (1 : MvPolynomial (Fin n) F).totalDegree (P.getD a 0).totalDegree :=
              MvPolynomial.totalDegree_sub _ _
          _ = (P.getD a 0).totalDegree := by simp
          _ ≤ D := hP a (by simp [Gate.refs])
      have hb : (1 - P.getD b 0).totalDegree ≤ D := by
        calc (1 - P.getD b 0).totalDegree
            ≤ max (1 : MvPolynomial (Fin n) F).totalDegree (P.getD b 0).totalDegree :=
              MvPolynomial.totalDegree_sub _ _
          _ = (P.getD b 0).totalDegree := by simp
          _ ≤ D := hP b (by simp [Gate.refs])
      calc (1 - (1 - P.getD a 0) * (1 - P.getD b 0)).totalDegree
          ≤ max (1 : MvPolynomial (Fin n) F).totalDegree
              ((1 - P.getD a 0) * (1 - P.getD b 0)).totalDegree :=
            MvPolynomial.totalDegree_sub _ _
        _ ≤ max 0 (D + D) := by
            refine Nat.max_le.mpr ⟨by simp, ?_⟩
            exact Nat.le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add ha hb)
        _ = 2 * D := by
            rw [Nat.max_eq_right (by omega)]
            omega
  | not a =>
      simp only [polyOfGate3, polyOfGate']
      calc (1 - P.getD a 0).totalDegree
          ≤ max (1 : MvPolynomial (Fin n) F).totalDegree (P.getD a 0).totalDegree :=
            MvPolynomial.totalDegree_sub _ _
        _ = (P.getD a 0).totalDegree := by simp
        _ ≤ D := hP a (by simp [Gate.refs])
        _ ≤ 2 * D := by omega
  | mod k args =>
      rcases hg with h1 | ⟨h3, hlen⟩
      · subst h1
        have hpoly : polyOfGate3 (F := F) n P (Gate.mod 1 args) = 1 := by
          simp [polyOfGate3]
        rw [hpoly, MvPolynomial.totalDegree_one]
        omega
      · subst h3
        have hpoly : polyOfGate3 (F := F) n P (Gate.mod 3 args) = norPoly n P args := by
          simp [polyOfGate3, hlen]
        rw [hpoly]
        have hdeg := totalDegree_norPoly_le (F := F) n P args D hD
          (fun i hi => hP i (by simpa [Gate.refs] using hi))
        calc (norPoly n P args).totalDegree ≤ args.length * D := hdeg
          _ ≤ 2 * D := Nat.mul_le_mul_right D hlen

/-- 前 `k` 个节点的多项式值表（片段版）。 -/
noncomputable def polyUptoSmall (n : Nat) (C : Circuit) (k : Nat) :
    List (MvPolynomial (Fin n) F) :=
  (C.nodes.take k).foldl (polyStepSmall (F := F) n) []

theorem polyUptoSmall_length (n : Nat) (C : Circuit) (k : Nat) :
    (polyUptoSmall (F := F) n C k).length = min k C.nodes.length := by
  rw [polyUptoSmall, foldl_polyStepSmall_length, List.length_take]
  simp

theorem polyUptoSmall_full (n : Nat) (C : Circuit) :
    polyUptoSmall (F := F) n C C.nodes.length = polyValsSmall (F := F) n C := by
  rw [polyUptoSmall, polyValsSmall, List.take_of_length_le (le_refl _)]

theorem polyUptoSmall_succ (n : Nat) (C : Circuit) {k : Nat}
    (hk : k < C.nodes.length) :
    polyUptoSmall (F := F) n C (k + 1) =
      polyUptoSmall (F := F) n C k ++
        [polyOfGate3 (F := F) n (polyUptoSmall (F := F) n C k)
          (C.nodes.get ⟨k, hk⟩).gate] := by
  have htake : C.nodes.take (k + 1) = C.nodes.take k ++ [C.nodes.get ⟨k, hk⟩] := by
    have h := List.take_concat_get hk
    simpa [List.concat_eq_append] using h.symm
  rw [polyUptoSmall, polyUptoSmall, htake, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rfl

/-- **单步**：第 `k` 个节点的多项式次数 ≤ 2^(它的 level)。 -/
theorem degree_step_small (n : Nat) (C : Circuit) (hWF : C.WellFormed)
    (hmod : C.SmallGateOK) (k : Nat) (hk : k < C.nodes.length)
    (hprev : ∀ j, j < (polyUptoSmall (F := F) n C k).length →
        ((polyUptoSmall (F := F) n C k).getD j 0).totalDegree
          ≤ 2 ^ ((C.nodes.getD j defaultNode).level)) :
    (polyOfGate3 (F := F) n (polyUptoSmall (F := F) n C k) (C.nodes[k]'hk).gate).totalDegree
      ≤ 2 ^ (C.nodes[k]'hk).level := by
  generalize hnode : C.nodes[k]'hk = nd
  obtain ⟨g, ℓ⟩ := nd
  have hnd : C.nodes[k]? = some (⟨g, ℓ⟩ : Node) := by
    rw [← hnode]
    simpa using (List.getElem?_eq_getElem hk)
  have hmem : (⟨g, ℓ⟩ : Node) ∈ C.nodes := by
    rw [← hnode]
    exact List.getElem_mem hk
  have hlenk : (polyUptoSmall (F := F) n C k).length = k := by
    rw [polyUptoSmall_length]
    omega
  have hWFk : ∀ i ∈ g.refs, i < k ∧ ∃ m, C.nodes[i]? = some m ∧ m.level < ℓ :=
    fun i hi => hWF.2.2 k ⟨g, ℓ⟩ hnd i hi
  have hg : g.SmallExactOK := hmod ⟨g, ℓ⟩ hmem
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓpos
  · -- level 0：没有任何引用
    subst hℓ
    have hno : ∀ i ∈ g.refs, False := by
      intro i hi
      obtain ⟨-, m, -, hm⟩ := hWFk i hi
      omega
    have hrefs : g.refs = [] := List.eq_nil_iff_forall_not_mem.mpr hno
    cases g with
    | inp i =>
        by_cases hi : i < n
        · simp only [polyOfGate3, polyOfGate', dif_pos hi, MvPolynomial.totalDegree_X]
          norm_num
        · simp only [polyOfGate3, polyOfGate', dif_neg hi, MvPolynomial.totalDegree_zero]
          norm_num
    | const b =>
        simp only [polyOfGate3, polyOfGate', MvPolynomial.totalDegree_C]
        norm_num
    | and a b => simp [Gate.refs] at hrefs
    | or a b => simp [Gate.refs] at hrefs
    | not a => simp [Gate.refs] at hrefs
    | mod k' args =>
        have hargs : args = [] := hrefs
        rw [hargs]
        rcases hg with h1 | ⟨h3, hlen⟩
        · subst h1; simp [polyOfGate3]
        · subst h3; simp [polyOfGate3, norPoly]
  · -- level ≥ 1：引用次数 ≤ 2^(ℓ-1)，门最多翻倍
    have hD : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_pow _ _ (by norm_num)
    have href : ∀ i ∈ g.refs,
        ((polyUptoSmall (F := F) n C k).getD i 0).totalDegree ≤ 2 ^ (ℓ - 1) := by
      intro i hi
      obtain ⟨hik, m, hm, hml⟩ := hWFk i hi
      have hlt : i < (polyUptoSmall (F := F) n C k).length := by omega
      have hdeg := hprev i hlt
      have hgd : C.nodes.getD i defaultNode = m := by
        rw [List.getD_eq_getElem?_getD, hm]
        rfl
      rw [hgd] at hdeg
      exact Nat.le_trans hdeg (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmain := totalDegree_polyOfGateSmall_le (F := F) n (polyUptoSmall (F := F) n C k) g hg
      (2 ^ (ℓ - 1)) hD href
    calc (polyOfGate3 (F := F) n (polyUptoSmall (F := F) n C k) g).totalDegree
        ≤ 2 * 2 ^ (ℓ - 1) := hmain
      _ = 2 ^ ℓ := by
          conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

/-- **前缀不变量**：每个节点的多项式次数 ≤ 2^(该节点 level)。 -/
theorem polyUptoSmall_degree_le (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.SmallGateOK) :
    ∀ (k : Nat), k ≤ C.nodes.length →
      ∀ j, j < (polyUptoSmall (F := F) n C k).length →
        ((polyUptoSmall (F := F) n C k).getD j 0).totalDegree
          ≤ 2 ^ ((C.nodes.getD j defaultNode).level) := by
  intro k
  induction k with
  | zero => intro _ j hj; simp [polyUptoSmall] at hj
  | succ m ih =>
      intro hk idx hidx
      have hklt : m < C.nodes.length := by omega
      have hkle : m ≤ C.nodes.length := by omega
      have hlenm : (polyUptoSmall (F := F) n C m).length = m := by
        rw [polyUptoSmall_length]
        omega
      rw [polyUptoSmall_succ (F := F) n C hklt] at hidx ⊢
      by_cases hjold : idx < (polyUptoSmall (F := F) n C m).length
      · rw [getD_append_left_g _ _ _ hjold]
        exact ih hkle idx hjold
      · have hidxeq : idx = (polyUptoSmall (F := F) n C m).length := by
          simp only [List.length_append, List.length_singleton] at hidx
          omega
        have hidxm : idx = m := by omega
        rw [hidxm]
        rw [getD_concat_of_eq (polyUptoSmall (F := F) n C m) _ 0 (by omega)]
        have hgd : C.nodes.getD m defaultNode = C.nodes[m]'hklt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]
          rfl
        rw [hgd]
        exact degree_step_small (F := F) n C hWF hmod m hklt (fun i hi => ih hkle i hi)

/-- **低次性**：片段内、深度 `d` 的电路，输出多项式全次数 ≤ `2^d`。 -/
theorem degree_le_of_depth_small (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.SmallGateOK) :
    (polyEvalSmall (F := F) n C).totalDegree ≤ 2 ^ C.depth := by
  rcases Nat.eq_zero_or_pos C.nodes.length with h0 | hpos
  · have hnil : C.nodes = [] := List.eq_nil_of_length_eq_zero h0
    simp [polyEvalSmall, polyValsSmall, hnil]
  · have hk : C.nodes.length - 1 < C.nodes.length := by omega
    have hmain := polyUptoSmall_degree_le (F := F) n C hWF hmod C.nodes.length (le_refl _)
      (C.nodes.length - 1) (by rw [polyUptoSmall_length]; omega)
    rw [polyUptoSmall_full] at hmain
    have hlevel : (C.nodes.getD (C.nodes.length - 1) defaultNode).level < C.depth := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      exact hWF.2.1 _ (List.getElem_mem hk)
    have hpow : 2 ^ (C.nodes.getD (C.nodes.length - 1) defaultNode).level ≤ 2 ^ C.depth :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hlevel)
    calc (polyEvalSmall (F := F) n C).totalDegree
        = ((polyValsSmall (F := F) n C).getD (C.nodes.length - 1) 0).totalDegree := by
          simp [polyEvalSmall, polyValsSmall_length, Circuit.size]
      _ ≤ 2 ^ C.depth := Nat.le_trans hmain hpow

/-! ## §4 主定理 -/

/-- **主定理**：`n % 6 ≠ 3`、`char F ≠ 2,3`，`C` 良形且 `SmallGateOK`
（含 k = 3、arity ≤ 2 的 MOD_3 门），且 `C` 在 `{0,1}^n` 上算出 `MOD_3`。
则 `n ≤ 2 ^ C.depth`。

证明：`degree_le_of_depth_small` 给上界，E31+E32 的次数下界给下界，夹逼。 -/
theorem acc0_no_modthree_small_gates (n : Nat) (h6 : n % 6 ≠ 3)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (C : Circuit) (hWF : C.WellFormed) (hok : C.SmallGateOK)
    (hcomp : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = modThreeFn n x) :
    n ≤ 2 ^ C.depth := by
  have hlower : n ≤ (polyEvalSmall (F := F) n C).totalDegree := by
    refine ACC0ModThreeCircuit.modThreeNeedsDegree_of_mod_ne_three (F := F) h6 h2 h3
      (polyEvalSmall (F := F) n C) ?_
    intro x
    rw [eval_polyEvalSmall_on_cube n C hok x, hcomp x]
  have hupper : (polyEvalSmall (F := F) n C).totalDegree ≤ 2 ^ C.depth :=
    degree_le_of_depth_small (F := F) n C hWF hok
  exact Nat.le_trans hlower hupper

/-- E34 主定理是本定理的推论（`ModTrivial ⊆ SmallGateOK`）。 -/
theorem acc0_no_modthree_of_small_superset (n : Nat) (h6 : n % 6 ≠ 3)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (C : Circuit) (hWF : C.WellFormed) (hmod : C.ModTrivial)
    (hcomp : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = modThreeFn n x) :
    n ≤ 2 ^ C.depth :=
  acc0_no_modthree_small_gates n h6 h2 h3 C hWF
    (fun nd hnd => Gate.smallExactOK_of_modTrivial (hmod nd hnd)) hcomp

/-! ## §5 边界：arity ≥ 3 的 MOD_3 不在片段内 -/

/-- **边界**：元数 3 的 MOD_3 门**不在** `SmallExactOK` 内。
（E37 `modThree_arity3_not_exact` 的直接改写。） -/
theorem modThree_arity3_not_small :
    ¬ (Gate.mod 3 [0, 1, 2]).SmallExactOK := by
  intro h
  have h' : (Gate.mod 3 [0, 1, 2]).ModThreeSmallExact :=
    Gate.modThreeSmallExact_of_smallExactOK h
  exact modThree_arity3_not_exact h'

/-- 元数 2 的 MOD_3 门**在**片段内（正例，说明边界恰在 arity 3）。 -/
theorem modThree_arity2_small : (Gate.mod 3 [0, 1]).SmallExactOK :=
  Or.inr ⟨rfl, by simp⟩

/-! ## §6 公理足迹自检 -/

#print axioms ACC0ModThreeSmallCircuit.eval_polyEvalSmall_on_cube
#print axioms ACC0ModThreeSmallCircuit.degree_le_of_depth_small
#print axioms ACC0ModThreeSmallCircuit.acc0_no_modthree_small_gates
#print axioms ACC0ModThreeSmallCircuit.acc0_no_modthree_of_small_superset
#print axioms ACC0ModThreeSmallCircuit.modThree_arity3_not_small

end ACC0ModThreeSmallCircuit
end PvsNP
