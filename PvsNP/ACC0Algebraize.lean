/-
  PvsNP/ACC0Algebraize.lean  —  E15
  Williams 路线：ACC⁰ 的**代数化表示**（多项式 + 低次性）+ 与 restriction 的接口

  ## 这个文件是什么

  E1/E5 的结论是：Williams 的 ACC⁰ SAT 算法之所以可能，关键不是「枚举电路描述」，
  而是 ACC⁰ **可代数化**：每个门都能写成一个多项式，且深度 d 的电路得到的多项式
  全次数 ≤ 2^d —— 对**常数深度**而言这是**与 n 无关的常数**，于是 Schwartz–Zippel
  给出「随机限制下多项式归零概率 ≤ 2^d/|F|」这种常数级的上界。

  本文件把这条链子机器化：

  §1 `bit : Bool → F`：真值的 0/1 嵌入，以及 `&&`/`||`/`!` 的多项式恒等式；
  §2 `polyOfGate`：门的多线性多项式表示
     * `inp i ↦ X i`（越界读 0，与 `Gate.eval` 的 `getD … false` 一致）
     * `const b ↦ C (bit b)`
     * `and a b ↦ P a * P b`
     * `or a b ↦ 1 - (1 - P a) * (1 - P b)`
     * `not a ↦ 1 - P a`
     * `mod k _ ↦ if k = 1 then 1 else 0`（**诚实缺口**：k ≠ 1 时这只是占位符，
       见 §9 的 `mod_placeholder_gap`；`Gate.ModTrivial` 把「真的可代数化」的门
       单独圈出来）
  §3 通用 `getD` 引理；
  §4 `eval_polyOfGate` / §5 `eval_polyVals` / `eval_polyEval`：语义一致
     （在 `ModTrivial` 片段上，多项式求值 = 0/1 嵌入的布尔真值）；
  §6 `totalDegree_polyOfGate_le` + `degree_le_of_depth`：**低次性**
     深度 d 的电路 ⇒ 多项式全次数 ≤ 2^d（与输入长度 n 无关）；
  §7 `acc0_restriction_bound`：接上 `RestrictionGeneric.restriction_generic`，
     坏方向比例 ≤ 2^depth / |F|；
  §8 `ApproximatingPoly`：近似接口（等价于 `SelfCorrection` 里的 `Ã`/`B` 包装），
     以及「精确多项式是坏集为空的特例」；
  §9 诚实边界 + `mod_placeholder_gap`（一个具体的 `≠`：占位符确实不对）。

  ## 关于 MOD 门的一处更正（对 E8 文档）

  `ACC0Syntax.lean` 的 `Gate.mod` 文档写「`k = 0` 时 `% 0 = 0`，恒真」。但在 Lean 4
  里 `Nat.mod_zero : a % 0 = a`，所以 `MOD_0` 其实是「一个 true 都没有」的 NOR 门，
  **不是**恒真。恒真的只有 `k = 1`（`Nat.mod_one : a % 1 = 0`）。本文件因此只把
  `k = 1` 放进 `ModTrivial`；`MOD_0` 也属于 §9 的缺口。

  ## 这个文件不是什么

  * **不提供 SAT 算法**，**不证 NEXP ⊄ ACC⁰**，**不证 P ≠ NP**；
  * 没有把 `2^depth` 折进「多项式时间」的预算账本（Williams 的其余步骤：CKK 的
    低次近似、以及把 SAT 算法转成下界，都不在这里）；
  * MOD_m（m ≠ 1）的精确多项式表示**没有**给出。这是真正的缺口，不是笔误：
    在特征 ≠ 2 的域上，「MOD_2 的示性函数」作为 {0,1}^n 上的多线性多项式次数是 n，
    指数爆炸；Williams 路线必须改用**近似**多项式（见 §8 的接口）。
  * `degree_le_of_depth` 的 2^d 界对常数深度是常数，但它**不是** n 的多项式；
    这正是「为什么必须限制在常数深度」的形式化内容。
-/

import PvsNP.ACC0Syntax
import PvsNP.RestrictionGeneric

set_option autoImplicit false

namespace PvsNP

/-! ## §2a 语法侧的 `ModTrivial`（`MOD` 门的可代数化判别） -/

namespace ACC0Syntax

/-- 「这个门的 MOD 部分是可代数化的」：`k = 1` 时 `MOD_1` 恒真（`n % 1 = 0`），
    可以精确写成常数多项式 `1`。`k ≠ 1` 是缺口。 -/
def Gate.ModTrivial : Gate → Prop
  | .mod k _ => k = 1
  | _ => True

/-- 电路里所有门都在 `ModTrivial` 片段内。 -/
def Circuit.ModTrivial (C : Circuit) : Prop := ∀ nd ∈ C.nodes, nd.gate.ModTrivial

@[simp] theorem Gate.modTrivial_inp (i : Nat) : (Gate.inp i).ModTrivial := trivial

@[simp] theorem Gate.modTrivial_const (b : Bool) : (Gate.const b).ModTrivial := trivial

@[simp] theorem Gate.modTrivial_and (a b : Nat) : (Gate.and a b).ModTrivial := trivial

@[simp] theorem Gate.modTrivial_or (a b : Nat) : (Gate.or a b).ModTrivial := trivial

@[simp] theorem Gate.modTrivial_not (a : Nat) : (Gate.not a).ModTrivial := trivial

@[simp] theorem Gate.modTrivial_mod {k : Nat} {args : List Nat} (h : k = 1) :
    (Gate.mod k args).ModTrivial := h

end ACC0Syntax

namespace ACC0Algebraize

open PvsNP.ACC0Syntax
open PvsNP.SelfCorrection

/-! ## §1 布尔的 0/1 嵌入 -/

section Bit

variable {F : Type*} [Field F]

/-- 布尔真值嵌入到域：`true ↦ 1`，`false ↦ 0`。 -/
def bit (b : Bool) : F := if b then 1 else 0

@[simp] theorem bit_true : bit (F := F) true = 1 := rfl

@[simp] theorem bit_false : bit (F := F) false = 0 := rfl

/-- AND 的多项式恒等式。 -/
theorem bit_and (a b : Bool) : bit (F := F) (a && b) = bit a * bit b := by
  cases a <;> cases b <;> simp [bit]

/-- OR 的多项式恒等式（de Morgan 形式，次数与 AND 相同）。 -/
theorem bit_or (a b : Bool) :
    bit (F := F) (a || b) = 1 - (1 - bit a) * (1 - bit b) := by
  cases a <;> cases b <;> simp [bit]

/-- NOT 的多项式恒等式。 -/
theorem bit_not (a : Bool) : bit (F := F) (!a) = 1 - bit a := by
  cases a <;> simp [bit]

end Bit

/-! ## §2 门与电路的多项式表示 -/

variable (F : Type*) [Field F]

/-- **门的多项式表示**。`P` 是「此前所有节点的多项式值表」（下标 = 节点编号，
    与 `Gate.eval` 的 `vals` 完全同构），越界读 `0`。

    `mod k _` 分支的处理是**显式的**：`k = 1` 时输出常数 `1`（正确）；`k ≠ 1` 时
    输出 `0`（占位符，**不正确**，见 §9）。把 `0` 写成占位符而不是 `sorry`，
    是为了让「缺口」本身可被机器检验：`mod_placeholder_gap` 证明它确实不等。 -/
noncomputable def polyOfGate (n : Nat) (P : List (MvPolynomial (Fin n) F)) :
    Gate → MvPolynomial (Fin n) F
  | .inp i => if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0
  | .const b => MvPolynomial.C (bit b)
  | .and a b => P.getD a 0 * P.getD b 0
  | .or a b => 1 - (1 - P.getD a 0) * (1 - P.getD b 0)
  | .not a => 1 - P.getD a 0
  | .mod k _ => if k = 1 then 1 else 0

/-- 多项式版的一步：把当前节点的多项式追加到值表末尾。 -/
noncomputable def polyStep (n : Nat) (acc : List (MvPolynomial (Fin n) F)) (nd : Node) :
    List (MvPolynomial (Fin n) F) :=
  acc ++ [polyOfGate F n acc nd.gate]

/-- 电路的多项式值表（与 `Circuit.vals` 同构）。 -/
noncomputable def polyVals (n : Nat) (C : Circuit) : List (MvPolynomial (Fin n) F) :=
  C.nodes.foldl (polyStep F n) ([] : List (MvPolynomial (Fin n) F))

/-- 电路输出的多项式（最后一个节点的多项式；空电路为 `0`，与 `Circuit.eval` 的
    `getD … false` 一致）。 -/
noncomputable def polyEval (n : Nat) (C : Circuit) : MvPolynomial (Fin n) F :=
  (polyVals F n C).getD ((polyVals F n C).length - 1) (0 : MvPolynomial (Fin n) F)

/-! ## §3 通用 `getD` 引理（`List.getD_map` 等未在导入闭包里，自己证一遍） -/

section GetDLemmas

variable {α β : Type*}

theorem getD_append_left_g (l₁ l₂ : List α) (d : α) :
    ∀ {i : Nat}, i < l₁.length → (l₁ ++ l₂).getD i d = l₁.getD i d := by
  induction l₁ with
  | nil => intro i h; simp at h
  | cons a as ih =>
      intro i h
      cases i with
      | zero => rfl
      | succ k =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
          simp only [List.cons_append, List.getD_cons_succ]
          exact ih h

theorem getD_append_right_g (l₁ l₂ : List α) (d : α) :
    ∀ {i : Nat}, l₁.length ≤ i → (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  induction l₁ with
  | nil => intro i _; simp
  | cons a as ih =>
      intro i h
      cases i with
      | zero => simp at h
      | succ k =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at h
          simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
          have hidx : k + 1 - (as.length + 1) = k - as.length := by omega
          rw [hidx]
          exact ih h

theorem getD_map_g (f : α → β) (l : List α) (d : α) :
    ∀ i, (l.map f).getD i (f d) = f (l.getD i d) := by
  induction l with
  | nil => intro i; simp
  | cons a as ih =>
      intro i
      cases i with
      | zero => rfl
      | succ k => simp [List.getD_cons_succ, ih k]

/-- `getD` 的默认值可以换（只要 `f d = d'`）。 -/
theorem getD_map_g' (f : α → β) (l : List α) (d : α) (d' : β) (hd : f d = d') :
    ∀ i, (l.map f).getD i d' = f (l.getD i d) := by
  intro i
  rw [← hd]
  exact getD_map_g f l d i

theorem getD_concat_self (l : List α) (a d : α) : (l ++ [a]).getD l.length d = a := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
      exact ih

theorem getD_concat_of_eq (l : List α) (a d : α) {j : Nat} (hj : j = l.length) :
    (l ++ [a]).getD j d = a := by
  subst hj
  exact getD_concat_self l a d

/-- 长度不够时 `getD` 返回默认值。 -/
theorem getD_false_of_le (x : List Bool) : ∀ {i : Nat}, x.length ≤ i → x.getD i false = false
  | 0, h => by cases x <;> simp_all
  | k + 1, h => by
      cases x with
      | nil => rfl
      | cons b bs =>
          have h' : bs.length ≤ k := by simpa using h
          simpa [List.getD_cons_succ] using getD_false_of_le bs h'

end GetDLemmas

/-! ## §4 语义一致：门 -/

/-- **门级语义一致**：在 `ModTrivial` 片段上，多项式在 `v` 处求值等于布尔真值的
    0/1 嵌入。前提是「表对应」：`v` 在每个输入位上取对应的 `bit`，且 `P` 的每个
    元素与 `vals` 的每个元素在 `eval v` 下对应。 -/
theorem eval_polyOfGate (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (x vals : List Bool) (v : Fin n → F) (g : Gate)
    (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false))
    (hg : g.ModTrivial) :
    MvPolynomial.eval v (polyOfGate F n P g) = bit (g.eval x vals) := by
  cases g with
  | inp i =>
      by_cases hi : i < n
      · simp only [polyOfGate, Gate.eval, dif_pos hi]
        rw [MvPolynomial.eval_X, hv i hi]
      · have hxi : x.getD i false = false := getD_false_of_le x (by omega)
        simp only [polyOfGate, Gate.eval, dif_neg hi, hxi]
        simp [bit]
  | const b =>
      simp only [polyOfGate, Gate.eval]
      cases b <;> simp [bit]
  | and a b =>
      simp only [polyOfGate, Gate.eval]
      rw [MvPolynomial.eval_mul, hP a, hP b, ← bit_and]
  | or a b =>
      simp only [polyOfGate, Gate.eval]
      simp only [map_sub, map_mul, map_one, hP a, hP b, ← bit_or]
  | not a =>
      simp only [polyOfGate, Gate.eval]
      simp only [map_sub, map_one, hP a, ← bit_not]
  | mod k args =>
      have hk : k = 1 := hg
      subst hk
      have hev : (Gate.mod 1 args).eval x vals = true := by
        simp [Gate.eval, Nat.mod_one]
      have hpoly : polyOfGate F n P (Gate.mod 1 args) = 1 := by
        simp [polyOfGate]
      rw [hpoly, hev]
      simp [bit]

/-! ## §5 语义一致：电路（沿值表折） -/

theorem foldl_polyStep_map (n : Nat) (ns : List Node) (x : List Bool) (v : Fin n → F)
    (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hmod : ∀ nd ∈ ns, nd.gate.ModTrivial) :
    ∀ (acc : List (MvPolynomial (Fin n) F)) (vals : List Bool),
      acc.map (MvPolynomial.eval v) = vals.map bit →
      (ns.foldl (polyStep F n) acc).map (MvPolynomial.eval v)
        = (ns.foldl (Circuit.step x) vals).map bit := by
  induction ns with
  | nil => intro acc vals h; simpa using h
  | cons nd rest ih =>
      intro acc vals hacc
      have hnd : nd.gate.ModTrivial := hmod nd (by simp)
      have hrest : ∀ m ∈ rest, m.gate.ModTrivial := fun m hm => hmod m (by simp [hm])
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
      have hstep : (polyStep F n acc nd).map (MvPolynomial.eval v)
          = (Circuit.step x vals nd).map bit := by
        have hdef : polyStep F n acc nd = acc ++ [polyOfGate F n acc nd.gate] := rfl
        have hcs : Circuit.step x vals nd = vals ++ [nd.gate.eval x vals] := rfl
        rw [hdef, hcs, List.map_append, List.map_singleton, List.map_append,
          List.map_singleton,
          eval_polyOfGate F n acc x vals v nd.gate hx hv hP hnd, hacc]
      simp only [List.foldl_cons]
      exact ih hrest (polyStep F n acc nd) (Circuit.step x vals nd) hstep

/-- **电路级语义一致**。 -/
theorem eval_polyVals (n : Nat) (C : Circuit) (x : List Bool) (v : Fin n → F)
    (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hmod : C.ModTrivial) :
    (polyVals F n C).map (MvPolynomial.eval v) = (C.vals x).map bit := by
  have h := foldl_polyStep_map F n C.nodes x v hx hv hmod
    ([] : List (MvPolynomial (Fin n) F)) ([] : List Bool) (by simp)
  simpa [polyVals, Circuit.vals] using h

theorem foldl_polyStep_length (n : Nat) (ns : List Node)
    (acc : List (MvPolynomial (Fin n) F)) :
    (ns.foldl (polyStep F n) acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => simp
  | cons nd rest ih =>
      rw [List.foldl_cons, ih, polyStep, List.length_append, List.length_singleton]
      simp
      omega

theorem polyVals_length (n : Nat) (C : Circuit) : (polyVals F n C).length = C.size := by
  rw [polyVals, foldl_polyStep_length]
  simp [Circuit.size]

/-- **输出级语义一致**：`polyEval` 的求值 = 电路布尔输出的 0/1 嵌入。 -/
theorem eval_polyEval (n : Nat) (C : Circuit) (x : List Bool) (v : Fin n → F)
    (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hmod : C.ModTrivial) :
    MvPolynomial.eval v (polyEval F n C) = bit (C.eval x) := by
  have hmap := eval_polyVals F n C x v hx hv hmod
  have hlen : (polyVals F n C).length = (C.vals x).length := by
    rw [polyVals_length, Circuit.size, vals_length, Circuit.size]
  calc MvPolynomial.eval v (polyEval F n C)
      = MvPolynomial.eval v ((polyVals F n C).getD ((C.vals x).length - 1) 0) := by
          simp [polyEval, hlen]
    _ = ((polyVals F n C).map (MvPolynomial.eval v)).getD ((C.vals x).length - 1) 0 := by
          rw [← getD_map_g' (f := MvPolynomial.eval v) (l := polyVals F n C)
            (d := (0 : MvPolynomial (Fin n) F)) (d' := (0 : F)) (map_zero _)]
    _ = ((C.vals x).map (bit (F := F))).getD ((C.vals x).length - 1) 0 := by rw [hmap]
    _ = bit ((C.vals x).getD ((C.vals x).length - 1) false) := by
          rw [← getD_map_g' (f := bit (F := F)) (l := C.vals x) (d := false) (d' := (0 : F))
            (bit_false : bit (F := F) false = (0 : F))]
    _ = bit (C.eval x) := rfl

/-! ## §6 低次性：深度 d ⇒ 全次数 ≤ 2^d -/

/-- **门级的次数增长**：若所有被引用多项式次数 ≤ D（且 D ≥ 1），则门多项式的
    全次数 ≤ 2D。AND/OR/NOT 都是「次数相加 / 不增」，`inp`/`const`/`MOD_1` 是常数。 -/
theorem totalDegree_polyOfGate_le (n : Nat) (P : List (MvPolynomial (Fin n) F)) (g : Gate)
    (hg : g.ModTrivial) (D : Nat) (hD : 1 ≤ D)
    (hP : ∀ i ∈ g.refs, (P.getD i 0).totalDegree ≤ D) :
    (polyOfGate F n P g).totalDegree ≤ 2 * D := by
  cases g with
  | inp i =>
      by_cases hi : i < n
      · simp only [polyOfGate, dif_pos hi, MvPolynomial.totalDegree_X]
        omega
      · simp only [polyOfGate, dif_neg hi, MvPolynomial.totalDegree_zero]
        omega
  | const b =>
      simp only [polyOfGate, MvPolynomial.totalDegree_C]
      omega
  | and a b =>
      simp only [polyOfGate]
      have ha : (P.getD a 0).totalDegree ≤ D := hP a (by simp [Gate.refs])
      have hb : (P.getD b 0).totalDegree ≤ D := hP b (by simp [Gate.refs])
      calc (P.getD a 0 * P.getD b 0).totalDegree
          ≤ (P.getD a 0).totalDegree + (P.getD b 0).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ D + D := Nat.add_le_add ha hb
        _ = 2 * D := by omega
  | or a b =>
      simp only [polyOfGate]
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
      simp only [polyOfGate]
      calc (1 - P.getD a 0).totalDegree
          ≤ max (1 : MvPolynomial (Fin n) F).totalDegree (P.getD a 0).totalDegree :=
            MvPolynomial.totalDegree_sub _ _
        _ = (P.getD a 0).totalDegree := by simp
        _ ≤ D := hP a (by simp [Gate.refs])
        _ ≤ 2 * D := by omega
  | mod k args =>
      have hk : k = 1 := hg
      subst hk
      have hpoly : polyOfGate F n P (Gate.mod 1 args) = 1 := by simp [polyOfGate]
      rw [hpoly, MvPolynomial.totalDegree_one]
      omega

/-- 默认节点（`getD` 的兜底，level 0、常量 `false`）。 -/
def defaultNode : Node := ⟨Gate.const false, 0⟩

/-- 前 `k` 个节点的多项式值表（用 `take` 定义，方便对 `k` 做归纳）。 -/
noncomputable def polyUpto (n : Nat) (C : Circuit) (k : Nat) :
    List (MvPolynomial (Fin n) F) :=
  (C.nodes.take k).foldl (polyStep F n) ([] : List (MvPolynomial (Fin n) F))

theorem polyUpto_length (n : Nat) (C : Circuit) (k : Nat) :
    (polyUpto F n C k).length = min k C.nodes.length := by
  rw [polyUpto, foldl_polyStep_length, List.length_take]
  simp

theorem polyUpto_full (n : Nat) (C : Circuit) :
    polyUpto F n C C.nodes.length = polyVals F n C := by
  rw [polyUpto, polyVals, List.take_of_length_le (le_refl _)]

/-- 追加第 `k` 个节点。 -/
theorem polyUpto_succ (n : Nat) (C : Circuit) {k : Nat} (hk : k < C.nodes.length) :
    polyUpto F n C (k + 1) =
      polyUpto F n C k ++ [polyOfGate F n (polyUpto F n C k) (C.nodes.get ⟨k, hk⟩).gate] := by
  have htake : C.nodes.take (k + 1) = C.nodes.take k ++ [C.nodes.get ⟨k, hk⟩] := by
    have h := List.take_concat_get hk
    simpa [List.concat_eq_append] using h.symm
  rw [polyUpto, polyUpto, htake, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rfl

/-- **单步**：第 `k` 个节点的多项式次数 ≤ 2^(它的 level)。 -/
theorem degree_step (n : Nat) (C : Circuit) (hWF : C.WellFormed) (hmod : C.ModTrivial)
    (k : Nat) (hk : k < C.nodes.length)
    (hprev : ∀ j, j < (polyUpto F n C k).length →
        ((polyUpto F n C k).getD j 0).totalDegree
          ≤ 2 ^ ((C.nodes.getD j defaultNode).level)) :
    (polyOfGate F n (polyUpto F n C k) (C.nodes[k]'hk).gate).totalDegree
      ≤ 2 ^ (C.nodes[k]'hk).level := by
  generalize hnode : C.nodes[k]'hk = nd
  obtain ⟨g, ℓ⟩ := nd
  have hnd : C.nodes[k]? = some (⟨g, ℓ⟩ : Node) := by
    rw [← hnode]
    simpa using (List.getElem?_eq_getElem hk)
  have hmem : (⟨g, ℓ⟩ : Node) ∈ C.nodes := by
    rw [← hnode]
    exact List.getElem_mem hk
  have hlenk : (polyUpto F n C k).length = k := by
    rw [polyUpto_length]
    omega
  have hWFk : ∀ i ∈ g.refs, i < k ∧ ∃ m, C.nodes[i]? = some m ∧ m.level < ℓ :=
    fun i hi => hWF.2.2 k ⟨g, ℓ⟩ hnd i hi
  have hg : g.ModTrivial := hmod ⟨g, ℓ⟩ hmem
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓpos
  · -- level 0：没有任何引用，门只能是 inp / const / mod
    subst hℓ
    have hno : ∀ i ∈ g.refs, False := by
      intro i hi
      obtain ⟨-, m, -, hm⟩ := hWFk i hi
      omega
    have hrefs : g.refs = [] := List.eq_nil_iff_forall_not_mem.mpr hno
    cases g with
    | inp i =>
        by_cases hi : i < n
        · simp only [polyOfGate, dif_pos hi, MvPolynomial.totalDegree_X]
          norm_num
        · simp only [polyOfGate, dif_neg hi, MvPolynomial.totalDegree_zero]
          norm_num
    | const b =>
        simp only [polyOfGate, MvPolynomial.totalDegree_C]
        norm_num
    | and a b => simp [Gate.refs] at hrefs
    | or a b => simp [Gate.refs] at hrefs
    | not a => simp [Gate.refs] at hrefs
    | mod k' args =>
        simp only [polyOfGate]
        split <;> simp
  · -- level ≥ 1：引用次数 ≤ 2^(ℓ-1)，门最多翻倍
    have hD : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_pow _ _ (by norm_num)
    have href : ∀ i ∈ g.refs,
        ((polyUpto F n C k).getD i 0).totalDegree ≤ 2 ^ (ℓ - 1) := by
      intro i hi
      obtain ⟨hik, m, hm, hml⟩ := hWFk i hi
      have hlt : i < (polyUpto F n C k).length := by omega
      have hdeg := hprev i hlt
      have hgd : C.nodes.getD i defaultNode = m := by
        rw [List.getD_eq_getElem?_getD, hm]
        rfl
      rw [hgd] at hdeg
      exact Nat.le_trans hdeg (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmain := totalDegree_polyOfGate_le F n (polyUpto F n C k) g hg
      (2 ^ (ℓ - 1)) hD href
    calc (polyOfGate F n (polyUpto F n C k) g).totalDegree
        ≤ 2 * 2 ^ (ℓ - 1) := hmain
      _ = 2 ^ ℓ := by
          conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

/-- **前缀不变量**：每个节点的多项式次数 ≤ 2^(该节点 level)。 -/
theorem polyUpto_degree_le (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial) :
    ∀ (k : Nat), k ≤ C.nodes.length →
      ∀ j, j < (polyUpto F n C k).length →
        ((polyUpto F n C k).getD j 0).totalDegree
          ≤ 2 ^ ((C.nodes.getD j defaultNode).level) := by
  intro k
  induction k with
  | zero => intro _ j hj; simp [polyUpto] at hj
  | succ m ih =>
      intro hk idx hidx
      have hklt : m < C.nodes.length := by omega
      have hkle : m ≤ C.nodes.length := by omega
      have hlenm : (polyUpto F n C m).length = m := by
        rw [polyUpto_length]
        omega
      rw [polyUpto_succ F n C hklt] at hidx ⊢
      by_cases hjold : idx < (polyUpto F n C m).length
      · rw [getD_append_left_g _ _ _ hjold]
        exact ih hkle idx hjold
      · have hidxeq : idx = (polyUpto F n C m).length := by
          simp only [List.length_append, List.length_singleton] at hidx
          omega
        have hidxm : idx = m := by omega
        rw [hidxm]
        rw [getD_concat_of_eq (polyUpto F n C m) _ 0 (by omega)]
        have hgd : C.nodes.getD m defaultNode = C.nodes[m]'hklt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]
          rfl
        rw [hgd]
        exact degree_step F n C hWF hmod m hklt (fun i hi => ih hkle i hi)

/-- **低次性（主定理）**：深度 `d` 的 `ModTrivial` 电路，输出多项式全次数 ≤ `2^d`。

    注意这个界**与输入长度 `n` 无关**：常量深度的电路给出常量次数的多项式，正是
    Williams 代数化所需的性质。 -/
theorem degree_le_of_depth (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial) :
    (polyEval F n C).totalDegree ≤ 2 ^ C.depth := by
  rcases Nat.eq_zero_or_pos C.nodes.length with h0 | hpos
  · have hnil : C.nodes = [] := List.eq_nil_of_length_eq_zero h0
    simp [polyEval, polyVals, hnil]
  · have hk : C.nodes.length - 1 < C.nodes.length := by omega
    have hmain := polyUpto_degree_le F n C hWF hmod C.nodes.length (le_refl _)
      (C.nodes.length - 1) (by rw [polyUpto_length]; omega)
    rw [polyUpto_full] at hmain
    have hlevel : (C.nodes.getD (C.nodes.length - 1) defaultNode).level < C.depth := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      exact hWF.2.1 _ (List.getElem_mem hk)
    have hpow : 2 ^ (C.nodes.getD (C.nodes.length - 1) defaultNode).level ≤ 2 ^ C.depth :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hlevel)
    calc (polyEval F n C).totalDegree
        = ((polyVals F n C).getD (C.nodes.length - 1) 0).totalDegree := by
          simp [polyEval, polyVals_length, Circuit.size]
      _ ≤ 2 ^ C.depth := Nat.le_trans hmain hpow

/-- 具体数值：深度 10 的电路，多项式次数 ≤ 1024（与 `n` 无关）。 -/
theorem degree_le_1024_of_depth_ten (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial) (hd : C.depth ≤ 10) :
    (polyEval F n C).totalDegree ≤ 1024 := by
  have h := degree_le_of_depth F n C hWF hmod
  have h1024 : (1024 : Nat) = 2 ^ 10 := by norm_num
  have h2 : 2 ^ C.depth ≤ 1024 := by
    rw [h1024]
    exact Nat.pow_le_pow_right (by norm_num) hd
  omega

/-! ## §7 与 restriction 的接口 -/

/-- **ACC⁰ 的随机限制界**：设 `C` 是深度 `depth` 的 `ModTrivial` 电路，其输出多项式
    非零。则使整条直线限制 `t ↦ P(y + t·z)` 恒为零的方向 `z` 占 `F^n` 的比例
    ≤ `2^depth / |F|`。

    这条定理是 §6 与 `RestrictionGeneric.restriction_generic` 的**组合**：
    低次性（`degree_le_of_depth`）把 `totalDegree` 换成 `2^depth`，
    Schwartz–Zippel 再把次数换成概率。 -/
theorem acc0_restriction_bound (n : Nat) [Fintype F] [DecidableEq F]
    (C : Circuit) (hWF : C.WellFormed) (hmod : C.ModTrivial)
    (hne : polyEval F n C ≠ 0) (y : Fin n → F) :
    ((Finset.univ.filter (fun z : Fin n → F => linePoly (polyEval F n C) y z = 0)).card : ℚ≥0)
        / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ ((2 ^ C.depth : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
  have h1 := RestrictionGeneric.restriction_generic (F := F) (n := n) (polyEval F n C) hne y
  have h2 : ((polyEval F n C).totalDegree : ℚ≥0) ≤ ((2 ^ C.depth : ℕ) : ℚ≥0) := by
    exact_mod_cast degree_le_of_depth F n C hWF hmod
  have h3 : ((polyEval F n C).totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0)
      ≤ ((2 ^ C.depth : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
    gcongr
  exact le_trans h1 h3

/-! ## §8 近似多项式接口（显式下一步） -/

/-- **近似多项式**：一个次数 ≤ `deg` 的多项式，与目标函数在坏集 `badSet` 外逐点相等。

    这正是 `SelfCorrection.lean` 里的 `Ã`/`B` 结构（`agrees` 就是那里的 `hB`），
    也是 CKK/Williams 低次近似那一步要产出的对象：对 `MOD_m`（m ≥ 2）没有精确
    低次多项式，只有「坏集很小」的近似多项式。 -/
structure ApproximatingPoly (n : Nat) (F : Type*) [Field F]
    (target : (Fin n → F) → F) where
  poly : MvPolynomial (Fin n) F
  deg : Nat
  degree_le : poly.totalDegree ≤ deg
  badSet : Finset (Fin n → F)
  agrees : ∀ x, x ∉ badSet → MvPolynomial.eval x poly = target x

/-- 精确多项式是坏集为空的特例（`ModTrivial` 电路就是这种情形）。 -/
def ApproximatingPoly.ofExact {n : Nat} {F : Type*} [Field F]
    (P : MvPolynomial (Fin n) F) (d : Nat) (h : P.totalDegree ≤ d) :
    ApproximatingPoly n F (fun x => MvPolynomial.eval x P) where
  poly := P
  deg := d
  degree_le := h
  badSet := ∅
  agrees := by intro x _; rfl

/-- **近似 + 自校正**：给定 `ApproximatingPoly`（次数 `deg`、坏集 `badSet`），
    `RestrictionGeneric.selfCorrection_random` 直接给出失败概率界
    `(deg+1)/|F| + (deg+1)·#badSet/|F|^n`。

    这就是「低次近似」这一层的**消费者**：本文件只提供接口，不构造近似多项式。 -/
theorem approximation_self_corrects (n : Nat) [Fintype F] [DecidableEq F]
    {target : (Fin n → F) → F} (A : ApproximatingPoly n F target) (y : Fin n → F)
    (hcard : A.deg + 1 ≤ Fintype.card F) :
    ((RestrictionGeneric.badTuples A.badSet y A.deg).card : ℚ≥0)
        / (((RestrictionGeneric.bigTs (F := F) A.deg).card : ℚ≥0)
            * (((Fintype.card F) ^ n : ℕ) : ℚ≥0))
      ≤ ((A.deg + 1 : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0)
          + ((A.deg + 1 : ℕ) : ℚ≥0)
            * ((A.badSet.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)) := by
  have h := (RestrictionGeneric.selfCorrection_random (P := A.poly) (d := A.deg)
    A.degree_le target A.badSet (fun x hx => (A.agrees x hx).symm) y hcard
    (le_refl ((A.badSet.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)))).1
  simpa using h

/-! ## §9 诚实边界与缺口证据 -/

/-- **占位符确实不对**：`MOD_0` 在 Lean 4 里是「一个 `true` 都没有」（因为
    `Nat.mod_zero : a % 0 = a`），空参数时它输出 `true`；而 `polyOfGate` 对
    `k ≠ 1` 一律给 `0`。所以 `0 ≠ bit true = 1`：`ModTrivial` 这个限制是
    **实质性的**，不是装饰。 -/
theorem mod_placeholder_gap :
    MvPolynomial.eval (Fin.elim0 : Fin 0 → F)
        (polyOfGate F 0 [] (Gate.mod 0 []))
      ≠ bit (F := F) ((Gate.mod 0 []).eval ([] : List Bool) ([] : List Bool)) := by
  simp [polyOfGate, Gate.eval, bit]

/-- `2^10` 的具体数值（供报告引用）。 -/
theorem two_pow_ten : (2 : Nat) ^ 10 = 1024 := by norm_num

#print axioms eval_polyOfGate
#print axioms eval_polyEval
#print axioms degree_le_of_depth
#print axioms acc0_restriction_bound
#print axioms approximation_self_corrects
#print axioms mod_placeholder_gap

end ACC0Algebraize

end PvsNP
