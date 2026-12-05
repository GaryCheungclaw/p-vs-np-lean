/-
  PvsNP/ACC0ModBinary.lean  —  S2-lite：门集扩到「二元 MOD₂」的接口背书（不做最终装配）

  §1 `Gate.ModBinary` / `Circuit.ModBinary`：`mod 2 args` 只在 `args.length = 2` 时收
     （变长 MOD₂ 的次数 = arity，不挡住它 `2 * D` 界就会假）；其余 mod 门仍要求 `k = 1`。
     §4 的 `example` 当场验：收 `mod 2 [0,1]`、拒 `mod 2 [0,1,2]`、收 `mod 1 []`。
  §2 `polyOfGateB`：只给 `.mod 2 [a,b]` 写真式子，其余委托已机检的 `polyOfGate`。
  §3 交付：`EvalPolyOfGateB`（门级语义）、`GateDegreeB`（门级次数 ≤ 2D）、`bit_xor` 桥。

  两条口径（对计划书的两处修正/澄清）：
  * 本语法 `mod 2` 的语义是「真值个数 ≡ 0 (mod 2)」（偶校验），所以 arity-2 门多项式是
    `1 - (x + y - 2xy)`；计划书的 `x + y - 2xy` 是奇校验（XOR），即 `bit_xor` 桥。
  * 门级 `2 * D` 界不需要 `(2 : F) ≠ 0`（char 2 时两项退化成 `x + y`，在立方体上仍是
    XOR / 偶校验）。`(2 : F) ≠ 0` 只在下界侧才需要，属 S1 的账。

  不做：`Acc0NoParityOfDepthXor` 最终装配；不改任何现有 `.lean`。
  编译：`lake env lean PvsNP/ACC0ModBinary.lean`，零 sorry / 零 axiom。
-/

import PvsNP.ACC0Algebraize

set_option autoImplicit false

namespace PvsNP

open PvsNP.ACC0Syntax
open PvsNP.ACC0Algebraize

/-! ## §1 谓词：只收「二元」的 MOD₂ -/

namespace ACC0Syntax

/-- **S2 谓词**。`mod 2 args` 要求 `args.length = 2`（变长的 MOD₂ 次数 = arity，
放进来 `2 * D` 就假了，见 `ACC0XorScratch` §1(b)）；其余 mod 门仍要求 `k = 1`。 -/
def Gate.ModBinary : Gate → Prop
  | .mod 2 args => args.length = 2
  | .mod k _ => k = 1
  | _ => True

/-- 电路里所有门都在 `ModBinary` 片段内。 -/
def Circuit.ModBinary (C : Circuit) : Prop := ∀ nd ∈ C.nodes, nd.gate.ModBinary

@[simp] theorem Gate.modBinary_inp (i : Nat) : (Gate.inp i).ModBinary := trivial

@[simp] theorem Gate.modBinary_const (b : Bool) : (Gate.const b).ModBinary := trivial

@[simp] theorem Gate.modBinary_and (a b : Nat) : (Gate.and a b).ModBinary := trivial

@[simp] theorem Gate.modBinary_or (a b : Nat) : (Gate.or a b).ModBinary := trivial

@[simp] theorem Gate.modBinary_not (a : Nat) : (Gate.not a).ModBinary := trivial

/-- `mod 2` 分支的判别式。 -/
@[simp] theorem Gate.modBinary_mod_two (args : List Nat) :
    (Gate.mod 2 args).ModBinary ↔ args.length = 2 := by
  simp [Gate.ModBinary]

/-- `ModBinary` 在 MOD 门上的完整判别式。 -/
theorem Gate.modBinary_mod_iff (k : Nat) (args : List Nat) :
    (Gate.mod k args).ModBinary ↔ (k = 2 ∧ args.length = 2) ∨ k = 1 := by
  rcases k with _ | _ | _ | k
  · simp [Gate.ModBinary]
  · simp [Gate.ModBinary]
  · simp [Gate.ModBinary]
  · have h1 : k + 3 ≠ 2 := by omega
    simp [Gate.ModBinary, h1]

/-- `mod 0` 被拒（`k = 1` 不成立）。 -/
theorem Gate.not_modBinary_zero (args : List Nat) :
    ¬ (Gate.mod 0 args).ModBinary := by
  rw [Gate.modBinary_mod_iff]
  rintro (⟨h, -⟩ | h) <;> omega

end ACC0Syntax

/-! ## §2 门多项式 `polyOfGateB` -/

section Poly

variable {F : Type*} [Field F]

/-- **门多项式（ModBinary 版）**。

`mod 2 [a,b]` 的语义是「两个真值个数 ≡ 0 (mod 2)」（偶校验），
在 `{0,1}²` 上的多线性表示是 `1 - (x + y - 2xy)`（次数 2，与 AND/OR 同阶）。
其余门一律委托 `polyOfGate`（`k = 1` 分支正确，且不需要重证）。 -/
noncomputable def polyOfGateB (n : Nat) (P : List (MvPolynomial (Fin n) F)) :
    Gate → MvPolynomial (Fin n) F
  | .mod 2 [a, b] =>
      1 - (P.getD a 0 + P.getD b 0 - 2 * (P.getD a 0 * P.getD b 0))
  | g => polyOfGate F n P g

end Poly

/-! ## §3 三条交付签名 -/

section Signatures

variable {F : Type*} [Field F]

/-- **奇校验（XOR）的 0/1 恒等式**：`bit (a != b) = x + y - 2xy`。
    这就是计划书里 `x + y - 2xy` 的准确位置——对 `Gate.mod 2` 它是补，
    对 `Bool.xor` 它才是本式。任意域成立，不需要 `(2 : F) ≠ 0`。 -/
theorem bit_xor (a b : Bool) :
    bit (F := F) (a != b) = bit a + bit b - 2 * (bit a * bit b) := by
  cases a <;> cases b <;> simp [bit]
  all_goals ring

/-- `Gate.mod 2 [a,b]` 的求值化成「两个 0/1 之和 % 2 = 0」。 -/
theorem Gate.eval_mod_two (x vals : List Bool) (a b : Nat) :
    (Gate.mod 2 [a, b]).eval x vals =
      decide (((if vals.getD a false then 1 else 0)
        + (if vals.getD b false then 1 else 0)) % 2 = 0) := by
  simp [Gate.eval]

/-- **偶校验的 0/1 恒等式**：`bit (even a b) = 1 - (x + y - 2xy)`。 -/
theorem bit_mod_two_pair (a b : Bool) :
    bit (F := F) (decide (((if a = true then 1 else 0) + (if b = true then 1 else 0)) % 2 = 0))
      = 1 - (bit a + bit b - 2 * (bit a * bit b)) := by
  cases a <;> cases b <;> simp [bit]
  all_goals ring

/-- `args.length = 2` 时 `args` 就是 `[a,b]`。 -/
theorem eq_pair_of_length_two {args : List Nat} (h : args.length = 2) :
    ∃ a b, args = [a, b] := by
  cases args with
  | nil => simp at h
  | cons a as =>
      cases as with
      | nil => simp at h
      | cons b bs =>
          cases bs with
          | nil => exact ⟨a, b, rfl⟩
          | cons c cs => simp at h

/-- `eval` 把 `1 - (p + q - 2pq)` 送到域里的同一形状（不需要 `2 ≠ 0`）。 -/
theorem eval_mod_two_poly (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (vals : List Bool) (v : Fin n → F) (a b : Nat)
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false)) :
    MvPolynomial.eval v
        (1 - (P.getD a 0 + P.getD b 0 - 2 * (P.getD a 0 * P.getD b 0)))
      = 1 - (bit (vals.getD a false) + bit (vals.getD b false)
          - 2 * (bit (vals.getD a false) * bit (vals.getD b false))) := by
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_mul,
    MvPolynomial.eval_ofNat, hP a, hP b]
  rw [← MvPolynomial.C_1, MvPolynomial.eval_C]

/-- `k ≠ 2` 时，`polyOfGateB` 在 `mod k args` 上就是 `polyOfGate`（定义里的兜底分支）。 -/
theorem polyOfGateB_mod_of_ne_two {k : Nat} (hk : k ≠ 2)
    (n : Nat) (P : List (MvPolynomial (Fin n) F)) (args : List Nat) :
    polyOfGateB n P (Gate.mod k args) = polyOfGate F n P (Gate.mod k args) := by
  rcases k with _ | _ | _ | k
  · rfl
  · rfl
  · simp at hk
  · rfl

/-- **交付 1：门级语义**。`ModBinary` 门上，多项式求值 = 布尔真值的 0/1 嵌入。
    （对应侦察稿里的 Prop 存根 `EvalPolyOfGateB`。） -/
theorem EvalPolyOfGateB (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (x vals : List Bool) (v : Fin n → F) (g : Gate)
    (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false))
    (hg : g.ModBinary) :
    MvPolynomial.eval v (polyOfGateB n P g) = bit (g.eval x vals) := by
  cases g with
  | inp i => simpa [polyOfGateB] using eval_polyOfGate (F := F) n P x vals v (Gate.inp i) hx hv hP trivial
  | const b => simpa [polyOfGateB] using eval_polyOfGate (F := F) n P x vals v (Gate.const b) hx hv hP trivial
  | and a b => simpa [polyOfGateB] using eval_polyOfGate (F := F) n P x vals v (Gate.and a b) hx hv hP trivial
  | or a b => simpa [polyOfGateB] using eval_polyOfGate (F := F) n P x vals v (Gate.or a b) hx hv hP trivial
  | not a => simpa [polyOfGateB] using eval_polyOfGate (F := F) n P x vals v (Gate.not a) hx hv hP trivial
  | mod k args =>
      by_cases hk2 : k = 2
      · subst hk2
        obtain ⟨a, b, rfl⟩ := eq_pair_of_length_two (hg : args.length = 2)
        rw [polyOfGateB, Gate.eval_mod_two,
          bit_mod_two_pair (vals.getD a false) (vals.getD b false)]
        exact eval_mod_two_poly n P vals v a b hP
      · have hk1 : k = 1 := by
          rcases (Gate.modBinary_mod_iff k args).mp hg with ⟨h, -⟩ | h
          · exact absurd h hk2
          · exact h
        rw [polyOfGateB_mod_of_ne_two hk2 n P args]
        exact eval_polyOfGate (F := F) n P x vals v (Gate.mod k args) hx hv hP
          (show (Gate.mod k args).ModTrivial from hk1)

/-- 标量 2 不抬高次数（系数不影响 `totalDegree`）。 -/
theorem totalDegree_two_mul_le {n : Nat} (q : MvPolynomial (Fin n) F) :
    (2 * q).totalDegree ≤ q.totalDegree := by
  calc (2 * q).totalDegree
      ≤ (2 : MvPolynomial (Fin n) F).totalDegree + q.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = q.totalDegree := by
        rw [show (2 : MvPolynomial (Fin n) F) = MvPolynomial.C (2 : F) from rfl,
          MvPolynomial.totalDegree_C]
        omega

/-- **偶校验多项式的次数**：两项次数 ≤ D、`1 ≤ D` ⇒ `1 - (p + q - 2pq)` 次数 ≤ 2D。 -/
theorem totalDegree_mod_two_pair {n : Nat} (p q : MvPolynomial (Fin n) F) (D : Nat)
    (hD : 1 ≤ D) (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) :
    (1 - (p + q - 2 * (p * q))).totalDegree ≤ 2 * D := by
  have hpq : (p * q).totalDegree ≤ 2 * D := by
    calc (p * q).totalDegree ≤ p.totalDegree + q.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ D + D := Nat.add_le_add hp hq
      _ = 2 * D := by omega
  have h2 : (2 * (p * q)).totalDegree ≤ 2 * D :=
    Nat.le_trans (totalDegree_two_mul_le (p * q)) hpq
  have hsum : (p + q).totalDegree ≤ 2 * D := by
    calc (p + q).totalDegree ≤ max p.totalDegree q.totalDegree :=
          MvPolynomial.totalDegree_add _ _
      _ ≤ 2 * D := Nat.max_le.mpr
          ⟨Nat.le_trans hp (by omega), Nat.le_trans hq (by omega)⟩
  have hinner : (p + q - 2 * (p * q)).totalDegree ≤ 2 * D := by
    calc (p + q - 2 * (p * q)).totalDegree
        ≤ max (p + q).totalDegree (2 * (p * q)).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 2 * D := Nat.max_le.mpr ⟨hsum, h2⟩
  calc (1 - (p + q - 2 * (p * q))).totalDegree
      ≤ max (1 : MvPolynomial (Fin n) F).totalDegree
          (p + q - 2 * (p * q)).totalDegree :=
        MvPolynomial.totalDegree_sub _ _
    _ ≤ 2 * D := Nat.max_le.mpr ⟨by simp, hinner⟩

/-- **交付 2：门级次数**。所有被引用多项式次数 ≤ D（`1 ≤ D`）时，
    `ModBinary` 门的次数 ≤ 2D。应用时取 D = 电路门数即得「D 为门数」的读法。
    （对应侦察稿里的 Prop 存根 `GateDegreeB`。） -/
theorem GateDegreeB (n D : Nat) (P : List (MvPolynomial (Fin n) F)) (g : Gate)
    (hD : 1 ≤ D) (hg : g.ModBinary)
    (hP : ∀ i ∈ g.refs, (P.getD i 0).totalDegree ≤ D) :
    (polyOfGateB n P g).totalDegree ≤ 2 * D := by
  cases g with
  | inp i => simpa [polyOfGateB] using totalDegree_polyOfGate_le (F := F) n P (Gate.inp i) trivial D hD hP
  | const b => simpa [polyOfGateB] using totalDegree_polyOfGate_le (F := F) n P (Gate.const b) trivial D hD hP
  | and a b => simpa [polyOfGateB] using totalDegree_polyOfGate_le (F := F) n P (Gate.and a b) trivial D hD hP
  | or a b => simpa [polyOfGateB] using totalDegree_polyOfGate_le (F := F) n P (Gate.or a b) trivial D hD hP
  | not a => simpa [polyOfGateB] using totalDegree_polyOfGate_le (F := F) n P (Gate.not a) trivial D hD hP
  | mod k args =>
      by_cases hk2 : k = 2
      · subst hk2
        obtain ⟨a, b, rfl⟩ := eq_pair_of_length_two (hg : args.length = 2)
        rw [polyOfGateB]
        exact totalDegree_mod_two_pair (P.getD a 0) (P.getD b 0) D hD
          (hP a (by simp [Gate.refs])) (hP b (by simp [Gate.refs]))
      · have hk1 : k = 1 := by
          rcases (Gate.modBinary_mod_iff k args).mp hg with ⟨h, -⟩ | h
          · exact absurd h hk2
          · exact h
        rw [polyOfGateB_mod_of_ne_two hk2 n P args]
        exact totalDegree_polyOfGate_le (F := F) n P (Gate.mod k args)
          (show (Gate.mod k args).ModTrivial from hk1) D hD hP

end Signatures

/-! ## §4 非平凡实例与具体数值（护栏） -/

/-- 收：二元 `mod 2`。 -/
example : Gate.ModBinary (Gate.mod 2 [0, 1]) := rfl

/-- 拒：三元 `mod 2`（次数 = arity = 3，`2 * D` 会假）。 -/
example : ¬ Gate.ModBinary (Gate.mod 2 [0, 1, 2]) := by simp [Gate.ModBinary]

/-- 收：`mod 1 []`（平凡 MOD₁）。 -/
example : Gate.ModBinary (Gate.mod 1 []) := rfl

/-- 拒：`mod 0`。 -/
example : ¬ Gate.ModBinary (Gate.mod 0 [0, 1]) := Gate.not_modBinary_zero [0, 1]

/-- 具体数值：二元偶校验门多项式在「两个输入全 1」处求值为 `1`
    （真值个数 2 为偶数，门输出 true）。旧占位符 `polyOfGate` 在这里给 `0`。 -/
example : MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))
    (polyOfGateB (F := ℚ) 2 [MvPolynomial.X 0, MvPolynomial.X 1]
      (Gate.mod 2 [0, 1])) = 1 := by
  simp only [polyOfGateB, MvPolynomial.eval_sub, MvPolynomial.eval_add,
    MvPolynomial.eval_mul,
    show (2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (2 : ℚ) from rfl,
    MvPolynomial.eval_C]
  rw [← MvPolynomial.C_1, MvPolynomial.eval_C]
  norm_num

/-- 与旧占位符的具体 `≠`：新多项式在该点给 1，旧 `polyOfGate` 给 0。 -/
example : MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))
    (polyOfGateB (F := ℚ) 2 [MvPolynomial.X 0, MvPolynomial.X 1]
      (Gate.mod 2 [0, 1]))
    ≠ MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))
      (polyOfGate (F := ℚ) 2 [MvPolynomial.X 0, MvPolynomial.X 1]
        (Gate.mod 2 [0, 1])) := by
  simp only [polyOfGateB, polyOfGate, MvPolynomial.eval_sub, MvPolynomial.eval_add,
    MvPolynomial.eval_mul,
    show (2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (2 : ℚ) from rfl,
    MvPolynomial.eval_C]
  rw [← MvPolynomial.C_1, MvPolynomial.eval_C]
  norm_num

end PvsNP
