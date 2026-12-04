/-
  PvsNP/ACC0ModThreeSmall.lean  —  E37

  E18 (`ACC0ModExact.lean`) 把 `Gate.ModExact` 定在 k ∈ {0,1}（NOR / 恒真），
  k ≥ 2 仍是占位符 0。本文件补上**第一块 k = 3 的真结果**，并且只补到
  元数 ≤ 2 —— 因为在这一区域 MOD_3 根本不是新函数：

  * 元数 1：true 计数 ∈ {0,1}，只有 0 满足 `% 3 = 0` ⇒ `MOD_3(x) = NOT x`；
  * 元数 2：true 计数 ∈ {0,1,2}，只有 0 满足 ⇒ `MOD_3(x,y) = NOR(x,y)`，
    多项式 `1 - a - b + a*b`。

  于是 k = 3（元数 ≤ 2）与 k = 0 的**多项式完全一致**。这正说明 E18 里
  「m ≥ 3 才难」的边界来自**元数**，不是模数：模数换成 3 在 arity ≤ 2 上
  不产生任何新多项式；真正的困难从 arity ≥ 3 开始（§5 有机器见证）。

  ## 已证（零 sorry / 零 axiom，全部机器检查）

  * §2 `eval_modThreeSmall_arity1` / `_arity2`：与 `norPoly` 求值一致，
    并且 `norPoly_unary_eq_notPoly` / `norPoly_two` 给出显式多项式形式；
  * §3 `Gate.ModThreeSmallExact` + `polyOfGate3` + `eval_polyOfGate3`：
    门级语义一致从 k ∈ {0,1} 扩到 k ∈ {0,1} ∪ {(3, arity ≤ 2)}；
  * §5 `modThree_arity3_not_nor`：arity 3 时 NOR 表示**失效**（全 1 赋值下
    NOR 给 0、MOD_3 给 1），所以边界确实在元数 ≥ 3。

  ## 未做（明说，不冒充）

  * arity ≥ 3 的 MOD_3 精确低次表示：未给出，也不假装能给出；
  * 没有重做 `polyVals` / 深度次数账本（E15/E18 的记账可原样复用）。
-/

import PvsNP.ACC0ModExact

set_option autoImplicit false

namespace PvsNP

/-! ## §0a 语法侧：`ModThreeSmallExact`（k = 0 / 1 / (3, arity ≤ 2)） -/

namespace ACC0Syntax

/-- 「这个 MOD 门在可精确代数化的范围内」：k = 0（NOR）、k = 1（恒真）、
    或 k = 3 且元数 ≤ 2（此时 MOD_3 恰好是 NOR）。 -/
def Gate.ModThreeSmallExact : Gate → Prop
  | .mod k args => k = 0 ∨ k = 1 ∨ (k = 3 ∧ args.length ≤ 2)
  | _ => True

end ACC0Syntax

namespace ACC0ModThreeSmall

open ACC0Syntax
open ACC0ModExact
open ACC0Algebraize

variable {F : Type*} [Field F]

/-! ## §1 计数、MOD_3 小元数函数、基本不等式 -/

/-- `args` 中在 `vals` 下取 true 的个数（与 `Gate.eval` 的 mod 分支同一个折）。 -/
def trueCount (vals : List Bool) (args : List Nat) : Nat :=
  (args.map (fun i => if vals.getD i false then 1 else 0)).foldr (· + ·) 0

/-- 计数不超过参数个数。 -/
theorem trueCount_le_length (vals : List Bool) : ∀ args : List Nat,
    trueCount vals args ≤ args.length
  | [] => by simp [trueCount]
  | i :: rest => by
      have ih := trueCount_le_length vals rest
      have hc : (if vals.getD i false then 1 else 0) ≤ 1 := by
        split <;> omega
      calc trueCount vals (i :: rest)
          = (if vals.getD i false then 1 else 0) + trueCount vals rest := by
            simp [trueCount]
        _ ≤ 1 + rest.length := Nat.add_le_add hc ih
        _ = (i :: rest).length := by simp; omega

/-- **元数 ≤ 2 时的 MOD_3**：true 计数 `% 3 = 0`。
    （计数只可能是 0/1/2，所以它等价于「计数 = 0」。） -/
def modThreeSmall (count : Nat) : Bool := decide (count % 3 = 0)

/-- 计数 ≤ 2 时，`MOD_3` 的 0/1 嵌入就是「计数 = 0」的指示函数。 -/
theorem bit_modThreeSmall_of_le_two {c : Nat} (h : c ≤ 2) :
    bit (F := F) (modThreeSmall c) = if c = 0 then (1 : F) else 0 := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> simp [modThreeSmall, bit]

/-- `norPoly` 求值的 `trueCount` 形式（E18 `eval_norPoly` 的改写）。 -/
theorem eval_norPoly' (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (vals : List Bool) (v : Fin n → F)
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false))
    (args : List Nat) :
    MvPolynomial.eval v (norPoly n P args)
      = if trueCount vals args = 0 then (1 : F) else 0 := by
  simpa [trueCount] using eval_norPoly (F := F) n P vals v hP args

/-! ## §2 arity 1 / arity 2：与 NOR（= 显式多项式）一致 -/

/-- 一元 NOR 就是 NOT：`(1 - a)`。 -/
theorem norPoly_unary_eq_notPoly (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (a : Nat) :
    norPoly n P [a] = 1 - P.getD a 0 := by
  simp [norPoly]

/-- **arity 1**：`MOD_3` 的多项式求值 = `modThreeSmall (计数)` 的 0/1 嵌入。 -/
theorem eval_modThreeSmall_arity1 (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (vals : List Bool) (v : Fin n → F)
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false))
    (a : Nat) :
    MvPolynomial.eval v (norPoly n P [a])
      = bit (F := F) (modThreeSmall (trueCount vals [a])) := by
  have hle : trueCount vals [a] ≤ 2 := by
    have h : trueCount vals [a] ≤ 1 := by
      simpa using trueCount_le_length vals [a]
    omega
  rw [eval_norPoly' n P vals v hP [a], bit_modThreeSmall_of_le_two hle]

/-- **arity 2**：`MOD_3` 的多项式求值 = `modThreeSmall (计数)` 的 0/1 嵌入。 -/
theorem eval_modThreeSmall_arity2 (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (vals : List Bool) (v : Fin n → F)
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false))
    (a b : Nat) :
    MvPolynomial.eval v (norPoly n P [a, b])
      = bit (F := F) (modThreeSmall (trueCount vals [a, b])) := by
  have hle : trueCount vals [a, b] ≤ 2 := by
    have h : trueCount vals [a, b] ≤ 2 := by
      simpa using trueCount_le_length vals [a, b]
    omega
  rw [eval_norPoly' n P vals v hP [a, b], bit_modThreeSmall_of_le_two hle]

/-- arity 2 的显式多项式形式（与 E18 `norPoly_two` 对齐）：
    `1 - a - b + a*b`。 -/
theorem eval_modThreeSmall_arity2_explicit
    (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (vals : List Bool) (v : Fin n → F)
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false))
    (a b : Nat) :
    MvPolynomial.eval v (norPoly n P [a, b])
      = 1 - bit (vals.getD a false) - bit (vals.getD b false)
          + bit (vals.getD a false) * bit (vals.getD b false) := by
  rw [norPoly_two]
  simp only [map_add, map_sub, map_mul, map_one, hP a, hP b]

/-! ## §3 门级：`ModThreeSmallExact` 与 `polyOfGate3` -/

/-- 门多项式（E37 版）：在 E18 `polyOfGate'` 基础上只多认 `k = 3 ∧ arity ≤ 2`，
    其多项式**就是** `norPoly`（与 `k = 0` 完全同一份）。 -/
noncomputable def polyOfGate3 (n : Nat) (P : List (MvPolynomial (Fin n) F)) :
    Gate → MvPolynomial (Fin n) F
  | .mod k args =>
      match k with
      | 0 => norPoly n P args
      | 1 => 1
      | 3 => if args.length ≤ 2 then norPoly n P args else 0
      | _ => 0
  | g => polyOfGate' n P g

/-- 门级语义一致：在 `ModThreeSmallExact` 片段上，多项式求值 = 布尔真值的 0/1 嵌入。 -/
theorem eval_polyOfGate3 (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (x vals : List Bool) (v : Fin n → F) (g : Gate)
    (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false))
    (hg : g.ModThreeSmallExact) :
    MvPolynomial.eval v (polyOfGate3 n P g) = bit (g.eval x vals) := by
  cases g with
  | inp i =>
      simpa [polyOfGate3] using
        eval_polyOfGate' n P x vals v (.inp i) hx hv hP (trivial : (Gate.inp i).ModExact)
  | const b =>
      simpa [polyOfGate3] using
        eval_polyOfGate' n P x vals v (.const b) hx hv hP (trivial : (Gate.const b).ModExact)
  | and a b =>
      simpa [polyOfGate3] using
        eval_polyOfGate' n P x vals v (.and a b) hx hv hP (trivial : (Gate.and a b).ModExact)
  | or a b =>
      simpa [polyOfGate3] using
        eval_polyOfGate' n P x vals v (.or a b) hx hv hP (trivial : (Gate.or a b).ModExact)
  | not a =>
      simpa [polyOfGate3] using
        eval_polyOfGate' n P x vals v (.not a) hx hv hP (trivial : (Gate.not a).ModExact)
  | mod k args =>
      rcases hg with h0 | h1 | ⟨h3, hlen⟩
      · subst h0
        have hpoly : polyOfGate3 n P (Gate.mod 0 args) = norPoly n P args := by
          simp [polyOfGate3]
        have hev : (Gate.mod 0 args).eval x vals
            = decide (trueCount vals args = 0) := by
          simp [Gate.eval, trueCount, Nat.mod_zero]
        rw [hpoly, eval_norPoly' n P vals v hP args, hev, bit_decide]
      · subst h1
        have hpoly : polyOfGate3 n P (Gate.mod 1 args) = 1 := by
          simp [polyOfGate3]
        have hev : (Gate.mod 1 args).eval x vals = true := by
          simp [Gate.eval, Nat.mod_one]
        rw [hpoly, hev]
        simp [bit]
      · subst h3
        have hpoly : polyOfGate3 n P (Gate.mod 3 args) = norPoly n P args := by
          simp [polyOfGate3, hlen]
        have hev : (Gate.mod 3 args).eval x vals = modThreeSmall (trueCount vals args) := by
          simp [Gate.eval, trueCount, modThreeSmall]
        have hle : trueCount vals args ≤ 2 :=
          le_trans (trueCount_le_length vals args) hlen
        rw [hpoly, eval_norPoly' n P vals v hP args, hev, bit_modThreeSmall_of_le_two hle]

/-- 退化检查：门级定理在 k = 3、arity 2 上的具体实例。 -/
example : (Gate.mod 3 [0, 1]).ModThreeSmallExact := Or.inr (Or.inr ⟨rfl, by simp⟩)

/-- 残留边界：`ModThreeSmallExact` 不覆盖 arity ≥ 3 的 MOD_3。 -/
theorem modThree_arity3_not_exact :
    ¬ (Gate.mod 3 [0, 1, 2]).ModThreeSmallExact := by
  intro h
  rcases h with h0 | h1 | ⟨h3, hlen⟩
  · omega
  · omega
  · simp only [List.length_cons, List.length_nil] at hlen
    omega

/-! ## §4 与 E18 的接口：k = 0/1 上两份多项式相同 -/

/-- 在 k ∈ {0,1} 上，E37 的 `polyOfGate3` 与 E18 的 `polyOfGate'` 逐点相同
    （新增只碰 `k = 3`，没有动已验证分支）。 -/
theorem polyOfGate3_eq_polyOfGate'_of_modExact (n : Nat)
    (P : List (MvPolynomial (Fin n) F)) (g : Gate) (hg : g.ModExact) :
    polyOfGate3 n P g = polyOfGate' n P g := by
  cases g with
  | inp i => rfl
  | const b => rfl
  | and a b => rfl
  | or a b => rfl
  | not a => rfl
  | mod k args =>
      rcases hg with h0 | h1
      · subst h0; rfl
      · subst h1; rfl

/-! ## §5 边界见证：arity 3 时 NOR 表示失效 -/

/-- **机器见证**：三个输入全 true 时，`MOD_3` 输出 true（计数 3 % 3 = 0），
    而 NOR 多项式 `∏(1 - Xᵢ)` 在该赋值下是 0。所以 arity ≥ 3 上
    「MOD_3 = NOR」不成立 —— 边界来自元数，不是模数。 -/
theorem modThree_arity3_not_nor :
    MvPolynomial.eval (fun _ : Fin 3 => (1 : F))
        (norPoly 3 [MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] [0, 1, 2])
      ≠ bit (F := F)
          ((Gate.mod 3 [0, 1, 2]).eval ([] : List Bool) [true, true, true]) := by
  simp [norPoly, Gate.eval, bit]

/-! ## §6 机器检查日志（`#print axioms`：应全部为「无 axiom」） -/

#print axioms ACC0ModThreeSmall.eval_modThreeSmall_arity1
#print axioms ACC0ModThreeSmall.eval_modThreeSmall_arity2
#print axioms ACC0ModThreeSmall.eval_polyOfGate3
#print axioms ACC0ModThreeSmall.modThree_arity3_not_nor
#print axioms ACC0ModThreeSmall.modThree_arity3_not_exact

end ACC0ModThreeSmall

end PvsNP
