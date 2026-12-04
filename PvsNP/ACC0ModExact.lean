/-
  PvsNP/ACC0ModExact.lean  —  E18
  Williams 线：把 MOD 门的代数化从「k ≠ 1 一律占位符 0」推进到
  「k = 0 (NOR) 精确、k = 1 精确；k ≥ 2 明确立界 + 显式接口（未证）」

  ## §0 这个文件做了什么 / 没做什么

  ### 已证（全部机器检查，零 sorry / 零 axiom）

  * §1 `norPoly`：**任意元数** NOR 多项式 `∏ (1 - P i)`，以及
    - `norPoly_two`：二元时恰是 `1 - a - b + a*b`（任务卡要求的形式）；
    - `totalDegree_norPoly_le`：一般次数界 `len(args) * D`；
    - `totalDegree_norPoly_two_le`：二元、每路次数 ≤ 1 ⇒ 次数 ≤ 2
      （所以 MOD_0 门**不需要** E15 的 `2^depth` 粗界）。
  * §2 `eval_polyOfGate'_mod_one`：`MOD_1` 恒真，与 `bit` 一致（无任何前提，
    与 §1 的 NOR 形成对照）。
  * §3 `polyOfGate'` + `Gate.ModExact`（k = 0 或 k = 1）+ 统一的
    `eval_polyOfGate'`：所有非 MOD 门与 `MOD_0` / `MOD_1` 上，
    多项式求值 = 布尔真值的 0/1 嵌入。
  * §4 **关掉 E15 的缺口（k = 0 情形）**：`mod_zero_gap_closed` 给出与
    E15 `mod_placeholder_gap` 同形状的**等式**（特别是空参数 `mod 0 []`，
    E15 的缺口正是出现在这里）；`mod_zero_E15_gap_vs_fix` 并列展示
    E15 版给 0、修正版给 1。
  * §5 二元 NOR 真值表四行，多项式求值逐行机器检查。
  * §6 m ≥ 2 的**已证**部分与**未做**部分分开：
    - 已证 `mod_two_empty_placeholder_gap`：E15 的占位符对 `MOD_2` 也错
      （不是只有 k = 0 一处问题）；
    - 已证 `mod_ge_three_binary_nor`：m ≥ 3 的**二元** MOD 门其实恰好是 NOR
      （所以「m ≥ 2 一律不可能」这个说法是错的，必须限定元数）；
    - 已证 `mod_ge_three_binary_not_handled`：本文件的 `polyOfGate'` 对 k ≥ 2
      仍返回占位符 0，**这是残留缺口**（见 §7）。

  ### 未证（显式接口 / 目标命题，绝不冒充定理）

  * `ModTwoDegreeLowerBound`：MOD_2 的精确表示次数下界 `n`（特征 ≠ 2，
    标准 Möbius/系数论证）——本文件只把它**定义成一个 Prop**，
    **没有证明**，也没有 `axiom` 它。
  * `CKKModApproxInput`：接 CKK 近似路线所需的全部输入（近似多项式、
    次数界、坏集误差界）作为 structure 字段列出，**不实现构造**。

  ### 残留缺口（§7 有完整清单）

  * `polyOfGate'` 只对 k ∈ {0,1} 精确；k ≥ 2 仍是 0，且 `mod_ge_three_binary_not_handled`
    机器证明了这个占位符在具体赋值上确实出错。
  * 只做了门级/单门多项式；没有像 E15 那样重做 `polyVals` / 深度次数账本
    （本卡不要求，且 E15 的记账对 ModExact 片段可原样复用）。
-/

import PvsNP.ACC0Algebraize

set_option autoImplicit false

namespace PvsNP

/-! ## §0a 语法侧：`ModExact`（k = 0 或 k = 1） -/

namespace ACC0Syntax

/-- 「这个 MOD 门的模数在可精确代数化的范围内」：`k = 0`（NOR）或 `k = 1`（恒真）。

    注意 `k = 0` 在 Lean 4 里是 `a % 0 = a`，语义是「一个 true 都没有」，
    即 NOR；E15 的 `ModTrivial` 只收 `k = 1`，本文件把 `k = 0` 也收进来。 -/
def Gate.ModExact : Gate → Prop
  | .mod k _ => k = 0 ∨ k = 1
  | _ => True

@[simp] theorem Gate.modExact_inp (i : Nat) : (Gate.inp i).ModExact := trivial

@[simp] theorem Gate.modExact_const (b : Bool) : (Gate.const b).ModExact := trivial

@[simp] theorem Gate.modExact_and (a b : Nat) : (Gate.and a b).ModExact := trivial

@[simp] theorem Gate.modExact_or (a b : Nat) : (Gate.or a b).ModExact := trivial

@[simp] theorem Gate.modExact_not (a : Nat) : (Gate.not a).ModExact := trivial

@[simp] theorem Gate.modExact_mod_zero (args : List Nat) :
    (Gate.mod 0 args).ModExact := Or.inl rfl

@[simp] theorem Gate.modExact_mod_one (args : List Nat) :
    (Gate.mod 1 args).ModExact := Or.inr rfl

end ACC0Syntax

namespace ACC0ModExact

open ACC0Syntax
open ACC0Algebraize

variable {F : Type*} [Field F]

/-! ## §1 NOR 多项式：任意元数 + 二元闭形式 + 次数 -/

/-- NOR 多项式：`args` 指向的每个多项式取 `1 - P`，全部相乘。
    空乘积 = 1（`NOR []` 恒真），二元时 = `(1-a)(1-b) = 1 - a - b + ab`。 -/
noncomputable def norPoly (n : Nat) (P : List (MvPolynomial (Fin n) F)) :
    List Nat → MvPolynomial (Fin n) F
  | [] => 1
  | i :: rest => (1 - P.getD i 0) * norPoly n P rest

/-- **NOR 多项式的求值**：在「`P` 的每个元素求值 = 对应布尔值的 0/1 嵌入」下，
    多项式求值 = 「计数是否为 0」的 0/1 嵌入。

    对**任意元数**成立：空参数给 1，任何一个 true 都给 0（因为出现因子 `1-1=0`）。 -/
theorem eval_norPoly (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (vals : List Bool) (v : Fin n → F)
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false)) :
    ∀ args : List Nat,
      MvPolynomial.eval v (norPoly n P args)
        = if ((args.map (fun i => if vals.getD i false then 1 else 0)).foldr (· + ·) 0 = 0)
            then (1 : F) else 0 := by
  intro args
  induction args with
  | nil => simp [norPoly]
  | cons i rest ih =>
      have hstep : MvPolynomial.eval v (norPoly n P (i :: rest))
          = (1 - bit (vals.getD i false)) * MvPolynomial.eval v (norPoly n P rest) := by
        simp only [norPoly, map_mul, map_sub, map_one, hP i]
      rw [hstep, ih]
      have hfold :
          (((i :: rest).map (fun i => if vals.getD i false then 1 else 0)).foldr (· + ·) 0)
            = (if vals.getD i false then 1 else 0)
              + ((rest.map (fun i => if vals.getD i false then 1 else 0)).foldr (· + ·) 0) :=
        rfl
      rw [hfold]
      cases hb : vals.getD i false with
      | false => simp [bit]
      | true => simp [bit]

/-- 二元 NOR 的闭形式：`(1-a)(1-b) = 1 - a - b + a*b`。 -/
theorem norPoly_two (n : Nat) (P : List (MvPolynomial (Fin n) F)) (a b : Nat) :
    norPoly n P [a, b] =
      1 - P.getD a 0 - P.getD b 0 + P.getD a 0 * P.getD b 0 := by
  simp only [norPoly]
  ring

/-- 一般次数界：每路次数 ≤ D（D ≥ 1）⇒ NOR 多项式次数 ≤ `len(args) * D`。 -/
theorem totalDegree_norPoly_le (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (args : List Nat) (D : Nat) (hD : 1 ≤ D)
    (hP : ∀ i ∈ args, (P.getD i 0).totalDegree ≤ D) :
    (norPoly n P args).totalDegree ≤ args.length * D := by
  induction args with
  | nil => simp [norPoly]
  | cons i rest ih =>
      have hi : (P.getD i 0).totalDegree ≤ D := hP i (by simp)
      have hrest : (norPoly n P rest).totalDegree ≤ rest.length * D :=
        ih (fun j hj => hP j (by simp [hj]))
      have hone : (1 - P.getD i 0).totalDegree ≤ D := by
        calc (1 - P.getD i 0).totalDegree
            ≤ max (1 : MvPolynomial (Fin n) F).totalDegree (P.getD i 0).totalDegree :=
              MvPolynomial.totalDegree_sub _ _
          _ ≤ D := by
              rw [MvPolynomial.totalDegree_one]
              exact max_le (by omega) hi
      calc (norPoly n P (i :: rest)).totalDegree
          = ((1 - P.getD i 0) * norPoly n P rest).totalDegree := by simp only [norPoly]
        _ ≤ (1 - P.getD i 0).totalDegree + (norPoly n P rest).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ D + rest.length * D := Nat.add_le_add hone hrest
        _ = (i :: rest).length * D := by
            rw [List.length_cons, Nat.add_mul, Nat.one_mul]
            omega

/-- **二元 MOD_0 的次数 ≤ 2**：每路次数 ≤ 1 时 `1 - a - b + a*b` 次数 ≤ 2。
    即 MOD_0 条件下不需要 `2^depth` 那种粗界（恒等式的次数增长是 2 倍，不是 2^d）。 -/
theorem totalDegree_norPoly_two_le (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (a b : Nat) (ha : (P.getD a 0).totalDegree ≤ 1)
    (hb : (P.getD b 0).totalDegree ≤ 1) :
    (norPoly n P [a, b]).totalDegree ≤ 2 := by
  have h := totalDegree_norPoly_le (F := F) n P [a, b] 1 (le_refl 1) (by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb)
  simpa using h

/-! ## §2 MOD_1：恒真，与 `bit` 一致（无前提的对照定理） -/

/-- `MOD_1` 恒真（`a % 1 = 0`），多项式是常数 `1`；这条对**任意**赋值成立，
    不需要任何「表对应」前提（与 §1 的 NOR 形成对照）。 -/
theorem eval_polyOfGate'_mod_one_placeholder_free
    (n : Nat) (P : List (MvPolynomial (Fin n) F)) (x vals : List Bool)
    (v : Fin n → F) (args : List Nat) :
    MvPolynomial.eval v
        (if (1 : Nat) = 0 then norPoly n P args else if (1 : Nat) = 1 then 1 else 0)
      = bit (F := F) ((Gate.mod 1 args).eval x vals) := by
  have hev : (Gate.mod 1 args).eval x vals = true := by
    simp [Gate.eval, Nat.mod_one]
  have hpoly : (if (1 : Nat) = 0 then norPoly n P args
      else if (1 : Nat) = 1 then 1 else (0 : MvPolynomial (Fin n) F)) = 1 := by
    simp
  rw [hpoly, hev]
  simp [bit]

/-! ## §3 修正版门多项式：`polyOfGate'` 与统一语义定理 -/

/-- **修正版门多项式**：与 E15 的 `polyOfGate` 逐分支相同，只有 `.mod` 分支出入：

    * `k = 0` ⇒ `norPoly`（NOR，精确）；
    * `k = 1` ⇒ `1`（恒真，精确）；
    * `k ≥ 2` ⇒ `0`（**仍是占位符**，见 §6/§7，不假装能做）。

    其余门（inp/const/and/or/not）与 E15 完全一致。 -/
noncomputable def polyOfGate' (n : Nat) (P : List (MvPolynomial (Fin n) F)) :
    Gate → MvPolynomial (Fin n) F
  | .inp i => if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0
  | .const b => MvPolynomial.C (bit (F := F) b)
  | .and a b => P.getD a 0 * P.getD b 0
  | .or a b => 1 - (1 - P.getD a 0) * (1 - P.getD b 0)
  | .not a => 1 - P.getD a 0
  | .mod k args => if k = 0 then norPoly n P args else if k = 1 then 1 else 0

/-- `bit (decide p) = if p then 1 else 0`。 -/
theorem bit_decide (p : Prop) [Decidable p] :
    bit (F := F) (decide p) = if p then (1 : F) else 0 := by
  by_cases h : p <;> simp [bit, h]

/-- **门级语义一致（修正版）**：在 `ModExact` 片段（k = 0 或 k = 1）上，
    多项式求值 = 布尔真值的 0/1 嵌入。前提与 E15 的 `eval_polyOfGate` 完全同形。 -/
theorem eval_polyOfGate' (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (x vals : List Bool) (v : Fin n → F) (g : Gate)
    (hx : x.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false))
    (hP : ∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false))
    (hg : g.ModExact) :
    MvPolynomial.eval v (polyOfGate' n P g) = bit (g.eval x vals) := by
  cases g with
  | inp i =>
      by_cases hi : i < n
      · simp only [polyOfGate', dite_eq_left hi, Gate.eval, MvPolynomial.eval_X, hv i hi]
      · have hxi : x.getD i false = false := getD_false_of_le x (by omega)
        simp only [polyOfGate', dite_eq_right hi, Gate.eval, hxi]
        simp [bit]
  | const b =>
      simp only [polyOfGate', Gate.eval]
      cases b <;> simp [bit]
  | and a b =>
      simp only [polyOfGate', Gate.eval]
      rw [MvPolynomial.eval_mul, hP a, hP b, ← bit_and]
  | or a b =>
      simp only [polyOfGate', Gate.eval]
      simp only [map_sub, map_mul, map_one, hP a, hP b, ← bit_or]
  | not a =>
      simp only [polyOfGate', Gate.eval]
      simp only [map_sub, map_one, hP a, ← bit_not]
  | mod k args =>
      rcases hg with h0 | h1
      · -- k = 0：NOR，精确
        subst h0
        have hpoly : polyOfGate' n P (Gate.mod 0 args) = norPoly n P args := by
          simp [polyOfGate']
        have hev : (Gate.mod 0 args).eval x vals
            = decide (((args.map (fun i => if vals.getD i false then 1 else 0)).foldr
                (· + ·) 0) = 0) := by
          simp [Gate.eval, Nat.mod_zero]
        rw [hpoly, hev, eval_norPoly n P vals v hP args, bit_decide]
      · -- k = 1：恒真，精确
        subst h1
        have hpoly : polyOfGate' n P (Gate.mod 1 args) = 1 := by
          simp [polyOfGate']
        have hev : (Gate.mod 1 args).eval x vals = true := by
          simp [Gate.eval, Nat.mod_one]
        rw [hpoly, hev]
        simp [bit]

/-- `MOD_1` 在修正版 `polyOfGate'` 下的语义一致（§2 的无前提版本，套上定义）。 -/
theorem eval_polyOfGate'_mod_one (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (x vals : List Bool) (v : Fin n → F) (args : List Nat) :
    MvPolynomial.eval v (polyOfGate' n P (Gate.mod 1 args))
      = bit (F := F) ((Gate.mod 1 args).eval x vals) := by
  have h := eval_polyOfGate'_mod_one_placeholder_free (F := F) n P x vals v args
  simpa [polyOfGate'] using h

/-- 在 `ModTrivial` 门（E15 的片段，只有 k = 1）上，修正版与 E15 版多项式**相同**：
    修正只在 k = 0 处生效，没有动任何已验证的分支。 -/
theorem polyOfGate'_eq_polyOfGate (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (g : Gate) (hg : g.ModTrivial) :
    polyOfGate' n P g = polyOfGate F n P g := by
  cases g with
  | inp i => rfl
  | const b => rfl
  | and a b => rfl
  | or a b => rfl
  | not a => rfl
  | mod k args =>
      have hk : k = 1 := hg
      subst hk
      simp [polyOfGate', polyOfGate]

/-! ## §4 关掉 E15 的占位符缺口（k = 0 情形） -/

/-- **E15 `mod_placeholder_gap` 的修正版**：同样的空参数 `MOD_0`，E15 的
    `polyOfGate` 给占位符 `0`（所以它证明了 `≠`），本文件的 `polyOfGate'` 给
    空乘积 `1`，与 `bit true = 1` **相等**。 -/
theorem mod_zero_gap_closed :
    MvPolynomial.eval (Fin.elim0 : Fin 0 → F) (polyOfGate' 0 [] (Gate.mod 0 []))
      = bit (F := F) ((Gate.mod 0 []).eval ([] : List Bool) ([] : List Bool)) := by
  have h := eval_polyOfGate' (F := F) 0 ([] : List (MvPolynomial (Fin 0) F))
    ([] : List Bool) ([] : List Bool) (Fin.elim0) (Gate.mod 0 [])
    rfl
    (by intro i hi; exact absurd hi (Nat.not_lt_zero i))
    (by intro j; simp)
    (Or.inl rfl)
  simpa using h

/-- 具体的值：修正版在 `mod 0 []` 上求值为 `1`（E15 是 `0`）。 -/
theorem mod_zero_gap_closed_value :
    MvPolynomial.eval (Fin.elim0 : Fin 0 → F) (polyOfGate' 0 [] (Gate.mod 0 [])) = 1 := by
  rw [mod_zero_gap_closed]
  simp [Gate.eval, bit]

/-- 并列对照：E15 版给 `0`，修正版给 `1`，而正确值是 `bit true = 1`。 -/
theorem mod_zero_E15_gap_vs_fix :
    MvPolynomial.eval (Fin.elim0 : Fin 0 → F) (polyOfGate F 0 [] (Gate.mod 0 [])) = 0 ∧
    MvPolynomial.eval (Fin.elim0 : Fin 0 → F) (polyOfGate' 0 [] (Gate.mod 0 [])) = 1 := by
  constructor
  · simp [polyOfGate]
  · exact mod_zero_gap_closed_value

/-! ## §5 防退化：二元 NOR 真值表四行（多项式求值逐行机器检查） -/

/-- 赋值构造：`pairVal va vb` 把两个布尔值嵌入 `Fin 2 → F`。 -/
def pairVal (va vb : Bool) : Fin 2 → F :=
  fun i => if (i : Nat) = 0 then bit (F := F) va else bit (F := F) vb

/-- 二元 NOR 多项式（输入变量版）：`1 - X0 - X1 + X0*X1`。 -/
noncomputable def norTwoPoly : MvPolynomial (Fin 2) F :=
  norPoly 2 [MvPolynomial.X 0, MvPolynomial.X 1] [0, 1]

theorem norTwoPoly_eq : norTwoPoly (F := F) =
    1 - MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2)
      + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) := by
  rw [norTwoPoly, norPoly_two]
  simp

/-- 行 1：`(false, false) ↦ 1`。 -/
example : MvPolynomial.eval (pairVal (F := F) false false) (norTwoPoly (F := F)) = 1 := by
  simp [norTwoPoly, pairVal, norPoly, MvPolynomial.eval_X, bit]

/-- 行 2：`(false, true) ↦ 0`。 -/
example : MvPolynomial.eval (pairVal (F := F) false true) (norTwoPoly (F := F)) = 0 := by
  simp [norTwoPoly, pairVal, norPoly, MvPolynomial.eval_X, bit]

/-- 行 3：`(true, false) ↦ 0`。 -/
example : MvPolynomial.eval (pairVal (F := F) true false) (norTwoPoly (F := F)) = 0 := by
  simp [norTwoPoly, pairVal, norPoly, MvPolynomial.eval_X, bit]

/-- 行 4：`(true, true) ↦ 0`。 -/
example : MvPolynomial.eval (pairVal (F := F) true true) (norTwoPoly (F := F)) = 0 := by
  simp [norTwoPoly, pairVal, norPoly, MvPolynomial.eval_X, bit]

/-- 四行与 `Gate.eval` 的真值表逐行一致（同一个 `pairVal` 赋值）。 -/
example : (Gate.mod 0 [0, 1]).eval [false, false] [false, false] = true := by
  simp [Gate.eval]

example : (Gate.mod 0 [0, 1]).eval [false, true] [false, true] = false := by
  simp [Gate.eval]

example : (Gate.mod 0 [0, 1]).eval [true, false] [true, false] = false := by
  simp [Gate.eval]

example : (Gate.mod 0 [0, 1]).eval [true, true] [true, true] = false := by
  simp [Gate.eval]

/-! ## §6 m ≥ 2：已证的部分 / 明确未做的部分 -/

/-- `MOD_2` 的空参数求值为 `true`（`0 % 2 = 0`）。 -/
theorem mod_two_empty_eval_true :
    (Gate.mod 2 ([] : List Nat)).eval ([] : List Bool) ([] : List Bool) = true := by
  simp [Gate.eval]

/-- E15 的占位符不只在 k = 0 处错：`MOD_2` 空参数也错。
    这说明「k = 0 修好」不等于「MOD 门修好」，k ≥ 2 是真缺口。 -/
theorem mod_two_empty_placeholder_gap :
    MvPolynomial.eval (Fin.elim0 : Fin 0 → F) (polyOfGate F 0 [] (Gate.mod 2 []))
      ≠ bit (F := F) ((Gate.mod 2 []).eval ([] : List Bool) ([] : List Bool)) := by
  rw [mod_two_empty_eval_true]
  simp [polyOfGate, bit]

/-- **m ≥ 3 的二元 MOD 门恰好是 NOR**（计数 ∈ {0,1,2}，只有 0 能被 m ≥ 3 整除）。
    所以「m ≥ 2 一律不可能精确低次表示」是**错的**：必须限定元数。
    真正的困难从三元（或 m = 2 的二元 XNOR 之外）才开始。 -/
theorem mod_ge_three_binary_nor {m : Nat} (hm : 3 ≤ m)
    (x vals : List Bool) (a b : Nat) :
    (Gate.mod m [a, b]).eval x vals
      = !(vals.getD a false || vals.getD b false) := by
  have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % m = 2 := Nat.mod_eq_of_lt (by omega)
  rcases hva : vals.getD a false with _ | _ <;>
    rcases hvb : vals.getD b false with _ | _ <;>
      simp only [List.getD_eq_getElem?_getD] at hva hvb <;>
      simp [Gate.eval, hva, hvb, h1, h2]

/-- 本文件对 k ≥ 2 **仍是占位符**：`mod 3 [0,1]`（两个都为 false 时正确值是 1）
    在空值表上的多项式求值是 `0`。这是残留缺口的机器证据，不是注释。 -/
theorem mod_ge_three_binary_not_handled :
    MvPolynomial.eval (Fin.elim0 : Fin 0 → F) (polyOfGate' 0 [] (Gate.mod 3 [0, 1])) = 0 := by
  simp [polyOfGate']

/-! ### §6b 未证命题的显式陈述（Prop 定义，不是定理） -/

/-- MOD_m 的 0/1 示性函数（在布尔立方体上）。 -/
noncomputable def modIndicator (m n : Nat) (F : Type*) [Field F] [DecidableEq F] :
    (Fin n → F) → F :=
  fun v => if (Finset.univ.filter (fun i => v i = 1)).card % m = 0 then 1 else 0

/-- 「多项式 `p` 在布尔立方体上表示 `target`」。 -/
def RepresentsOnBoolCube {F : Type*} [Field F] (n : Nat)
    (target : (Fin n → F) → F) (p : MvPolynomial (Fin n) F) : Prop :=
  ∀ v : Fin n → F, (∀ i, v i = 0 ∨ v i = 1) → MvPolynomial.eval v p = target v

/-- 「`target` 的任何精确表示次数都 ≥ d」。 -/
def ExactDegreeAtLeast {F : Type*} [Field F] (n d : Nat)
    (target : (Fin n → F) → F) : Prop :=
  ∀ p : MvPolynomial (Fin n) F, RepresentsOnBoolCube n target p → d ≤ p.totalDegree

/-- **未证（接口目标）**：MOD_2 在 `n` 元输入上的精确表示次数下界是 `n`
    （特征 ≠ 2）。标准论证：Möbius 反演给出单项式 `x₀⋯x_{n-1}` 的系数是
    `(-2)^{n-1} ≠ 0`，故次数不能低于 `n`。

    本文件**只定义这个 Prop**，没有证明它，也没有把它当公理使用。 -/
def ModTwoDegreeLowerBound (n : Nat) (F : Type*) [Field F] [DecidableEq F] : Prop :=
  ExactDegreeAtLeast n n (modIndicator 2 n F)

/-- **未实现（CKK 近似路线的输入清单）**：接 Williams/CKK 的低次近似需要

    * 目标函数（MOD_m 的示性，m ≥ 2）；
    * 一个 `ApproximatingPoly`：多项式 + 次数界 + 坏集；
    * 坏集占全空间比例的**误差上界** `errBound`（及其证明 `herr`）。

    本文件只列字段，**不构造**任何实例；这是「下一步要接什么」的形式化清单。 -/
structure CKKModApproxInput (n : Nat) (F : Type*) [Field F] [Fintype F] [DecidableEq F] where
  /-- 模数 -/
  m : Nat
  /-- m ≥ 2（真正的 MOD 门，不是 NOR/恒真） -/
  hm : 2 ≤ m
  /-- 门的元数 -/
  arity : Nat
  /-- 元数 ≥ 3：这是精确低次表示真正不可能的区域 -/
  hArity : 3 ≤ arity
  /-- 目标函数 -/
  target : (Fin n → F) → F
  /-- 近似多项式（坏集很小） -/
  approx : ApproximatingPoly n F target
  /-- 次数界 -/
  degBound : Nat
  /-- 近似多项式的次数确实 ≤ degBound -/
  hdeg : approx.poly.totalDegree ≤ degBound
  /-- 坏集比例的误差上界 -/
  errBound : ℚ≥0
  /-- 坏集比例确实 ≤ errBound（**未证**，作为输入假设） -/
  herr : ((approx.badSet.card : ℚ≥0)
      / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)) ≤ errBound

/-! ## §7 残留缺口清单（与文件头 §0 对应）

1. `polyOfGate'` 对 `k ≥ 2` 仍是 `0`；`mod_ge_three_binary_not_handled` 给出了
   一个具体出错的赋值。修它需要按元数分类（二元 m ≥ 3 其实是 NOR，见
   `mod_ge_three_binary_nor`），本卡没做。
2. `ModTwoDegreeLowerBound` **未证**：只作为 Prop 定义存在，没有证明、没有公理。
3. `CKKModApproxInput` **未实现**：只有字段清单，没有任何实例。
4. 本文件只做门级多项式；没有重做 E15 的 `polyVals` / `degree_le_of_depth`
   账本（E15 的记账在 `ModExact` 片段上可原样复用，因为
   `polyOfGate'_eq_polyOfGate` 说明非 MOD 分支完全一致，而 MOD_0 的次数由
   §1 的 `totalDegree_norPoly_le` 直接给出）。
-/

/-! ## §8 公理足迹自检 -/

#print axioms eval_norPoly
#print axioms norPoly_two
#print axioms totalDegree_norPoly_two_le
#print axioms eval_polyOfGate'
#print axioms mod_zero_gap_closed
#print axioms mod_zero_gap_closed_value
#print axioms mod_zero_E15_gap_vs_fix
#print axioms mod_two_empty_placeholder_gap
#print axioms mod_ge_three_binary_nor
#print axioms mod_ge_three_binary_not_handled

end ACC0ModExact

end PvsNP
