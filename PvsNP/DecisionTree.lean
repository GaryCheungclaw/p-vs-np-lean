/-
  PvsNP/DecisionTree.lean — §R17：决策树深度（一般 n，零 sorry）。
  深度 2 已打满；再往上走的工具是「限制 → 决策树」。本文件做最基础的三件事：
  1. `DT n` / `dtEval` / `dtDepth` / `dtLeaves` / `pathOf`；
  2. `parity_dt_depth`：逐点等于 PARITY ⇒ `dtDepth ≥ n`（每个变量都必须被查询：
     i 不在路径上 ⇒ 翻转它仍走同一路径，但 parity 取反 ⇒ 矛盾）；
  3. `parity_dt_leaves`：叶子数 ≥ `2^(n-1)`（子立方体归纳；不可达分支只帮不害）；
  4. `dt_to_dnf`：展开成 DNF，字面量数 ≤ `leaves × depth`（每条根到叶路径 = 一个合取项）。
  ⚠️ 诚实条款：决策树 ≠ 电路；深度下界不会自动变成电路规模下界 —— 那是开关引理，本卡不做。
-/
import PvsNP.Duality
import Mathlib.Tactic

namespace PvsNP.DecisionTree
open PvsNP.ParityDnf

/-! ## 1. 语法与语义 -/
/-- 决策树：叶子输出 Bool；内部结点查询 `i`，按 `x i` 选分支。 -/
inductive DT (n : ℕ) : Type
  | leaf (b : Bool) : DT n
  | node (i : Fin n) (lo hi : DT n) : DT n
  deriving DecidableEq, Repr

variable {n : ℕ}

/-- 沿输入 `x` 从根走到叶。 -/
def dtEval (x : Fin n → Bool) : DT n → Bool
  | .leaf b => b
  | .node i lo hi => if x i then dtEval x hi else dtEval x lo

/-- 叶 = 0；内部结点 = 1 + 两子树深度的较大者。 -/
def dtDepth : DT n → ℕ
  | .leaf _ => 0
  | .node _ lo hi => 1 + max (dtDepth lo) (dtDepth hi)
/-- 叶子数。 -/
def dtLeaves : DT n → ℕ
  | .leaf _ => 1
  | .node _ lo hi => dtLeaves lo + dtLeaves hi
/-- 沿 `x` 的根到叶路径上被查询的变量序列（按查询顺序）。 -/
def pathOf (x : Fin n → Bool) : DT n → List (Fin n)
  | .leaf _ => []
  | .node i lo hi => i :: (if x i then pathOf x hi else pathOf x lo)
/-! ## 2. 路径的两个基本事实 -/
lemma pathOf_length_le : ∀ (t : DT n) (x : Fin n → Bool), (pathOf x t).length ≤ dtDepth t
  | .leaf _, _ => by simp [pathOf, dtDepth]
  | .node i lo hi, x => by
      have il := pathOf_length_le lo x
      have ir := pathOf_length_le hi x
      by_cases hx : x i
      · rw [show pathOf x (.node i lo hi) = i :: pathOf x hi by simp [pathOf, hx]]
        simp only [dtDepth, List.length_cons]; omega
      · rw [show pathOf x (.node i lo hi) = i :: pathOf x lo by simp [pathOf, hx]]
        simp only [dtDepth, List.length_cons]; omega

/-- 一致性：若 `y` 与 `x` 在 `x` 的路径上处处一致，则求值相同（不需要顺序信息）。 -/
lemma dtEval_congr : ∀ (t : DT n) (x y : Fin n → Bool),
    (∀ i ∈ pathOf x t, y i = x i) → dtEval y t = dtEval x t
  | .leaf _, _, _, _ => rfl
  | .node i lo hi, x, y, h => by
      have hyi : y i = x i := h i (by simp [pathOf])
      by_cases hx : x i
      · have hsub : ∀ j ∈ pathOf x hi, y j = x j := by
          intro j hj
          refine h j ?_
          rw [show pathOf x (.node i lo hi) = i :: pathOf x hi by simp [pathOf, hx]]
          exact List.mem_cons_of_mem _ hj
        have ih := dtEval_congr hi x y hsub
        simp only [dtEval, hx, hyi] at ih ⊢; exact ih
      · have hsub : ∀ j ∈ pathOf x lo, y j = x j := by
          intro j hj
          refine h j ?_
          rw [show pathOf x (.node i lo hi) = i :: pathOf x lo by simp [pathOf, hx]]
          exact List.mem_cons_of_mem _ hj
        have ih := dtEval_congr lo x y hsub
        simp only [dtEval, hx, hyi] at ih ⊢; exact ih

/-! ## 3. PARITY 的决策树深度下界：`dtDepth ≥ n` -/
lemma parity_flip_ne (x : Fin n → Bool) (i : Fin n) : parity (flip i x) ≠ parity x := by
  rw [PvsNP.Duality.parity_flip]; cases parity x <;> simp

/-- **任何决策树若逐点等于 PARITY，则深度至少 n。**
    取全 false 输入 `x0`，其路径长 `≤ dtDepth`；若 `dtDepth < n`，某坐标 `i` 不在路径上，
    翻转 `i` 仍走同一路径（一致性引理）⇒ 输出不变，但 PARITY 取反 ⇒ 矛盾。 -/
theorem parity_dt_depth (t : DT n)
    (h : ∀ x : Fin n → Bool, dtEval x t = parity x) : n ≤ dtDepth t := by
  classical
  let x0 : Fin n → Bool := fun _ => false
  by_contra hlt
  push_neg at hlt
  have hplen : (pathOf x0 t).length < n := lt_of_le_of_lt (pathOf_length_le t x0) hlt
  have hex : ∃ i : Fin n, i ∉ pathOf x0 t := by
    by_contra hc
    push_neg at hc
    have huniv : (pathOf x0 t).toFinset = Finset.univ :=
      Finset.eq_univ_of_forall (fun i => by simpa using hc i)
    have hcard : (pathOf x0 t).toFinset.card = n := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hle := List.toFinset_card_le (pathOf x0 t)
    omega
  obtain ⟨i, hi⟩ := hex
  have hagree : ∀ j ∈ pathOf x0 t, ParityDnf.flip i x0 j = x0 j := by
    intro j hj
    have hji : j ≠ i := fun hji => hi (hji ▸ hj)
    rw [ParityDnf.flip]
    exact Function.update_of_ne hji _ _
  have hcongr := dtEval_congr t x0 (ParityDnf.flip i x0) hagree
  have heq : parity (ParityDnf.flip i x0) = parity x0 := by
    rw [← h (ParityDnf.flip i x0), ← h x0]; exact hcongr
  exact parity_flip_ne x0 i heq

/-! ## 4. 叶子数下界：`2^(n-1) ≤ dtLeaves`
    子立方体版归纳：在固定 `S` 的坐标的输入上算 PARITY 的树，叶子数 ≥ `2^(n - |S| - 1)`。
    叶子数把不可达分支也数进去 ⇒ 只多不少。 -/

lemma two_pow_le_double (k : ℕ) : 2 ^ k ≤ 2 ^ (k - 1) + 2 ^ (k - 1) := by
  cases k with
  | zero => norm_num
  | succ k => rw [Nat.succ_sub_one, pow_succ]; omega

lemma leaves_ge_subcube : ∀ (t : DT n) (S : Finset (Fin n)) (v : Fin n → Bool),
    (∀ x : Fin n → Bool, (∀ j ∈ S, x j = v j) → dtEval x t = parity x) →
    2 ^ (n - S.card - 1) ≤ dtLeaves t
  | .leaf b, S, v, h => by
      rcases Nat.lt_or_ge (n - S.card) 2 with h2 | h2
      · have e : n - S.card - 1 = 0 := by omega
        rw [e]; simp [dtLeaves]
      · -- 余维 ≥ 2：叶子（常数函数）不可能算 PARITY
        exfalso
        have hScard : S.card < n := by omega
        have hSne : S ≠ Finset.univ := by
          intro hEq; rw [hEq, Finset.card_univ, Fintype.card_fin] at hScard; omega
        have hex : ∃ j : Fin n, j ∉ S := by
          by_contra hc
          push_neg at hc
          exact hSne (Finset.eq_univ_of_forall (fun j => by simpa using hc j))
        obtain ⟨j, hj⟩ := hex
        let x : Fin n → Bool := fun k => if k ∈ S then v k else false
        have hxS : ∀ k ∈ S, x k = v k := by intro k hk; simp [x, hk]
        have hyS : ∀ k ∈ S, ParityDnf.flip j x k = v k := by
          intro k hk
          have hkj : k ≠ j := fun hkj => hj (hkj ▸ hk)
          rw [ParityDnf.flip, Function.update_of_ne hkj]
          exact hxS k hk
        have e1 : b = parity x := h x hxS
        have e2 : b = parity (ParityDnf.flip j x) := h (ParityDnf.flip j x) hyS
        rw [e1, PvsNP.Duality.parity_flip] at e2
        cases hb : parity x <;> simp [hb] at e2
  | .node i lo hi, S, v, h => by
      by_cases hiS : i ∈ S
      · -- `i` 已固定：只有一个分支可达，叶子数只多不少
        cases hv : v i
        · have hreach : ∀ x : Fin n → Bool, (∀ j ∈ S, x j = v j) → dtEval x lo = parity x :=
            fun x hx => by simpa [dtEval, hx i hiS, hv] using h x hx
          have ih := leaves_ge_subcube lo S v hreach
          simp only [dtLeaves]; omega
        · have hreach : ∀ x : Fin n → Bool, (∀ j ∈ S, x j = v j) → dtEval x hi = parity x :=
            fun x hx => by simpa [dtEval, hx i hiS, hv] using h x hx
          have ih := leaves_ge_subcube hi S v hreach
          simp only [dtLeaves]; omega
      · -- `i ∉ S`：两分支各自是固定 `insert i S` 的子立方体
        have hcard : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hiS
        have hlo : ∀ x : Fin n → Bool,
            (∀ j ∈ insert i S, x j = Function.update v i false j) → dtEval x lo = parity x := by
          intro x hx
          have hxi : x i = false := by
            simpa [Function.update] using hx i (Finset.mem_insert_self i S)
          have hxS : ∀ j ∈ S, x j = v j := by
            intro j hj
            have hji : j ≠ i := fun hji => hiS (hji ▸ hj)
            simpa [Function.update, hji] using hx j (Finset.mem_insert_of_mem hj)
          simpa [dtEval, hxi] using h x hxS
        have hhi : ∀ x : Fin n → Bool,
            (∀ j ∈ insert i S, x j = Function.update v i true j) → dtEval x hi = parity x := by
          intro x hx
          have hxi : x i = true := by
            simpa [Function.update] using hx i (Finset.mem_insert_self i S)
          have hxS : ∀ j ∈ S, x j = v j := by
            intro j hj
            have hji : j ≠ i := fun hji => hiS (hji ▸ hj)
            simpa [Function.update, hji] using hx j (Finset.mem_insert_of_mem hj)
          simpa [dtEval, hxi] using h x hxS
        have e1 := leaves_ge_subcube lo (insert i S) (Function.update v i false) hlo
        have e2 := leaves_ge_subcube hi (insert i S) (Function.update v i true) hhi
        have hk : n - (insert i S).card - 1 = n - S.card - 1 - 1 := by rw [hcard]; omega
        rw [hk] at e1 e2
        have key := two_pow_le_double (n - S.card - 1)
        simp only [dtLeaves]; omega

/-- **叶子数下界**：任何算 PARITY 的决策树叶子数 ≥ `2^(n-1)`。 -/
theorem parity_dt_leaves (t : DT n)
    (h : ∀ x : Fin n → Bool, dtEval x t = parity x) : 2 ^ (n - 1) ≤ dtLeaves t := by
  have := leaves_ge_subcube t ∅ (fun _ => false) (by intro x _; exact h x)
  simpa using this

variable {n : ℕ}

/-! ## 5. 决策树 → DNF（每条根到叶路径 = 一个合取项）
    叶 true → 空合取项（恒真），叶 false → 空 DNF（恒假），结点给两侧各项加一个字面量。
    字面量总数 = 各叶子深度之和 ≤ 叶子数 × 树深。 -/

def dtToDNF : DT n → DNF n
  | .leaf true => [[]]
  | .leaf false => []
  | .node i lo hi =>
      (dtToDNF lo).map (fun T => (i, false) :: T) ++ (dtToDNF hi).map (fun T => (i, true) :: T)

private lemma any_map_cons (l : List (Term n)) (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (l.map (fun T => (i, b) :: T)).any (termEval x) = ((x i == b) && l.any (termEval x)) := by
  induction l with
  | nil => simp
  | cons T rest ih =>
      simp only [List.map_cons, List.any_cons, List.all_cons, termEval, litEval, ih]
      cases h : (x i == b) <;> simp

lemma dtToDNF_eval : ∀ (t : DT n) (x : Fin n → Bool), dnfEval x (dtToDNF t) = dtEval x t
  | .leaf true, x => by simp [dtToDNF, dnfEval, dtEval, termEval]
  | .leaf false, x => by simp [dtToDNF, dnfEval, dtEval]
  | .node i lo hi, x => by
      have h1 := any_map_cons (dtToDNF lo) x i false; have h2 := any_map_cons (dtToDNF hi) x i true
      simp only [dtToDNF, dnfEval, List.any_append, h1, h2, dtEval]
      cases hx : x i
      · have h : List.any (dtToDNF lo) (termEval x) = dtEval x lo := dtToDNF_eval lo x
        simp [hx, h]
      · have h : List.any (dtToDNF hi) (termEval x) = dtEval x hi := dtToDNF_eval hi x
        simp [hx, h]

/-- 字面量总数（与 `size` 同值，按列表结构递归，便于归纳）。 -/
def lits : List (Term n) → ℕ
  | [] => 0
  | T :: rest => T.length + lits rest

private lemma lits_eq_size (D : DNF n) : size D = lits D := by
  induction D with
  | nil => rfl
  | cons T rest ih =>
      show T.length + (rest.map List.length).sum = T.length + lits rest
      rw [← ih]; rfl

private lemma lits_append (A B : DNF n) : lits (A ++ B) = lits A + lits B := by
  induction A with
  | nil => simp [lits]
  | cons T rest ih => simp only [List.cons_append, lits, ih]; omega

private lemma lits_map_cons (l : DNF n) (i : Fin n) (b : Bool) :
    lits (l.map (fun T => (i, b) :: T)) = lits l + l.length := by
  induction l with
  | nil => simp [lits]
  | cons T rest ih => simp only [List.map_cons, lits, ih, List.length_cons]; omega

lemma length_dtToDNF_le : ∀ (t : DT n), (dtToDNF t).length ≤ dtLeaves t
  | .leaf true => by simp [dtToDNF, dtLeaves]
  | .leaf false => by simp [dtToDNF, dtLeaves]
  | .node i lo hi => by
      have a := length_dtToDNF_le lo; have b := length_dtToDNF_le hi
      simp only [dtToDNF, List.length_append, List.length_map, dtLeaves]; omega

/-- **字面量数 ≤ 叶子数 × 树深**。 -/
lemma size_dtToDNF_le : ∀ (t : DT n), size (dtToDNF t) ≤ dtLeaves t * dtDepth t
  | .leaf true => by simp [dtToDNF, size, dtLeaves, dtDepth]
  | .leaf false => by simp [dtToDNF, size, dtLeaves, dtDepth]
  | .node i lo hi => by
      have hs₁ := size_dtToDNF_le lo; have hs₂ := size_dtToDNF_le hi
      have hl₁ := length_dtToDNF_le lo; have hl₂ := length_dtToDNF_le hi
      rw [lits_eq_size] at hs₁ hs₂ ⊢
      have key : lits (dtToDNF (.node i lo hi))
          = (lits (dtToDNF lo) + (dtToDNF lo).length) +
            (lits (dtToDNF hi) + (dtToDNF hi).length) := by
        rw [dtToDNF, lits_append, lits_map_cons, lits_map_cons]
      rw [key]
      have e₁ : lits (dtToDNF lo) + (dtToDNF lo).length ≤ dtLeaves lo * (dtDepth lo + 1) := by
        rw [Nat.mul_succ]; omega
      have e₂ : lits (dtToDNF hi) + (dtToDNF hi).length ≤ dtLeaves hi * (dtDepth hi + 1) := by
        rw [Nat.mul_succ]; omega
      have m₁ : dtLeaves lo * (dtDepth lo + 1) ≤
          dtLeaves lo * (1 + max (dtDepth lo) (dtDepth hi)) :=
        Nat.mul_le_mul_left _ (by have := le_max_left (dtDepth lo) (dtDepth hi); omega)
      have m₂ : dtLeaves hi * (dtDepth hi + 1) ≤
          dtLeaves hi * (1 + max (dtDepth lo) (dtDepth hi)) :=
        Nat.mul_le_mul_left _ (by have := le_max_right (dtDepth lo) (dtDepth hi); omega)
      have hD : dtLeaves (.node i lo hi) * dtDepth (.node i lo hi)
          = (dtLeaves lo + dtLeaves hi) * (1 + max (dtDepth lo) (dtDepth hi)) := by
        simp [dtLeaves, dtDepth]
      rw [hD, Nat.add_mul]; omega

/-- **`dt_to_dnf`**：展开保语义（逐点相等），字面量数 ≤ 叶子数 × 深度。 -/
theorem dt_to_dnf (t : DT n) :
    (∀ x : Fin n → Bool, dnfEval x (dtToDNF t) = dtEval x t) ∧
      size (dtToDNF t) ≤ dtLeaves t * dtDepth t :=
  ⟨fun x => dtToDNF_eval t x, size_dtToDNF_le t⟩

/-- 深度 ≤ 2 的树展开出的 DNF 字面量数 ≤ `2 × 叶子数`（与深度 2 下界对接的形状）。 -/
theorem dt_to_dnf_depth2 (t : DT n) (hd : dtDepth t ≤ 2) :
    size (dtToDNF t) ≤ 2 * dtLeaves t := by
  have := size_dtToDNF_le t
  have h2 : dtLeaves t * dtDepth t ≤ dtLeaves t * 2 := Nat.mul_le_mul_left _ hd
  omega

/-! ## 6. n = 3 机检 -/
/-- n = 3 的 8 个输入。 -/
def inputs3 : List (Fin 3 → Bool) := (List.range 8).map (fun k i => (k / 2 ^ (i : ℕ)) % 2 == 1)

/-- 深度 ≤ k 的全部决策树（n = 3）。 -/
def trees3 : ℕ → List (DT 3)
  | 0 => [.leaf false, .leaf true]
  | k + 1 =>
      trees3 k ++ (trees3 k).flatMap fun lo => (trees3 k).flatMap fun hi =>
        [.node 0 lo hi, .node 1 lo hi, .node 2 lo hi]

/-- 深度 3 的 PARITY 树（查询顺序 0,1,2）。 -/
def parTree3 : DT 3 :=
  .node 0
    (.node 1 (.node 2 (.leaf false) (.leaf true)) (.node 2 (.leaf true) (.leaf false)))
    (.node 1 (.node 2 (.leaf true) (.leaf false)) (.node 2 (.leaf false) (.leaf true)))

#eval ((trees3 2).filter (fun t => inputs3.all (fun x => dtEval x t == parity x))).length
#eval dtDepth parTree3   -- 3
#eval dtLeaves parTree3  -- 8
#eval inputs3.all (fun x => dtEval x parTree3 == parity x)  -- true
#eval size (dtToDNF parTree3)  -- 12（4 个 true 叶 × 3 字面量）

end PvsNP.DecisionTree
