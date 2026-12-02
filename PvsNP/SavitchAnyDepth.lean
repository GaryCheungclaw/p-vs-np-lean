/-
  SavitchAnyDepth：把「两层 ∀∃」推到**任意深度 k**。

  结构：
  - `QFn : ℕ → Type`：深度参数化公式族。第 0 层是原子（变量编号），
    第 k+1 层是 k 层公式的量词块（子式列表）。
  - **交替语义是类型强制的**：第 k 层（从原子数起）的量词种类由 k 的奇偶决定，
    k 偶数 = ∀ 段（全真才真）、k 奇数 = ∃ 段（一真即真）。
    于是相邻两层必然 ∀∃ 交替，**写不出**「全 ∀」或「全 ∃」冒充的公式；
    k = 2 的外层是 ∀、内层是 ∃（与 `accept_iff_true_two` 的 `.all [.any, .any]` 对齐）。
  - `evalQFn`：标准递归真值；`machValQFn`：真机 merge 链语义
    （∀ 段 = `chainAll` 从 `z1` 起折，∃ 段 = `chainAny` 从 `z0` 起折）。
  - `chain_depth`：k 层折叠（机器值）= `sgOfB (evalQFn k …)`，对任意 k。
  - `accept_iff_true_k`（唯一验收）：`AcceptK k φ σ ↔ evalQFn k φ σ = true`，
    对**任意 k** 归纳证明，不是逐 k 试。
  - `two_is_instance`：k = 2 时与现有 `AcceptTwo` / `accept_iff_true_two` 逐字对上。

  证明不新造布尔函数：每层折链用的就是 `chainAll`/`chainAny`，
  其语义由 `MergeCorrect.foldr_mergeAll_map'` / `foldr_mergeAny_map'` 给出。
-/

import PvsNP.SavitchSemantics

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchAnyDepth

open SavitchStackTM SavitchNoPend SavitchRealTM SavitchPairRead SavitchRecurse
  SavitchAlternation SavitchRealTQBF2 SavitchMergeCorrect SavitchFinalLoop SavitchSemantics

/-! ## §1 深度参数化公式类型（交替由层号奇偶强制） -/

/-- 深度 k 的公式族。
    - `QFn 0 = ℕ`：原子就是变量编号。
    - `QFn (k+1) = List (QFn k)`：一个量词块，其子式是 k 层公式。
    量词种类不写在语法里——由层号 k 的奇偶唯一决定（见 `evalQFn`），
    因此任何项都只能按 ∀∃∀∃… 交替解释，无法构造全 ∀ / 全 ∃。 -/
@[reducible] def QFn : ℕ → Type
  | 0 => ℕ
  | k+1 => List (QFn k)

/-- 第 `k` 层是否 ∀ 段：k 偶数 → ∀（`true`），k 奇数 → ∃（`false`）。
    相邻两层奇偶相反，故逐层交替。 -/
def layerIsAll (k : ℕ) : Bool := k % 2 == 0

/-- **标准递归真值**。第 0 层读赋值；第 k+1 层：
    k+1 偶数 → ∀ 段（`true` 起始的 `&&` 折）；k+1 奇数 → ∃ 段（`false` 起始的 `||` 折）。
    量词种类只看层号，交替是结构性的。 -/
def evalQFn : (k : ℕ) → QFn k → Assign → Bool
  | 0, v, σ => σ v
  | k+1, xs, σ =>
      if (k+1) % 2 = 0 then
        xs.foldr (fun x acc => evalQFn k x σ && acc) true
      else
        xs.foldr (fun x acc => evalQFn k x σ || acc) false

/-- **机器值**：每层用真机 merge 相位的折链。
    ∀ 段 = `chainAll`（`mergeAllStep` 从 `z1` 折）；∃ 段 = `chainAny`（`mergeAnyStep` 从 `z0` 折）。
    子式的机器值由递归给出——机器不知道公式语义，只会折子结果位。 -/
def machValQFn : (k : ℕ) → QFn k → Assign → SG
  | 0, v, σ => sgOfB (σ v)
  | k+1, xs, σ =>
      if (k+1) % 2 = 0 then
        chainAll (xs.map (fun x => machValQFn k x σ))
      else
        chainAny (xs.map (fun x => machValQFn k x σ))

/-- **深度 k 的机器接受**：机器值等于接受态进位 `z1`。 -/
def AcceptK (k : ℕ) (φ : QFn k) (σ : Assign) : Prop := machValQFn k φ σ = SG.z1

/-! ## §2 折叠 = 真值：辅助映射引理 -/

/-- 若列表中每个子式的机器值都等于其真值位，则整张列表的机器值映射
    等于「真值列表再逐项 `sgOfB`」。 -/
theorem map_machVal_sg (k : ℕ) :
    ∀ (xs : List (QFn k)) (σ : Assign),
      (∀ x ∈ xs, machValQFn k x σ = sgOfB (evalQFn k x σ)) →
      xs.map (fun x => machValQFn k x σ) = (xs.map (fun x => evalQFn k x σ)).map sgOfB
  | [], _, _ => rfl
  | x :: xs, σ, h => by
      simp only [List.map_cons]
      rw [h x (by simp)]
      rw [map_machVal_sg k xs σ (fun y hy => h y (by simp [hy]))]

/-! ## §3 `chain_depth`：任意 k 层折叠 = `evalQFn k` -/

/-- `map` 进 `&&` 折（避免 `List.foldr_map` 在隐式透明下的类型摩擦）。 -/
theorem foldr_and_map (α : Type) (f : α → Bool) (xs : List α) (init : Bool) :
    (xs.map f).foldr (fun a b => a && b) init = xs.foldr (fun x acc => f x && acc) init := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih]

/-- `map` 进 `||` 折。 -/
theorem foldr_or_map (α : Type) (f : α → Bool) (xs : List α) (init : Bool) :
    (xs.map f).foldr (fun a b => a || b) init = xs.foldr (fun x acc => f x || acc) init := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih]

/-- **`chain_depth`（任意 k）**：k 层 merge 折叠的机器值，
    逐字等于 `sgOfB` 包住的 `evalQFn` 真值。
    归纳在 k 上：k+1 层按奇偶分两支，分别引用 `foldr_mergeAll_map'` / `foldr_mergeAny_map'`。 -/
theorem chain_depth : ∀ (k : ℕ) (φ : QFn k) (σ : Assign),
    machValQFn k φ σ = sgOfB (evalQFn k φ σ)
  | 0, v, σ => rfl
  | k+1, xs, σ => by
      have hmap := map_machVal_sg k xs σ (fun x _ => chain_depth k x σ)
      by_cases h : (k+1) % 2 = 0
      · simp only [machValQFn, evalQFn, h, ite_true]
        rw [hmap]
        rw [chainAll, foldr_mergeAll_map' _ rfl]
        congr 1
        exact foldr_and_map _ (fun x => evalQFn k x σ) xs true
      · simp only [machValQFn, evalQFn, h, ite_false]
        rw [hmap]
        rw [chainAny, foldr_mergeAny_map' _ rfl]
        congr 1
        exact foldr_or_map _ (fun x => evalQFn k x σ) xs false

/-! ## §4 唯一验收：`AcceptK k ↔ evalQFn k = true`，任意 k -/

/-- **`accept_iff_true_k`（唯一验收）**：对**任意**深度 k，
    机器接受 ⟺ 公式真值为真。由 `chain_depth` 加 `z1 ⟺ true` 直接得到。 -/
theorem accept_iff_true_k (k : ℕ) (φ : QFn k) (σ : Assign) :
    AcceptK k φ σ ↔ evalQFn k φ σ = true := by
  unfold AcceptK
  rw [chain_depth k φ σ]
  exact sgOfB_eq_z1 _

/-! ## §5 一致性：k = 2 与现有 `accept_iff_true_two` 对上 -/

/-- 深度 2 的具体编码：外层 ∀ 的两个 ∃-块 `[xs, ys]`
    （即 `∀x (∃y …) ∧ (∃y' …)`，与 `accept_iff_true_two` 的公式形状相同）。 -/
def twoOf (xs ys : List ℕ) : QFn 2 := [xs, ys]

/-- 深度 1 的机器值 = 内层 `chainAny` 折原子（∃ 段）。 -/
theorem machValQFn_one (xs : List ℕ) (σ : Assign) :
    machValQFn 1 xs σ = chainAny (atomVals xs σ) := by
  simp [machValQFn, atomVals, chainAny]

/-- 深度 2 的机器值与现有 `machValTwo` **逐字相同**：
    外层 `chainAll`，两个内层 `chainAny`，原子读 `sgOfB ∘ σ`。 -/
theorem machValQFn_two (xs ys : List ℕ) (σ : Assign) :
    machValQFn 2 (twoOf xs ys) σ = machValTwo xs ys σ := by
  simp [machValQFn, twoOf, machValTwo, atomVals, chainAny]

/-- **`two_is_instance`**：k = 2 时，任意深度的接受定义与现有两层定义一致
    （两边都化归到 `machValTwo … = z1`）。 -/
theorem two_is_instance (xs ys : List ℕ) (σ : Assign) :
    AcceptK 2 (twoOf xs ys) σ ↔ AcceptTwo xs ys σ := by
  unfold AcceptK AcceptTwo
  rw [machValQFn_two]

/-- **与现有定理的结论直接对接**：`AcceptK 2` 的 iff 结论
    与 `accept_iff_true_two` 的 iff 结论同形。 -/
theorem accept_two_iff_true (xs ys : List ℕ) (σ : Assign) :
    AcceptK 2 (twoOf xs ys) σ ↔
      evalQF (.all [QF.any (atoms xs), QF.any (atoms ys)]) σ = true := by
  rw [two_is_instance, accept_iff_true_two]

/-! ## §6 具体例：深度 2 / 3 的真值与接受 -/

/-- 例：深度 2、`[[0],[1]]`（∀ 外层、∃ 内层），`σ 0 = true, σ 1 = false`：
    第二支 ∃ 全假 → 整式假。 -/
theorem depth2_concrete_false :
    evalQFn 2 ([[0], [1]] : List (List ℕ)) testAssign = false := by decide

/-- 同一形状换成 `[[0],[0]]`：两支都有真 → 整式真。 -/
theorem depth2_concrete_true :
    evalQFn 2 ([[0], [0]] : List (List ℕ)) testAssign = true := by decide

/-- 深度 3 交替方向的检查：外层 ∃（第 3 层奇数），存在一个全假分支即可真。
    `[[[1]], [[0]]]`：第一支内层 ∀ 含 `σ 1 = false` → 假；第二支内层 ∀ 只含 `σ 0 = true` → 真，
    外层 ∃ 取到真 → 整式真。 -/
theorem depth3_concrete_true :
    evalQFn 3 ([[[1]], [[0]]] : List (List (List ℕ))) testAssign = true := by decide

/-- 深度 3 反例：所有外层分支都假 → 整式假。 -/
theorem depth3_concrete_false :
    evalQFn 3 ([[[1]], [[1]]] : List (List (List ℕ))) testAssign = false := by decide

/-! ## §7 公理自检 -/

#print axioms chain_depth
#print axioms accept_iff_true_k
#print axioms two_is_instance
#print axioms accept_two_iff_true
#print axioms depth2_concrete_false
#print axioms depth3_concrete_true

end SavitchAnyDepth
end PvsNP
