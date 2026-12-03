/-
# L12h · 规格桥：`evalDbl` ↔ `reachZ 0`（机器基例 ⟺ 规格基例）

只新建，零 `sorry`/`admit`/新 `axiom`。**形状不同，故有 adapter**：
`evalDbl : (ℕ → List ℕ) → ℕ → (ℕ → ℕ → ℕ → Bool)`（显式 `n`、顶点是 `ℕ`、`k` 在 `u v` 前），
`reachZ : (Fin n → List (Fin n)) → ℕ → Fin n → Fin n → Bool`。本文件用
`adjOf`（`Fin n` 图 → `ℕ` 图）+ 包装 `evalDblFin G u v := evalDbl (adjOf G) n 0 u.val v.val`
对齐卡面形状；桥定理给「裸版」「卡面版」各一条。文末公理只
`propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.SavitchSpecK1
import PvsNP.DblEval

namespace PvsNP

variable {n : ℕ}
/-! ## §2 适配器：`Fin n` 图 → `ℕ` 图（越界一律空表） -/

def adjOf (G : Fin n → List (Fin n)) : ℕ → List ℕ :=
  fun i => if h : i < n then (G ⟨i, h⟩).map Fin.val else []

/-- 适配器在合法顶点上的邻接语义与 `Fin n` 图完全一致（双向）。 -/
theorem adjOf_val (G : Fin n → List (Fin n)) (u v : Fin n) :
    v.val ∈ adjOf G u.val ↔ v ∈ G u := by
  unfold adjOf
  split
  · rename_i h
    rw [List.mem_map]
    constructor
    · rintro ⟨w, hw, hwv⟩
      have hwv' : w = v := Fin.ext hwv
      rwa [hwv'] at hw
    · intro hv
      exact ⟨v, hv, rfl⟩
  · rename_i h
    simp only [List.not_mem_nil, false_iff]
    exact fun _ => absurd u.isLt h

/-- 卡面形状的包装（adapter）：`evalDblFin G u v` 就是 `evalDbl` 的 `k = 0`。 -/
def evalDblFin (G : Fin n → List (Fin n)) (u v : Fin n) : Bool :=
  evalDbl (adjOf G) n 0 u.val v.val

/-- adapter 登记：包装与原 `evalDbl` 定义级相等（`rfl`）。 -/
theorem evalDblFin_eq_evalDbl (G : Fin n → List (Fin n)) (u v : Fin n) :
    evalDblFin G u v = evalDbl (adjOf G) n 0 u.val v.val := rfl
/-! ## §3 桥定理（验收 1）：机器基例 ⟺ 规格基例 -/

/-- **桥（裸 `evalDbl` 版）**：`evalDbl` 在 `k = 0` 与 `reachZ G 0` 同口径。 -/
theorem evalDbl_iff_reachZ0 (G : Fin n → List (Fin n)) (u v : Fin n) :
    evalDbl (adjOf G) n 0 u.val v.val = true ↔ reachZ G 0 u v = true := by
  rw [evalDbl_zero, reachZ_zero]
  simp only [decide_eq_true_iff, adjOf_val]
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr h

/-- **桥（卡面形状版）**：`evalDblFin G u v = true ↔ reachZ G 0 u v = true`。 -/
theorem evalDblFin_iff_reachZ0 (G : Fin n → List (Fin n)) (u v : Fin n) :
    evalDblFin G u v = true ↔ reachZ G 0 u v = true :=
  evalDbl_iff_reachZ0 G u v
/-! ## §4 语义推论（验收 2）：基例真 ⟺ 路径长度 ≤ 1 -/

/-- 长度 ≤ 1 的路径只有两种：零长 `u = v`，或一条边 `Adj u v`。 -/
theorem path_le_one (G : Fin n → List (Fin n)) {u v : Fin n} {k : ℕ}
    (h : Path G u v k) (hk : k ≤ 1) : u = v ∨ Adj G u v := by
  cases h with
  | nil => exact Or.inl rfl
  | step hab hrest =>
    cases hrest with
    | nil => exact Or.inr hab
    | step _ _ => omega

/-- **验收 2（裸版）**：`evalDbl` 基例真 ⟺ 存在长度 ≤ 1 的 `Path`。 -/
theorem evalDbl_iff_path1 (G : Fin n → List (Fin n)) (u v : Fin n) :
    evalDbl (adjOf G) n 0 u.val v.val = true ↔ ∃ k, k ≤ 1 ∧ Path G u v k := by
  rw [evalDbl_iff_reachZ0, reachZ_zero]
  constructor
  · rintro (h | h)
    · exact ⟨0, Nat.zero_le 1, by cases h; exact Path.nil u⟩
    · exact ⟨1, le_refl 1, by simpa using Path.step h (Path.nil v)⟩
  · rintro ⟨k, hk, hp⟩
    rcases path_le_one G hp hk with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- **验收 2（卡面形状版）**：`evalDblFin` 真 ⟺ 路径长度 ≤ 1。 -/
theorem evalDblFin_iff_path1 (G : Fin n → List (Fin n)) (u v : Fin n) :
    evalDblFin G u v = true ↔ ∃ k, k ≤ 1 ∧ Path G u v k :=
  evalDbl_iff_path1 G u v
/-! ## §5 例子：链 `0 → 1 → 2`（零长 / 一条边 / 两条边） -/

#eval evalDblFin chainG 0 0
#eval evalDblFin chainG 0 1
#eval evalDblFin chainG 0 2

example : evalDblFin chainG 0 0 = true := by decide   -- 零长
example : evalDblFin chainG 0 1 = true := by decide   -- 一条边
example : evalDblFin chainG 0 2 = false := by decide  -- 两条边

/-- 同三值在规格侧 `reachZ 0` 一致。 -/
example : reachZ chainG 0 0 0 = true := by decide
example : reachZ chainG 0 0 1 = true := by decide
example : reachZ chainG 0 0 2 = false := by decide
/-! ## §6 数字与具体反例 -/

example : (1 : ℕ) ≠ 0 := by decide
example : (2 : ℕ) ≠ 0 := by decide
example : (0 : Fin 3) ≠ 1 := by decide

/-- 三值具体化：链上 `0 ↦ 2`（假）≠ `0 ↦ 1`（真）。 -/
example : evalDblFin chainG 0 2 ≠ evalDblFin chainG 0 1 := by decide

/-- `false ≠ true` 的具体化。 -/
example : (false : Bool) ≠ true := by decide
/-! ## §7 公理自检 -/

#print axioms adjOf_val
#print axioms evalDblFin_eq_evalDbl
#print axioms evalDbl_iff_reachZ0
#print axioms evalDblFin_iff_reachZ0
#print axioms path_le_one
#print axioms evalDbl_iff_path1
#print axioms evalDblFin_iff_path1

end PvsNP
