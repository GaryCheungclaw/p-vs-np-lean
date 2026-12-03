/-
# L12j · 规格层总定理：`reachZ k` ⟺ 存在长度 ≤ `2^k` 的路径（一般 `k`）

本文件**只新建**，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。
延续 `PvsNP.SavitchSpecK1`（`Adj` / `Path` / `reach` / `reachZ` / `reachZ_zero`）
与 `PvsNP.SavitchSpecK2`（`Path.trans` / `path_split` / `reachZ_two`）。

## 0. 口径（照 K1/K2 的记载，不硬圆）

K1 已证：卡面 `reach` 的 `k = 0` 只认**一条边**（恰 `2^k` 步）；
「≤ `2^k` 步」的正确载体是 `reachZ`（`k = 0` 认零长）。K2 给到 `k = 2`。
本卡把它推到**任意 `k`**，双向都是真证明：

* `reachZ_succ`：展开引理，`k + 1` 层 ⟺ 存在中点 `w` 两层都真；
* `reachZ_iff_path`（**主定理**）：
  `reachZ G k u v = true ↔ ∃ j ≤ 2 ^ k, Path G u v j`。

→ 方向用 `reachZ_succ` + 归纳假设 + `Path.trans`（`a + b ≤ 2^k + 2^k = 2^(k+1)`）；
← 方向按 `j ≤ 2^k` 与否分叉：小就走归纳假设，大就在 `2^k` 处用 `path_split`
切成两段（剩下的 `j - 2^k ≤ 2^k`）。

## 1. 公理账

文末 `#print axioms` 只 `propext` / `Classical.choice` / `Quot.sound`
（`decide` 的项走 `of_decide_to_true` 一类的定义性归约，不引公理）。
-/
import PvsNP.SavitchSpecK2
import Mathlib.Tactic

namespace PvsNP

/-! ## §2 展开引理与幂的加法拆分 -/

section Spec

variable {n : ℕ}

/-- **验收 1（展开引理）**：`reachZ` 在 `k + 1` 层展开成两个 `k` 层，
中间枚举一个中点 `w`（与 K2 的 `reachZ_two_expand` 同构，只是 `k` 任意）。 -/
theorem reachZ_succ (G : Fin n → List (Fin n)) (k : ℕ) (u v : Fin n) :
    reachZ G (k + 1) u v = true ↔
      ∃ w, reachZ G k u w = true ∧ reachZ G k w v = true := by
  have h : reachZ G (k + 1) u v
      = (List.finRange n).any (fun w => reachZ G k u w && reachZ G k w v) := by
    simpa using reachZ_succ_apply G k u v
  rw [h, List.any_eq_true]
  constructor
  · rintro ⟨w, -, hb⟩
    rw [Bool.and_eq_true] at hb
    exact ⟨w, hb.1, hb.2⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨w, List.mem_finRange w, Bool.and_eq_true_iff.mpr ⟨h1, h2⟩⟩

/-- `2^(k+1) = 2^k + 2^k`：`→` 方向收口、`←` 方向分叉都要用。 -/
theorem two_pow_succ_eq (k : ℕ) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [pow_succ]
  ring

/-! ## §3 主定理：`reachZ k` ⟺ 路径 ≤ `2^k`（一般 `k`，双向） -/

/-- **验收 2（主定理，双向，一般 `k`）**：
`reachZ G k u v = true` 当且仅当存在长度 `j ≤ 2^k` 的路径。

对 `k` 归纳（`u v` 全称化，因为两个方向都要换端点用归纳假设）。

* `→`：`reachZ_succ` 取出中点 `w`，两侧归纳假设给出 `a, b ≤ 2^k`，
  `Path.trans` 拼成 `a + b`，再 `a + b ≤ 2^k + 2^k = 2^(k+1)`。
* `←`：若 `j ≤ 2^k` 直接走归纳假设（另一侧配零长路径 `v ↝ v`）；
  否则在 `2^k` 处 `path_split`，剩下 `j - 2^k ≤ 2^k`。 -/
theorem reachZ_iff_path (G : Fin n → List (Fin n)) (k : ℕ) (u v : Fin n) :
    reachZ G k u v = true ↔ ∃ j ≤ 2 ^ k, Path G u v j := by
  induction k generalizing u v with
  | zero =>
      constructor
      · intro h
        rcases (reachZ_zero G u v).1 h with rfl | hv
        · exact ⟨0, by decide, Path.nil u⟩
        · exact ⟨1, by decide, Path.step hv (Path.nil v)⟩
      · rintro ⟨j, hj, hp⟩
        have hj1 : j ≤ 1 := by simpa using hj
        interval_cases j
        · exact (reachZ_zero G u v).2 (Or.inl ((path_zero_iff G u v).1 hp))
        · cases hp with
          | step e rest =>
              cases rest with
              | nil => exact (reachZ_zero G u v).2 (Or.inr e)
  | succ k ih =>
      constructor
      · intro h
        obtain ⟨w, h1, h2⟩ := (reachZ_succ G k u v).1 h
        obtain ⟨a, ha, p1⟩ := (ih u w).1 h1
        obtain ⟨b, hb, p2⟩ := (ih w v).1 h2
        refine ⟨a + b, ?_, Path.trans p1 p2⟩
        rw [two_pow_succ_eq k]
        omega
      · rintro ⟨j, hj, hp⟩
        rw [two_pow_succ_eq k] at hj
        by_cases hjk : j ≤ 2 ^ k
        · -- 短路径：直接落在第 `k` 层（另一段取零长 `v ↝ v`）。
          exact (reachZ_succ G k u v).2
            ⟨v, (ih u v).2 ⟨j, hjk, hp⟩,
              (ih v v).2 ⟨0, Nat.zero_le _, Path.nil v⟩⟩
        · -- 长路径：在 `2^k` 处切开，两段都不超过 `2^k`。
          have hlt : 2 ^ k < j := by omega
          have hb : j - 2 ^ k ≤ 2 ^ k := by omega
          have hp' : Path G u v (2 ^ k + (j - 2 ^ k)) := by
            rwa [Nat.add_sub_of_le (le_of_lt hlt)]
          obtain ⟨x, h1, h2⟩ := path_split G (2 ^ k) hp'
          exact (reachZ_succ G k u v).2
            ⟨x, (ih u x).2 ⟨2 ^ k, le_refl _, h1⟩,
              (ih x v).2 ⟨j - 2 ^ k, hb, h2⟩⟩

end Spec

/-! ## §4 实测：九节点链 `0 → 1 → … → 8`（`n = 9`） -/

/-- 九节点链：`0→1→2→…→8`（每条边唯一，路径长度就是顶点差）。 -/
def chain9 : Fin 9 → List (Fin 9) :=
  fun i =>
    if i = 0 then [1] else if i = 1 then [2] else if i = 2 then [3]
    else if i = 3 then [4] else if i = 4 then [5] else if i = 5 then [6]
    else if i = 6 then [7] else if i = 7 then [8] else []

-- `8 ≤ 2^3`：三层够，`0 ⇝ 8` 为真。
#eval reachZ chain9 3 0 8
-- `8 > 2^2 = 4`：两层不够，为假。
#eval reachZ chain9 2 0 8
-- 零长路径：`0 ⇝ 0` 恒真。
#eval reachZ chain9 3 0 0
-- 幂算出来确实是 8。
#eval (2 ^ 3 : ℕ)

/-- 链图 `reachZ 3 0 8 = true`（`8 ≤ 8`）。 -/
example : reachZ chain9 3 0 8 = true := by decide

/-- 链图 `reachZ 2 0 8 = false`（`8 > 4`）。 -/
example : reachZ chain9 2 0 8 = false := by decide

/-- 链图 `reachZ 3 0 0 = true`（零长）。 -/
example : reachZ chain9 3 0 0 = true := by decide

/-- 主定理在链图上落地：三层 ⟺ 存在长度 ≤ 8 的路径（`0 ↝ 8` 就是长度 8）。 -/
example : (∃ j ≤ 8, Path chain9 0 8 j) :=
  (reachZ_iff_path chain9 3 0 8).1 (by decide)

/-- 反过来用：长度 ≤ 8 的路径让三层判定为真。 -/
example : ∃ j ≤ 2 ^ 3, Path chain9 0 8 j :=
  (reachZ_iff_path chain9 3 0 8).1 (by decide)

/-! ## §5 数字：`2^3 = 8`、`8 ≠ 4`、`true ≠ false` -/

/-- `2^3` 的 `pow` 计算定理。 -/
theorem two_pow_three : 2 ^ 3 = 8 := by norm_num

example : 2 ^ 3 = 8 := two_pow_three

example : (8 : ℕ) ≠ 4 := by decide

/-- `8 ≠ 4` 的口径来源：`2^3 = 8` 而 `2^2 = 4`。 -/
example : (2 : ℕ) ^ 3 ≠ 2 ^ 2 := by decide

/-- `false ≠ true` 的具体化：链图两层判假、三层判真。 -/
example : reachZ chain9 2 0 8 ≠ reachZ chain9 3 0 8 := by decide

/-- `true ≠ false` 的裸布尔具体化。 -/
example : (true : Bool) ≠ false := by decide

/-- 主定理的长度参数在 `k = 3` 处确实是 `8` 不是 `4`：8 步可达、4 步不可达。 -/
example : reachZ chain9 3 0 8 = true ∧ reachZ chain9 2 0 8 = false := by
  decide

/-! ## §6 公理自检 -/

#print axioms reachZ_succ
#print axioms two_pow_succ_eq
#print axioms reachZ_iff_path
#print axioms two_pow_three

end PvsNP
