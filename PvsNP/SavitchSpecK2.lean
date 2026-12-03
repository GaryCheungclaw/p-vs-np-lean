/-
# L12g · 规格层第二步：`reach 2` ↔ 路径 ≤ 4 步

本文件**只新建**，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。
延续 `PvsNP.SavitchSpecK1` 的定义（`Adj` / `Path` / `reach` / `reachZ`）。

## 0. 口径（照 K1 的记载，不硬圆）

K1 已指出：卡面 `reach` 在 `k = 0` 只认**一条边**，所以 `reach k` 判的是
**恰 `2^k` 步**；而「≤ `2^k` 步」的正确载体是 `reachZ`（`k = 0` 认零长）。
本卡因此给两条主定理：

1. `reach_two`：`reach G 2 u v = true ↔ Path G u v (2 + 2)`（恰 4 步）；
2. `reachZ_two`：`reachZ G 2 u v = true ↔ ∃ k ≤ 4, Path G u v k`（≤ 4 步，卡意原句）。

两条都双向真证。外加 `reach_two_expand`（`reach` 两步展开）、
`Path.trans`（路径拼接）、n=4 链图四值实测、数字 `4 ≠ 2`。

## 1. 公理账

文末 `#print axioms` 只 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.SavitchSpecK1
import Mathlib.Tactic

namespace PvsNP

/-! ## §2 路径拼接：`Path.trans` -/

section Spec

variable {n : ℕ}

/-- **拼接引理**：`a` 步到 `w`、再 `b` 步到 `v`，合起来正是 `a + b` 步。 -/
theorem Path.trans {G : Fin n → List (Fin n)} {u w v : Fin n} {a b : ℕ}
    (h1 : Path G u w a) (h2 : Path G w v b) : Path G u v (a + b) := by
  induction h1 generalizing v b with
  | nil u => simpa using h2
  | step e rest ih =>
      have := Path.step e (ih h2)
      simpa [Nat.succ_add] using this

/-- 拼接的逆：`a + b` 步的路径能在第 `a` 步切开（对前缀长 `a` 归纳）。 -/
theorem path_split (G : Fin n → List (Fin n)) (a : ℕ) :
    ∀ {u v : Fin n} {b : ℕ}, Path G u v (a + b) →
      ∃ w, Path G u w a ∧ Path G w v b := by
  induction a with
  | zero =>
      intro u v b h
      exact ⟨u, Path.nil u, by simpa using h⟩
  | succ a ih =>
      intro u v b h
      rw [Nat.succ_add] at h
      cases h with
      | step e rest =>
          obtain ⟨x, h1, h2⟩ := ih rest
          exact ⟨x, Path.step e h1, h2⟩

/-- `2` 步路径 = 存在中点（K1 的 `path_two_iff` 换个写法）。 -/
theorem path_two_iff' (G : Fin n → List (Fin n)) (u v : Fin n) :
    Path G u v 2 ↔ ∃ w, Adj G u w ∧ Adj G w v :=
  path_two_iff G u v

/-! ## §3 `reach` 的两步展开与主定理（恰 4 步） -/

/-- **验收 1a**：`reach` 在 `k = 2` 展开成两个 `k = 1`。 -/
theorem reach_two_expand (G : Fin n → List (Fin n)) (u v : Fin n) :
    reach G 2 u v = true ↔
      ∃ w, reach G 1 u w = true ∧ reach G 1 w v = true := by
  have h : reach G 2 u v
      = (List.finRange n).any (fun w => reach G 1 u w && reach G 1 w v) := by
    simpa using reach_succ_apply G 1 u v
  rw [h, List.any_eq_true]
  constructor
  · rintro ⟨w, -, hb⟩
    rw [Bool.and_eq_true] at hb
    exact ⟨w, hb.1, hb.2⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨w, List.mem_finRange w, Bool.and_eq_true_iff.mpr ⟨h1, h2⟩⟩

/-- **验收 1b（主定理）**：卡面 `reach` 在 `k = 2` 判的是**恰 4 步**路径。 -/
theorem reach_two (G : Fin n → List (Fin n)) (u v : Fin n) :
    reach G 2 u v = true ↔ Path G u v (2 + 2) := by
  rw [reach_two_expand]
  constructor
  · rintro ⟨w, h1, h2⟩
    exact Path.trans ((reach_one_iff_path_two G u w).1 h1)
      ((reach_one_iff_path_two G w v).1 h2)
  · intro hp
    obtain ⟨w, h1, h2⟩ := path_split G 2 hp
    exact ⟨w, (reach_one_iff_path_two G u w).2 h1,
      (reach_one_iff_path_two G w v).2 h2⟩

/-! ## §4 `reachZ` 的展开与主定理（≤ 4 步，卡意原句） -/

/-- `reachZ` 在 `k = 2` 展开成两个 `k = 1`（与 `reach_two_expand` 同构）。 -/
theorem reachZ_two_expand (G : Fin n → List (Fin n)) (u v : Fin n) :
    reachZ G 2 u v = true ↔
      ∃ w, reachZ G 1 u w = true ∧ reachZ G 1 w v = true := by
  have h : reachZ G 2 u v
      = (List.finRange n).any (fun w => reachZ G 1 u w && reachZ G 1 w v) := by
    simpa using reachZ_succ_apply G 1 u v
  rw [h, List.any_eq_true]
  constructor
  · rintro ⟨w, -, hb⟩
    rw [Bool.and_eq_true] at hb
    exact ⟨w, hb.1, hb.2⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨w, List.mem_finRange w, Bool.and_eq_true_iff.mpr ⟨h1, h2⟩⟩

/-- `reachZ 1` 给出的就是「≤ 2 步」路径。 -/
theorem reachZ_one_path {G : Fin n → List (Fin n)} {u v : Fin n}
    (h : reachZ G 1 u v = true) : ∃ k ≤ 2, Path G u v k := by
  rcases (reachZ_one G u v).1 h with rfl | hv | ⟨w, h1, h2⟩
  · exact ⟨0, by decide, Path.nil u⟩
  · exact ⟨1, by decide, Path.step hv (Path.nil v)⟩
  · exact ⟨2, by decide, Path.step h1 (Path.step h2 (Path.nil v))⟩

/-- 反过来：≤ 2 步的路径让 `reachZ 1` 为真。 -/
theorem path_le_two_reachZ_one {G : Fin n → List (Fin n)} {u v : Fin n} {k : ℕ}
    (hk : k ≤ 2) (h : Path G u v k) : reachZ G 1 u v = true := by
  interval_cases k
  · exact (reachZ_one G u v).2 (Or.inl ((path_zero_iff G u v).1 h))
  · cases h with
    | step e rest =>
        cases rest with
        | nil => exact (reachZ_one G u v).2 (Or.inr (Or.inl e))
  · obtain ⟨w, h1, h2⟩ := (path_two_iff' G u v).1 h
    exact (reachZ_one G u v).2 (Or.inr (Or.inr ⟨w, h1, h2⟩))

/-- **验收 2（主定理，卡意原句）**：`reachZ 2` ⟺ 存在长度 ≤ 4 的路径。 -/
theorem reachZ_two (G : Fin n → List (Fin n)) (u v : Fin n) :
    reachZ G 2 u v = true ↔ ∃ k ≤ 4, Path G u v k := by
  constructor
  · intro h
    obtain ⟨w, h1, h2⟩ := (reachZ_two_expand G u v).1 h
    obtain ⟨a, ha, p1⟩ := reachZ_one_path h1
    obtain ⟨b, hb, p2⟩ := reachZ_one_path h2
    exact ⟨a + b, by omega, Path.trans p1 p2⟩
  · rintro ⟨k, hk, hp⟩
    by_cases hk2 : 2 ≤ k
    · have hsplit : 2 + (k - 2) = k := by omega
      rw [← hsplit] at hp
      obtain ⟨w, h1, h2⟩ := path_split G 2 hp
      have hb : k - 2 ≤ 2 := by omega
      exact (reachZ_two_expand G u v).2
        ⟨w, path_le_two_reachZ_one (by omega) h1,
          path_le_two_reachZ_one hb h2⟩
    · have hk1 : k ≤ 1 := by omega
      have hone : reachZ G 1 u v = true := by
        interval_cases k
        · exact (reachZ_one G u v).2 (Or.inl ((path_zero_iff G u v).1 hp))
        · cases hp with
          | step e rest =>
              cases rest with
              | nil => exact (reachZ_one G u v).2 (Or.inr (Or.inl e))
      exact (reachZ_two_expand G u v).2
        ⟨v, hone, (reachZ_one G v v).2 (Or.inl rfl)⟩

end Spec

/-! ## §5 实测：n = 4 链图 `0 → 1 → 2 → 3` -/

/-- 四节点链：`0→1→2→3`。 -/
def chain4 : Fin 4 → List (Fin 4) :=
  fun i =>
    if i = 0 then [1] else if i = 1 then [2] else if i = 2 then [3] else []

-- 恰 2 步：0→1→2。
#eval reach chain4 1 0 2
-- 恰 2 步：0 到 3 是三步，不是两步。
#eval reach chain4 1 0 3
-- 恰 4 步：链上到 3 只有三步，没有四步路径。
#eval reach chain4 2 0 3
-- ≤ 4 步（reachZ 口径）：三步算数。
#eval reachZ chain4 2 0 3
-- 恰 4 步回不到 0（无回路）。
#eval reach chain4 2 0 0
-- ≤ 4 步：零长路径算数。
#eval reachZ chain4 2 0 0

/-- 链图 `reach 1 0 2 = true`（0→1→2）。 -/
example : reach chain4 1 0 2 = true := by decide

/-- 链图 `reach 1 0 3 = false`（两步到不了 3）。 -/
example : reach chain4 1 0 3 = false := by decide

/-- 链图 `reach 2 0 3 = false`（恰 4 步；链只有 3 步）。 -/
example : reach chain4 2 0 3 = false := by decide

/-- 链图 `reachZ 2 0 3 = true`（≤ 4 步）。 -/
example : reachZ chain4 2 0 3 = true := by decide

/-- 链图 `reach 2 0 0 = false`（无 4 步回路）。 -/
example : reach chain4 2 0 0 = false := by decide

/-- 链图 `reachZ 2 0 0 = true`（零长）。 -/
example : reachZ chain4 2 0 0 = true := by decide

/-! ## §6 数字 -/

example : (4 : ℕ) ≠ 2 := by decide
example : (2 : ℕ) ≠ 1 := by decide

/-- 两种口径在链图 0↦3 上确实不同：`false ≠ true`。 -/
example : reach chain4 2 0 3 ≠ reachZ chain4 2 0 3 := by decide

/-- `reach_two` 的长度参数确实是 4 不是 2：链图上 4 步口径为假而 2 步口径为真。 -/
example : reach chain4 2 0 3 = false ∧ reach chain4 1 0 2 = true := by
  decide

/-! ## §7 公理自检 -/

#print axioms Path.trans
#print axioms path_split
#print axioms reach_two_expand
#print axioms reach_two
#print axioms reachZ_two_expand
#print axioms reachZ_one_path
#print axioms path_le_two_reachZ_one
#print axioms reachZ_two

end PvsNP
