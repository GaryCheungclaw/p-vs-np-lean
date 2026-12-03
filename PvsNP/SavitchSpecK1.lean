/-
# L12e · 规格层起点：抽象 Savitch 递归对 k ≤ 1 的正确性

本文件**只新建**，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。
纯图论 + 归纳，**不碰真机、不碰 δ**。

## 0. 先说一处卡面不一致（照实记，不硬圆）

卡给的 `reach` 在 `k = 0` 只认**一条边**（`Adj`），不含零长路径 `u = v`。
于是卡里 `reach_one` 的右边 `u = v ∨ ∃ w, Adj u w ∧ Adj w v` **不成立**：

- 三角形 `0→1→2→0` 上 `reach 1 0 0 = false`（没有任何中点能既从 `0` 出、
  又两步内回到 `0`；`0→1→2→0` 是三步），但 `0 = 0` 真；
- 链 `0→1→2` 上 `reach 1 0 1 = false`（一步路被 `k = 0` 的「恰一条边」语义
  排除了），但 `Adj 0 1` 真。

根因：卡面的 `reach` 判的是**恰 `2^k` 步**（`k = 0` 恰 1 步，`k = 1` 恰 2 步），
不是「≤ `2^k`」。仓库里已有的 N126 `evalDbl` 用的是正确口径——`k = 0` 认
`u = v ∨ v ∈ adj u`（见 `evalDbl_zero`）。所以本文件分三层：

1. `reach_zero`：按卡**原样证明**（`k = 0` ⟺ 一条边）；
2. `reach_one`：证卡面 `reach` 的**真命题**——恰 2 步
   `reach 1 u v = true ↔ ∃ w, Adj u w ∧ Adj w v`；
3. `reachZ`：采用 `evalDbl` 的口径（`k = 0` 认零长），证它的 `k ≤ 1` 语义
   「≤ 2 步」——这才是卡里那句话的正确载体；
4. 三角/链实测 + `decide` 反例 + 数字，把上面三件事钉成机检事实。

## 1. 公理账

文末 `#print axioms` 只 `propext` / `Classical.choice` / `Quot.sound`
（`decide` 的项走 `of_decide_eq_true`，不引公理）。
-/
import PvsNP.DblEval
import Mathlib.Tactic

namespace PvsNP

/-! ## §2 图、路径、卡面判定器 -/

section Spec

variable {n : ℕ}

/-- 邻接关系：`v` 在 `u` 的邻接表里。 -/
def Adj (G : Fin n → List (Fin n)) (u v : Fin n) : Prop := v ∈ G u

/-- `Adj` 的可判定性（`decide` 要用；定义体是 `v ∈ G u`，直接搬实例）。 -/
instance decidableAdj (G : Fin n → List (Fin n)) (u v : Fin n) :
    Decidable (Adj G u v) := inferInstanceAs (Decidable (v ∈ G u))

/-- 定长路径：`Path G u v k` = 从 `u` 沿边恰好走 `k` 步到 `v`。 -/
inductive Path (G : Fin n → List (Fin n)) : Fin n → Fin n → ℕ → Prop
  | nil (u) : Path G u u 0
  | step {u w v k} : Adj G u w → Path G w v k → Path G u v (k + 1)

/-- 卡面给的递归判定器：`k = 0` 只认一条边（不含 `u = v`）。 -/
def reach : (G : Fin n → List (Fin n)) → ℕ → Fin n → Fin n → Bool
  | G, 0, u, v => decide (Adj G u v)
  | G, k + 1, u, v => (List.finRange n).any fun w => reach G k u w && reach G k w v

/-- `k = 0` 的展开式（`rfl`）。 -/
theorem reach_zero_apply (G : Fin n → List (Fin n)) (u v : Fin n) :
    reach G 0 u v = decide (Adj G u v) := rfl

/-- `k + 1` 的展开式（`rfl`）。 -/
theorem reach_succ_apply (G : Fin n → List (Fin n)) (k : ℕ) (u v : Fin n) :
    reach G (k + 1) u v =
      (List.finRange n).any (fun w => reach G k u w && reach G k w v) := rfl

/-- **验收 1**：`k = 0` 判的就是一条边（卡面原式，真证）。 -/
theorem reach_zero (G : Fin n → List (Fin n)) (u v : Fin n) :
    reach G 0 u v = true ↔ Adj G u v := by
  rw [reach_zero_apply, decide_eq_true_iff]

/-- **验收 2（校正版）**：卡面 `reach` 在 `k = 1` 判的是**恰 2 步**。
卡里写的 `u = v ∨ …` 不含在这里——见 §5 的反例。 -/
theorem reach_one (G : Fin n → List (Fin n)) (u v : Fin n) :
    reach G 1 u v = true ↔ ∃ w, Adj G u w ∧ Adj G w v := by
  have h : reach G 1 u v
      = (List.finRange n).any (fun w => reach G 0 u w && reach G 0 w v) := by
    simpa using reach_succ_apply G 0 u v
  rw [h, List.any_eq_true]
  constructor
  · rintro ⟨w, -, hb⟩
    rw [Bool.and_eq_true] at hb
    exact ⟨w, (reach_zero G u w).1 hb.1, (reach_zero G w v).1 hb.2⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨w, List.mem_finRange w,
      Bool.and_eq_true_iff.mpr ⟨(reach_zero G u w).2 h1, (reach_zero G w v).2 h2⟩⟩

/-! ## §3 路径侧：`Path` 在 0、2 步上的展开（与 `reach_one` 对接） -/

/-- `0` 步路径就是 `u = v`。 -/
theorem path_zero_iff (G : Fin n → List (Fin n)) (u v : Fin n) :
    Path G u v 0 ↔ u = v := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst h
    exact Path.nil u

/-- `2` 步路径 = 存在一个中点。与 `reach_one` 同形。 -/
theorem path_two_iff (G : Fin n → List (Fin n)) (u v : Fin n) :
    Path G u v (1 + 1) ↔ ∃ w, Adj G u w ∧ Adj G w v := by
  constructor
  · intro h
    cases h with
    | step h1 h2 =>
      cases h2 with
      | step h2 h3 =>
        cases h3 with
        | nil => exact ⟨_, h1, h2⟩
  · rintro ⟨w, h1, h2⟩
    exact Path.step h1 (Path.step h2 (Path.nil v))

/-- `reach_one` 与 `Path` 的 2 步语义是同一件事。 -/
theorem reach_one_iff_path_two (G : Fin n → List (Fin n)) (u v : Fin n) :
    reach G 1 u v = true ↔ Path G u v (1 + 1) := by
  rw [reach_one, path_two_iff]

/-! ## §4 与 `evalDbl` 同口径的版本 `reachZ`（`k = 0` 认零长）

N126 的 `evalDbl` 基样例是 `decide (u = v ∨ v ∈ adj u)`（`evalDbl_zero`）；
本节的 `reachZ` 就是它在 `Fin n` 图上的写法。卡想要的「≤ 2^k」语义属于它，
不属于 §2 那个 `k = 0` 只认边的 `reach`。 -/

/-- 零长认可的递归判定器（对齐仓库 `evalDbl`）。 -/
def reachZ : (G : Fin n → List (Fin n)) → ℕ → Fin n → Fin n → Bool
  | G, 0, u, v => decide (u = v ∨ Adj G u v)
  | G, k + 1, u, v => (List.finRange n).any fun w => reachZ G k u w && reachZ G k w v

theorem reachZ_zero_apply (G : Fin n → List (Fin n)) (u v : Fin n) :
    reachZ G 0 u v = decide (u = v ∨ Adj G u v) := rfl

theorem reachZ_succ_apply (G : Fin n → List (Fin n)) (k : ℕ) (u v : Fin n) :
    reachZ G (k + 1) u v =
      (List.finRange n).any (fun w => reachZ G k u w && reachZ G k w v) := rfl

/-- `reachZ` 的 `k = 0`：零长路径或一条边。 -/
theorem reachZ_zero (G : Fin n → List (Fin n)) (u v : Fin n) :
    reachZ G 0 u v = true ↔ (u = v ∨ Adj G u v) := by
  rw [reachZ_zero_apply, decide_eq_true_iff]

/-- **卡里那句话的正确载体**：`reachZ` 在 `k = 1` 恰好判「≤ 2 步」。 -/
theorem reachZ_one (G : Fin n → List (Fin n)) (u v : Fin n) :
    reachZ G 1 u v = true ↔
      (u = v ∨ Adj G u v ∨ ∃ w, Adj G u w ∧ Adj G w v) := by
  have h : reachZ G 1 u v
      = (List.finRange n).any (fun w => reachZ G 0 u w && reachZ G 0 w v) := by
    simpa using reachZ_succ_apply G 0 u v
  rw [h, List.any_eq_true]
  constructor
  · rintro ⟨w, -, hb⟩
    rw [Bool.and_eq_true] at hb
    rcases (reachZ_zero G u w).1 hb.1 with h1 | h1
    · rcases (reachZ_zero G w v).1 hb.2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · subst h1; exact Or.inr (Or.inl h2)
    · rcases (reachZ_zero G w v).1 hb.2 with h2 | h2
      · subst h2; exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨w, h1, h2⟩)
  · rintro (rfl | hv | ⟨w, h1, h2⟩)
    · exact ⟨u, List.mem_finRange u,
        Bool.and_eq_true_iff.mpr ⟨(reachZ_zero G u u).2 (Or.inl rfl),
                                   (reachZ_zero G u u).2 (Or.inl rfl)⟩⟩
    · exact ⟨v, List.mem_finRange v,
        Bool.and_eq_true_iff.mpr ⟨(reachZ_zero G u v).2 (Or.inr hv),
                                   (reachZ_zero G v v).2 (Or.inl rfl)⟩⟩
    · exact ⟨w, List.mem_finRange w,
        Bool.and_eq_true_iff.mpr ⟨(reachZ_zero G u w).2 (Or.inr h1),
                                   (reachZ_zero G w v).2 (Or.inr h2)⟩⟩

end Spec

/-! ## §5 实测：三角形 / 链图（`#eval` 全打） -/

/-- 三角形：`0 → 1 → 2 → 0`。 -/
def triG : Fin 3 → List (Fin 3) :=
  fun i => if i = 0 then [1] else if i = 1 then [2] else [0]

/-- 链：`0 → 1 → 2`。 -/
def chainG : Fin 3 → List (Fin 3) :=
  fun i => if i = 0 then [1] else if i = 1 then [2] else []

-- 三角形：两步从 0 到 2（0→1→2）。
#eval reach triG 1 0 2
-- 三角形：两步回不到 0（0→1→2 才到 2；回路要三步）——这就是卡面 `u = v` 项的反例。
#eval reach triG 1 0 0
-- 链：0 到 2 不是一条边。
#eval reach chainG 0 0 2
-- 链：两步到 2。
#eval reach chainG 1 0 2
-- 链：一步 0→1 被 `reach` 的 k=0 排除（恰一条边语义的反面）。
#eval reach chainG 1 0 1
-- 零长口径：链上 `reachZ 1 0 0` 认 0 步。
#eval reachZ chainG 1 0 0

/-- 验收 3a：三角形 `reach 1 0 2 = true`。 -/
example : reach triG 1 0 2 = true := by decide

/-- 验收 3b：链 `reach 0 0 2 = false`（0→2 无边）。 -/
example : reach chainG 0 0 2 = false := by decide

/-- 验收 3c：链 `reach 1 0 2 = true`（0→1→2）。 -/
example : reach chainG 1 0 2 = true := by decide

/-- 反例：三角形 `reach 1 0 0 = false`，但 `0 = 0` 真——卡面原式的分歧点。 -/
example : reach triG 1 0 0 = false := by decide

/-- **卡面 `reach_one` 原式不成立**（三角形 `0 ↦ 0` 上右真左假）。 -/
theorem card_reach_one_claim_fails :
    ¬ (reach triG 1 0 0 = true ↔
        ((0 : Fin 3) = 0 ∨ ∃ w, Adj triG 0 w ∧ Adj triG w 0)) := by
  intro h
  have hf : reach triG 1 0 0 = false := by decide
  have ht : reach triG 1 0 0 = true := h.mpr (Or.inl rfl)
  rw [hf] at ht
  exact Bool.noConfusion ht

/-- 零长口径在链上补上 `0 ↦ 0`：`reachZ 1 0 0 = true`。 -/
example : reachZ chainG 1 0 0 = true := by decide

/-! ## §6 数字 -/

example : (0 : ℕ) ≠ 1 := by decide
example : (2 : ℕ) ≠ 1 := by decide

/-- 两个具体布尔值确实不同：三角两步回环（假）≠ 链两步到 2（真）。 -/
example : reach triG 1 0 0 ≠ reach chainG 1 0 2 := by decide

/-- `false ≠ true` 的具体化。 -/
example : (false : Bool) ≠ true := by decide

-- 对照：仓库 N126 已有的 `evalDbl`（基例含 `u = v`，与 `reachZ` 同口径）。
#check @evalDbl

/-! ## §7 公理自检 -/

#print axioms reach_zero
#print axioms reach_one
#print axioms path_zero_iff
#print axioms path_two_iff
#print axioms reach_one_iff_path_two
#print axioms reachZ_zero
#print axioms reachZ_one
#print axioms card_reach_one_claim_fails

end PvsNP
