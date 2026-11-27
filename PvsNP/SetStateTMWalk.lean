import PvsNP.ApplyTMWalk

/-!
# S5 通用引理：左行覆写（`eraseLeft` / `writeLσ`）

`ApplyTMWalk.lean` 的 `walkHomeL` / `writeL` 都是「原样写回」。S5 改状态段要的是
**「每步写常量 `σ`」**，所以这里补两条同构引理（任意状态类型、任意机器）：

| 引理 | 动作 | 步数 |
|---|---|---|
| `eraseLeft` | 左行、每步覆写 `σ`、撞 `μ` 停（最后一步写回 `μ`） | `\|A\| + 2` |
| `writeLσ` | 左行、每步覆写 `σ`、`c` 步（`c ≥ 1`） | `c` |

另外补一条列表工具 `eq_replicate_of_forall`：所有元素都等于 `b` 的列表就是 `replicate`。

零 sorry、零 admit；公理只用 `propext` / `Quot.sound`。
-/

namespace PvsNP
namespace SetStateTM

open PvsNP.HeadTM3
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 0. 列表工具 -/

/-- 所有元素都等于 `b` ⇒ 列表就是 `b` 的 `replicate`。 -/
theorem eq_replicate_of_forall {α : Type} {b : α} :
    ∀ {l : List α}, (∀ a ∈ l, a = b) → l = List.replicate l.length b
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x = b := h x (by simp)
    have hxs : ∀ a ∈ xs, a = b := fun a ha => h a (by simp [ha])
    show x :: xs = List.replicate (xs.length + 1) b
    rw [hx, eq_replicate_of_forall hxs, List.replicate_succ]
    simp

/-! ## 1. 左行覆写常量 + 撞字形收（`eraseLeft`） -/

/-- **左行擦**：左带 `A ++ (μ :: L)`（`μ ∉ A`），读头 `x`（`x ≠ μ`）。
每步覆写常量 `σ` 并左移；`|A| + 1` 步后撞 `μ`，最后一步写回 `μ` 停（`stay`）。
结果左带 `L`，右带 `σ^(|A|+1) ++ t`。 -/
theorem eraseLeft {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (σ μ : ΓH) (s s0 : Q)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ μ → M.δ s g = (s, σ, Dir.left))
    (hstop : M.δ s μ = (s0, μ, Dir.stay)) :
    ∀ (A : List ΓH), μ ∉ A → ∀ (x : ΓH), x ≠ μ → ∀ (L t : List ΓH),
      M.run (A.length + 2) ⟨s, A ++ (μ :: L), x, t⟩
        = ⟨s0, L, μ, List.replicate (A.length + 1) σ ++ t⟩
  | [], _, x, hx, L, t => by
    simp only [List.length_nil, List.nil_append]
    rw [show (0 : ℕ) + 2 = 1 + 1 from by omega, TM.run_add (M := M) 1 1,
      stepOf M s s x σ Dir.left hne hne' (hstep x hx) (μ :: L) t, mvLeft,
      stepOf M s s0 μ μ Dir.stay hne hne' hstop L (σ :: t), mvStay]
    simp
  | a :: A', hA, x, hx, L, t => by
    have ha : a ≠ μ := fun h => hA (by simp [h])
    have hA' : μ ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 2 = 1 + (A'.length + 2) from by omega,
      TM.run_add (M := M) 1 (A'.length + 2),
      stepOf M s s x σ Dir.left hne hne' (hstep x hx) (a :: (A' ++ μ :: L)) t, mvLeft,
      eraseLeft M σ μ s s0 hne hne' hstep hstop A' hA' a ha L (σ :: t)]
    congr 1
    simp [List.replicate_succ', List.append_assoc]

/-! ## 2. 左行覆写常量 `c` 步（`writeLσ`） -/

/-- **左行写 `σ`**：状态族 `S`，`c ≥ 1` 步每步覆写 `σ` 并左移；左带 `A ++ (y :: L)`
（`|A| = c−1`），读头 `x`。结果左带 `L`、读头 `y`、右带 `σ^c ++ t`。 -/
theorem writeLσ {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (σ : ΓH) (S : ℕ → Q)
    (hne : ∀ c, 1 ≤ c → S c ≠ M.accept) (hne' : ∀ c, 1 ≤ c → S c ≠ M.reject)
    (hδ : ∀ (c : ℕ) (g : ΓH), 1 ≤ c → M.δ (S c) g = (S (c - 1), σ, Dir.left)) :
    ∀ (c : ℕ), 1 ≤ c → ∀ (A : List ΓH), A.length = c - 1 → ∀ (y : ΓH) (L t : List ΓH)
      (x : ΓH),
      M.run c ⟨S c, A ++ (y :: L), x, t⟩ = ⟨S 0, L, y, List.replicate c σ ++ t⟩
  | 0, hc, _, _, _, _, _, _ => by omega
  | 1, hc, A, hA, y, L, t, x => by
    cases A with
    | nil =>
      simp only [List.nil_append]
      rw [stepOf M (S 1) (S 0) x σ Dir.left (hne 1 hc) (hne' 1 hc) (hδ 1 x hc) (y :: L) t,
        mvLeft]
      simp
    | cons a u => simp at hA
  | c + 2, hc, A, hA, y, L, t, x => by
    obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
      cases A with
      | nil => simp at hA
      | cons a u => exact ⟨a, u, rfl⟩
    have hA' : A'.length = (c + 1) - 1 := by simp at hA ⊢; omega
    simp only [List.cons_append]
    rw [show c + 2 = 1 + (c + 1) from by omega, TM.run_add (M := M) 1 (c + 1),
      show 1 + (c + 1) = c + 2 from by omega,
      stepOf M (S (c + 2)) (S (c + 1)) x σ Dir.left (hne (c + 2) (by omega))
        (hne' (c + 2) (by omega)) (hδ (c + 2) x (by omega)) (a :: (A' ++ y :: L)) t, mvLeft,
      writeLσ M σ S hne hne' hδ (c + 1) (by omega) A' hA' y L (σ :: t) a]
    congr 1
    simp [List.replicate_succ', List.append_assoc]

end SetStateTM
end PvsNP

#print axioms PvsNP.SetStateTM.eq_replicate_of_forall
#print axioms PvsNP.SetStateTM.eraseLeft
#print axioms PvsNP.SetStateTM.writeLσ
