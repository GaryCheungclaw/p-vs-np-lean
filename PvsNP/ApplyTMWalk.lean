import PvsNP.HeadTM3

/-!
# S4 通用行走引理（`applyTM` 的骨架）

配置段机器都是「单带头 + 定宽格」上的局部动作：右行/左行、原样写回或覆写一个常量符号、
撞到某个字形就停。这里把四类动作各证一条**与机器无关**的引理（任意状态类型 `Q`），
后面的 `applyTM` / 将来的 `setStateTM` 都直接实例化，不再各写一遍归纳。

四条：

| 引理 | 动作 | 步数 |
|---|---|---|
| `walkHit` | 右行、原样写回、撞 `μ` 收（最后一步按 `(s',a',dd)` 走） | `\|A\| + 2` |
| `writeR` | 右行、每步覆写常量 `σ`，`c` 步 | `c` |
| `writeL` | 左行、原样写回，`c` 步 | `c` |
| `walkHomeL` | 左行、原样写回、撞 `σ` 收 | `\|A\| + 2` |

零 sorry、零 admit；公理只用 `propext` / `Quot.sound`。
-/

namespace PvsNP
namespace ApplyTM

open PvsNP.HeadTM3

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. `move` 的三个形状（都是 `rfl`） -/

theorem mvStay {Q : Type} (M : TM Q ΓH) (s : Q) (L t : List ΓH) (a : ΓH) :
    M.move s L a t Dir.stay = ⟨s, L, a, t⟩ := rfl

theorem mvRight {Q : Type} (M : TM Q ΓH) (s : Q) (L : List ΓH) (a b : ΓH) (r : List ΓH) :
    M.move s L a (b :: r) Dir.right = ⟨s, a :: L, b, r⟩ := rfl

theorem mvLeft {Q : Type} (M : TM Q ΓH) (s : Q) (b : ΓH) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    M.move s (b :: L) a t Dir.left = ⟨s, L, b, a :: t⟩ := rfl

/-! ## 2. 单步展开（任意状态类型） -/

/-- 单步：状态 `s` 读 `a`，按 `δ s a = (s',a',dd)` 写 `a'`、按 `dd` 移位。 -/
theorem stepOf {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (s s' : Q) (a a' : ΓH) (dd : Dir)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hδ : M.δ s a = (s', a', dd)) (L r : List ΓH) :
    M.run 1 ⟨s, L, a, r⟩ = M.move s' L a' r dd := by
  have hh : ¬ M.halted ⟨s, L, a, r⟩ := fun h => h.elim hne hne'
  show M.step ⟨s, L, a, r⟩ = _
  unfold TM.step
  rw [if_neg hh, hδ]

/-! ## 3. 右行 + 撞字形收 -/

/-- **右行撞 `μ`**：左带 `L`、读头 `x`（`x ≠ μ`）、右带 `A ++ μ :: t`（`μ ∉ A`）。
`|A| + 2` 步后按 `(s',a',dd)` 收，左带 `A^rev ++ x :: L`。 -/
theorem walkHit {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (μ : ΓH) (s s' : Q) (a' : ΓH) (dd : Dir)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ μ → M.δ s g = (s, g, Dir.right))
    (hhit : M.δ s μ = (s', a', dd)) :
    ∀ (A : List ΓH), μ ∉ A → ∀ (x : ΓH), x ≠ μ → ∀ (L t : List ΓH),
      M.run (A.length + 2) ⟨s, L, x, A ++ μ :: t⟩ = M.move s' (A.reverse ++ (x :: L)) a' t dd
  | [], _, x, hx, L, t => by
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 : ℕ) + 2 = 1 + 1 from by omega, TM.run_add (M := M) 1 1,
      stepOf M s s x x Dir.right hne hne' (hstep x hx) L (μ :: t), mvRight,
      stepOf M s s' μ a' dd hne hne' hhit (x :: L) t]
  | a :: A', hA, x, hx, L, t => by
    have ha : a ≠ μ := fun h => hA (by simp [h])
    have hA' : μ ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 2 = 1 + (A'.length + 2) from by omega,
      TM.run_add (M := M) 1 (A'.length + 2),
      stepOf M s s x x Dir.right hne hne' (hstep x hx) L (a :: (A' ++ μ :: t)), mvRight,
      walkHit M μ s s' a' dd hne hne' hstep hhit A' hA' a ha (x :: L) t,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 4. 右行覆写常量 -/

/-- **右行写 `σ`**：状态族 `S`，`c ≥ 1` 步每步写常量 `σ`，右带 `A ++ y :: rest`
（`|A| = c−1`）。结果左带 `σ^c ++ L`，读头落到 `y`。 -/
theorem writeR {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (σ : ΓH) (S : ℕ → Q)
    (hne : ∀ c, 1 ≤ c → S c ≠ M.accept) (hne' : ∀ c, 1 ≤ c → S c ≠ M.reject)
    (hδ : ∀ (c : ℕ) (g : ΓH), 1 ≤ c → M.δ (S c) g = (S (c - 1), σ, Dir.right)) :
    ∀ (c : ℕ), 1 ≤ c → ∀ (A : List ΓH), A.length = c - 1 → ∀ (L : List ΓH) (x y : ΓH)
      (rest : List ΓH),
      M.run c ⟨S c, L, x, A ++ y :: rest⟩ = ⟨S 0, List.replicate c σ ++ L, y, rest⟩
  | 0, hc, _, _, _, _, _, _ => by omega
  | 1, hc, A, hA, L, x, y, rest => by
    cases A with
    | nil =>
      simp only [List.nil_append]
      rw [stepOf M (S 1) (S 0) x σ Dir.right (hne 1 hc) (hne' 1 hc) (hδ 1 x hc) L (y :: rest),
        mvRight]
      rfl
    | cons a t => simp at hA
  | c + 2, hc, A, hA, L, x, y, rest => by
    obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
      cases A with
      | nil => simp at hA
      | cons a t => exact ⟨a, t, rfl⟩
    have hA' : A'.length = (c + 1) - 1 := by simp at hA ⊢; omega
    simp only [List.cons_append]
    rw [show c + 2 = 1 + (c + 1) from by omega, TM.run_add (M := M) 1 (c + 1),
      show 1 + (c + 1) = c + 2 from by omega,
      stepOf M (S (c + 2)) (S (c + 1)) x σ Dir.right (hne (c + 2) (by omega))
        (hne' (c + 2) (by omega)) (hδ (c + 2) x (by omega)) L (a :: (A' ++ y :: rest)), mvRight,
      writeR M σ S hne hne' hδ (c + 1) (by omega) A' hA' (σ :: L) a y rest,
      rep_cons_append (c + 1) σ L]

/-! ## 5. 左行 + 原样写回（计数） -/

/-- **左行 `c` 步**：状态族 `S`，左带 `A ++ (y :: L)`（`|A| = c−1`），读头 `x`。
`c` 步后读头落到 `y`，走过的一切倒序进右带。 -/
theorem writeL {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (S : ℕ → Q)
    (hne : ∀ c, 1 ≤ c → S c ≠ M.accept) (hne' : ∀ c, 1 ≤ c → S c ≠ M.reject)
    (hδ : ∀ (c : ℕ) (g : ΓH), 1 ≤ c → M.δ (S c) g = (S (c - 1), g, Dir.left)) :
    ∀ (c : ℕ), 1 ≤ c → ∀ (A : List ΓH), A.length = c - 1 → ∀ (y : ΓH) (L t : List ΓH)
      (x : ΓH),
      M.run c ⟨S c, A ++ (y :: L), x, t⟩ = ⟨S 0, L, y, A.reverse ++ (x :: t)⟩
  | 0, hc, _, _, _, _, _, _ => by omega
  | 1, hc, A, hA, y, L, t, x => by
    cases A with
    | nil =>
      simp only [List.nil_append, List.reverse_nil]
      rw [stepOf M (S 1) (S 0) x x Dir.left (hne 1 hc) (hne' 1 hc) (hδ 1 x hc) (y :: L) t,
        mvLeft]
    | cons a u => simp at hA
  | c + 2, hc, A, hA, y, L, t, x => by
    obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
      cases A with
      | nil => simp at hA
      | cons a t => exact ⟨a, t, rfl⟩
    have hA' : A'.length = (c + 1) - 1 := by simp at hA ⊢; omega
    simp only [List.cons_append]
    rw [show c + 2 = 1 + (c + 1) from by omega, TM.run_add (M := M) 1 (c + 1),
      show 1 + (c + 1) = c + 2 from by omega,
      stepOf M (S (c + 2)) (S (c + 1)) x x Dir.left (hne (c + 2) (by omega))
        (hne' (c + 2) (by omega)) (hδ (c + 2) x (by omega)) (a :: (A' ++ y :: L)) t, mvLeft,
      writeL M S hne hne' hδ (c + 1) (by omega) A' hA' y L (x :: t) a,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 6. 左行 + 撞墙收 -/

/-- **左行撞 `σ`**：左带 `A ++ (σ :: L)`（`σ ∉ A`），读头 `x`（`x ≠ σ`）。
`|A| + 2` 步后停在 `σ` 上（`stay`），左带 `L`。 -/
theorem walkHomeL {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (σ : ΓH) (s s0 : Q)
    (hne : s ≠ M.accept) (hne' : s ≠ M.reject)
    (hstep : ∀ g, g ≠ σ → M.δ s g = (s, g, Dir.left))
    (hstop : M.δ s σ = (s0, σ, Dir.stay)) :
    ∀ (A : List ΓH), σ ∉ A → ∀ (x : ΓH), x ≠ σ → ∀ (L t : List ΓH),
      M.run (A.length + 2) ⟨s, A ++ (σ :: L), x, t⟩ = ⟨s0, L, σ, A.reverse ++ (x :: t)⟩
  | [], _, x, hx, L, t => by
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 : ℕ) + 2 = 1 + 1 from by omega, TM.run_add (M := M) 1 1,
      stepOf M s s x x Dir.left hne hne' (hstep x hx) (σ :: L) t, mvLeft,
      stepOf M s s0 σ σ Dir.stay hne hne' hstop L (x :: t), mvStay]
  | a :: A', hA, x, hx, L, t => by
    have ha : a ≠ σ := fun h => hA (by simp [h])
    have hA' : σ ∉ A' := fun h => hA (by simp [h])
    simp only [List.length_cons, List.cons_append]
    rw [show A'.length + 1 + 2 = 1 + (A'.length + 2) from by omega,
      TM.run_add (M := M) 1 (A'.length + 2),
      stepOf M s s x x Dir.left hne hne' (hstep x hx) (a :: (A' ++ σ :: L)) t, mvLeft,
      walkHomeL M σ s s0 hne hne' hstep hstop A' hA' a ha L (x :: t),
      List.reverse_cons, List.append_assoc, List.singleton_append]


/-! ## 7. 右行逐位覆写（每步的符号随计数器变） -/

/-- 左带累积（最近优先）：`written p c = [p 1, p 2, …, p c]`。 -/
def written (p : ℕ → ΓH) : ℕ → List ΓH
  | 0 => []
  | k + 1 => written p k ++ [p (k + 1)]

theorem written_length (p : ℕ → ΓH) : ∀ c : ℕ, (written p c).length = c
  | 0 => rfl
  | k + 1 => by
    show (written p k ++ [p (k + 1)]).length = k + 1
    simp [written_length p k]

theorem written_notMem (p : ℕ → ΓH) (σ : ΓH) (h : ∀ k, p k ≠ σ) :
    ∀ c : ℕ, σ ∉ written p c
  | 0 => by simp [written]
  | k + 1 => by
    show σ ∉ written p k ++ [p (k + 1)]
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h1
    · exact written_notMem p σ h k h1
    · exact h (k + 1) (List.mem_singleton.mp h1).symm

/-- **右行逐位覆写**：还剩 `c` 个格位时写 `p c`，`c` 从初值降到 1。
右带 `A ++ y :: rest`（`|A| = c−1`）；结果左带 `written p c ++ L`，读头落到 `y`。 -/
theorem writePat {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (p : ℕ → ΓH) (S : ℕ → Q)
    (hne : ∀ c, 1 ≤ c → S c ≠ M.accept) (hne' : ∀ c, 1 ≤ c → S c ≠ M.reject)
    (hδ : ∀ (c : ℕ) (g : ΓH), 1 ≤ c → M.δ (S c) g = (S (c - 1), p c, Dir.right)) :
    ∀ (c : ℕ), 1 ≤ c → ∀ (A : List ΓH), A.length = c - 1 → ∀ (L : List ΓH) (x y : ΓH)
      (rest : List ΓH),
      M.run c ⟨S c, L, x, A ++ y :: rest⟩ = ⟨S 0, written p c ++ L, y, rest⟩
  | 0, hc, _, _, _, _, _, _ => by omega
  | 1, hc, A, hA, L, x, y, rest => by
    cases A with
    | nil =>
      simp only [List.nil_append]
      rw [stepOf M (S 1) (S 0) x (p 1) Dir.right (hne 1 hc) (hne' 1 hc) (hδ 1 x hc) L
        (y :: rest), mvRight]
      rfl
    | cons a t => simp at hA
  | c + 2, hc, A, hA, L, x, y, rest => by
    obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
      cases A with
      | nil => simp at hA
      | cons a t => exact ⟨a, t, rfl⟩
    have hA' : A'.length = (c + 1) - 1 := by simp at hA ⊢; omega
    simp only [List.cons_append]
    rw [show c + 2 = 1 + (c + 1) from by omega, TM.run_add (M := M) 1 (c + 1),
      show 1 + (c + 1) = c + 2 from by omega,
      stepOf M (S (c + 2)) (S (c + 1)) x (p (c + 2)) Dir.right (hne (c + 2) (by omega))
        (hne' (c + 2) (by omega)) (hδ (c + 2) x (by omega)) L (a :: (A' ++ y :: rest)), mvRight,
      writePat M p S hne hne' hδ (c + 1) (by omega) A' hA' (p (c + 2) :: L) a y rest]
    congr 1
    rw [show written p (c + 2) = written p (c + 1) ++ [p (c + 2)] from rfl, List.append_assoc,
      List.singleton_append]

end ApplyTM
end PvsNP

#print axioms PvsNP.ApplyTM.stepOf
#print axioms PvsNP.ApplyTM.walkHit
#print axioms PvsNP.ApplyTM.writeR
#print axioms PvsNP.ApplyTM.writeL
#print axioms PvsNP.ApplyTM.walkHomeL
#print axioms PvsNP.ApplyTM.writePat
