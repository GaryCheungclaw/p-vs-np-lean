import PvsNP.StepMove
import PvsNP.StepWrite

/-!
# T3 阶段 7 / 9 的「中途不停机」不变式（stepB 的 side condition）

`TM.seq` / `TM.branch` 串机时每台机器都要「到接受态之前不停机」。目前缺两条：

* 阶段 7 `StepWrite.restore`（把源段里被涂成 `y` 的 `o` 改回 `o`）：`k+2` 步，`k+1` 步之内状态恒为 `0`；
* 阶段 9 的左分支 `StepMove.moveLeft`（`moveRight` 的镜像）：`u + npad + 3` 步，
  `u + npad + 2` 步之内状态只会是 `0/1`，绝不进 `2`（接受）/`3`（拒绝）。

两条都用和 `PhaseSafe.moveRight_run_state` 一样的写法（状态 `1` 下往左走的辅助引理 +
`run_succ` 拆一步）。末尾各给一个 `decide` 实例真跑一遍。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace StepBSafe

open PvsNP Lookup

set_option autoImplicit false

/-! ## 1. `restore`（阶段 7） -/

/-- **`restore` 的前缀安全**：`k+2` 步之内（`i ≤ k+1`）状态恒为 `0`。 -/
theorem restore_run_zero : ∀ (k i : ℕ) (L R : List ΓL), i ≤ k + 1 →
    (StepWrite.restore.run i ⟨0, L, y, List.replicate k y ++ z :: R⟩).state = (0 : Fin 3)
  | 0, i, L, R, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rfl
    · rw [List.replicate_zero, List.nil_append, StepWrite.restore_yz L R]
  | k + 1, i, L, R, hi => by
    rcases i with _ | j
    · rfl
    · have hj : j ≤ k + 1 := by omega
      rw [show List.replicate (k + 1) y ++ z :: R = y :: (List.replicate k y ++ z :: R) from by
        rw [List.replicate_succ, List.cons_append]]
      rw [show j + 1 = 1 + j by omega, TM.run_add,
        StepWrite.restore_y L (List.replicate k y ++ z :: R)]
      exact restore_run_zero k j (o :: L) R hj

/-- **阶段 7 的不停机不变式**：`restore` 到接受态之前（`i ≤ k+1`）既不是 `1` 也不是 `2`。 -/
theorem restore_run_state (k : ℕ) (L R : List ΓL) (i : ℕ) (hi : i ≤ k + 1) :
    (StepWrite.restore.run i ⟨0, L, y, List.replicate k y ++ z :: R⟩).state ≠ (1 : Fin 3) ∧
    (StepWrite.restore.run i ⟨0, L, y, List.replicate k y ++ z :: R⟩).state ≠ (2 : Fin 3) := by
  have h := restore_run_zero k i L R hi
  rw [h]
  exact ⟨by decide, by decide⟩

/-! ## 2. `moveLeft`（阶段 9 的左分支） -/

/-- 状态 `1` 下往左走过 `A`（只含 `w`/`o`），停在 `h` 上一格之前：状态恒为 `1`。 -/
theorem ml_skip_state : ∀ (A : List ΓL) (post R : List ΓL) (g h : ΓL) (i : ℕ),
    (g = w ∨ g = o) → (∀ c ∈ A, c = w ∨ c = o) → i ≤ A.length + 1 →
    ((StepMove.moveLeft).run i ⟨1, A ++ h :: post, g, R⟩).state = (1 : Fin 4)
  | [], post, R, g, h, i, hg, _, hi => by
    have hi1 : i ≤ 1 := by simpa using hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rfl
    · rcases hg with hh | hh
      · subst hh
        show (StepMove.moveLeft.run 1 ⟨1, h :: post, w, R⟩).state = (1 : Fin 4)
        rw [StepMove.ml_step_w post h R]
      · subst hh
        show (StepMove.moveLeft.run 1 ⟨1, h :: post, o, R⟩).state = (1 : Fin 4)
        rw [StepMove.ml_step_o post h R]
  | c :: A, post, R, g, h, i, hg, hA, hi => by
    have hc : c = w ∨ c = o := hA c (by simp)
    have hA' : ∀ d ∈ A, d = w ∨ d = o := fun d hd => hA d (by simp [hd])
    rcases i with _ | j
    · rfl
    · have hj : j ≤ A.length + 1 := by
        simp only [List.length_cons] at hi
        omega
      have h1 : (StepMove.moveLeft).run 1 ⟨1, (c :: A) ++ h :: post, g, R⟩
          = ⟨1, A ++ h :: post, c, g :: R⟩ := by
        rw [show (c :: A) ++ h :: post = c :: (A ++ h :: post) from rfl]
        rcases hg with hh | hh
        · subst hh
          exact StepMove.ml_step_w (A ++ h :: post) c R
        · subst hh
          exact StepMove.ml_step_o (A ++ h :: post) c R
      rw [show j + 1 = 1 + j by omega, TM.run_add, h1]
      exact ml_skip_state A post (g :: R) c h j hc hA' hj

/-- **阶段 9（左）的不停机不变式**：`moveLeft` 到接受态之前（`i ≤ u + npad + 2`）
状态既不是 `2`（接受）也不是 `3`（拒绝）。 -/
theorem moveLeft_run_state (npad u : ℕ) (pre R : List ΓL) (i : ℕ)
    (hi : i ≤ u + npad + 2) :
    ((StepMove.moveLeft).run i
        ⟨0, List.replicate (u + 1) o ++ (List.replicate npad w ++ z :: pre), x, R⟩).state ≠ 2 ∧
    ((StepMove.moveLeft).run i
        ⟨0, List.replicate (u + 1) o ++ (List.replicate npad w ++ z :: pre), x, R⟩).state ≠ 3 := by
  rcases i with _ | j
  · have h0 : (StepMove.moveLeft.run 0
        ⟨0, List.replicate (u + 1) o ++ (List.replicate npad w ++ z :: pre), x, R⟩).state
        = (0 : Fin 4) := rfl
    rw [h0]
    exact ⟨by decide, by decide⟩
  · have hj : j ≤ u + npad + 1 := by omega
    rw [List.replicate_succ]
    simp only [List.cons_append]
    rw [show j + 1 = 1 + j by omega, TM.run_add,
      StepMove.ml_step0 (List.replicate u o ++ (List.replicate npad w ++ z :: pre)) o R]
    have h := ml_skip_state (List.replicate u o ++ List.replicate npad w) pre (z :: R) o z j
      (Or.inr rfl)
      (by
        intro c hc
        rcases List.mem_append.mp hc with h' | h'
        · exact Or.inr (List.eq_of_mem_replicate h')
        · exact Or.inl (List.eq_of_mem_replicate h'))
      (by simp only [List.length_append, List.length_replicate]; omega)
    have h' : (StepMove.moveLeft.run j
        ⟨1, List.replicate u o ++ (List.replicate npad w ++ z :: pre), o, z :: R⟩).state
        = (1 : Fin 4) := by
      have e : List.replicate u o ++ (List.replicate npad w ++ z :: pre)
          = List.replicate u o ++ List.replicate npad w ++ z :: pre := by
        rw [List.append_assoc]
      rw [e]
      exact h
    rw [h']
    exact ⟨by decide, by decide⟩

/-! ## 3. `decide` 实例 -/

/-- 阶段 7：`k = 2` 的源段 `y y y z`，`4` 步之内状态不是 `1`/`2`（真跑）。 -/
example : (StepWrite.restore.run 3 ⟨0, [w], y, [y, y, z]⟩).state = (0 : Fin 3) := by decide

/-- 阶段 9（左）：一元段 `o o o o`、`npad = 0`，第 `5` 步时状态还是 `1`（还没刹车）。 -/
example : (StepMove.moveLeft.run 5 ⟨0, [o, o, o, o, z], x, []⟩).state = (1 : Fin 4) := by decide

/-- 阶段 9（左）：`ok` 情形 —— `npad = 2`、段 `o o`，第 `4` 步时状态仍是 `1`。 -/
example : (StepMove.moveLeft.run 4 ⟨0, [o, o, w, w, z], x, [o]⟩).state = (1 : Fin 4) := by decide

end StepBSafe
end PvsNP

#print axioms PvsNP.StepBSafe.restore_run_state
#print axioms PvsNP.StepBSafe.moveLeft_run_state
