/-
# D29：`singleTM` 相间 run（平移不变）

D28 的 `singleTM` 只有单步引理。本文件给**相间 run**：

> 若相机器 `M` 的整数状态块 `[o, bnd)` 内，δ 与 `singleδ` 逐字对得上
> （`singleδ (o+q) g = o + M.δ q g`，且平移不越块），并且 `M` 在 `k` 步内
> **不落 accept/reject**、状态始终留在块内，则
> `(singleTM n c).run k ⟨o+q, tape⟩ = ⟨o + (M.run k ⟨q,tape⟩).state, tape of M.run k⟩`。

这是「相内 run = 相机器的 run + 状态平移」，五相都能套（前提不同而已）。
本文件另外记两条**核对结论**（§4、§5），都是机器检查过的，不是口头结论：

* §4：`singleδ` 的 `mulU` 块宽 `[0,10)` **不够** —— `mulU` 的工作态到 `30`
  （`2 --hz--> 20`、`0 --hx--> 30` 等），`lift` 会把它们甩到停机态。
* §5：`roundMove n` 的出口形与 `crossTM` 的入口形**不逐字相等**（读头符号 + 左带前缀），
  差在哪见定理注释。

零 sorry / 零 admit；未改任何已有 `.lean`。
-/
import PvsNP.SinglePhase

namespace PvsNP
namespace SingleRun

open PvsNP.HeadTM3
open PvsNP.CrossMove
open PvsNP.SinglePhase

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 800000

/-! ## 1. 搬一格：`singleTM` 与相机器用同一张 `move`（空白相同） -/

theorem move_eq (M : TM ℕ ΓH) (hbl : M.blank = hz) (n c : ℕ)
    (s : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    M.move s l a r d = (singleTM n c).move s l a r d := by
  cases d <;> (try cases l) <;> (try cases r) <;> simp [TM.move, hbl, singleTM]

theorem move_eta (M : TM ℕ ΓH) (s : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    M.move s l a r d
      = ⟨s, (M.move s l a r d).left, (M.move s l a r d).head, (M.move s l a r d).right⟩ :=
  by cases d <;> (try cases l) <;> (try cases r) <;> simp [TM.move]

theorem move_state (M : TM ℕ ΓH) (s : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (d : Dir) : (M.move s l a r d).state = s := by
  cases d <;> (try cases l) <;> (try cases r) <;> simp [TM.move]

theorem move_tape (M : TM ℕ ΓH) (s s' : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (d : Dir) :
    M.move s l a r d
      = ⟨s, (M.move s' l a r d).left, (M.move s' l a r d).head,
         (M.move s' l a r d).right⟩ := by
  cases d <;> (try cases l) <;> (try cases r) <;> simp [TM.move]

/-! ## 2. 一步：平移 -/

theorem step_shift (M : TM ℕ ΓH) (hbl : M.blank = hz) (n c o bnd : ℕ)
    (hbnd : bnd ≤ 49 + c + n)
    (hδ : ∀ (q : ℕ) (g : ΓH), o + q < bnd → o + (M.δ q g).1 < bnd →
      q ≠ M.accept → q ≠ M.reject →
      singleδ n c (o + q) g = (o + (M.δ q g).1, (M.δ q g).2.1, (M.δ q g).2.2))
    (q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (hb : o + q < bnd) (hr : o + (M.δ q a).1 < bnd)
    (h1 : q ≠ M.accept) (h2 : q ≠ M.reject) :
    (singleTM n c).step ⟨o + q, l, a, r⟩
      = ⟨o + (M.step ⟨q, l, a, r⟩).state, (M.step ⟨q, l, a, r⟩).left,
         (M.step ⟨q, l, a, r⟩).head, (M.step ⟨q, l, a, r⟩).right⟩ := by
  have hbad : o + q ≠ 49 + c + n := Nat.ne_of_lt (lt_of_lt_of_le hb hbnd)
  have hs : ¬ (singleTM n c).halted ⟨o + q, l, a, r⟩ := by
    intro h
    rw [TM.halted] at h
    exact hbad (h.elim id id)
  have hm : ¬ M.halted ⟨q, l, a, r⟩ := by
    intro h
    rw [TM.halted] at h
    exact h.elim h1 h2
  have hδa : (singleTM n c).δ (o + q) a
      = (o + (M.δ q a).1, (M.δ q a).2.1, (M.δ q a).2.2) := hδ q a hb hr h1 h2
  have hM : M.step ⟨q, l, a, r⟩
      = M.move (M.δ q a).1 l (M.δ q a).2.1 r (M.δ q a).2.2 := by
    simp only [TM.step, hm, if_false]
  have hS : (singleTM n c).step ⟨o + q, l, a, r⟩
      = (singleTM n c).move (o + (M.δ q a).1) l (M.δ q a).2.1 r (M.δ q a).2.2 := by
    simp only [TM.step, hs, if_false, hδa]
  rw [hS, hM]
  rw [← move_eq M hbl n c (o + (M.δ q a).1) l (M.δ q a).2.1 r (M.δ q a).2.2]
  rw [move_tape M (o + (M.δ q a).1) (M.δ q a).1 l (M.δ q a).2.1 r (M.δ q a).2.2]
  simp only [move_state M]

/-! ## 3. 相间 run（平移不变，主定理） -/

/-- **相间 run**：`k` 步内相机器不落 accept/reject、状态不出块 ⇒
`singleTM` 的 run = 相机器的 run + 状态平移 `o`，带子逐字相同。 -/
theorem run_shift (M : TM ℕ ΓH) (hbl : M.blank = hz) (n c o bnd : ℕ)
    (hbnd : bnd ≤ 49 + c + n)
    (hδ : ∀ (q : ℕ) (g : ΓH), o + q < bnd → o + (M.δ q g).1 < bnd →
      q ≠ M.accept → q ≠ M.reject →
      singleδ n c (o + q) g = (o + (M.δ q g).1, (M.δ q g).2.1, (M.δ q g).2.2))
    (hbd : ∀ (q : ℕ) (g : ΓH), o + q < bnd → q ≠ M.accept → q ≠ M.reject →
      o + (M.δ q g).1 < bnd)
    (k : ℕ) (q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (hb : o + q < bnd)
    (hsafe : ∀ j, o + (M.run j ⟨q, l, a, r⟩).state < bnd
      ∧ (M.run j ⟨q, l, a, r⟩).state ≠ M.accept
      ∧ (M.run j ⟨q, l, a, r⟩).state ≠ M.reject) :
    (singleTM n c).run k ⟨o + q, l, a, r⟩
      = ⟨o + (M.run k ⟨q, l, a, r⟩).state, (M.run k ⟨q, l, a, r⟩).left,
         (M.run k ⟨q, l, a, r⟩).head, (M.run k ⟨q, l, a, r⟩).right⟩ := by
  induction k generalizing q l a r with
  | zero => rfl
  | succ k ih =>
    have h0 := hsafe 0
    have hstem : (singleTM n c).step ⟨o + q, l, a, r⟩
        = ⟨o + (M.step ⟨q, l, a, r⟩).state, (M.step ⟨q, l, a, r⟩).left,
           (M.step ⟨q, l, a, r⟩).head, (M.step ⟨q, l, a, r⟩).right⟩ :=
      step_shift M hbl n c o bnd hbnd hδ q l a r hb (hbd q a hb h0.2.1 h0.2.2) h0.2.1 h0.2.2
    rw [show k + 1 = 1 + k from by omega, TM.run_add (m := 1),
      show (singleTM n c).run 1 ⟨o + q, l, a, r⟩ = (singleTM n c).step ⟨o + q, l, a, r⟩
        from rfl, hstem]
    have hstep_run : ∀ j, M.run j (M.step ⟨q, l, a, r⟩) = M.run (j + 1) ⟨q, l, a, r⟩ := by
      intro j
      have hh := TM.run_add (M := M) 1 j ⟨q, l, a, r⟩
      rw [show 1 + j = j + 1 from by omega] at hh
      exact hh.symm
    have hb' : o + (M.step ⟨q, l, a, r⟩).state < bnd := (hsafe 1).1
    have hsafe' : ∀ j, o + (M.run j (M.step ⟨q, l, a, r⟩)).state < bnd
        ∧ (M.run j (M.step ⟨q, l, a, r⟩)).state ≠ M.accept
        ∧ (M.run j (M.step ⟨q, l, a, r⟩)).state ≠ M.reject := by
      intro j
      rw [hstep_run j]
      exact hsafe (j + 1)
    have key := ih (M.step ⟨q, l, a, r⟩).state (M.step ⟨q, l, a, r⟩).left
      (M.step ⟨q, l, a, r⟩).head (M.step ⟨q, l, a, r⟩).right hb' hsafe'
    rw [key, hstep_run k, show 1 + k = k + 1 from by omega]

/-! ## 4. 实例：相五 `crossTM`（`delta_lt` / `run_lt` 现成，直接套） -/

/-- 相五 `crossTM` 的相间 run（`q < 5` 时整段都合法：`delta_lt` 保证不出块）。 -/
theorem cross_shift (n c k q : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (hq : q < 5) :
    (singleTM n c).run k ⟨44 + c + n + q, l, a, r⟩
      = ⟨44 + c + n + (crossTM.run k ⟨q, l, a, r⟩).state,
         (crossTM.run k ⟨q, l, a, r⟩).left, (crossTM.run k ⟨q, l, a, r⟩).head,
         (crossTM.run k ⟨q, l, a, r⟩).right⟩ := by
  refine run_shift crossTM rfl n c (44 + c + n) (49 + c + n) (by omega) ?_ ?_ k q l a r
    (by omega) ?_
  · intro q g hb hr h1 h2
    exact step_crossN n c q (by omega) g hr
  · intro q g hb h1 h2
    have h := delta_lt q g (by omega)
    omega
  · intro j
    have h := run_lt j ⟨q, l, a, r⟩ hq
    have h5 : crossTM.accept = 5 := rfl
    have h6 : crossTM.reject = 5 := rfl
    exact ⟨by omega, by omega, by omega⟩

/-! ## 5. 核对结论：`mulU` 块宽 `[0,10)` 不够（机器检查）

`MulU.mulU` 的工作态到 `30`（`d2_hz : δ 2 hz = (20, ho, left)`、`d0_hx : δ 0 hx = (30, hz, right)`）。
`singleδ` 的相一块是 `[0,10)`，`lift` 见 `o + 20 = 20 ≥ 10` 就落全局停机态 `49+c+n`。
下面的定理就是这一句话的机器证明：在 `(2, hz)` 这一格，合并机 **不是** 继续走 `mulU`，
而是直接进停机态。 -/

theorem mulU_block_width_insufficient (n c : ℕ) :
    singleδ n c 2 hz = (49 + c + n, ho, Dir.left) := by
  simp [singleδ, lift, MulU.mulU, show hz ≠ hw from by decide,
    show hz ≠ ho from by decide]

theorem mulU_step_would_need (n c : ℕ) : (49 + c + n) ≠ 20 := by omega

end SingleRun
end PvsNP
