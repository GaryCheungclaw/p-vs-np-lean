import PvsNP.StepPhase

/-!
# T3 阶段 3：把读写头标记搬一格（`moveRight`）

定宽格子的形状是

```
encCellW W v = o^(v+1) z w^(W-(v+2))          （普通格）
encHeadW W v = o^(v+1) x w^(W-(v+2))          （头所在格，`x` 顶替 `z`）
```

「头往右挪一格」= 当前格的 `x` 改回 `z`，然后一直右移跳过本格的填充 `w`
和下一格的一元段 `o`，撞到下一格的终止符 `z` 就把它改写成 `x`。
关键观察：**`w` 和 `o` 都不可能是终止符**，所以「跳过」只需要一个状态。

`moveRight` 用 4 个状态：`0` 起点、`1` 跳过、`2` 完成、`3` 拒绝。

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace StepMove

open PvsNP Lookup Lookup.CfgCodec

/-- 头往右挪一格。 -/
def moveRight : TM (Fin 4) ΓL where
  start := 0
  accept := 2
  reject := 3
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = x then (1, z, Dir.right) else (3, g, Dir.stay))
    else if q = 1 then
      (if g = w then (1, g, Dir.right)
       else if g = o then (1, g, Dir.right)
       else if g = z then (2, x, Dir.stay) else (3, g, Dir.stay))
    else (q, g, Dir.stay)

/-! ## 一、单步 -/

/-- 起点：把 `x` 改回 `z`，右移一格。 -/
theorem mr_step0 (L : List ΓL) (g : ΓL) (R : List ΓL) :
    moveRight.run 1 ⟨0, L, x, g :: R⟩ = ⟨1, z :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, moveRight, TM.move]

/-- 跳过 `w`。 -/
theorem mr_step_w (L : List ΓL) (g : ΓL) (R : List ΓL) :
    moveRight.run 1 ⟨1, L, w, g :: R⟩ = ⟨1, w :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, moveRight, TM.move, show w ≠ z from by decide]

/-- 跳过 `o`。 -/
theorem mr_step_o (L : List ΓL) (g : ΓL) (R : List ΓL) :
    moveRight.run 1 ⟨1, L, o, g :: R⟩ = ⟨1, o :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, moveRight, TM.move, show o ≠ w from by decide,
    show o ≠ z from by decide]

/-- 撞到终止符 `z`：改写成 `x` 并停下。 -/
theorem mr_step_z (L : List ΓL) (R : List ΓL) :
    moveRight.run 1 ⟨1, L, z, R⟩ = ⟨2, L, x, R⟩ := by
  simp [TM.run, TM.step, TM.halted, moveRight, TM.move, show z ≠ w from by decide,
    show z ≠ o from by decide]

/-! ## 二、跳过一段（只含 `w` / `o`） -/

/-- 一般化的跳过引理：脚下 `g` 与后面整段 `A` 都只含 `w` / `o`，
右移 `|A| + 1` 步后停在第一个 `z` 上，走过的符号逆序堆进左边。 -/
theorem mr_skip : ∀ (A : List ΓL) (L R : List ΓL) (g : ΓL),
    (g = w ∨ g = o) → (∀ c ∈ A, c = w ∨ c = o) →
    moveRight.run (A.length + 1) ⟨1, L, g, A ++ z :: R⟩
      = ⟨1, A.reverse ++ g :: L, z, R⟩
  | [], L, R, g, hg, _ => by
    cases hg with
    | inl h => subst h; exact mr_step_w L z R
    | inr h => subst h; exact mr_step_o L z R
  | c :: A, L, R, g, hg, hA => by
    have hc : c = w ∨ c = o := hA c (by simp)
    have hA' : ∀ d ∈ A, d = w ∨ d = o := fun d hd => hA d (by simp [hd])
    have h1 : moveRight.run 1 ⟨1, L, g, c :: (A ++ z :: R)⟩
        = ⟨1, g :: L, c, A ++ z :: R⟩ := by
      cases hg with
      | inl h => subst h; exact mr_step_w L c (A ++ z :: R)
      | inr h => subst h; exact mr_step_o L c (A ++ z :: R)
    have e : (c :: A).length + 1 = 1 + (A.length + 1) := by
      simp [List.length_cons]; omega
    rw [e, TM.run_add]
    simp only [List.cons_append]
    rw [h1, mr_skip A (g :: L) R c hc hA']
    simp [List.reverse_cons]

/-! ## 三、整机：往右挪一格 -/

/-- **往右挪一格**：头下面 `x` 右边是「本格填充 `npad` 个 `w`」+「下一格一元段 `u+1` 个 `o`」
+「下一格终止符 `z`」。跑 `npad + u + 3` 步后 `x` 落到下一格的终止符上。 -/
theorem moveRight_run (npad u : ℕ) (L R : List ΓL) :
    moveRight.run (npad + u + 3)
      ⟨0, L, x, List.replicate npad w ++ List.replicate (u + 1) o ++ z :: R⟩
      = ⟨2, (List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: L, x, R⟩ := by
  cases npad with
  | zero =>
    rw [List.replicate_zero, List.nil_append, List.replicate_succ]
    simp only [List.cons_append, List.length_replicate]
    rw [show 0 + u + 3 = (1 + (u + 1)) + 1 by omega, TM.run_add,
      TM.run_add (m := 1) (n := u + 1), mr_step0 L o (List.replicate u o ++ z :: R),
      show u + 1 = (List.replicate u o).length + 1 by simp [List.length_replicate],
      mr_skip (List.replicate u o) (z :: L) R o (Or.inr rfl)
        (by intro c hc; right; exact (List.mem_replicate.mp hc).2),
      mr_step_z]
    simp
  | succ j =>
    rw [show List.replicate (j + 1) w = w :: List.replicate j w from List.replicate_succ]
    simp only [List.cons_append, List.length_append, List.length_replicate]
    have hmemA : ∀ c ∈ List.replicate j w ++ List.replicate (u + 1) o, c = w ∨ c = o := by
      intro c hc
      rcases List.mem_append.mp hc with h | h
      · left; exact (List.mem_replicate.mp h).2
      · right; exact (List.mem_replicate.mp h).2
    rw [show j + 1 + u + 3 = (1 + (j + (u + 1) + 1)) + 1 by omega, TM.run_add,
      TM.run_add (m := 1) (n := j + (u + 1) + 1),
      mr_step0 L w (List.replicate j w ++ List.replicate (u + 1) o ++ z :: R),
      show j + (u + 1) + 1
        = (List.replicate j w ++ List.replicate (u + 1) o).length + 1 by
        simp [List.length_append, List.length_replicate],
      mr_skip (List.replicate j w ++ List.replicate (u + 1) o) (z :: L) R w (Or.inl rfl) hmemA,
      mr_step_z]
    simp

end StepMove
end PvsNP

#print axioms PvsNP.StepMove.moveRight_run
