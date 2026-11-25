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

/-! ## 四、头往左挪一格 -/

/-- 头往左挪一格。 -/
def moveLeft : TM (Fin 4) ΓL where
  start := 0
  accept := 2
  reject := 3
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = x then (1, z, Dir.left) else (3, g, Dir.stay))
    else if q = 1 then
      (if g = w then (1, g, Dir.left)
       else if g = o then (1, g, Dir.left)
       else if g = z then (2, x, Dir.stay) else (3, g, Dir.stay))
    else (q, g, Dir.stay)

/-- 起点：把 `x` 改回 `z`，左移一格。 -/
theorem ml_step0 (L : List ΓL) (g : ΓL) (R : List ΓL) :
    moveLeft.run 1 ⟨0, g :: L, x, R⟩ = ⟨1, L, g, z :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, moveLeft, TM.move]

/-- 跳过 `w`（脚下 `w`，左移一格）。 -/
theorem ml_step_w (L : List ΓL) (g : ΓL) (R : List ΓL) :
    moveLeft.run 1 ⟨1, g :: L, w, R⟩ = ⟨1, L, g, w :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, moveLeft, TM.move, show w ≠ z from by decide]

/-- 跳过 `o`（脚下 `o`，左移一格）。 -/
theorem ml_step_o (L : List ΓL) (g : ΓL) (R : List ΓL) :
    moveLeft.run 1 ⟨1, g :: L, o, R⟩ = ⟨1, L, g, o :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, moveLeft, TM.move, show o ≠ w from by decide,
    show o ≠ z from by decide]

/-- 撞到终止符 `z`：改写成 `x` 并停下。 -/
theorem ml_step_z (L : List ΓL) (R : List ΓL) :
    moveLeft.run 1 ⟨1, L, z, R⟩ = ⟨2, L, x, R⟩ := by
  simp [TM.run, TM.step, TM.halted, moveLeft, TM.move, show z ≠ w from by decide,
    show z ≠ o from by decide]

/-- 向左跳过一段（只含 `w` / `o`）：脚下 `g`，左边整段 `A`，`A` 左边是 `h`。 -/
theorem ml_skip : ∀ (A : List ΓL) (post R : List ΓL) (g h : ΓL),
    (g = w ∨ g = o) → (∀ c ∈ A, c = w ∨ c = o) →
    moveLeft.run (A.length + 1) ⟨1, A ++ h :: post, g, R⟩
      = ⟨1, post, h, A.reverse ++ g :: R⟩
  | [], post, R, g, h, hg, _ => by
    cases hg with
    | inl hw => subst hw; exact ml_step_w post h R
    | inr ho => subst ho; exact ml_step_o post h R
  | c :: A, post, R, g, h, hg, hA => by
    have hc : c = w ∨ c = o := hA c (by simp)
    have hA' : ∀ d ∈ A, d = w ∨ d = o := fun d hd => hA d (by simp [hd])
    have h1 : moveLeft.run 1 ⟨1, c :: (A ++ h :: post), g, R⟩
        = ⟨1, A ++ h :: post, c, g :: R⟩ := by
      cases hg with
      | inl hw => subst hw; exact ml_step_w (A ++ h :: post) c R
      | inr ho => subst ho; exact ml_step_o (A ++ h :: post) c R
    have e : (c :: A).length + 1 = 1 + (A.length + 1) := by
      simp [List.length_cons]; omega
    rw [e, TM.run_add]
    simp only [List.cons_append]
    rw [h1, ml_skip A post (g :: R) c h hc hA']
    simp [List.reverse_cons]

/-- **往左挪一格**：头下面 `x` 左边是「本格一元段 `u+1` 个 `o`」+「上一格填充 `npad` 个 `w`」
+「上一格终止符 `z`」。跑 `u + npad + 3` 步后 `x` 落到上一格的终止符上。 -/
theorem moveLeft_run (npad u : ℕ) (pre R : List ΓL) :
    moveLeft.run (u + npad + 3)
      ⟨0, List.replicate (u + 1) o ++ (List.replicate npad w ++ z :: pre), x, R⟩
      = ⟨2, pre, x,
          (List.replicate u o ++ List.replicate npad w).reverse ++ o :: z :: R⟩ := by
  rw [List.replicate_succ]
  simp only [List.cons_append]
  have hmemA : ∀ c ∈ List.replicate u o ++ List.replicate npad w, c = w ∨ c = o := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · right; exact (List.mem_replicate.mp h).2
    · left; exact (List.mem_replicate.mp h).2
  have hshape : List.replicate u o ++ (List.replicate npad w ++ z :: pre)
      = (List.replicate u o ++ List.replicate npad w) ++ z :: pre := by
    rw [List.append_assoc]
  rw [hshape]
  rw [show u + npad + 3 = (1 + ((List.replicate u o ++ List.replicate npad w).length + 1)) + 1 by
      simp [List.length_append, List.length_replicate]; omega,
    TM.run_add,
    TM.run_add (m := 1) (n := (List.replicate u o ++ List.replicate npad w).length + 1),
    ml_step0 _ o R,
    ml_skip (List.replicate u o ++ List.replicate npad w) pre (z :: R) o z (Or.inr rfl) hmemA,
    ml_step_z]

#print axioms PvsNP.StepMove.moveRight_run
#print axioms PvsNP.StepMove.moveLeft_run




/-! ## 五、跟格子编码对接：搬一格 = 头格换人 -/

/-- **右边挪一格，编码层面**：`P` 是 `x` 左边整段（**正序**），`S` 是右边整段。
搬完之后左边的正序段变成 `P ++ z :: w^(W-(v+2)) ++ o^(v'+1)`（旧头格降为普通格 + 新头格的一元段），
右边剩下 `w^(W-(v'+2)) ++ rest`。 -/
theorem moveRight_cells (W v v' npad : ℕ) (P rest : List ΓL)
    (hnpad : npad = W - (v + 2)) :
    moveRight.run (npad + v' + 3)
      ⟨0, P.reverse, x, List.replicate npad w ++ List.replicate (v' + 1) o ++ z :: rest⟩
      = ⟨2, (P ++ z :: List.replicate npad w ++ List.replicate (v' + 1) o).reverse, x,
          rest⟩ := by
  subst hnpad
  have hmain := moveRight_run (W - (v + 2)) v' P.reverse rest
  have hleft : (List.replicate (W - (v + 2)) w ++ List.replicate (v' + 1) o).reverse ++ z :: P.reverse
      = (P ++ z :: List.replicate (W - (v + 2)) w ++ List.replicate (v' + 1) o).reverse := by
    simp [List.reverse_append, List.append_assoc]
  rw [hmain, hleft]


/-- 格子串的可拆性：把某一段拆出来不影响前后。 -/
theorem encCellsW_cons_append (W : ℕ) (A : List (ℕ × Bool)) (v : ℕ) (h : Bool)
    (B : List (ℕ × Bool)) :
    encCellsW W (A ++ (v, h) :: B)
      = encCellsW W A ++ (if h then encHeadW W v else encCellW W v) ++ encCellsW W B := by
  induction A with
  | nil => simp [encCellsW]
  | cons p A ih =>
    obtain ⟨pv, ph⟩ := p
    cases ph <;> simp [encCellsW, ih, List.append_assoc]

/-- **搬一格的编码层结论（右）**：头在第 `j` 格（值 `v`），下一格值 `v'`。
搬完之后头落到第 `j+1` 格，旧头格变回普通格。 -/
theorem moveRight_encCellsW (W v v' : ℕ) (A B : List (ℕ × Bool))
    (_hv : v + 2 ≤ W) (hv' : v' + 2 ≤ W) :
    moveRight.run (W - (v + 2) + v' + 3)
      ⟨0, (encCellsW W A ++ List.replicate (v + 1) o).reverse, x,
        List.replicate (W - (v + 2)) w ++ List.replicate (v' + 1) o
          ++ z :: (List.replicate (W - (v' + 2)) w ++ encCellsW W B)⟩
      = ⟨2, ((encCellsW W A ++ List.replicate (v + 1) o)
            ++ z :: List.replicate (W - (v + 2)) w ++ List.replicate (v' + 1) o).reverse, x,
          List.replicate (W - (v' + 2)) w ++ encCellsW W B⟩ :=
  moveRight_cells W v v' (W - (v + 2)) (encCellsW W A ++ List.replicate (v + 1) o)
    (List.replicate (W - (v' + 2)) w ++ encCellsW W B) rfl

/-- 编码层结论的整齐写法：搬完后头格前面的正序段就是「旧头格降为普通格 + 新头格的一元段」。 -/
theorem moveRight_encCellsW' (W v v' : ℕ) (A B : List (ℕ × Bool))
    (hv : v + 2 ≤ W) (hv' : v' + 2 ≤ W) :
    moveRight.run (W - (v + 2) + v' + 3)
      ⟨0, (encCellsW W A ++ List.replicate (v + 1) o).reverse, x,
        List.replicate (W - (v + 2)) w ++ List.replicate (v' + 1) o
          ++ z :: (List.replicate (W - (v' + 2)) w ++ encCellsW W B)⟩
      = ⟨2, (encCellsW W A ++ encCellW W v ++ List.replicate (v' + 1) o).reverse, x,
          List.replicate (W - (v' + 2)) w ++ encCellsW W B⟩ := by
  rw [moveRight_encCellsW W v v' A B hv hv']
  simp [encCellW, List.append_assoc]

#print axioms PvsNP.StepMove.moveRight_encCellsW
#print axioms PvsNP.StepMove.moveRight_encCellsW'

#print axioms PvsNP.StepMove.moveRight_cells

end StepMove
end PvsNP
