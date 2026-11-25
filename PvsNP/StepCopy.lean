import PvsNP.StepWrite

/-!
# T3 阶段 4b 第 4 块：主循环 `copyRun`（往格子里写 `k+1` 个 `o`）

`pushx` 把 `x` 推到格子左端之后，格子是 `x w^(pad-1)`；现在从格子右边、`s` 之后的
**源段**（表项里那段一元）一个一个搬 `o` 过来：

```
x w^(pad-1) | s o^(k+1) z R   --(k+1 轮)-->   o^(k+1) x w^(pad-(k+1)) | s o^(k+1) z R
```

搬过的 `o` 在源段里涂成 `y` 记账，最后一轮之后再走一趟 `restore` 把 `y` 全改回 `o`
（表是只读的，用完要还）。

一轮 = 三次跨越：`x` → 右扫过填充 `w`、跳过 `s` 与源段已消费的 `y`、把第一个 `o` 涂成 `y`；
源段 → 左扫回 `x`；`x` 上 `writeOne` 写一个 `o` 并把 `x` 右推一格。

不变量（`phaseA`，第 `j` 轮开始，`0 ≤ j ≤ k+1`）：

```
⟨0, o^j ++ L, x, w^(pad-j) ++ s :: y^j ++ o^(k+1-j) ++ z :: R⟩
```

每轮恒为 `2*pad+8` 步：往右那半程随 `w` 变少而变短，往左那半程随 `y` 变多而变长，正好抵消。

状态：`0` 在 `x` 上右扫、`1` 源段（跳 `y`／把第一个 `o` 涂 `y`）、`2` 左扫回 `x`、
`3`+`6` 写一个 `o`、`5` 收尾（左扫回源段开头）、`7` 复原 `y→o`；`8` 接受、`9` 拒绝。

判据：零报错、零 sorry、无新 axiom。
-/

set_option autoImplicit false

namespace PvsNP
namespace StepWrite

open PvsNP Lookup Lookup.CfgCodec

/-- 主循环机。 -/
def copyRun : TM (Fin 10) ΓL where
  start := 0
  accept := 8
  reject := 9
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = s then (1, s, Dir.right) else (0, g, Dir.right))
    else if q = 1 then
      (if g = y then (1, y, Dir.right)
       else if g = o then (2, y, Dir.stay) else (5, g, Dir.stay))
    else if q = 2 then
      (if g = x then (3, x, Dir.stay) else (2, g, Dir.left))
    else if q = 3 then
      (if g = x then (6, o, Dir.right) else (9, g, Dir.stay))
    else if q = 6 then
      (if g = w then (0, x, Dir.stay) else (9, g, Dir.stay))
    else if q = 5 then
      (if g = y then (5, y, Dir.left)
       else if g = z then (5, z, Dir.left)
       else if g = s then (7, s, Dir.right) else (9, g, Dir.stay))
    else if q = 7 then
      (if g = y then (7, o, Dir.right)
       else if g = z then (8, z, Dir.stay) else (9, g, Dir.stay))
    else (q, g, Dir.stay)

/-! ## 0. 单步引理 -/

/-- `0`：脚下不是 `s` 就右移。 -/
theorem step_right (A : List ΓL) (b : ΓL) (S : List ΓL) (g : ΓL) (hg : g ≠ s) :
    copyRun.run 1 ⟨0, A, g, b :: S⟩ = ⟨0, g :: A, b, S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, hg]

/-- `0`：撞到 `s`，右移一格进 `1`（站到源段第一个符号上）。 -/
theorem step_enter (A : List ΓL) (b : ΓL) (S : List ΓL) :
    copyRun.run 1 ⟨0, A, s, b :: S⟩ = ⟨1, s :: A, b, S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move]

/-- `1`：脚下是 `y` 就右移（跳过已消费的）。 -/
theorem step_skipY (A : List ΓL) (b : ΓL) (S : List ΓL) :
    copyRun.run 1 ⟨1, A, y, b :: S⟩ = ⟨1, y :: A, b, S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, show (1 : Fin 10) ≠ 8 from by decide,
    show (1 : Fin 10) ≠ 9 from by decide]

/-- `1`：撞到 `o`，涂成 `y`（消费一个），进 `2`。 -/
theorem step_consume (A : List ΓL) (S : List ΓL) :
    copyRun.run 1 ⟨1, A, o, S⟩ = ⟨2, A, y, S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, show (1 : Fin 10) ≠ 8 from by decide,
    show (1 : Fin 10) ≠ 9 from by decide, show o ≠ y from by decide]

/-- `1`：撞到 `z`（源段空了），进 `5`（不移动）。 -/
theorem step_z5 (A : List ΓL) (S : List ΓL) :
    copyRun.run 1 ⟨1, A, z, S⟩ = ⟨5, A, z, S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, show (1 : Fin 10) ≠ 8 from by decide,
    show (1 : Fin 10) ≠ 9 from by decide, show z ≠ y from by decide,
    show z ≠ o from by decide]

/-- `2`：脚下不是 `x` 就左移（脚下原文非空）。 -/
theorem step_leftNE (c : ΓL) (A' : List ΓL) (g : ΓL) (S : List ΓL) (hg : g ≠ x) :
    copyRun.run 1 ⟨2, c :: A', g, S⟩ = ⟨2, A', c, g :: S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, show (2 : Fin 10) ≠ 8 from by decide,
    show (2 : Fin 10) ≠ 9 from by decide, hg]

/-- `2`：站到 `x` 上，写回，进 `3`。 -/
theorem step_atX (A : List ΓL) (S : List ΓL) :
    copyRun.run 1 ⟨2, A, x, S⟩ = ⟨3, A, x, S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, show (2 : Fin 10) ≠ 8 from by decide,
    show (2 : Fin 10) ≠ 9 from by decide]

/-- `3`+`6`：在 `x` 位写 `o`，把 `x` 写到右边那个 `w` 上（`x` 右推一格）。 -/
theorem step_write (A : List ΓL) (S : List ΓL) :
    copyRun.run 2 ⟨3, A, x, w :: S⟩ = ⟨0, o :: A, x, S⟩ := by
  show copyRun.run 1 (copyRun.run 1 ⟨3, A, x, w :: S⟩) = ⟨0, o :: A, x, S⟩
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, show (3 : Fin 10) ≠ 8 from by decide,
    show (3 : Fin 10) ≠ 9 from by decide, show (6 : Fin 10) ≠ 8 from by decide,
    show (6 : Fin 10) ≠ 9 from by decide]

/-- `5`：脚下是 `y` 就左移（脚下原文非空）。 -/
theorem step_left5Y (c : ΓL) (A' : List ΓL) (S : List ΓL) :
    copyRun.run 1 ⟨5, c :: A', y, S⟩ = ⟨5, A', c, y :: S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, show (5 : Fin 10) ≠ 8 from by decide,
    show (5 : Fin 10) ≠ 9 from by decide]

/-- `5`：脚下是 `z` 就左移（脚下原文非空）。 -/
theorem step_left5Z (c : ΓL) (A' : List ΓL) (S : List ΓL) :
    copyRun.run 1 ⟨5, c :: A', z, S⟩ = ⟨5, A', c, z :: S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, show (5 : Fin 10) ≠ 8 from by decide,
    show (5 : Fin 10) ≠ 9 from by decide, show z ≠ s from by decide,
    show z ≠ y from by decide]

/-- `5`：撞到 `s`，右移一格进 `7`（站到源段第一个 `y` 上）。 -/
theorem step_atS5 (A : List ΓL) (b : ΓL) (S : List ΓL) :
    copyRun.run 1 ⟨5, A, s, b :: S⟩ = ⟨7, s :: A, b, S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, show (5 : Fin 10) ≠ 8 from by decide,
    show (5 : Fin 10) ≠ 9 from by decide, show s ≠ y from by decide,
    show s ≠ z from by decide]

/-- `7`：复原一个 `y` 成 `o`，右移。 -/
theorem step_undo (A : List ΓL) (b : ΓL) (S : List ΓL) :
    copyRun.run 1 ⟨7, A, y, b :: S⟩ = ⟨7, o :: A, b, S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, show (7 : Fin 10) ≠ 8 from by decide,
    show (7 : Fin 10) ≠ 9 from by decide, show y ≠ z from by decide]

/-- `7`：撞到 `z`，进接受态。 -/
theorem step_undoZ (A : List ΓL) (S : List ΓL) :
    copyRun.run 1 ⟨7, A, z, S⟩ = ⟨8, A, z, S⟩ := by
  simp [TM.run, TM.step, TM.halted, copyRun, TM.move, show (7 : Fin 10) ≠ 8 from by decide,
    show (7 : Fin 10) ≠ 9 from by decide, show z ≠ y from by decide]

/-- 两段航程拼接。 -/
theorem glue {n m : ℕ} {c d e : Cfg (Fin 10) ΓL}
    (h1 : copyRun.run n c = d) (h2 : copyRun.run m d = e) :
    copyRun.run (n + m) c = e := by
  rw [TM.run_add, h1, h2]

/-! ## 1. 几段小航程 -/

/-- 从 `x` 往右走过 `n` 个 `w` 站到 `s` 上（`n+1` 步）。 -/
theorem toSep : ∀ (n : ℕ) (A : List ΓL) (S : List ΓL) (g : ΓL), g ≠ s →
    copyRun.run (n + 1) ⟨0, A, g, List.replicate n w ++ s :: S⟩
      = ⟨0, List.replicate n w ++ g :: A, s, S⟩
  | 0, A, S, g, hg => by
    show copyRun.run 1 ⟨0, A, g, s :: S⟩ = ⟨0, g :: A, s, S⟩
    exact step_right A s S g hg
  | n + 1, A, S, g, hg => by
    have hw : w ≠ s := by decide
    rw [show n + 1 + 1 = 1 + (n + 1) by omega, TM.run_add]
    rw [show List.replicate (n + 1) w ++ s :: S = w :: (List.replicate n w ++ s :: S) from by
      rw [List.replicate_succ]; rfl]
    rw [step_right A w (List.replicate n w ++ s :: S) g hg]
    rw [toSep n (g :: A) S w hw]
    rw [StepErase.rep_shift n w (g :: A)]

/-- 源段跳过 `jj` 个 `y`，把下一个 `o` 涂成 `y`（`jj+2` 步）。 -/
theorem skipY : ∀ (jj : ℕ) (A : List ΓL) (S : List ΓL),
    copyRun.run (jj + 2) ⟨1, A, y, List.replicate jj y ++ o :: S⟩
      = ⟨2, List.replicate jj y ++ y :: A, y, S⟩
  | 0, A, S => by
    show copyRun.run 2 ⟨1, A, y, o :: S⟩ = ⟨2, y :: A, y, S⟩
    rw [show 2 = 1 + 1 from rfl, TM.run_add, step_skipY A o S, step_consume (y :: A) S]
  | jj + 1, A, S => by
    rw [show jj + 1 + 2 = 1 + (jj + 2) by omega, TM.run_add]
    rw [show List.replicate (jj + 1) y ++ o :: S = y :: (List.replicate jj y ++ o :: S) from by
      rw [List.replicate_succ]; rfl]
    rw [step_skipY A y (List.replicate jj y ++ o :: S)]
    rw [skipY jj (y :: A) S]
    rw [StepErase.rep_shift jj y (y :: A)]

/-- 源段跳过 `jj` 个 `y` 之后撞到 `z`（源段空了），进 `5`（`jj+2` 步）。 -/
theorem skipToZ : ∀ (jj : ℕ) (A : List ΓL) (S : List ΓL),
    copyRun.run (jj + 2) ⟨1, A, y, List.replicate jj y ++ z :: S⟩
      = ⟨5, List.replicate jj y ++ y :: A, z, S⟩
  | 0, A, S => by
    show copyRun.run 2 ⟨1, A, y, z :: S⟩ = ⟨5, y :: A, z, S⟩
    rw [show 2 = 1 + 1 from rfl, TM.run_add, step_skipY A z S, step_z5 (y :: A) S]
  | jj + 1, A, S => by
    rw [show jj + 1 + 2 = 1 + (jj + 2) by omega, TM.run_add]
    rw [show List.replicate (jj + 1) y ++ z :: S = y :: (List.replicate jj y ++ z :: S) from by
      rw [List.replicate_succ]; rfl]
    rw [step_skipY A y (List.replicate jj y ++ z :: S)]
    rw [skipToZ jj (y :: A) S]
    rw [StepErase.rep_shift jj y (y :: A)]

/-- 从源段往左回到 `x`（走过 `A` 里所有不是 `x` 的符号），进 `3`（`|A|+2` 步）。 -/
theorem backToX : ∀ (A : List ΓL) (B : List ΓL) (g : ΓL) (S : List ΓL),
    (∀ c ∈ A, c ≠ x) → g ≠ x →
    copyRun.run (A.length + 2) ⟨2, A ++ x :: B, g, S⟩
      = ⟨3, B, x, A.reverse ++ g :: S⟩
  | [], B, g, S, _, hg => by
    show copyRun.run 2 ⟨2, x :: B, g, S⟩ = ⟨3, B, x, g :: S⟩
    rw [show 2 = 1 + 1 from rfl, TM.run_add, step_leftNE x B g S hg, step_atX B (g :: S)]
  | c :: A', B, g, S, hA, hg => by
    have hc : c ≠ x := hA c (by simp)
    have hA' : ∀ d ∈ A', d ≠ x := fun d hd => hA d (by simp [hd])
    rw [show (c :: A').length + 2 = 1 + (A'.length + 2) by simp; omega, TM.run_add]
    rw [show List.cons c A' ++ x :: B = c :: (A' ++ x :: B) from rfl]
    rw [step_leftNE c (A' ++ x :: B) g S hg]
    rw [backToX A' B c (g :: S) hA' hc]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- 收尾：往左走过 `jj` 个 `y`，站到 `s` 上（`jj+1` 步）。脚下是 `y` 或 `z`。 -/
theorem leftOverY : ∀ (jj : ℕ) (A : List ΓL) (g : ΓL) (S : List ΓL), (g = y ∨ g = z) →
    copyRun.run (jj + 1) ⟨5, List.replicate jj y ++ s :: A, g, S⟩
      = ⟨5, A, s, List.replicate jj y ++ g :: S⟩
  | 0, A, g, S, hg => by
    rcases hg with rfl | rfl
    · show copyRun.run 1 ⟨5, s :: A, y, S⟩ = ⟨5, A, s, y :: S⟩
      exact step_left5Y s A S
    · show copyRun.run 1 ⟨5, s :: A, z, S⟩ = ⟨5, A, s, z :: S⟩
      exact step_left5Z s A S
  | jj + 1, A, g, S, hg => by
    rw [show jj + 1 + 1 = 1 + (jj + 1) by omega, TM.run_add]
    rw [show List.replicate (jj + 1) y ++ s :: A = y :: (List.replicate jj y ++ s :: A) from by
      rw [List.replicate_succ]; rfl]
    rcases hg with rfl | rfl
    · rw [step_left5Y y (List.replicate jj y ++ s :: A) S]
      rw [leftOverY jj A y (y :: S) (Or.inl rfl)]
      rw [StepErase.rep_shift jj y (y :: S)]
    · rw [step_left5Z y (List.replicate jj y ++ s :: A) S]
      rw [leftOverY jj A y (z :: S) (Or.inl rfl)]
      rw [StepErase.rep_shift jj y (z :: S)]

/-- 复原源段的 `y`（`restore` 在 `copyRun` 里的内联版），`k+2` 步。 -/
theorem copy_restore : ∀ (k : ℕ) (L R : List ΓL),
    copyRun.run (k + 2) ⟨7, L, y, List.replicate k y ++ z :: R⟩
      = ⟨8, List.replicate k o ++ o :: L, z, R⟩
  | 0, L, R => by
    show copyRun.run 2 ⟨7, L, y, z :: R⟩ = ⟨8, o :: L, z, R⟩
    rw [show 2 = 1 + 1 from rfl, TM.run_add, step_undo L z R, step_undoZ (o :: L) R]
  | k + 1, L, R => by
    rw [show k + 1 + 2 = 1 + (k + 2) by omega, TM.run_add]
    rw [show List.replicate (k + 1) y ++ z :: R = y :: (List.replicate k y ++ z :: R) from by
      rw [List.replicate_succ]; rfl]
    rw [step_undo L y (List.replicate k y ++ z :: R)]
    rw [copy_restore k (o :: L) R]
    rw [StepErase.rep_shift k o (o :: L)]


/-! ## 2. 轮不变量与单轮 -/

/-- 第 `j` 轮开始时的配置（`0 ≤ j ≤ k+1`）：格内已写 `o^j`，源段已消费 `y^j`。 -/
def phaseA (pad k j : ℕ) (L R : List ΓL) : Cfg (Fin 10) ΓL :=
  ⟨0, List.replicate j o ++ L, x,
   List.replicate (pad - j) w
     ++ (s :: (List.replicate j y ++ (List.replicate (k + 1 - j) o ++ (z :: R))))⟩

/-- 第 0 轮：源段还没消费，`s` 之后直接是 `o^(k+1)`。 -/
theorem round_zero (pad k : ℕ) (L R : List ΓL) (hpad : 1 ≤ pad) :
    copyRun.run (2 * pad + 8) (phaseA pad k 0 L R) = phaseA pad k 1 L R := by
  have e0 : phaseA pad k 0 L R
      = ⟨0, L, x, List.replicate pad w
          ++ (s :: (o :: (List.replicate k o ++ (z :: R))))⟩ := rfl
  have e1 : phaseA pad k 1 L R
      = ⟨0, o :: L, x, List.replicate (pad - 1) w
          ++ (s :: (y :: (List.replicate k o ++ (z :: R))))⟩ := rfl
  have hmem : ∀ c ∈ (s :: List.replicate pad w), c ≠ x := by
    intro c hc
    simp only [List.mem_cons, List.mem_replicate] at hc
    rcases hc with rfl | ⟨-, rfl⟩
    · exact show s ≠ x from by decide
    · exact show w ≠ x from by decide
  have l1 : copyRun.run (pad + 1)
      ⟨0, L, x, List.replicate pad w ++ (s :: (o :: (List.replicate k o ++ (z :: R))))⟩
      = ⟨0, List.replicate pad w ++ (x :: L), s,
          o :: (List.replicate k o ++ (z :: R))⟩ :=
    toSep pad L (o :: (List.replicate k o ++ (z :: R))) x (by decide)
  have l2 : copyRun.run 1
      ⟨0, List.replicate pad w ++ (x :: L), s, o :: (List.replicate k o ++ (z :: R))⟩
      = ⟨1, s :: (List.replicate pad w ++ (x :: L)), o,
          List.replicate k o ++ (z :: R)⟩ :=
    step_enter (List.replicate pad w ++ (x :: L)) o (List.replicate k o ++ (z :: R))
  have l3 : copyRun.run 1
      ⟨1, s :: (List.replicate pad w ++ (x :: L)), o, List.replicate k o ++ (z :: R)⟩
      = ⟨2, s :: (List.replicate pad w ++ (x :: L)), y,
          List.replicate k o ++ (z :: R)⟩ :=
    step_consume (s :: (List.replicate pad w ++ (x :: L))) (List.replicate k o ++ (z :: R))
  have l4 : copyRun.run (pad + 3)
      ⟨2, s :: (List.replicate pad w ++ (x :: L)), y, List.replicate k o ++ (z :: R)⟩
      = ⟨3, L, x, List.replicate pad w
          ++ (s :: (y :: (List.replicate k o ++ (z :: R))))⟩ := by
    have h := backToX (s :: List.replicate pad w) L y (List.replicate k o ++ (z :: R))
      hmem (by decide)
    have hlen : (s :: List.replicate pad w).length + 2 = pad + 3 := by
      simp [List.length_cons, List.length_replicate]
    rw [hlen] at h
    simpa [List.reverse_cons, List.reverse_replicate, List.append_assoc,
      List.singleton_append] using h
  have l5 : copyRun.run 2
      ⟨3, L, x, List.replicate pad w ++ (s :: (y :: (List.replicate k o ++ (z :: R))))⟩
      = ⟨0, o :: L, x, List.replicate (pad - 1) w
          ++ (s :: (y :: (List.replicate k o ++ (z :: R))))⟩ := by
    rw [show List.replicate pad w ++ (s :: (y :: (List.replicate k o ++ (z :: R))))
        = w :: (List.replicate (pad - 1) w
          ++ (s :: (y :: (List.replicate k o ++ (z :: R))))) from by
      rw [show pad = (pad - 1) + 1 by omega, List.replicate_succ]; rfl]
    exact step_write L (List.replicate (pad - 1) w
      ++ (s :: (y :: (List.replicate k o ++ (z :: R)))))
  have h := glue (glue (glue (glue l1 l2) l3) l4) l5
  rw [show pad + 1 + 1 + 1 + (pad + 3) + 2 = 2 * pad + 8 from by omega] at h
  rw [e0, e1]
  exact h

/-- 第 `j > 0` 轮。 -/
theorem round_pos (pad k j : ℕ) (L R : List ΓL) (hjk : j ≤ k) (hpad : j + 1 ≤ pad)
    (hpos : 1 ≤ j) :
    copyRun.run (2 * pad + 8) (phaseA pad k j L R) = phaseA pad k (j + 1) L R := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hmem : ∀ c ∈ (List.replicate (j' + 1) y ++ s :: List.replicate (pad - (j' + 1)) w),
      c ≠ x := by
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hc
    rcases hc with ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩
    · exact show y ≠ x from by decide
    · exact show s ≠ x from by decide
    · exact show w ≠ x from by decide
  have e0 : phaseA pad k (j' + 1) L R
      = ⟨0, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - (j' + 1)) w
            ++ (s :: (y :: (List.replicate j' y
              ++ (o :: (List.replicate (k - j' - 1) o ++ (z :: R))))))⟩ := by
    have hO : List.replicate (k + 1 - (j' + 1)) o
        = o :: List.replicate (k - j' - 1) o := by
      rw [show k + 1 - (j' + 1) = (k - j' - 1) + 1 by omega, List.replicate_succ]
    have hY : List.replicate (j' + 1) y = y :: List.replicate j' y := rfl
    simp only [phaseA, hO, hY, List.cons_append]
  have e1 : phaseA pad k (j' + 1 + 1) L R
      = ⟨0, o :: (List.replicate (j' + 1) o ++ L), x,
          List.replicate (pad - (j' + 1) - 1) w
            ++ (s :: (List.replicate (j' + 1 + 1) y
              ++ (List.replicate (k - j' - 1) o ++ (z :: R))))⟩ := by
    have hO : List.replicate (k + 1 - (j' + 1 + 1)) o
        = List.replicate (k - j' - 1) o := by
      rw [show k + 1 - (j' + 1 + 1) = k - j' - 1 by omega]
    have hW : List.replicate (pad - (j' + 1 + 1)) w
        = List.replicate (pad - (j' + 1) - 1) w := by
      rw [show pad - (j' + 1 + 1) = pad - (j' + 1) - 1 by omega]
    have hO2 : List.replicate (j' + 1 + 1) o = o :: List.replicate (j' + 1) o := rfl
    simp only [phaseA, hO, hW, hO2, List.cons_append]
  have l1 : copyRun.run (pad - j')
      ⟨0, List.replicate (j' + 1) o ++ L, x,
        List.replicate (pad - (j' + 1)) w
          ++ (s :: (y :: (List.replicate j' y
            ++ (o :: (List.replicate (k - j' - 1) o ++ (z :: R))))))⟩
      = ⟨0, List.replicate (pad - (j' + 1)) w ++ (x :: (List.replicate (j' + 1) o ++ L)), s,
          y :: (List.replicate j' y
            ++ (o :: (List.replicate (k - j' - 1) o ++ (z :: R))))⟩ := by
    have h := toSep (pad - (j' + 1)) (List.replicate (j' + 1) o ++ L)
      (y :: (List.replicate j' y
        ++ (o :: (List.replicate (k - j' - 1) o ++ (z :: R))))) x (by decide)
    rw [show pad - (j' + 1) + 1 = pad - j' from by omega] at h
    exact h
  have l2 : copyRun.run 1
      ⟨0, List.replicate (pad - (j' + 1)) w ++ (x :: (List.replicate (j' + 1) o ++ L)), s,
        y :: (List.replicate j' y ++ (o :: (List.replicate (k - j' - 1) o ++ (z :: R))))⟩
      = ⟨1, s :: (List.replicate (pad - (j' + 1)) w
            ++ (x :: (List.replicate (j' + 1) o ++ L))), y,
          List.replicate j' y ++ (o :: (List.replicate (k - j' - 1) o ++ (z :: R)))⟩ :=
    step_enter (List.replicate (pad - (j' + 1)) w ++ (x :: (List.replicate (j' + 1) o ++ L)))
      y (List.replicate j' y ++ (o :: (List.replicate (k - j' - 1) o ++ (z :: R))))
  have l3 : copyRun.run (j' + 2)
      ⟨1, s :: (List.replicate (pad - (j' + 1)) w
            ++ (x :: (List.replicate (j' + 1) o ++ L))), y,
        List.replicate j' y ++ (o :: (List.replicate (k - j' - 1) o ++ (z :: R)))⟩
      = ⟨2, List.replicate (j' + 1) y
            ++ (s :: (List.replicate (pad - (j' + 1)) w
              ++ (x :: (List.replicate (j' + 1) o ++ L)))), y,
          List.replicate (k - j' - 1) o ++ (z :: R)⟩ := by
    have h := skipY j' (s :: (List.replicate (pad - (j' + 1)) w
        ++ (x :: (List.replicate (j' + 1) o ++ L))))
      (List.replicate (k - j' - 1) o ++ (z :: R))
    rw [StepErase.rep_shift j' y (s :: (List.replicate (pad - (j' + 1)) w
      ++ (x :: (List.replicate (j' + 1) o ++ L))))] at h
    exact h
  have l4 : copyRun.run (pad + 3)
      ⟨2, List.replicate (j' + 1) y
            ++ (s :: (List.replicate (pad - (j' + 1)) w
              ++ (x :: (List.replicate (j' + 1) o ++ L)))), y,
          List.replicate (k - j' - 1) o ++ (z :: R)⟩
      = ⟨3, List.replicate (j' + 1) o ++ L, x,
          List.replicate (pad - (j' + 1)) w
            ++ (s :: (List.replicate (j' + 1) y
              ++ (y :: (List.replicate (k - j' - 1) o ++ (z :: R)))))⟩ := by
    have h := backToX (List.replicate (j' + 1) y ++ (s :: List.replicate (pad - (j' + 1)) w))
      (List.replicate (j' + 1) o ++ L) y
      (List.replicate (k - j' - 1) o ++ (z :: R)) hmem (by decide)
    rw [show (List.replicate (j' + 1) y ++ (s :: List.replicate (pad - (j' + 1)) w))
          ++ (x :: (List.replicate (j' + 1) o ++ L))
        = List.replicate (j' + 1) y ++ (s :: (List.replicate (pad - (j' + 1)) w
            ++ (x :: (List.replicate (j' + 1) o ++ L)))) from by
      rw [List.append_assoc, List.cons_append]] at h
    have hlen : (List.replicate (j' + 1) y ++ s :: List.replicate (pad - (j' + 1)) w).length
        + 2 = pad + 3 := by
      simp [List.length_append, List.length_replicate, List.length_cons]; omega
    rw [hlen] at h
    simpa [List.reverse_cons, List.reverse_replicate, List.reverse_append, List.append_assoc,
      List.singleton_append, List.cons_append] using h
  have l5 : copyRun.run 2
      ⟨3, List.replicate (j' + 1) o ++ L, x,
        List.replicate (pad - (j' + 1)) w
          ++ (s :: (List.replicate (j' + 1) y
            ++ (y :: (List.replicate (k - j' - 1) o ++ (z :: R)))))⟩
      = ⟨0, o :: (List.replicate (j' + 1) o ++ L), x,
          List.replicate (pad - (j' + 1) - 1) w
            ++ (s :: (List.replicate (j' + 1 + 1) y
              ++ (List.replicate (k - j' - 1) o ++ (z :: R))))⟩ := by
    rw [StepErase.rep_shift (j' + 1) y (List.replicate (k - j' - 1) o ++ (z :: R))]
    rw [show List.replicate (pad - (j' + 1)) w
          ++ (s :: (List.replicate (j' + 1 + 1) y
            ++ (List.replicate (k - j' - 1) o ++ (z :: R))))
        = w :: (List.replicate (pad - (j' + 1) - 1) w
          ++ (s :: (List.replicate (j' + 1 + 1) y
            ++ (List.replicate (k - j' - 1) o ++ (z :: R))))) from by
      rw [show pad - (j' + 1) = (pad - (j' + 1) - 1) + 1 by omega, List.replicate_succ]; rfl]
    exact step_write (List.replicate (j' + 1) o ++ L)
      (List.replicate (pad - (j' + 1) - 1) w
        ++ (s :: (List.replicate (j' + 1 + 1) y
          ++ (List.replicate (k - j' - 1) o ++ (z :: R)))))
  have h := glue (glue (glue (glue l1 l2) l3) l4) l5
  rw [show pad - j' + 1 + (j' + 2) + (pad + 3) + 2 = 2 * pad + 8 from by omega] at h
  rw [← e0] at h
  rw [← e1] at h
  exact h

#print axioms PvsNP.StepWrite.round_zero
#print axioms PvsNP.StepWrite.round_pos
