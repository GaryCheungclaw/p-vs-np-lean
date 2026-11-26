import PvsNP.T9Loop7

/-!
# T9 · 第八批：原地对调机 `segSwap`（`oneStep ▸ roundTM` 那一缝）

## 缝（量过的，`#eval` 见 §11）

```
oneStep 出口： hd │ pre │ B │ s │ o^(k+1) z │ R6      （pre = roundMid ++ 镜像格，长 2W）
roundIn 入口： hd │ pre │ s │ o^(k+1) z │ B │ R6
```

`B = encCellsW W (A ++ [(a,false),(k,true)])`，`|B| = W·(|A|+2) ≥ 1`（`oneStepOut_seam_never`）。
两边**逐符号等长**（`oneStepOut_seam_len`）⇒ 纯置换，空白需求 0。

## 做法：区 `Z = B ++ srcSeg k`（`srcSeg k = s :: encU k`）原地左旋 `|B|` 次

单次左旋（区 `n` 格，头在区首）：
* 右走 `n-1` 步（原样写回，区首符号 `c0` 记进状态）；
* 末格一步：写 `c0`、拾起末格符号 `cN`、左移（转相）；
* 左走 `n-1` 步：每步「写携带的符号、拾起本格符号、左移」，最后一步写、交接。

`2n-1` 步，头回区首，区左旋一格，**带上不需要任何临时记号**（携带符号只在状态里）。

`|B|` 次由状态里的计数器串起（每次旋转最后一笔即下一次的起点），旋转部分正好 `|B|·(2n-1)` 步。

## 外壳

`walkR (2W+1) ▸ segRot n |B| ▸ walkL (2W+1)`：从 home（头格）右走 `2W+1` 到区首，
旋完左走 `2W+1` 回 home。总步数 `4W + 6 + |B|·(2n-1)`（含两次 `seq` 交接）。

判据：零 sorry、零 `admit`、零新公理。
-/

namespace PvsNP
namespace T9G

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.T9E (walkR walkL walkR_run walkL_run)
open PvsNP.T9F (walkR_safe walkL_safe)
open PvsNP.T9 (srcSeg)
open PvsNP.T9C (roundMid roundSuf roundIn roundIn_right)
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000

/-! ## 0. 「这一段没有 `y`」（`y` 只许出现在状态里，不许落在带上） -/

/-- 这段带上没有 `y`。 -/
def NoY (l : List ΓL) : Prop := ∀ c ∈ l, c ≠ y

theorem noY_nil : NoY [] := by intro c hc; simp at hc

theorem noY_append {l₁ l₂ : List ΓL} (h₁ : NoY l₁) (h₂ : NoY l₂) : NoY (l₁ ++ l₂) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h₁ c h
  · exact h₂ c h

/-! ## 1. 状态类型与机器

状态 `Sum.inl (i, (dir, j, a))`：`i` = 还需旋转次数，`dir` = 相（`false` 右相 / `true` 左相），
`j` = 本相剩余步数，`a` = 携带的符号（右相首步用 `y` 当「尚未拾起」的哨兵，只在状态里）。 -/

abbrev QSW : Type := (ℕ × (Bool × ℕ × ΓL)) ⊕ Fin 2

/-- 一次旋转的最后一笔之后：还有 `i` 次要转（`i = 1` 即收官）。 -/
def backSt (n i : ℕ) : QSW :=
  if i = 1 then Sum.inr 0 else Sum.inl (i - 1, (false, n - 1, y))

/-- **区左旋机**：区 `n` 格，转 `m` 次（`start` 只服务总装）。 -/
def segRot (n m : ℕ) : TM QSW ΓL where
  start := Sum.inl (m, (false, n - 1, y))
  accept := Sum.inr 0
  reject := Sum.inr 1
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    match q with
    | Sum.inl (i, (false, j, a)) =>
      if j = 0 then (Sum.inl (i, (true, n - 2, g)), a, Dir.left)
      else if a = y then (Sum.inl (i, (false, j - 1, g)), g, Dir.right)
      else (Sum.inl (i, (false, j - 1, a)), g, Dir.right)
    | Sum.inl (i, (true, j, a)) =>
      if j = 0 then
        (if i = 1 then (Sum.inr 0, a, Dir.stay)
         else (Sum.inl (i - 1, (false, n - 1, y)), a, Dir.stay))
      else (Sum.inl (i, (true, j - 1, g)), a, Dir.left)
    | Sum.inr k => (Sum.inr k, g, Dir.stay)

theorem segRot_blank (n m : ℕ) : (segRot n m).blank = z := rfl

theorem segRot_accept (n m : ℕ) : (segRot n m).accept = Sum.inr (0 : Fin 2) := rfl

theorem segRot_reject (n m : ℕ) : (segRot n m).reject = Sum.inr (1 : Fin 2) := rfl

theorem backSt_one (n : ℕ) : backSt n 1 = Sum.inr (0 : Fin 2) := by simp [backSt]

theorem backSt_go (n i : ℕ) (h : i ≠ 1) :
    backSt n i = Sum.inl (i - 1, (false, n - 1, y)) := by simp [backSt, h]

/-! ## 2. 各相位的单步 -/

/-- 右相保号步（`a ≠ y`）：写回本格、带着 `a`、右移。 -/
theorem sr_step_pass {n m i j : ℕ} {a : ΓL} (ha : a ≠ y) (L : List ΓL) (b c : ΓL)
    (R : List ΓL) :
    (segRot n m).step ⟨Sum.inl (i, (false, j + 1, a)), L, b, c :: R⟩
      = ⟨Sum.inl (i, (false, j, a)), b :: L, c, R⟩ := by
  have h1 : ¬ ((Sum.inl (i, (false, j + 1, a)) : QSW) = Sum.inr (0 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl (i, (false, j + 1, a)) : QSW) = Sum.inr (1 : Fin 2)) := by simp
  simp [TM.step, TM.halted, TM.move, segRot, h1, h2, ha]

/-- 右相首步（`y` 哨兵）：写回本格符号、把它带进状态、右移。 -/
theorem sr_step_first {n m i j : ℕ} (L : List ΓL) (b c : ΓL) (R : List ΓL) :
    (segRot n m).step ⟨Sum.inl (i, (false, j + 1, y)), L, b, c :: R⟩
      = ⟨Sum.inl (i, (false, j, b)), b :: L, c, R⟩ := by
  have h1 : ¬ ((Sum.inl (i, (false, j + 1, y)) : QSW) = Sum.inr (0 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl (i, (false, j + 1, y)) : QSW) = Sum.inr (1 : Fin 2)) := by simp
  simp [TM.step, TM.halted, TM.move, segRot, h1, h2]

/-- 转相步（右相计数到 0）：写携带的 `a`、拾起末格符号、左移。 -/
theorem sr_step_turn {n m i : ℕ} (a : ΓL) (b : ΓL) (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (segRot n m).step ⟨Sum.inl (i, (false, 0, a)), b :: L, c, R⟩
      = ⟨Sum.inl (i, (true, n - 2, c)), L, b, a :: R⟩ := by
  have h1 : ¬ ((Sum.inl (i, (false, 0, a)) : QSW) = Sum.inr (0 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl (i, (false, 0, a)) : QSW) = Sum.inr (1 : Fin 2)) := by simp
  simp [TM.step, TM.halted, TM.move, segRot, h1, h2]

/-- 左相步：写携带的、拾起本格符号、左移。 -/
theorem sr_step_back {n m i j : ℕ} (a : ΓL) (b : ΓL) (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (segRot n m).step ⟨Sum.inl (i, (true, j + 1, a)), b :: L, c, R⟩
      = ⟨Sum.inl (i, (true, j, c)), L, b, a :: R⟩ := by
  have h1 : ¬ ((Sum.inl (i, (true, j + 1, a)) : QSW) = Sum.inr (0 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl (i, (true, j + 1, a)) : QSW) = Sum.inr (1 : Fin 2)) := by simp
  simp [TM.step, TM.halted, TM.move, segRot, h1, h2]

/-- 收官步（左相计数到 0）：写最后一格，交接 / 接受。 -/
theorem sr_step_fin {n m i : ℕ} (a : ΓL) (L : List ΓL) (b : ΓL) (R : List ΓL) :
    (segRot n m).step ⟨Sum.inl (i, (true, 0, a)), L, b, R⟩
      = ⟨backSt n i, L, a, R⟩ := by
  have h1 : ¬ ((Sum.inl (i, (true, 0, a)) : QSW) = Sum.inr (0 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl (i, (true, 0, a)) : QSW) = Sum.inr (1 : Fin 2)) := by simp
  rcases Nat.eq_zero_or_pos (i - 1) with h0 | hpos
  · -- i = 0 或 i = 1
    have hi : i = 1 ∨ i = 0 := by omega
    rcases hi with rfl | rfl
    · simp [TM.step, TM.halted, TM.move, segRot, h1, h2, backSt]
    · simp [TM.step, TM.halted, TM.move, segRot, h1, h2, backSt]
  · have hi2 : i ≠ 1 := by omega
    simp [TM.step, TM.halted, TM.move, segRot, h1, h2, backSt, hi2]

/-! ## 3. 两相走位时「状态一直是 `Sum.inl`」（给不停机用） -/

/-- 右相：走 `j ≤ |X|+1` 步之内，状态一直是 `Sum.inl`。 -/
theorem sr_go_state (n m : ℕ) : ∀ (X : List ΓL) (i : ℕ) {a : ΓL}, a ≠ y →
    ∀ (L : List ΓL) (hd c : ΓL) (R : List ΓL) (j : ℕ), j ≤ X.length + 1 →
      ∃ (k : ℕ) (a' : ΓL),
        ((segRot n m).run j
          ⟨Sum.inl (i, (false, X.length + 1, a)), L, hd, X ++ c :: R⟩).state
          = Sum.inl (i, (false, k, a'))
  | [], i, a, ha, L, hd, c, R, j, hj => by
    have hj1 : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hj1 with rfl | rfl
    · exact ⟨1, a, rfl⟩
    · refine ⟨0, a, ?_⟩
      show ((segRot n m).run 1 ⟨Sum.inl (i, (false, 1, a)), L, hd, c :: R⟩).state
          = Sum.inl (i, (false, 0, a))
      rw [show (segRot n m).run 1 ⟨Sum.inl (i, (false, 1, a)), L, hd, c :: R⟩
          = (segRot n m).step ⟨Sum.inl (i, (false, 1, a)), L, hd, c :: R⟩ from rfl,
        sr_step_pass ha L hd c R]
  | x :: t, i, a, ha, L, hd, c, R, j, hj => by
    cases j with
    | zero => exact ⟨t.length + 2, a, rfl⟩
    | succ j =>
      have hj' : j ≤ t.length + 1 := by simp at hj; omega
      show ∃ (k : ℕ) (a' : ΓL), ((segRot n m).run (j + 1)
            ⟨Sum.inl (i, (false, t.length + 1 + 1, a)), L, hd, x :: (t ++ c :: R)⟩).state
          = Sum.inl (i, (false, k, a'))
      rw [show (segRot n m).run (j + 1)
            ⟨Sum.inl (i, (false, t.length + 1 + 1, a)), L, hd, x :: (t ++ c :: R)⟩
          = (segRot n m).run j ((segRot n m).step
              ⟨Sum.inl (i, (false, t.length + 1 + 1, a)), L, hd, x :: (t ++ c :: R)⟩) from rfl,
        sr_step_pass ha L hd x (t ++ c :: R)]
      exact sr_go_state n m t i ha (hd :: L) x c R j hj'

/-- 右相（`y` 哨兵起）：同样 `j ≤ |X|+1` 之内状态一直是 `Sum.inl`。 -/
theorem sr_go0_state (n m : ℕ) : ∀ (X : List ΓL) (i : ℕ) (L : List ΓL) (hd c : ΓL)
    (R : List ΓL), (∀ g ∈ hd :: X, g ≠ y) → ∀ (j : ℕ), j ≤ X.length + 1 →
      ∃ (k : ℕ) (a' : ΓL),
        ((segRot n m).run j
          ⟨Sum.inl (i, (false, X.length + 1, y)), L, hd, X ++ c :: R⟩).state
          = Sum.inl (i, (false, k, a'))
  | [], i, L, hd, c, R, _, j, hj => by
    have hj1 : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hj1 with rfl | rfl
    · exact ⟨1, y, rfl⟩
    · refine ⟨0, hd, ?_⟩
      show ((segRot n m).run 1 ⟨Sum.inl (i, (false, 1, y)), L, hd, c :: R⟩).state
          = Sum.inl (i, (false, 0, hd))
      rw [show (segRot n m).run 1 ⟨Sum.inl (i, (false, 1, y)), L, hd, c :: R⟩
          = (segRot n m).step ⟨Sum.inl (i, (false, 1, y)), L, hd, c :: R⟩ from by simp [TM.run],
        sr_step_first L hd c R]
  | x :: t, i, L, hd, c, R, hNoY, j, hj => by
    cases j with
    | zero => exact ⟨t.length + 2, y, rfl⟩
    | succ j =>
      have hj' : j ≤ t.length + 1 := by simp at hj; omega
      have hhd : hd ≠ y := hNoY hd (by simp)
      show ∃ (k : ℕ) (a' : ΓL), ((segRot n m).run (j + 1)
            ⟨Sum.inl (i, (false, t.length + 1 + 1, y)), L, hd, x :: (t ++ c :: R)⟩).state
          = Sum.inl (i, (false, k, a'))
      rw [show (segRot n m).run (j + 1)
            ⟨Sum.inl (i, (false, t.length + 1 + 1, y)), L, hd, x :: (t ++ c :: R)⟩
          = (segRot n m).run j ((segRot n m).step
              ⟨Sum.inl (i, (false, t.length + 1 + 1, y)), L, hd, x :: (t ++ c :: R)⟩) from by
            simp [TM.run],
        sr_step_first L hd x (t ++ c :: R)]
      exact sr_go_state n m t i hhd (hd :: L) x c R j hj'

/-- 左相：走 `j < |zs|+1` 步之内，状态一直是 `Sum.inl`。 -/
theorem sr_back_state (n m : ℕ) (i : ℕ) (a : ΓL) :
    ∀ (zs : List ΓL) (L : List ΓL) (hd : ΓL) (R : List ΓL) (j : ℕ), j < zs.length + 1 →
      ∃ (k : ℕ) (a' : ΓL),
        ((segRot n m).run j ⟨Sum.inl (i, (true, zs.length, a)), zs ++ L, hd, R⟩).state
          = Sum.inl (i, (true, k, a'))
  | [], L, hd, R, j, hj => by
    have hj0 : j = 0 := by simp at hj; omega
    rw [hj0]
    exact ⟨0, a, rfl⟩
  | z0 :: t, L, hd, R, j, hj => by
    cases j with
    | zero => exact ⟨t.length + 1, a, rfl⟩
    | succ j =>
      have hj' : j < t.length + 1 := by simp at hj; omega
      show ∃ (k : ℕ) (a' : ΓL), ((segRot n m).run (j + 1)
            ⟨Sum.inl (i, (true, t.length + 1, a)), (z0 :: t) ++ L, hd, R⟩).state
          = Sum.inl (i, (true, k, a'))
      rw [show (segRot n m).run (j + 1)
            ⟨Sum.inl (i, (true, t.length + 1, a)), (z0 :: t) ++ L, hd, R⟩
          = (segRot n m).run j ((segRot n m).step
              ⟨Sum.inl (i, (true, t.length + 1, a)), z0 :: (t ++ L), hd, R⟩) from rfl,
        sr_step_back a z0 (t ++ L) hd R]
      exact sr_back_state n m i hd t L z0 (a :: R) j hj'


/-! ## 4. 右相走位（`n-1` 步走到末格） -/

/-- **右相保号走位**：从 `hd` 出发右走 `|X|+1` 步落在 `c` 上，带子原样（只把 `a` 一直带着）。 -/
theorem sr_go (n m : ℕ) : ∀ (X : List ΓL) (i : ℕ) {a : ΓL}, a ≠ y →
    ∀ (L : List ΓL) (hd c : ΓL) (R : List ΓL),
      (segRot n m).run (X.length + 1)
          ⟨Sum.inl (i, (false, X.length + 1, a)), L, hd, X ++ c :: R⟩
        = ⟨Sum.inl (i, (false, 0, a)), X.reverse ++ hd :: L, c, R⟩
  | [], i, a, ha, L, hd, c, R => by
    show (segRot n m).run 1 ⟨Sum.inl (i, (false, 1, a)), L, hd, c :: R⟩ = _
    rw [show (segRot n m).run 1 ⟨Sum.inl (i, (false, 1, a)), L, hd, c :: R⟩
        = (segRot n m).step ⟨Sum.inl (i, (false, 1, a)), L, hd, c :: R⟩ from rfl,
      sr_step_pass ha L hd c R]
    simp
  | x :: t, i, a, ha, L, hd, c, R => by
    have hIH := sr_go n m t i ha (hd :: L) x c R
    show (segRot n m).run (t.length + 1 + 1)
        ⟨Sum.inl (i, (false, t.length + 1 + 1, a)), L, hd, x :: (t ++ c :: R)⟩ = _
    rw [show (segRot n m).run (t.length + 1 + 1)
          ⟨Sum.inl (i, (false, t.length + 1 + 1, a)), L, hd, x :: (t ++ c :: R)⟩
        = (segRot n m).run (t.length + 1) ((segRot n m).step
            ⟨Sum.inl (i, (false, t.length + 1 + 1, a)), L, hd, x :: (t ++ c :: R)⟩) from rfl,
      sr_step_pass ha L hd x (t ++ c :: R)]
    rw [hIH]
    simp [List.reverse_cons]

/-- **右相首步 + 走位**（`y` 哨兵起）：`|X|+1` 步，把区首符号 `hd` 记进状态。 -/
theorem sr_go0 (n m : ℕ) : ∀ (X : List ΓL) (i : ℕ) (L : List ΓL) (hd c : ΓL) (R : List ΓL),
    hd ≠ y →
      (segRot n m).run (X.length + 1)
          ⟨Sum.inl (i, (false, X.length + 1, y)), L, hd, X ++ c :: R⟩
        = ⟨Sum.inl (i, (false, 0, hd)), X.reverse ++ hd :: L, c, R⟩
  | [], i, L, hd, c, R, hhd => by
    show (segRot n m).run 1 ⟨Sum.inl (i, (false, 1, y)), L, hd, c :: R⟩ = _
    rw [show (segRot n m).run 1 ⟨Sum.inl (i, (false, 1, y)), L, hd, c :: R⟩
        = (segRot n m).step ⟨Sum.inl (i, (false, 1, y)), L, hd, c :: R⟩ from rfl,
      sr_step_first L hd c R]
    simp
  | x :: t, i, L, hd, c, R, hhd => by
    have hIH := sr_go n m t i hhd (hd :: L) x c R
    show (segRot n m).run (t.length + 1 + 1)
        ⟨Sum.inl (i, (false, t.length + 1 + 1, y)), L, hd, x :: (t ++ c :: R)⟩ = _
    rw [show (segRot n m).run (t.length + 1 + 1)
          ⟨Sum.inl (i, (false, t.length + 1 + 1, y)), L, hd, x :: (t ++ c :: R)⟩
        = (segRot n m).run (t.length + 1) ((segRot n m).step
            ⟨Sum.inl (i, (false, t.length + 1 + 1, y)), L, hd, x :: (t ++ c :: R)⟩) from rfl,
      sr_step_first L hd x (t ++ c :: R)]
    rw [hIH]
    simp [List.reverse_cons]

/-! ## 5. 左相走位（`|Y|+3` 步：`|Y|+2` 次左移 + 最后一笔） -/

/-- **左相走位**：左文 = `Y.reverse ++ c1 :: c0 :: L`，头在 `hd`，带着 `a`，左走 `|Y|+2` 步
后头落在最左格（内容换成 `c1`），右文攒出 `Y ++ [hd, a]`。 -/
theorem sr_back (n m : ℕ) :
    ∀ (Y : List ΓL) (i : ℕ) (a hd c1 c0 : ΓL) (L R : List ΓL),
      (segRot n m).run (Y.length + 3)
          ⟨Sum.inl (i, (true, Y.length + 2, a)), Y.reverse ++ (c1 :: (c0 :: L)), hd, R⟩
        = ⟨backSt n i, L, c1, Y ++ (hd :: (a :: R))⟩ := by
  intro Y
  induction Y using List.reverseRecOn with
  | nil =>
    intro i a hd c1 c0 L R
    show (segRot n m).run 3 ⟨Sum.inl (i, (true, 2, a)), c1 :: (c0 :: L), hd, R⟩ = _
    rw [show (segRot n m).run 3 ⟨Sum.inl (i, (true, 2, a)), c1 :: (c0 :: L), hd, R⟩
        = (segRot n m).run 2 ((segRot n m).step
            ⟨Sum.inl (i, (true, 2, a)), c1 :: (c0 :: L), hd, R⟩) from rfl,
      sr_step_back a c1 (c0 :: L) hd R]
    rw [show (segRot n m).run 2 ⟨Sum.inl (i, (true, 1, hd)), c0 :: L, c1, a :: R⟩
        = (segRot n m).run 1 ((segRot n m).step
            ⟨Sum.inl (i, (true, 1, hd)), c0 :: L, c1, a :: R⟩) from rfl,
      sr_step_back hd c0 L c1 (a :: R)]
    rw [show (segRot n m).run 1 ⟨Sum.inl (i, (true, 0, c1)), L, c0, hd :: a :: R⟩
        = (segRot n m).step ⟨Sum.inl (i, (true, 0, c1)), L, c0, hd :: a :: R⟩ from rfl,
      sr_step_fin c1 L c0 (hd :: a :: R)]
    simp
  | append_singleton Y' yL ih =>
    intro i a hd c1 c0 L R
    have hlen : (Y' ++ [yL]).length = Y'.length + 1 := by simp
    rw [hlen]
    have hrev : (Y' ++ [yL]).reverse = yL :: Y'.reverse := by simp
    rw [hrev]
    have harith : Y'.length + 1 + 3 = (Y'.length + 3) + 1 := by omega
    rw [harith]
    show (segRot n m).run ((Y'.length + 3) + 1)
        ⟨Sum.inl (i, (true, Y'.length + 1 + 2, a)),
          yL :: (Y'.reverse ++ (c1 :: (c0 :: L))), hd, R⟩ = _
    rw [show (segRot n m).run ((Y'.length + 3) + 1)
          ⟨Sum.inl (i, (true, Y'.length + 1 + 2, a)),
            yL :: (Y'.reverse ++ (c1 :: (c0 :: L))), hd, R⟩
        = (segRot n m).run (Y'.length + 3) ((segRot n m).step
            ⟨Sum.inl (i, (true, Y'.length + 1 + 2, a)),
              yL :: (Y'.reverse ++ (c1 :: (c0 :: L))), hd, R⟩) from rfl,
      sr_step_back a yL (Y'.reverse ++ (c1 :: (c0 :: L))) hd R]
    rw [ih i hd yL c1 c0 L (a :: R)]
    simp [List.append_assoc]


/-! ## 6. 单次左旋 -/

/-- 右相那一段 + 转相：走 `n` 步后停在左相起点。 -/
theorem sr_rot_mid (n m : ℕ) (hn : 4 ≤ n) (i : ℕ) (L : List ΓL) (c0 c1 cL cN : ΓL)
    (mid : List ΓL) (hm : mid.length + 4 = n) (R : List ΓL) (hc0 : c0 ≠ y) :
    (segRot n m).run n
        ⟨Sum.inl (i, (false, n - 1, y)), L, c0, c1 :: (mid ++ (cL :: (cN :: R)))⟩
      = ⟨Sum.inl (i, (true, n - 2, cN)), mid.reverse ++ (c1 :: (c0 :: L)), cL, c0 :: R⟩ := by
  have hXlen : (c1 :: (mid ++ [cL])).length + 1 = n - 1 := by simp; omega
  have hXapp : (c1 :: (mid ++ [cL])) ++ (cN :: R) = c1 :: (mid ++ (cL :: (cN :: R))) := by
    simp
  have hgo := sr_go0 n m (c1 :: (mid ++ [cL])) i L c0 cN R hc0
  rw [hXapp, hXlen] at hgo
  have hgo' : (segRot n m).run (n - 1)
      ⟨Sum.inl (i, (false, n - 1, y)), L, c0, c1 :: (mid ++ (cL :: (cN :: R)))⟩
      = ⟨Sum.inl (i, (false, 0, c0)), cL :: (mid.reverse ++ (c1 :: (c0 :: L))), cN, R⟩ := by
    have := hgo
    simpa [List.reverse_cons, List.cons_append, List.nil_append, List.append_assoc] using this
  have hturn := sr_step_turn (n := n) (m := m) (i := i) c0 cL
    (mid.reverse ++ (c1 :: (c0 :: L))) cN R
  have key : (segRot n m).run ((n - 1) + 1)
      ⟨Sum.inl (i, (false, n - 1, y)), L, c0, c1 :: (mid ++ (cL :: (cN :: R)))⟩
      = ⟨Sum.inl (i, (true, n - 2, cN)), mid.reverse ++ (c1 :: (c0 :: L)), cL, c0 :: R⟩ := by
    rw [TM.run_add, hgo']
    simpa [TM.run] using hturn
  rwa [show (n - 1) + 1 = n from by omega] at key

/-- **单次左旋**：区 `c0 :: c1 :: mid ++ [cL, cN]` 左旋一格，`2n-1` 步，头回区首。 -/
theorem sr_rot (n m : ℕ) (hn : 4 ≤ n) (i : ℕ) (L : List ΓL) (c0 c1 cL cN : ΓL)
    (mid : List ΓL) (hm : mid.length + 4 = n) (R : List ΓL) (hc0 : c0 ≠ y) :
    (segRot n m).run (2 * n - 1)
        ⟨Sum.inl (i, (false, n - 1, y)), L, c0, c1 :: (mid ++ (cL :: (cN :: R)))⟩
      = ⟨backSt n i, L, c1, mid ++ (cL :: (cN :: (c0 :: R)))⟩ := by
  have hmid := sr_rot_mid n m hn i L c0 c1 cL cN mid hm R hc0
  have hback := sr_back n m mid i cN cL c1 c0 L (c0 :: R)
  have hback' : (segRot n m).run (n - 1)
      ⟨Sum.inl (i, (true, n - 2, cN)), mid.reverse ++ (c1 :: (c0 :: L)), cL, c0 :: R⟩
      = ⟨backSt n i, L, c1, mid ++ (cL :: (cN :: (c0 :: R)))⟩ := by
    have h3 : mid.length + 3 = n - 1 := by omega
    have h2 : mid.length + 2 = n - 2 := by omega
    simpa [h3, h2] using hback
  rw [show 2 * n - 1 = n + (n - 1) from by omega, TM.run_add, hmid, hback']

/-- 单次左旋全程不停机（`2n-1` 步之内状态一直是 `Sum.inl`）。 -/
theorem sr_rot_safe (n m : ℕ) (hn : 4 ≤ n) (i : ℕ) (L : List ΓL) (c0 c1 cL cN : ΓL)
    (mid : List ΓL) (hm : mid.length + 4 = n) (R : List ΓL)
    (hZY : NoY (c0 :: (c1 :: (mid ++ (cL :: (cN :: []))))))
    (j : ℕ) (hj : j < 2 * n - 1) :
    ((segRot n m).run j
        ⟨Sum.inl (i, (false, n - 1, y)), L, c0, c1 :: (mid ++ (cL :: (cN :: R)))⟩).state
        ≠ Sum.inr (0 : Fin 2)
    ∧ ((segRot n m).run j
        ⟨Sum.inl (i, (false, n - 1, y)), L, c0, c1 :: (mid ++ (cL :: (cN :: R)))⟩).state
        ≠ Sum.inr (1 : Fin 2) := by
  -- 前 `n-1` 步在右相，之后在左相
  by_cases hj1 : j ≤ n - 1
  · obtain ⟨k, a', hst⟩ := sr_go0_state n m (c1 :: (mid ++ [cL])) i L c0 cN R (by
      intro g hg
      exact hZY g (by
        simp only [List.mem_cons, List.mem_append] at hg ⊢
        tauto)) j (by
      have : (c1 :: (mid ++ [cL])).length + 1 = n - 1 := by simp; omega
      omega)
    have : ((segRot n m).run j
        ⟨Sum.inl (i, (false, n - 1, y)), L, c0, c1 :: (mid ++ (cL :: (cN :: R)))⟩).state
        = Sum.inl (i, (false, k, a')) := by
      have hXapp : (c1 :: (mid ++ [cL])) ++ (cN :: R) = c1 :: (mid ++ (cL :: (cN :: R))) := by
        simp
      have hXlen : (c1 :: (mid ++ [cL])).length + 1 = n - 1 := by simp; omega
      rw [← hXapp, ← hXlen]
      exact hst
    rw [this]
    exact ⟨by simp, by simp⟩
  · have hj2 : n ≤ j := by omega
    have hc0 : c0 ≠ y := hZY c0 (by simp)
    have hmid := sr_rot_mid n m hn i L c0 c1 cL cN mid hm R hc0
    have hjn : j - n < n - 1 := by omega
    have hzsl : (mid.reverse ++ [c1, c0]).length = n - 2 := by
      simp [List.length_append]; omega
    obtain ⟨k, a', hst⟩ := sr_back_state n m i cN (mid.reverse ++ [c1, c0]) L cL (c0 :: R)
      (j - n) (by rw [hzsl]; omega)
    have hzsl' : (mid.reverse ++ [c1, c0]).length + 1 = n - 1 := by rw [hzsl]; omega
    have : ((segRot n m).run j
        ⟨Sum.inl (i, (false, n - 1, y)), L, c0, c1 :: (mid ++ (cL :: (cN :: R)))⟩).state
        = Sum.inl (i, (true, k, a')) := by
      rw [show j = n + (j - n) from by omega, TM.run_add, hmid]
      have h2 := hst
      simp only [hzsl, List.append_assoc] at h2
      simpa [List.append_assoc] using h2
    rw [this]
    exact ⟨by simp, by simp⟩


/-! ## 7. 区分解 + 单次左旋（区形式）+ `i` 次左旋 -/

/-- 任何 `≥ 4` 格的区都能写成 `c0 :: c1 :: mid ++ [cL, cN]`。 -/
theorem zone_split : ∀ (Z : List ΓL), 4 ≤ Z.length →
    ∃ (c0 c1 cL cN : ΓL) (mid : List ΓL),
      Z = c0 :: c1 :: mid ++ [cL, cN] ∧ mid.length + 4 = Z.length
  | [], h => by simp at h
  | [a], h => by simp at h
  | [a, b], h => by simp at h
  | [a, b, c], h => by simp at h
  | [a, b, c, d], _ => ⟨a, b, c, d, [], by simp⟩
  | a :: b :: c :: d :: e :: t, h => by
    obtain ⟨c0, c1, cL, cN, mid, hZ, hlen⟩ :=
      zone_split (b :: c :: d :: e :: t) (by simp)
    refine ⟨a, c0, cL, cN, c1 :: mid, ?_, ?_⟩
    · rw [hZ]; simp
    · simp at hlen ⊢; omega

/-- 单次左旋（区用一个整表说）：`2n-1` 步，区左旋一格、头回区首。 -/
theorem sr_rot_Z (n m : ℕ) (hn : 4 ≤ n) (i : ℕ) (L R : List ΓL) (Z : List ΓL)
    (hZ : Z.length = n) (hZY : NoY Z) :
    (segRot n m).run (2 * n - 1)
        ⟨Sum.inl (i, (false, n - 1, y)), L, Z.headD z, Z.tail ++ R⟩
      = ⟨backSt n i, L, (Z.rotate 1).headD z, (Z.rotate 1).tail ++ R⟩ := by
  obtain ⟨c0, c1, cL, cN, mid, hsplit, hmlen⟩ := zone_split Z (by omega)
  have hml : mid.length + 4 = n := by omega
  have hc0 : c0 ≠ y := hZY c0 (by rw [hsplit]; simp)
  have key := sr_rot n m hn i L c0 c1 cL cN mid hml R hc0
  have hh : Z.headD z = c0 := by rw [hsplit]; simp
  have ht : Z.tail ++ R = c1 :: (mid ++ (cL :: (cN :: R))) := by rw [hsplit]; simp
  have hr : Z.rotate 1 = c1 :: (mid ++ (cL :: (cN :: (c0 :: [])))) := by
    rw [hsplit]; simp [List.rotate_cons_succ, List.cons_append, List.append_assoc]
  have hrh : (Z.rotate 1).headD z = c1 := by rw [hr]; simp
  have hrt : (Z.rotate 1).tail ++ R = mid ++ (cL :: (cN :: (c0 :: R))) := by
    rw [hr]; simp [List.append_assoc]
  rw [hh, ht, hrh, hrt]
  exact key

theorem noY_rotate_one {Z : List ΓL} (h : NoY Z) : NoY (Z.rotate 1) := by
  intro c hc
  exact h c (List.mem_rotate.mp hc)

/-- **`i` 次左旋的出口**（`i ≥ 1`）：区变成 `Z.rotate i`，头回区首，正好 `i·(2n-1)` 步。 -/
theorem sr_loop_run (n m : ℕ) (hn : 4 ≤ n) :
    ∀ (i : ℕ), 1 ≤ i → ∀ (L : List ΓL) (Z : List ΓL), Z.length = n → NoY Z →
      ∀ (R : List ΓL),
      (segRot n m).run (i * (2 * n - 1))
          ⟨Sum.inl (i, (false, n - 1, y)), L, Z.headD z, Z.tail ++ R⟩
        = ⟨Sum.inr (0 : Fin 2), L, (Z.rotate i).headD z, (Z.rotate i).tail ++ R⟩
  | 0, hi, L, Z, hZ, hZY, R => by omega
  | 1, hi, L, Z, hZ, hZY, R => by
    have key := sr_rot_Z n m hn 1 L R Z hZ hZY
    rw [show 1 * (2 * n - 1) = 2 * n - 1 from by omega]
    rw [key, backSt_one n]
  | (k + 2), hi, L, Z, hZ, hZY, R => by
    have hrot := sr_rot_Z n m hn (k + 2) L R Z hZ hZY
    have hbs : backSt n (k + 2) = Sum.inl (k + 1, (false, n - 1, y)) := by
      simp [backSt, show k + 2 ≠ 1 from by omega, show k + 2 - 1 = k + 1 from by omega]
    have hZ1 : (Z.rotate 1).length = n := by rw [List.length_rotate, hZ]
    have hZY1 : NoY (Z.rotate 1) := noY_rotate_one hZY
    have ih := sr_loop_run n m hn (k + 1) (by omega) L (Z.rotate 1) hZ1 hZY1 R
    have harith : (k + 2) * (2 * n - 1) = (2 * n - 1) + (k + 1) * (2 * n - 1) := by
      rw [show k + 2 = k + 1 + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [harith, TM.run_add, hrot, hbs, ih]
    rw [List.rotate_rotate, show 1 + (k + 1) = k + 2 from by omega]

/-- **`i` 次左旋全程不停机**。 -/
theorem sr_loop_safe (n m : ℕ) (hn : 4 ≤ n) :
    ∀ (i : ℕ), 1 ≤ i → ∀ (L : List ΓL) (Z : List ΓL), Z.length = n → NoY Z →
      ∀ (R : List ΓL) (j : ℕ), j < i * (2 * n - 1) →
      ((segRot n m).run j ⟨Sum.inl (i, (false, n - 1, y)), L, Z.headD z, Z.tail ++ R⟩).state
        ≠ Sum.inr (0 : Fin 2)
      ∧ ((segRot n m).run j
          ⟨Sum.inl (i, (false, n - 1, y)), L, Z.headD z, Z.tail ++ R⟩).state
        ≠ Sum.inr (1 : Fin 2) := by
  intro i
  induction i with
  | zero => intro hi; omega
  | succ i ih =>
    intro hi L Z hZ hZY R j hj
    have hZ4 : 4 ≤ Z.length := by rw [hZ]; exact hn
    by_cases hj1 : j < 2 * n - 1
    · -- 第一次旋转之内
      obtain ⟨c0, c1, cL, cN, mid, hsplit, hmlen⟩ := zone_split Z hZ4
      have hml : mid.length + 4 = n := by rw [← hZ]; omega
      have hh : Z.headD z = c0 := by rw [hsplit]; simp
      have ht : Z.tail ++ R = c1 :: (mid ++ (cL :: (cN :: R))) := by rw [hsplit]; simp
      have hZY' : NoY (c0 :: (c1 :: (mid ++ (cL :: (cN :: []))))) := by
        intro g hg
        exact hZY g (by rw [hsplit]; simpa using hg)
      rw [hh, ht]
      exact sr_rot_safe n m hn (i + 1) L c0 c1 cL cN mid hml R hZY' j hj1
    · -- 之后
      have hj2 : 2 * n - 1 ≤ j := Nat.le_of_not_lt hj1
      have h1 : (i + 1) * (2 * n - 1) = (2 * n - 1) + i * (2 * n - 1) := by
        rw [show i + 1 = 1 + i from by omega, Nat.add_mul, Nat.one_mul]
      have h2 : j < (2 * n - 1) + i * (2 * n - 1) := by rw [← h1]; exact hj
      have hi2 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · rw [h] at h2; simp at h2; omega
        · exact h
      have hbs : i + 1 ≠ 1 := by omega
      have hj' : j - (2 * n - 1) < i * (2 * n - 1) := by omega
      have hrot := sr_rot_Z n m hn (i + 1) L R Z hZ hZY
      have hbsi : backSt n (i + 1) = Sum.inl (i, (false, n - 1, y)) := backSt_go n (i + 1) hbs
      have hZ1 : (Z.rotate 1).length = n := by rw [List.length_rotate, hZ]
      have hZY1 : NoY (Z.rotate 1) := noY_rotate_one hZY
      have := ih hi2 L (Z.rotate 1) hZ1 hZY1 R (j - (2 * n - 1)) hj'
      rw [show j = (2 * n - 1) + (j - (2 * n - 1)) from by omega, TM.run_add, hrot, hbsi]
      exact this

/-! ## 9. `NoY` 工具：格子串与源段 -/

theorem noY_replicate_o : ∀ n : ℕ, NoY (List.replicate n o)
  | 0 => noY_nil
  | n + 1 => by
    rw [List.replicate_succ]
    refine noY_append (l₁ := [o]) ?_ (noY_replicate_o n)
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    decide

theorem noY_encCellW (W v : ℕ) : NoY (encCellW W v) := by
  intro c hc
  unfold encCellW at hc
  rcases List.mem_append.mp hc with h | h
  · rw [List.eq_of_mem_replicate h]; decide
  · rcases List.mem_cons.mp h with rfl | h
    · decide
    · rw [List.eq_of_mem_replicate h]; decide

theorem noY_encHeadW (W v : ℕ) : NoY (encHeadW W v) := by
  intro c hc
  unfold encHeadW at hc
  rcases List.mem_append.mp hc with h | h
  · rw [List.eq_of_mem_replicate h]; decide
  · rcases List.mem_cons.mp h with rfl | h
    · decide
    · rw [List.eq_of_mem_replicate h]; decide

theorem noY_encCellsW (W : ℕ) : ∀ vs : List (ℕ × Bool), NoY (encCellsW W vs)
  | [] => noY_nil
  | (v, b) :: t => by
    have hcell : NoY (if b then encHeadW W v else encCellW W v) := by
      cases b
      · exact noY_encCellW W v
      · exact noY_encHeadW W v
    exact noY_append hcell (noY_encCellsW W t)

theorem noY_srcSeg (k : ℕ) : NoY (srcSeg k) := by
  have h1 : srcSeg k = s :: Lookup.encU k := rfl
  have h2 : Lookup.encU k = List.replicate (k + 1) o ++ [z] := rfl
  rw [h1, h2]
  refine noY_append (l₁ := [s]) ?_ (noY_append (l₁ := List.replicate (k + 1) o)
    (noY_replicate_o (k + 1)) ?_)
  · intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    decide
  · intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    decide

/-- 非空表 = 首符号 :: 尾。 -/
theorem cons_headD_tail {l : List ΓL} (h : l ≠ []) : l.headD z :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-! ## 10. 总装：`walkR (2W+1) ▸ segRot n m ▸ walkL (2W+1)` -/

/-- **原地对调机**：右走 `2W+1` 到区首 ▸ 区左旋 `m` 次 ▸ 左走 `2W+1` 回 home。 -/
def segSwap (W n m : ℕ) : TM ((((ℕ ⊕ Fin 2) ⊕ QSW) ⊕ (ℕ ⊕ Fin 2))) ΓL :=
  ((walkR (2 * W + 1)).seq (segRot n m)).seq (walkL (2 * W + 1))

theorem segSwap_blank (W n m : ℕ) : (segSwap W n m).blank = z := rfl

theorem segSwap_accept (W n m : ℕ) :
    (segSwap W n m).accept = Sum.inr (Sum.inr (1 : Fin 2)) := rfl

theorem segSwap_reject (W n m : ℕ) :
    (segSwap W n m).reject = Sum.inr (Sum.inr (0 : Fin 2)) := rfl

/-- **总装的一次运行**：入口 `s ▸ L │ hd │ pre │ Z │ R6`，出口 `s ▸ L │ hd │ pre │ Z左旋m │ R6`，
`4W + 6 + m·(2n-1)` 步，全程不停机（`|pre| = 2W`、`|Z| = n ≥ 4`）。 -/
theorem segSwap_core (W n m : ℕ) (hn : 4 ≤ n) (hm : 1 ≤ m)
    (s0 : ΓL) (Ls : List ΓL) (hd : ΓL) (pre : List ΓL) (hpre : pre.length = 2 * W)
    (z0 : ΓL) (zt : List ΓL) (hzl : zt.length + 1 = n) (hzy : NoY (z0 :: zt))
    (R6 : List ΓL) :
    (segSwap W n m).run (4 * W + 6 + m * (2 * n - 1))
        ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s0 :: Ls, hd, pre ++ (z0 :: (zt ++ R6))⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 2)), s0 :: Ls, hd, pre ++ (((z0 :: zt).rotate m) ++ R6)⟩
    ∧ ∀ j < 4 * W + 6 + m * (2 * n - 1),
        ((segSwap W n m).run j
          ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s0 :: Ls, hd,
            pre ++ (z0 :: (zt ++ R6))⟩).state ≠ (segSwap W n m).accept
        ∧ ((segSwap W n m).run j
          ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s0 :: Ls, hd,
            pre ++ (z0 :: (zt ++ R6))⟩).state ≠ (segSwap W n m).reject := by
  have hzn : (z0 :: zt).length = n := by simp; omega
  -- ① walkR 段
  have hw : (walkR (2 * W + 1)).run (2 * W + 2)
      ⟨Sum.inl (2 * W + 1), s0 :: Ls, hd, pre ++ (z0 :: (zt ++ R6))⟩
      = ⟨Sum.inr (1 : Fin 2), pre.reverse ++ hd :: (s0 :: Ls), z0, zt ++ R6⟩ := by
    have h := walkR_run (2 * W + 1) pre (s0 :: Ls) hd z0 (zt ++ R6)
    rw [hpre] at h
    exact h
  -- ② segRot 段
  have hs : (segRot n m).run (m * (2 * n - 1))
      ⟨Sum.inl (m, (false, n - 1, y)), pre.reverse ++ hd :: (s0 :: Ls), z0, zt ++ R6⟩
      = ⟨Sum.inr (0 : Fin 2), pre.reverse ++ hd :: (s0 :: Ls),
          ((z0 :: zt).rotate m).headD z, ((z0 :: zt).rotate m).tail ++ R6⟩ := by
    have h := sr_loop_run n m hn m hm (pre.reverse ++ hd :: (s0 :: Ls)) (z0 :: zt) hzn hzy R6
    simpa using h
  -- ③ 左走段
  have hq : ((z0 :: zt).rotate m) ≠ [] := by
    intro hnil
    have hl : ((z0 :: zt).rotate m).length = n := by rw [List.length_rotate, hzn]
    rw [hnil] at hl
    simp at hl
    omega
  have hwl : (walkL (2 * W + 1)).run (2 * W + 2)
      ⟨Sum.inl (2 * W + 1), pre.reverse ++ hd :: (s0 :: Ls),
        ((z0 :: zt).rotate m).headD z, ((z0 :: zt).rotate m).tail ++ R6⟩
      = ⟨Sum.inr (1 : Fin 2), s0 :: Ls, hd,
          pre ++ (((z0 :: zt).rotate m) ++ R6)⟩ := by
    have h := walkL_run (2 * W + 1) pre.reverse hd s0 Ls
      (((z0 :: zt).rotate m).headD z) (((z0 :: zt).rotate m).tail ++ R6)
    rw [List.length_reverse, hpre] at h
    rw [h]
    simp only [List.reverse_reverse]
    rw [← List.cons_append, cons_headD_tail hq]
  -- ④ 第一次串接
  obtain ⟨hr1, hs1⟩ := seq_round (walkR (2 * W + 1)) (segRot n m) (by rfl)
    ⟨Sum.inl (2 * W + 1), s0 :: Ls, hd, pre ++ (z0 :: (zt ++ R6))⟩ (2 * W + 2)
    ⟨Sum.inr (1 : Fin 2), pre.reverse ++ hd :: (s0 :: Ls), z0, zt ++ R6⟩ hw
    (fun i hi => walkR_safe (2 * W + 1) (2 * W + 1) (s0 :: Ls) hd
      (pre ++ (z0 :: (zt ++ R6))) i (by omega))
    rfl
    (m * (2 * n - 1))
    ⟨Sum.inr (0 : Fin 2), pre.reverse ++ hd :: (s0 :: Ls),
      ((z0 :: zt).rotate m).headD z, ((z0 :: zt).rotate m).tail ++ R6⟩ hs
    (fun i hi => sr_loop_safe n m hn m hm (pre.reverse ++ hd :: (s0 :: Ls)) (z0 :: zt)
      hzn hzy R6 i hi)
  -- ⑤ 第二次串接
  obtain ⟨hr2, hs2⟩ := seq_round ((walkR (2 * W + 1)).seq (segRot n m)) (walkL (2 * W + 1))
    (by rfl)
    ⟨Sum.inl (Sum.inl (2 * W + 1)), s0 :: Ls, hd, pre ++ (z0 :: (zt ++ R6))⟩
    (2 * W + 2 + 1 + m * (2 * n - 1))
    ⟨Sum.inr (Sum.inr (0 : Fin 2)), pre.reverse ++ hd :: (s0 :: Ls),
      ((z0 :: zt).rotate m).headD z, ((z0 :: zt).rotate m).tail ++ R6⟩ hr1
    hs1 rfl (2 * W + 2)
    ⟨Sum.inr (1 : Fin 2), s0 :: Ls, hd, pre ++ (((z0 :: zt).rotate m) ++ R6)⟩ hwl
    (fun i hi => walkL_safe (2 * W + 1) (2 * W + 1) (pre.reverse ++ hd :: (s0 :: Ls))
      (((z0 :: zt).rotate m).headD z) (((z0 :: zt).rotate m).tail ++ R6) i (by omega))
  refine ⟨?_, ?_⟩
  · rw [show (2 * W + 2 + 1 + m * (2 * n - 1)) + 1 + (2 * W + 2) = 4 * W + 6 + m * (2 * n - 1)
      from by omega] at hr2
    exact hr2
  · intro j hj
    have := hs2 j (by
      rw [show (2 * W + 2 + 1 + m * (2 * n - 1)) + 1 + (2 * W + 2)
        = 4 * W + 6 + m * (2 * n - 1) from by omega]
      exact hj)
    exact this


/-! ## 11. 缝里的格块 `B` -/

/-- 缝里挡路的格块 `B = encCellsW W (A ++ [(a,false),(k,true)])`。 -/
def seamB (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : List ΓL :=
  encCellsW W (A ++ [(a, false), (k, true)])

/-- 区的长度 `n = |B| + k + 3`（`srcSeg k = s :: o^(k+1) z` 长 `k+3`）。 -/
def seamN (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : ℕ :=
  (seamB W A a k).length + k + 3

/-- 总步数：`4W + 6 + |B|·(2n-1)`。 -/
def seamSteps (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ) : ℕ :=
  4 * W + 6 + (seamB W A a k).length * (2 * seamN W A a k - 1)

theorem seamB_length (W : ℕ) (A : List (ℕ × Bool)) (a k : ℕ)
    (hA : ∀ p ∈ A, p.1 + 2 ≤ W) (ha : a + 2 ≤ W) (hk : k + 2 ≤ W) :
    (seamB W A a k).length = W * (A.length + 2) := by
  unfold seamB
  rw [encCellsW_length]
  · simp
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hA p hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ha
      · rw [List.mem_singleton] at hp
        subst hp
        exact hk


/-! ## 13. 接缝：`oneStepOut` 的出口 = `roundIn` 的入口 -/

theorem roundIn_left (W m m' : ℕ) (L R : List ΓL) : (roundIn W m m' L R).left = s :: L := rfl

theorem roundIn_head (W m m' : ℕ) (L R : List ΓL) : (roundIn W m m' L R).head = o := rfl

/-- **`roundIn` 入口右文**：`pre │ srcSeg k │ R`（`pre = roundMid ++ 镜像格`）。 -/
theorem roundIn_right_form (W m k : ℕ) (L R : List ΓL) :
    (roundIn W m k L R).right = (roundMid W m ++ encCellW W m) ++ (srcSeg k ++ R) := by
  rw [roundIn_right, roundSuf]
  simp [T9.srcSeg, Lookup.encU, List.append_assoc]

/-- **接缝（逐字）**：从 `oneStepOut` 出口那种形状进来，跑 `seamSteps` 步，
落在 `roundIn` 入口那种形状上（右文 `pre │ srcSeg k │ B │ R6`），且全程不停机。 -/
theorem segSwap_seam (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hA : ∀ p ∈ A, p.1 + 2 ≤ W) (ha : a + 2 ≤ W) (hk : k + 2 ≤ W) (hmW : m + 2 ≤ W) :
    (segSwap W (seamN W A a k) (seamB W A a k).length).run (seamSteps W A a k)
        ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s :: L, o,
          (roundMid W m ++ encCellW W m) ++ (seamB W A a k ++ (srcSeg k ++ R6))⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 2)), s :: L, o,
          (roundMid W m ++ encCellW W m) ++ ((srcSeg k ++ seamB W A a k) ++ R6)⟩
    ∧ ∀ j < seamSteps W A a k,
        ((segSwap W (seamN W A a k) (seamB W A a k).length).run j
          ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s :: L, o,
            (roundMid W m ++ encCellW W m) ++ (seamB W A a k ++ (srcSeg k ++ R6))⟩).state
          ≠ (segSwap W (seamN W A a k) (seamB W A a k).length).accept
        ∧ ((segSwap W (seamN W A a k) (seamB W A a k).length).run j
          ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s :: L, o,
            (roundMid W m ++ encCellW W m) ++ (seamB W A a k ++ (srcSeg k ++ R6))⟩).state
          ≠ (segSwap W (seamN W A a k) (seamB W A a k).length).reject := by
  have hBm : (seamB W A a k).length = W * (A.length + 2) := seamB_length W A a k hA ha hk
  have hB1 : 1 ≤ (seamB W A a k).length := by
    rw [hBm]
    have hW2 : 2 ≤ W := by omega
    have hA2 : 2 ≤ A.length + 2 := by omega
    have hmul : 2 * 2 ≤ W * (A.length + 2) := Nat.mul_le_mul hW2 hA2
    omega
  have hn4 : 4 ≤ seamN W A a k := by unfold seamN; omega
  have hzn : (seamB W A a k ++ srcSeg k).length = seamN W A a k := by
    unfold seamN
    rw [List.length_append, T9.srcSeg_length]
    omega
  have hzy : NoY (seamB W A a k ++ srcSeg k) :=
    noY_append (noY_encCellsW W _) (noY_srcSeg k)
  have hpre : (roundMid W m ++ encCellW W m).length = 2 * W := by
    rw [List.length_append, T9F.roundMid_length W m hmW, encCellW_length W m hmW]
    ring
  have hne : (seamB W A a k ++ srcSeg k) ≠ [] := by
    intro h
    have h3 : 0 = seamN W A a k := by rw [← hzn, h]; rfl
    omega
  have hcore := segSwap_core W (seamN W A a k) (seamB W A a k).length hn4 hB1
    s L o (roundMid W m ++ encCellW W m) hpre
    ((seamB W A a k ++ srcSeg k).headD z) ((seamB W A a k ++ srcSeg k).tail)
    (by
      have h1 : (seamB W A a k ++ srcSeg k).tail.length + 1
          = (seamB W A a k ++ srcSeg k).length := by
        rcases hs : seamB W A a k ++ srcSeg k with _ | ⟨q, qt⟩
        · rw [hs] at hne
          exact absurd rfl hne
        · simp
      omega)
    (by rw [cons_headD_tail hne]; exact hzy) R6
  have hentry : (roundMid W m ++ encCellW W m) ++
      ((seamB W A a k ++ srcSeg k).headD z :: ((seamB W A a k ++ srcSeg k).tail ++ R6))
      = (roundMid W m ++ encCellW W m) ++ (seamB W A a k ++ (srcSeg k ++ R6)) := by
    rw [← List.cons_append, cons_headD_tail hne]
    simp only [List.append_assoc]
  have hrot : ((seamB W A a k ++ srcSeg k).headD z ::
      (seamB W A a k ++ srcSeg k).tail).rotate (seamB W A a k).length
      = srcSeg k ++ seamB W A a k := by
    rw [cons_headD_tail hne]
    exact List.rotate_append_length_eq _ _
  rw [hentry, hrot] at hcore
  exact hcore

/-- **接缝（对 `roundIn` 说的版本）**：出口 = `roundIn W m k L (B ++ R6)` 的带子（逐字）。 -/
theorem segSwap_seam_roundIn (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hA : ∀ p ∈ A, p.1 + 2 ≤ W) (ha : a + 2 ≤ W) (hk : k + 2 ≤ W) (hmW : m + 2 ≤ W) :
    (segSwap W (seamN W A a k) (seamB W A a k).length).run (seamSteps W A a k)
        ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s :: L, o,
          (roundMid W m ++ encCellW W m) ++ (seamB W A a k ++ (srcSeg k ++ R6))⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 2)), (roundIn W m k L (seamB W A a k ++ R6)).left,
          (roundIn W m k L (seamB W A a k ++ R6)).head,
          (roundIn W m k L (seamB W A a k ++ R6)).right⟩ := by
  rw [(segSwap_seam W m k a A L R6 hA ha hk hmW).1, roundIn_left, roundIn_head,
    roundIn_right_form]
  simp only [List.append_assoc]


/-! ## 14. 与 `oneStepOut` 对账：入口就是它的出口 -/

/-- **入口方向**：`oneStepOut` 的右文逐字 = 本机的入口左文（`pre │ B │ srcSeg k │ R6`）。 -/
theorem oneStepOut_right_eq_seam_entry (W q m k a v : ℕ) (A : List (ℕ × Bool))
    (L R6 : List ΓL) :
    (StepB.oneStepOut W q m k a v A L R6).right
      = (roundMid W m ++ encCellW W m) ++ (seamB W A a k ++ (srcSeg k ++ R6)) := by
  rw [T9C.oneStepOut_right_shape, seamB, srcSeg]
  simp only [List.append_assoc, List.cons_append]

/-- **接缝两头对上了**：`oneStepOut` 的出口 ➜ 跑 `seamSteps` 步 ➜ `roundIn` 的入口。
左文 / 头也逐字一致（`oneStepOut.left = s :: L`、`.head = o`、`roundIn_left/head`）。 -/
theorem segSwap_from_oneStep (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hA : ∀ p ∈ A, p.1 + 2 ≤ W) (ha : a + 2 ≤ W) (hk : k + 2 ≤ W) (hmW : m + 2 ≤ W) :
    (segSwap W (seamN W A a k) (seamB W A a k).length).run (seamSteps W A a k)
        ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s :: L, o,
          (StepB.oneStepOut W q m k a v A L R6).right⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 2)), (roundIn W m k L (seamB W A a k ++ R6)).left,
          (roundIn W m k L (seamB W A a k ++ R6)).head,
          (roundIn W m k L (seamB W A a k ++ R6)).right⟩
    ∧ ∀ j < seamSteps W A a k,
        ((segSwap W (seamN W A a k) (seamB W A a k).length).run j
          ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s :: L, o,
            (StepB.oneStepOut W q m k a v A L R6).right⟩).state
          ≠ (segSwap W (seamN W A a k) (seamB W A a k).length).accept
        ∧ ((segSwap W (seamN W A a k) (seamB W A a k).length).run j
          ⟨Sum.inl (Sum.inl (Sum.inl (2 * W + 1))), s :: L, o,
            (StepB.oneStepOut W q m k a v A L R6).right⟩).state
          ≠ (segSwap W (seamN W A a k) (seamB W A a k).length).reject := by
  rw [oneStepOut_right_eq_seam_entry]
  exact ⟨segSwap_seam_roundIn W m k a A L R6 hA ha hk hmW,
    (segSwap_seam W m k a A L R6 hA ha hk hmW).2⟩

/-! ## 12. `#eval`：两组真跑（逐字核） -/

section Eval

/-- W=5、`A=[]`、`a=3`、`k=1`：`B` 长 10、`n=14`。 -/
def tB1 : List ΓL := seamB 5 [] 3 1
def tN1 : ℕ := seamN 5 [] 3 1
def tS1 : ℕ := seamSteps 5 [] 3 1
/-- W=6、`A=[(0,false)]`、`a=4`、`k=3`：`B` 长 18、`n=24`。 -/
def tB2 : List ΓL := seamB 6 [(0, false)] 4 3
def tN2 : ℕ := seamN 6 [(0, false)] 4 3
def tS2 : ℕ := seamSteps 6 [(0, false)] 4 3

/-- 第 1 组的入口格局（缝的入口 = `oneStepOut` 出口形状）。 -/
def tIn1 : Cfg ((((ℕ ⊕ Fin 2) ⊕ QSW) ⊕ (ℕ ⊕ Fin 2))) ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (2 * 5 + 1))), s :: [], o,
    roundMid 5 2 ++ (encCellW 5 2 ++ (tB1 ++ (s :: (Lookup.encU 1 ++ []))))⟩

def tIn2 : Cfg ((((ℕ ⊕ Fin 2) ⊕ QSW) ⊕ (ℕ ⊕ Fin 2))) ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (2 * 6 + 1))), s :: [], o,
    roundMid 6 2 ++ (encCellW 6 2 ++ (tB2 ++ (s :: (Lookup.encU 3 ++ []))))⟩

-- 尺寸账
#eval (tB1.length, tN1, tS1, 2 * tN1 - 1)
#eval (tB2.length, tN2, tS2, 2 * tN2 - 1)
-- 入口右文长度（应与 `roundIn` 入口一致）
#eval (tIn1.right.length, (T9C.roundIn 5 2 1 [] (tB1 ++ [])).right.length)
#eval (tIn2.right.length, (T9C.roundIn 6 2 3 [] (tB2 ++ [])).right.length)
-- 真跑第 1 组
#eval ((segSwap 5 tN1 tB1.length).run tS1 tIn1).state
#eval ((segSwap 5 tN1 tB1.length).run tS1 tIn1).left
#eval ((segSwap 5 tN1 tB1.length).run tS1 tIn1).head
#eval ((segSwap 5 tN1 tB1.length).run tS1 tIn1).right
#eval ((T9C.roundIn 5 2 1 [] (tB1 ++ [])).left,
        (T9C.roundIn 5 2 1 [] (tB1 ++ [])).head,
        (T9C.roundIn 5 2 1 [] (tB1 ++ [])).right)
-- 真跑第 2 组
#eval ((segSwap 6 tN2 tB2.length).run tS2 tIn2).state
#eval ((segSwap 6 tN2 tB2.length).run tS2 tIn2).left
#eval ((segSwap 6 tN2 tB2.length).run tS2 tIn2).head
#eval ((segSwap 6 tN2 tB2.length).run tS2 tIn2).right
#eval ((T9C.roundIn 6 2 3 [] (tB2 ++ [])).left,
        (T9C.roundIn 6 2 3 [] (tB2 ++ [])).head,
        (T9C.roundIn 6 2 3 [] (tB2 ++ [])).right)
-- 逐字核（布尔）
#eval (((segSwap 5 tN1 tB1.length).run tS1 tIn1).left == (T9C.roundIn 5 2 1 [] tB1).left
        && ((segSwap 5 tN1 tB1.length).run tS1 tIn1).head == (T9C.roundIn 5 2 1 [] tB1).head
        && ((segSwap 5 tN1 tB1.length).run tS1 tIn1).right == (T9C.roundIn 5 2 1 [] tB1).right)
#eval (((segSwap 6 tN2 tB2.length).run tS2 tIn2).left == (T9C.roundIn 6 2 3 [] tB2).left
        && ((segSwap 6 tN2 tB2.length).run tS2 tIn2).head == (T9C.roundIn 6 2 3 [] tB2).head
        && ((segSwap 6 tN2 tB2.length).run tS2 tIn2).right == (T9C.roundIn 6 2 3 [] tB2).right)
-- 带长不变（置换）
#eval (((segSwap 5 tN1 tB1.length).run tS1 tIn1).right.length == tIn1.right.length,
        ((segSwap 6 tN2 tB2.length).run tS2 tIn2).right.length == tIn2.right.length)
-- 出口带子里 `y` 的个数 = 0
#eval (((segSwap 5 tN1 tB1.length).run tS1 tIn1).right.filter (fun c => c == y)).length
#eval (((segSwap 6 tN2 tB2.length).run tS2 tIn2).right.filter (fun c => c == y)).length

end Eval

/-! ## 15. 收尾两件：临时记号为零（出口无 `y`）+ **接上 `roundTM`**

前十四节把「`oneStepOut` 出口 ➜ 带子逐字 = `roundIn` 入口」证完了。这里补最后两块：

1. `seam_exit_noY`：出口带子上**一个 `y` 都没有**（机器只在状态里用 `y`，不涂格）。
2. `oneStep_segSwap_roundTM`：`segSwap ▸ roundTM` 这台复合机**真跑**的定理 ——
   入口 = `oneStepOut` 出口格局，出口 = 一轮跑完的出口格局（`roundOutC`）。
   这就是「T9 循环接上 `oneStep`」的形式版本（不再是「带子看着一样」）。 -/

open PvsNP.T9C (QMW roundTM roundSteps round_run roundInC roundOutC)

/-- **出口右文没有 `y`**（`R6` 自己不带 `y` 时）：`pre │ srcSeg k │ B │ R6`。
`y` 只是状态里的「尚未拾起」哨兵，区上一格都不写。 -/
theorem seam_exit_noY (W m k a : ℕ) (A : List (ℕ × Bool)) (R6 : List ΓL) (hR6 : NoY R6) :
    NoY ((roundMid W m ++ encCellW W m) ++ ((srcSeg k ++ seamB W A a k) ++ R6)) := by
  have hmid : NoY (roundMid W m) := by
    have h := noY_encCellW W m
    intro c hc
    rw [roundMid] at hc
    rcases List.mem_append.mp hc with h1 | h1
    · exact h c (List.mem_of_mem_tail h1)
    · rw [List.mem_singleton] at h1
      subst h1
      exact (by decide : (s : ΓL) ≠ y)
  exact noY_append (noY_append hmid (noY_encCellW W m))
    (noY_append (noY_append (noY_srcSeg k) (noY_encCellsW W _)) hR6)
/-- **接上 `roundTM`**：`segSwap ▸ roundTM` 从 `oneStepOut` 的出口格局（状态抬进复合机）
跑 `seamSteps + 1 + roundSteps` 步，落到「一轮跑完」的出口格局 `roundOutC W m k L (B ++ R6)`。

* 交接一步（`seq`）把带子原样交给 `roundTM.start`，而 `roundIn` 的状态**就是** `roundTM.start`
  （`roundInC` 逐字定义），所以这里是真的拼上了，不是「差不多」。
* 前提 `k + 2 ≤ W - 1` 是一轮自己读源段的真限制。 -/
theorem oneStep_segSwap_roundTM (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hA : ∀ p ∈ A, p.1 + 2 ≤ W) (ha : a + 2 ≤ W) (hk : k + 2 ≤ W) (hmW : m + 2 ≤ W)
    (hk1 : k + 2 ≤ W - 1) :
    ((segSwap W (seamN W A a k) (seamB W A a k).length).seq roundTM).run
        (seamSteps W A a k + 1 + roundSteps W m k)
        ⟨(Sum.inl (Sum.inl (Sum.inl (Sum.inl (2 * W + 1)))) :
            (((ℕ ⊕ Fin 2) ⊕ QSW) ⊕ (ℕ ⊕ Fin 2)) ⊕ (QMW ⊕ Fin 5)),
          s :: L, o, (StepB.oneStepOut W q m k a v A L R6).right⟩
      = ⟨Sum.inr (roundOutC W m k L (seamB W A a k ++ R6)).state,
          (roundOutC W m k L (seamB W A a k ++ R6)).left,
          (roundOutC W m k L (seamB W A a k ++ R6)).head,
          (roundOutC W m k L (seamB W A a k ++ R6)).right⟩ := by
  obtain ⟨hrunS, hsafeS⟩ := segSwap_from_oneStep W q m k a v A L R6 hA ha hk hmW
  have hround := round_run W m k hmW hk1 L (seamB W A a k ++ R6)
  have hentryN : (⟨roundTM.start, (roundIn W m k L (seamB W A a k ++ R6)).left,
      (roundIn W m k L (seamB W A a k ++ R6)).head,
      (roundIn W m k L (seamB W A a k ++ R6)).right⟩ : Cfg (QMW ⊕ Fin 5) ΓL)
      = roundInC W m k L (seamB W A a k ++ R6) := rfl
  obtain ⟨h1, -⟩ := seq_round (segSwap W (seamN W A a k) (seamB W A a k).length) roundTM
    (by rfl) _ (seamSteps W A a k) _ hrunS hsafeS rfl (roundSteps W m k)
    (roundOutC W m k L (seamB W A a k ++ R6)) (by rw [hentryN]; exact hround.1)
    (by rw [hentryN]; exact hround.2)
  simpa using h1

end T9G
end PvsNP
