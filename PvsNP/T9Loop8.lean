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

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000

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

end T9G
end PvsNP
