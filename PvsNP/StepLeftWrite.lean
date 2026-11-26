import PvsNP.StepBFinal

/-!
# T3 收尾 · 左向写机 `copyRunL`（`dir = 0` 缺的那台）

口径见 `NOTES_T3_final.md` §6 与 `NOTES_T3_leftwrite.md`。

`navL`（`StepBFinal.navL_run`）把 `dir = 0` 的头三阶段跑到：

```
左文 = o^(z0+1) ++ ((encCellsW W A').reverse ++ ((encCellW W m).reverse ++ s :: L'))
头   = x                                   （目标格 z0 打上标记）
右文 = w^(W-(z0+2)) ++ (o^(a+1) ++ z :: (w^(W-(a+2)) ++ (encCellW W v
         ++ s :: (o^(k+1) ++ z :: R6))))
```

要把目标格写成 `encHeadW W k`（`o^(k+1) x w^(W-(k+2))`），**不能**复用
`eraseCell ▸ pushx ▸ copyRun`：左移之后目标格 pad 的左边是**上一格的 pad `w`**，
不是 `eraseCell`/`pushx` 认的 `z`（`StepBFinal.leftDest_ne_copyRunIn`）。

本文件的做法（两段，全部是**原地改写**，带长恒定）：

1. **磨段** `munchRun`：`x` 每次左移一格、把脚下那格改回 `w`
   （`o o x w` → `o x w w` → `x w w w`），一直磨到左邻不是 `o` 为止。
   左邻是上一格的 pad `w`（pad 空时是 `z`），**这就是目标格左端的边界**。
   磨完：`x` 站在目标格最左端，目标格整格都是 `w`（`w^(W-1)`），头格子标志还在。
   代价 `3*(z0+1) + 2` 步。
2. **写段**：直接**复用 `StepWrite.copyRun`**（一字不改）。它的第 `0` 态
   「脚下不是 `s` 就右移」会自己跨过旧头格（`o^(a+1) z w^… encCellW W v`）
   走到源段的 `s`，之后每一轮「消费一个源段 `o` + 回 `x` 写一个 `o`」正好是
   把源段**跨过旧头格**搬进目标格。`k+1` 轮之后目标格 = `o^(k+1) x w^(W-(k+2))`，
   源段的 `y` 由 `copyRun` 自己的第 `7` 态复原成 `o`（表只读）。

本文件 §1 = 磨段；§2 = 写段（`copyRun` 在**任意左文/任意 pad 段**下的通用化）；
§3 = 合体 `copyRunL := munchRun ▸ copyRun`。

判据：零 sorry、零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace StepLeftWrite

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 2000000

/-! ## 1. 磨段 `munchRun`

状态：`0` 在 `x` 上（先往左看）、`2` 在左邻（是 `o` 就占成 `x`、往右回旧 `x` 位）、
`3` 在旧 `x` 位（写 `w`、往左回到新 `x`）；`1` 接受（左邻不是 `o`：目标格已到左端）、
`4` 拒绝（入口形状不对，正常走不到）。 -/

/-- 磨格机：`o^(L) x w^p …` → `x w^(L) w^p …`（`L` 个 `o` 逐个磨成 `w`，`x` 左移 `L` 格）。 -/
def munchRun : TM (Fin 5) ΓL where
  start := 0
  accept := 1
  reject := 4
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then (2, g, Dir.left)
    else if q = 2 then
      (if g = o then (3, x, Dir.right) else (1, g, Dir.right))
    else if q = 3 then (0, w, Dir.left)
    else (q, g, Dir.stay)

/-- 磨格第一步（1 步）：`0` 态走到左邻上（带子不动）。 -/
theorem munch_inspect (L R : List ΓL) (g : ΓL) :
    munchRun.run 1 ⟨0, g :: L, x, R⟩ = ⟨2, L, g, x :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, munchRun, TM.move,
    show (0 : Fin 5) ≠ 1 from by decide, show (0 : Fin 5) ≠ 4 from by decide]

/-- 磨格第二步（1 步）：左邻是 `o`，占成 `x`，回到旧 `x` 位。 -/
theorem munch_take (L R : List ΓL) :
    munchRun.run 1 ⟨2, L, o, x :: R⟩ = ⟨3, x :: L, x, R⟩ := by
  simp [TM.run, TM.step, TM.halted, munchRun, TM.move,
    show (2 : Fin 5) ≠ 1 from by decide, show (2 : Fin 5) ≠ 4 from by decide]

/-- 磨格第三步（1 步）：旧 `x` 位写 `w`，回到新 `x`。 -/
theorem munch_clear (L R : List ΓL) :
    munchRun.run 1 ⟨3, x :: L, x, R⟩ = ⟨0, L, x, w :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, munchRun, TM.move,
    show (3 : Fin 5) ≠ 1 from by decide, show (3 : Fin 5) ≠ 4 from by decide]

/-- 一次磨格（3 步）：`o (x) …` → `(x) w …`（左邻是 `o` 时）。 -/
theorem munch_step (L R : List ΓL) :
    munchRun.run 3 ⟨0, o :: L, x, R⟩ = ⟨0, L, x, w :: R⟩ := by
  rw [show 3 = 1 + (1 + 1) from rfl, TM.run_add, TM.run_add,
    munch_inspect L R o, munch_take L R, munch_clear L R]

/-- 磨 `j` 次：`o^j (x) w^p …` → `(x) w^j w^p …`，`3j` 步。 -/
theorem munch_iter (j : ℕ) (L R : List ΓL) :
    munchRun.run (3 * j) ⟨0, List.replicate j o ++ L, x, R⟩
      = ⟨0, L, x, List.replicate j w ++ R⟩ := by
  induction j generalizing R with
  | zero => rfl
  | succ j ih =>
    rw [show 3 * (j + 1) = 3 + 3 * j by omega, TM.run_add]
    rw [show List.replicate (j + 1) o ++ L = o :: (List.replicate j o ++ L) from by
      rw [List.replicate_succ]; rfl]
    rw [munch_step (List.replicate j o ++ L) R, ih (w :: R)]
    rw [StepErase.rep_shift j w R]

/-- 收尾（2 步）：左邻不是 `o`（`w` 或 `z`）→ 回到 `x`，接受。 -/
theorem munch_finish (L R : List ΓL) (g : ΓL) (hg : g ≠ o) :
    munchRun.run 2 ⟨0, g :: L, x, R⟩ = ⟨1, g :: L, x, R⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add, munch_inspect L R g]
  simp [TM.run, TM.step, TM.halted, munchRun, TM.move,
    show (2 : Fin 5) ≠ 1 from by decide, show (2 : Fin 5) ≠ 4 from by decide, hg]

/-- **磨段整趟**：`o^(n+1) ⟨x⟩ w^p …` → `⟨x⟩ w^(n+1) w^p …`，跑 `3*(n+1) + 2` 步
（`g` = 目标格左邻：上一格的 pad `w`，pad 空时是 `z`；只要不是 `o` 就能停）。
磨完 `x` 站在目标格最左端、目标格整段是 `w`。 -/
theorem munch_run (n : ℕ) (L R : List ΓL) (g : ΓL) (hg : g ≠ o) :
    munchRun.run (3 * (n + 1) + 2) ⟨0, List.replicate (n + 1) o ++ g :: L, x, R⟩
      = ⟨1, g :: L, x, List.replicate (n + 1) w ++ R⟩ := by
  rw [show 3 * (n + 1) + 2 = 3 * (n + 1) + 2 from rfl, TM.run_add]
  rw [munch_iter (n + 1) (g :: L) R]
  exact munch_finish L (List.replicate (n + 1) w ++ R) g hg

#print axioms PvsNP.StepLeftWrite.munch_run

/-! ### 1.1 磨段安全：`3*(n+1)+2` 步之内不进接受 `1`、不进拒绝 `4`

（`TM.seq` 的交接要「前段全程不停机」。） -/

/-- 磨格循环里（`i < 3j`）状态只会是 `0 / 2 / 3`。 -/
theorem munch_iter_state : ∀ (j i : ℕ) (L R : List ΓL), i < 3 * j →
    (munchRun.run i ⟨0, List.replicate j o ++ L, x, R⟩).state = (0 : Fin 5)
    ∨ (munchRun.run i ⟨0, List.replicate j o ++ L, x, R⟩).state = (2 : Fin 5)
    ∨ (munchRun.run i ⟨0, List.replicate j o ++ L, x, R⟩).state = (3 : Fin 5)
  | 0, i, L, R, hi => by omega
  | j + 1, i, L, R, hi => by
    rw [show List.replicate (j + 1) o ++ L = o :: (List.replicate j o ++ L) from by
      rw [List.replicate_succ]; rfl]
    rcases Nat.lt_or_ge i 3 with h3 | h3
    · interval_cases i
      · exact Or.inl rfl
      · rw [munch_inspect (List.replicate j o ++ L) R o]
        exact Or.inr (Or.inl rfl)
      · rw [show 2 = 1 + 1 from rfl, TM.run_add,
          munch_inspect (List.replicate j o ++ L) R o, munch_take (List.replicate j o ++ L) R]
        exact Or.inr (Or.inr rfl)
    · obtain ⟨i', rfl⟩ : ∃ i', i = 3 + i' := ⟨i - 3, by omega⟩
      rw [TM.run_add, munch_step (List.replicate j o ++ L) R]
      exact munch_iter_state j i' L (w :: R) (by omega)

/-- **磨段全程不停机**：`3*(n+1)+2` 步之内不进 `1`（接受）也不进 `4`（拒绝）。 -/
theorem munch_run_state (n : ℕ) (L R : List ΓL) (g : ΓL) (_hg : g ≠ o) :
    ∀ i < 3 * (n + 1) + 2,
      (munchRun.run i ⟨0, List.replicate (n + 1) o ++ g :: L, x, R⟩).state ≠ (1 : Fin 5)
      ∧ (munchRun.run i ⟨0, List.replicate (n + 1) o ++ g :: L, x, R⟩).state
          ≠ (4 : Fin 5) := by
  intro i hi
  rcases Nat.lt_or_ge i (3 * (n + 1)) with h1 | h1
  · rcases munch_iter_state (n + 1) i (g :: L) R h1 with h | h | h <;> rw [h] <;> decide
  · obtain ⟨i', rfl⟩ : ∃ i', i = 3 * (n + 1) + i' := ⟨i - 3 * (n + 1), by omega⟩
    have hi' : i' < 2 := by omega
    rw [TM.run_add, munch_iter (n + 1) (g :: L) R]
    interval_cases i'
    · refine ⟨?_, ?_⟩
      · show (0 : Fin 5) ≠ 1
        decide
      · show (0 : Fin 5) ≠ 4
        decide
    · rw [munch_inspect L (List.replicate (n + 1) w ++ R) g]
      refine ⟨?_, ?_⟩
      · show (2 : Fin 5) ≠ 1
        decide
      · show (2 : Fin 5) ≠ 4
        decide

end StepLeftWrite
end PvsNP
