import PvsNP.StepMove

/-!
# T3 阶段 4 第一块：把头格擦成空白（`eraseCell`）

`phaseWrite` 第一步是把当前头格的一元段抹掉，格子变成「一整格填充 `w`」：

```
o^(v+1) x w^(W-(v+2))   -->   w^(v+1) x w^(W-(v+2))
```

长度不变，所以后面的格子一个都不用挪。

`eraseCell` 用 5 个状态（`Fin 5`）：

* `0` 起点（脚下必须是 `x`）：`x` 写回，左移，进 `1`
* `1` 抹：`o` → 改写成 `w`，左移；撞到上一格的终止符 `z` 写回 `z`，右移，进 `2`
* `2` 回来：`w` → 右移（走过刚抹出来的一串）；`x` → 停下，进 `3`
* `3` 接受；`4` 拒绝

🔴 **踩过的坑**：一开始写成 `Fin 4`、`reject := 2`，而「回来」那一段也用状态 `2`。
`TM.halted` 只看状态是否等于 `accept` / `reject`，所以机器一到状态 `2` 就再也不动了。
**工作状态绝不能和 accept / reject 撞号。**

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace StepErase

open PvsNP Lookup Lookup.CfgCodec

/-- 把当前头格擦成空白。 -/
def eraseCell : TM (Fin 5) ΓL where
  start := 0
  accept := 3
  reject := 4
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = x then (1, x, Dir.left) else (4, g, Dir.stay))
    else if q = 1 then
      (if g = o then (1, w, Dir.left)
       else if g = z then (2, z, Dir.right) else (4, g, Dir.stay))
    else if q = 2 then
      (if g = w then (2, g, Dir.right)
       else if g = x then (3, x, Dir.stay) else (4, g, Dir.stay))
    else (q, g, Dir.stay)

/-! ## 0. 列表小工具 -/

/-- 一串 `c` 再吞一个 `c`：`replicate k c ++ c :: R = replicate (k+1) c ++ R`。 -/
theorem rep_shift : ∀ (k : ℕ) (c : ΓL) (R : List ΓL),
    List.replicate k c ++ c :: R = List.replicate (k + 1) c ++ R
  | 0, c, R => rfl
  | k + 1, c, R => by
    rw [List.replicate_succ]
    simp only [List.cons_append]
    rw [rep_shift k c R]
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl]
    simp [List.replicate_succ, List.cons_append]

/-! ## 1. 单步 -/

/-- 起点：`x` 写回，左移一格。 -/
theorem er_step0 (L : List ΓL) (R : List ΓL) :
    eraseCell.run 1 ⟨0, o :: L, x, R⟩ = ⟨1, L, o, x :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, eraseCell, TM.move]

/-- 抹一个 `o`：改写成 `w`，左移一格。 -/
theorem er_step_o (a : ΓL) (L' : List ΓL) (R : List ΓL) :
    eraseCell.run 1 ⟨1, a :: L', o, R⟩ = ⟨1, L', a, w :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, eraseCell, TM.move, show o ≠ z from by decide]

/-- 撞到上一格终止符 `z`：写回 `z`，右移一格，进 `2`。 -/
theorem er_step_z (L : List ΓL) (g : ΓL) (R : List ΓL) :
    eraseCell.run 1 ⟨1, L, z, g :: R⟩ = ⟨2, z :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, eraseCell, TM.move, show z ≠ o from by decide]

/-- 撞到 `z`（右边是先 `k` 个 `w` 再一个 `w` 的写法）：写回 `z`，右移一格，进 `2`。 -/
theorem er_step_z_rep (k : ℕ) (L : List ΓL) (R : List ΓL) :
    eraseCell.run 1 ⟨1, L, z, List.replicate k w ++ w :: R⟩
      = ⟨2, z :: L, w, List.replicate k w ++ R⟩ := by
  rw [show List.replicate k w ++ w :: R = w :: (List.replicate k w ++ R) from by
    rw [rep_shift k w R, List.replicate_succ]
    simp only [List.cons_append]]
  exact er_step_z L w (List.replicate k w ++ R)

/-- 回到 `x` 就收工。 -/
theorem er_step_x (L : List ΓL) (R : List ΓL) :
    eraseCell.run 1 ⟨2, L, x, R⟩ = ⟨3, L, x, R⟩ := by
  simp [TM.run, TM.step, TM.halted, eraseCell, TM.move, show x ≠ w from by decide]

/-! ## 2. 抹一段 / 回来一段 -/

/-- 抹掉脚下这个 `o` 和左边的 `k` 个 `o`（整段只含 `o`），停在上一格的 `z` 上。
右边堆成 `replicate k w ++ w :: R`（故意不折成 `replicate (k+1) w ++ R`，省得整形）。 -/
theorem er_erase : ∀ (k : ℕ) (L R : List ΓL),
    eraseCell.run (k + 1) ⟨1, List.replicate k o ++ z :: L, o, R⟩
      = ⟨1, L, z, List.replicate k w ++ w :: R⟩
  | 0, L, R => by
    show eraseCell.run 1 ⟨1, z :: L, o, R⟩ = ⟨1, L, z, [] ++ w :: R⟩
    rw [List.nil_append]
    exact er_step_o z L R
  | k + 1, L, R => by
    rw [List.replicate_succ]
    simp only [List.cons_append]
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [er_step_o o (List.replicate k o ++ z :: L) R]
    rw [er_erase k L (w :: R)]
    rw [rep_shift k w (w :: R)]

/-- 回来：从 `z` 右边走过 `k` 个 `w`（脚下是 `w`），停在 `x` 上。 -/
theorem er_back : ∀ (k : ℕ) (L R : List ΓL) (g : ΓL) (hg : g ≠ w),
    eraseCell.run (k + 1) ⟨2, L, w, List.replicate k w ++ g :: R⟩
      = ⟨2, List.replicate k w ++ w :: L, g, R⟩
  | 0, L, R, g, hg => by
    show eraseCell.run 1 ⟨2, L, w, g :: R⟩ = ⟨2, w :: L, g, R⟩
    simp [TM.run, TM.step, TM.halted, eraseCell, TM.move, hg]
  | k + 1, L, R, g, hg => by
    rw [List.replicate_succ]
    simp only [List.cons_append]
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [show eraseCell.run 1 ⟨2, L, w, w :: (List.replicate k w ++ g :: R)⟩
      = ⟨2, w :: L, w, List.replicate k w ++ g :: R⟩ from by
        simp [TM.run, TM.step, TM.halted, eraseCell, TM.move]]
    rw [er_back k (w :: L) R g hg]
    rw [rep_shift k w (w :: L), rep_shift (k + 1) w L, rep_shift k w L,
      show k + 1 + 1 = (k + 1) + 1 from rfl, List.replicate_succ]
    simp only [List.cons_append]

/-! ## 3. 整机 -/

/-- **擦一格**：头格 `o^(v+1) x w^pad` 变成 `w^(v+1) x w^pad`，跑 `2v+5` 步。
左边必须给成 `replicate (v+1) o ++ z :: L`（`z` 是上一格的终止符）。 -/
theorem eraseCell_run (v pad : ℕ) (L R : List ΓL) :
    eraseCell.run (2 * v + 5)
      ⟨0, List.replicate (v + 1) o ++ z :: L, x, List.replicate pad w ++ R⟩
      = ⟨3, List.replicate (v + 1) w ++ z :: L, x, List.replicate pad w ++ R⟩ := by
  rw [List.replicate_succ]
  simp only [List.cons_append]
  rw [show 2 * v + 5 = 1 + ((v + 1) + (1 + ((v + 1) + 1))) by omega, TM.run_add,
    er_step0 (List.replicate v o ++ z :: L) (List.replicate pad w ++ R),
    TM.run_add,
    er_erase v L (x :: (List.replicate pad w ++ R)),
    TM.run_add,
    er_step_z_rep v L (x :: (List.replicate pad w ++ R)),
    TM.run_add,
    er_back v (z :: L) (List.replicate pad w ++ R) x (by decide),
    er_step_x (List.replicate v w ++ w :: z :: L) (List.replicate pad w ++ R),
    rep_shift v w (z :: L)]

#print axioms PvsNP.StepErase.eraseCell_run

/-! ## 4. 语义验算（内核 `decide`） -/

/-- 三个 `o` 的一元段：`o o o z | x | w w` → `w w w z | x | w w`（`2*3+5 = 11` 步，和主引理一致）。 -/
example : eraseCell.run 11 ⟨0, [o, o, o, z], x, [w, w]⟩
    = ⟨3, [w, w, w, z], x, [w, w]⟩ := by decide

/-- 一个 `o`：`o z | x` → `w z | x`（`2*1+5 = 7` 步）。 -/
example : eraseCell.run 7 ⟨0, [o, z], x, []⟩
    = ⟨3, [w, z], x, []⟩ := by decide

end StepErase
end PvsNP
