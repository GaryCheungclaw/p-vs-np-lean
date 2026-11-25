import PvsNP.StepBack

/-!
# T3 阶段 4b 前三块：`pushx` / `writeOne` / `restore`

`eraseCell` 之后头格是 `w^(v+1) x w^pad`（长度仍为 `W`）。要把它写成
`o^(k+1) x w^(W-(k+2))`，分三步走：

* `pushx`：把格子标记 `x` 推到格子最左端（与左边的 `w` 逐个对换，长度不变）；
* `writeOne`：`x` 左边写一个 `o`，`x` 右推一格（`… x w … → … o x …`）；
* `restore`：源段里被涂成 `y`（消费记号）的 `o` 全部改回 `o`（表是只读的，用完要还）。

三台机器各自都是「0 起始 / 1 接受 / 其它拒绝」的微机器，状态号和 accept/reject 不撞号。
`copyRun`（主循环）见 `PvsNP/StepCopy.lean`。

判据：零报错、零 sorry、无新 axiom。
-/

set_option autoImplicit false

namespace PvsNP
namespace StepWrite

open PvsNP Lookup Lookup.CfgCodec

/-! ## 1. `pushx`：把 `x` 推到格子左端 -/

/-- 把格子标记 `x` 推到格子最左端（左边那一串 `w` 全部对换到右边）。
一次对换 4 步：读 `x` 左移 → 在左格写 `x` 右移 → 把旧 `x` 改回 `w` → 左移回到 `x`。
状态：`0` 在 `x` 上、`2` 在左邻 `w` 上、`3` 在旧 `x`（已改成 `w`）位置的左边、
`4` 在旧 `x` 位上；`1` 接受、`5` 拒绝。 -/
def pushx : TM (Fin 6) ΓL where
  start := 0
  accept := 1
  reject := 5
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = x then (2, x, Dir.left) else (5, g, Dir.stay))
    else if q = 2 then
      (if g = w then (3, x, Dir.right)
       else if g = z then (1, z, Dir.right) else (5, g, Dir.stay))
    else if q = 3 then
      (if g = x then (4, w, Dir.stay) else (5, g, Dir.stay))
    else if q = 4 then
      (if g = w then (0, w, Dir.left) else (5, g, Dir.stay))
    else (q, g, Dir.stay)

/-- 一次对换（4 步）：`w^m ... x ...` → `w^(m-1) ... x ... w`（`m ≥ 1`）。 -/
theorem pushx_move (m : ℕ) (L R : List ΓL) (hm : 1 ≤ m) :
    pushx.run 4 ⟨0, List.replicate m w ++ z :: L, x, R⟩
      = ⟨0, List.replicate (m - 1) w ++ z :: L, x, w :: R⟩ := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [show m' + 1 - 1 = m' from by omega, List.replicate_succ]
  simp only [List.cons_append]
  simp [TM.run, TM.step, TM.halted, pushx, TM.move, show (0 : Fin 6) ≠ 1 from by decide,
    show (0 : Fin 6) ≠ 5 from by decide, show (2 : Fin 6) ≠ 1 from by decide,
    show (2 : Fin 6) ≠ 5 from by decide, show (3 : Fin 6) ≠ 1 from by decide,
    show (3 : Fin 6) ≠ 5 from by decide, show (4 : Fin 6) ≠ 1 from by decide,
    show (4 : Fin 6) ≠ 5 from by decide]

/-- 走 `j` 次对换。 -/
theorem pushx_iter (j m : ℕ) (L R : List ΓL) :
    pushx.run (4 * j) ⟨0, List.replicate (j + m) w ++ z :: L, x, R⟩
      = ⟨0, List.replicate m w ++ z :: L, x, List.replicate j w ++ R⟩ := by
  induction j generalizing m R with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    rfl
  | succ j ih =>
    rw [show 4 * (j + 1) = 4 + 4 * j by omega, TM.run_add]
    rw [show j + 1 + m = (j + m) + 1 by omega]
    rw [pushx_move (j + m + 1) L R (by omega)]
    rw [show j + m + 1 - 1 = j + m from by omega]
    rw [ih m (w :: R)]
    rw [StepErase.rep_shift j w R]

/-- 收尾：`x` 已在最左端（左边是 `z`），两步进接受态。 -/
theorem pushx_finish (L R : List ΓL) :
    pushx.run 2 ⟨0, z :: L, x, R⟩ = ⟨1, z :: L, x, R⟩ := by
  show pushx.run 1 (pushx.run 1 ⟨0, z :: L, x, R⟩) = ⟨1, z :: L, x, R⟩
  simp [TM.run, TM.step, TM.halted, pushx, TM.move, show (0 : Fin 6) ≠ 1 from by decide,
    show (0 : Fin 6) ≠ 5 from by decide, show (2 : Fin 6) ≠ 1 from by decide,
    show (2 : Fin 6) ≠ 5 from by decide, show z ≠ w from by decide]

/-- **推 `x` 到格子左端**：`w^(v+1) ... x ...` → `... x ... w^(v+1)`，跑 `4*(v+1)+2` 步。 -/
theorem pushx_run (v pad : ℕ) (L R : List ΓL) :
    pushx.run (4 * (v + 1) + 2)
      ⟨0, List.replicate (v + 1) w ++ z :: L, x, List.replicate pad w ++ R⟩
      = ⟨1, z :: L, x, List.replicate (v + 1) w ++ List.replicate pad w ++ R⟩ := by
  rw [show 4 * (v + 1) + 2 = 4 * (v + 1) + 2 from rfl, TM.run_add]
  rw [pushx_iter (v + 1) 0 L (List.replicate pad w ++ R)]
  rw [show v + 1 + 0 = v + 1 by omega, List.replicate_zero, List.nil_append]
  rw [← List.append_assoc]
  rw [pushx_finish L (List.replicate (v + 1) w ++ List.replicate pad w ++ R)]

#print axioms PvsNP.StepWrite.pushx_run

/-- 一个 `w` 的格子：`w z | x | w` → `z | x | w w`（`4*1+2 = 6` 步）。 -/
example : pushx.run 6 ⟨0, [w, z], x, [w]⟩ = ⟨1, [z], x, [w, w]⟩ := by decide

/-- 两个 `w` 的格子：`w w z | x | w` → `z | x | w w w`（`4*2+2 = 10` 步）。 -/
example : pushx.run 10 ⟨0, [w, w, z], x, [w]⟩ = ⟨1, [z], x, [w, w, w]⟩ := by decide

/-! ## 2. `writeOne`：写一个 `o`，把 `x` 右推一格 -/

/-- `… x w …` → `… o x …`（写的 `o` 留在原 `x` 位，`x` 落到右边那个 `w` 上），3 步。
状态：`0` 在 `x` 上、`3` 在刚写好的 `w` 位上；`1` 接受、`2` 拒绝。 -/
def writeOne : TM (Fin 4) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = x then (3, o, Dir.right) else (2, g, Dir.stay))
    else if q = 3 then
      (if g = w then (1, x, Dir.stay) else (2, g, Dir.stay))
    else (q, g, Dir.stay)

/-- **写一个 `o`**：`A | x | w R` → `o A | x | R`，3 步（末步是接受后的停步）。 -/
theorem writeOne_run (A R : List ΓL) :
    writeOne.run 3 ⟨0, A, x, w :: R⟩ = ⟨1, o :: A, x, R⟩ := by
  show writeOne.run 2 (writeOne.run 1 ⟨0, A, x, w :: R⟩) = ⟨1, o :: A, x, R⟩
  simp [TM.run, TM.step, TM.halted, writeOne, TM.move, show (0 : Fin 4) ≠ 1 from by decide,
    show (0 : Fin 4) ≠ 2 from by decide, show (3 : Fin 4) ≠ 1 from by decide,
    show (3 : Fin 4) ≠ 2 from by decide]

#print axioms PvsNP.StepWrite.writeOne_run

/-- `w w | x | w o` → `o w w | x | o`（3 步）。 -/
example : writeOne.run 3 ⟨0, [w, w], x, [w, o]⟩ = ⟨1, [o, w, w], x, [o]⟩ := by decide

/-- 空左文：`| x | w w` → `o | x | w`（3 步）。 -/
example : writeOne.run 3 ⟨0, [], x, [w, w]⟩ = ⟨1, [o], x, [w]⟩ := by decide

/-! ## 3. `restore`：把源段的 `y` 全部改回 `o` -/

/-- 把一串 `y` 改回 `o`（右行）。状态：`0` 工作、`1` 接受、`2` 拒绝。 -/
def restore : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = y then (0, o, Dir.right)
       else if g = z then (1, z, Dir.stay) else (2, g, Dir.stay))
    else (q, g, Dir.stay)

/-- 改一个 `y`：写 `o`，右移。 -/
theorem restore_y (L R : List ΓL) :
    restore.run 1 ⟨0, L, y, y :: R⟩ = ⟨0, o :: L, y, R⟩ := by
  simp [TM.run, TM.step, TM.halted, restore, TM.move, show (0 : Fin 3) ≠ 1 from by decide,
    show (0 : Fin 3) ≠ 2 from by decide]

/-- 改最后一个 `y`：写 `o`，右移，撞到 `z`。 -/
theorem restore_yz (L R : List ΓL) :
    restore.run 1 ⟨0, L, y, z :: R⟩ = ⟨0, o :: L, z, R⟩ := by
  simp [TM.run, TM.step, TM.halted, restore, TM.move, show (0 : Fin 3) ≠ 1 from by decide,
    show (0 : Fin 3) ≠ 2 from by decide]

/-- 撞到 `z`：进接受态（不移动）。 -/
theorem restore_z (L R : List ΓL) :
    restore.run 1 ⟨0, L, z, R⟩ = ⟨1, L, z, R⟩ := by
  simp [TM.run, TM.step, TM.halted, restore, TM.move, show (0 : Fin 3) ≠ 1 from by decide,
    show (0 : Fin 3) ≠ 2 from by decide, show z ≠ y from by decide]

/-- **复原一段 `y`**：`L | y | y^k z R` → `o^(k+1) L | z | R`，`k+2` 步（末步是停步）。 -/
theorem restore_run (k : ℕ) (L R : List ΓL) :
    restore.run (k + 2) ⟨0, L, y, List.replicate k y ++ z :: R⟩
      = ⟨1, List.replicate k o ++ o :: L, z, R⟩ := by
  induction k generalizing L with
  | zero =>
    rw [show 0 + 2 = 1 + 1 from rfl, TM.run_add, List.replicate_zero, List.nil_append,
      restore_yz L R, restore_z (o :: L) R]
    rfl
  | succ k ih =>
    rw [show k + 1 + 2 = 1 + (k + 2) by omega, TM.run_add, List.replicate_succ]
    simp only [List.cons_append]
    rw [restore_y L (List.replicate k y ++ z :: R), ih (o :: L)]
    rw [StepErase.rep_shift k o (o :: L)]

#print axioms PvsNP.StepWrite.restore_run

/-- 两个 `y`：`| y | y y z` → `o o o | z`（4 步）。 -/
example : restore.run 4 ⟨0, [], y, [y, y, z]⟩ = ⟨1, [o, o, o], z, []⟩ := by decide

/-- 一个 `y`：`w | y | z` → `o w | z`（3 步）。 -/
example : restore.run 3 ⟨0, [w], y, [z]⟩ = ⟨1, [o, w], z, []⟩ := by decide

end StepWrite
end PvsNP
