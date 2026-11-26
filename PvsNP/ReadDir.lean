import PvsNP.Search5Run
import PvsNP.Branch

/-!
# T3 · 缺件 A：读表项第 5 段 `dir` 并「按方向分支」

表项五段 `q | g | q' | g' | dir`（`SplitTable.entU5`），每段是 `encU v = o^(v+1) z`。

本文件造三台机（全部零 sorry / 无新 axiom）：

* **`readDirCore`**（`Fin 5`）：入口读头在 `dir` 段**第一个 `o`** 上、右边是 `o^d ++ z :: Rest`；
  读一元值 `d`：`d = 1` → **接受**（`Fin 5` 的 `3`）、`d = 0` → **拒绝**（`4`）、
  `d ≥ 2`（契约外）也落拒绝。出口读头在 `dir` 段**终止符 `z`** 上，左边是读过的 `encU d`（逆序）。
  步数：`d = 0` 走 **2** 步，`d = 1` 走 **3** 步。
* **`readDir`**（``ℕ ⊕ Fin 5``）：入口读头在 `g'` 段第一个 `o` 上（**逐字**等于
  `RoundBranch.hitPath_run` / `RoundOne.roundOne_run_hit` 的出口），先 `skipZ 1` 跳到 `dir` 段第一个
  `o`，再交给 `readDirCore`。步数 `(g1+2) + 1 + 2`（左）/ `... + 3`（右）。
* **`readDirFromItem`**（``ℕ ⊕ Fin 5``）：入口读头在**项首**（`q` 段第一个 `o`，即
  `Lookup5.advance_loop` 的循环不变式 / `search5` 的落点），`skipZ 4` 跳过前四段落在 `dir` 段。
  步数 `(q0+g0+q1+g1+8) + 1 + 2/3`。

「按 `dir` 分支」的落点就是状态本身：`accept` = 右、`reject` = 左，于是
`readDir.branch moveRight moveLeft` 由 `TM.branch_step_accept` / `TM.branch_step_reject`
立刻给出两条分支（见文末 `readDir_branch_*`）。
**接线**：`hitPath` / `roundOne` 的出口状态是那台机的接受态，所以接 `readDir` 要走一次 `seq`
交接（1 步、同带、`TM.seq_step_accept`），带子逐字不变 —— 也就是 `hitPath ▸ readDir` 的步数
是 `hitPath 的步数 + 1 + readDir 的步数`。
⚠️ 分支之后头还在**表区**（`dir` 段终止符），要接阶段 9/10 的**格区**入口还差缺件 D：本文件只
给出「方向在状态里」这个落点，导航（表区 → 格区）+ 搬运见 `PvsNP/Carry.lean`。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace ReadDir

open PvsNP Lookup SkipK

set_option autoImplicit false

/-! ## 1. 核心机：站在 `dir` 段第一个 `o` 上读一元值 -/

/-- 读 `dir` 段：`0` 在第一个 `o` 上、`1` 在第二格上、`2` 在第三格上；
`3` 接受（`d = 1`，向右）、`4` 拒绝（`d = 0`，向左；`d ≥ 2` 兜底也走这）。 -/
def readDirCore : TM (Fin 5) ΓL where
  start := 0
  accept := 3
  reject := 4
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = o then (1, o, Dir.right) else (4, g, Dir.stay))
    else if q = 1 then
      (if g = z then (4, z, Dir.stay)
       else if g = o then (2, o, Dir.right) else (4, g, Dir.stay))
    else if q = 2 then
      (if g = z then (3, z, Dir.stay) else (4, g, Dir.stay))
    else (q, g, Dir.stay)

theorem core_start : readDirCore.start = (0 : Fin 5) := rfl
theorem core_accept : readDirCore.accept = (3 : Fin 5) := rfl
theorem core_reject : readDirCore.reject = (4 : Fin 5) := rfl

/-! ### 单步 -/

theorem core_step0 (L : List ΓL) (c : ΓL) (R : List ΓL) :
    readDirCore.run 1 ⟨0, L, o, c :: R⟩ = ⟨1, o :: L, c, R⟩ := by
  show readDirCore.step ⟨0, L, o, c :: R⟩ = _
  simp [TM.step, TM.halted, TM.move, readDirCore, show (0 : Fin 5) ≠ 3 from by decide,
    show (0 : Fin 5) ≠ 4 from by decide]

theorem core_step1z (L : List ΓL) (R : List ΓL) :
    readDirCore.run 1 ⟨1, L, z, R⟩ = ⟨4, L, z, R⟩ := by
  show readDirCore.step ⟨1, L, z, R⟩ = _
  simp [TM.step, TM.halted, TM.move, readDirCore, show (1 : Fin 5) ≠ 3 from by decide,
    show (1 : Fin 5) ≠ 4 from by decide]

theorem core_step1o (L : List ΓL) (c : ΓL) (R : List ΓL) :
    readDirCore.run 1 ⟨1, L, o, c :: R⟩ = ⟨2, o :: L, c, R⟩ := by
  show readDirCore.step ⟨1, L, o, c :: R⟩ = _
  simp [TM.step, TM.halted, TM.move, readDirCore, show (1 : Fin 5) ≠ 3 from by decide,
    show (1 : Fin 5) ≠ 4 from by decide, show o ≠ z from by decide]

theorem core_step2z (L : List ΓL) (R : List ΓL) :
    readDirCore.run 1 ⟨2, L, z, R⟩ = ⟨3, L, z, R⟩ := by
  show readDirCore.step ⟨2, L, z, R⟩ = _
  simp [TM.step, TM.halted, TM.move, readDirCore, show (2 : Fin 5) ≠ 3 from by decide,
    show (2 : Fin 5) ≠ 4 from by decide]

theorem core_step2o (L : List ΓL) (R : List ΓL) :
    readDirCore.run 1 ⟨2, L, o, R⟩ = ⟨4, L, o, R⟩ := by
  show readDirCore.step ⟨2, L, o, R⟩ = _
  simp [TM.step, TM.halted, TM.move, readDirCore, show (2 : Fin 5) ≠ 3 from by decide,
    show (2 : Fin 5) ≠ 4 from by decide, show o ≠ z from by decide]

/-! ### 主引理：`d = 0` / `d = 1` / `d ≥ 2` -/

/-- **`d = 0`（向左）**：`o z` → 拒绝态，`2` 步，头停在终止符 `z` 上。 -/
theorem core_run_left (L : List ΓL) (Rest : List ΓL) :
    readDirCore.run 2 ⟨0, L, o, z :: Rest⟩ = ⟨4, o :: L, z, Rest⟩ := by
  rw [show 2 = 1 + 1 by omega, TM.run_add, core_step0 L z Rest, core_step1z (o :: L) Rest]

/-- **`d = 1`（向右）**：`o o z` → 接受态，`3` 步，头停在终止符 `z` 上。 -/
theorem core_run_right (L : List ΓL) (Rest : List ΓL) :
    readDirCore.run 3 ⟨0, L, o, o :: z :: Rest⟩
      = ⟨3, o :: o :: L, z, Rest⟩ := by
  rw [show 3 = 1 + 1 + 1 by omega, TM.run_add, TM.run_add,
    core_step0 L o (z :: Rest), core_step1o (o :: L) z Rest, core_step2z (o :: o :: L) Rest]

/-- **`d ≥ 2`（契约外，兜底拒绝）**：`o^2+k` 也只有 3 步，进拒绝态。 -/
theorem core_run_ge (k : ℕ) (L : List ΓL) (Rest : List ΓL) :
    readDirCore.run 3 ⟨0, L, o, o :: o :: (List.replicate k o ++ z :: Rest)⟩
      = ⟨4, o :: o :: L, o, List.replicate k o ++ z :: Rest⟩ := by
  rw [show 3 = 1 + 1 + 1 by omega, TM.run_add, TM.run_add,
    core_step0 L o (o :: (List.replicate k o ++ z :: Rest)),
    core_step1o (o :: L) o (List.replicate k o ++ z :: Rest),
    core_step2o (o :: o :: L) (List.replicate k o ++ z :: Rest)]

/-! ### 前缀安全（`branch` 的 `hM`） -/

theorem zero_ne_acc : (0 : Fin 5) ≠ 3 := by decide
theorem zero_ne_rej : (0 : Fin 5) ≠ 4 := by decide
theorem one_ne_acc : (1 : Fin 5) ≠ 3 := by decide
theorem one_ne_rej : (1 : Fin 5) ≠ 4 := by decide
theorem two_ne_acc : (2 : Fin 5) ≠ 3 := by decide
theorem two_ne_rej : (2 : Fin 5) ≠ 4 := by decide

theorem core_safe_left (L : List ΓL) (Rest : List ΓL) (i : ℕ) (hi : i < 2) :
    (readDirCore.run i ⟨0, L, o, z :: Rest⟩).state ≠ (3 : Fin 5) ∧
    (readDirCore.run i ⟨0, L, o, z :: Rest⟩).state ≠ (4 : Fin 5) := by
  interval_cases i
  · exact ⟨zero_ne_acc, zero_ne_rej⟩
  · rw [core_step0 L z Rest]; exact ⟨one_ne_acc, one_ne_rej⟩

theorem core_safe_right (L : List ΓL) (Rest : List ΓL) (i : ℕ) (hi : i < 3) :
    (readDirCore.run i ⟨0, L, o, o :: z :: Rest⟩).state ≠ (3 : Fin 5) ∧
    (readDirCore.run i ⟨0, L, o, o :: z :: Rest⟩).state ≠ (4 : Fin 5) := by
  interval_cases i
  · exact ⟨zero_ne_acc, zero_ne_rej⟩
  · rw [core_step0 L o (z :: Rest)]; exact ⟨one_ne_acc, one_ne_rej⟩
  · rw [show 2 = 1 + 1 by omega, TM.run_add, core_step0 L o (z :: Rest),
      core_step1o (o :: L) z Rest]
    exact ⟨two_ne_acc, two_ne_rej⟩

/-! ## 2. `readDir`：从 `g'` 段第一个 `o` 起（RoundOne / hitPath 的出口） -/

/-- `skipZ 1` ▸ `readDirCore`。 -/
def readDir : TM (ℕ ⊕ Fin 5) ΓL := (SkipK.skipZ 1).seq readDirCore

theorem readDir_start : readDir.start = Sum.inl 0 := rfl
theorem readDir_accept : readDir.accept = Sum.inr (3 : Fin 5) := rfl
theorem readDir_reject : readDir.reject = Sum.inr (4 : Fin 5) := rfl

/-- `skipZ 1` 在「从段首 `o` 起、右段是 `o^a z`」形状上的前缀安全。 -/
theorem skip1_safe (a : ℕ) (L : List ΓL) (Rest : List ΓL) (i : ℕ) (hi : i < a + 2) :
    ((SkipK.skipZ 1).run i ⟨0, L, o, List.replicate a o ++ z :: Rest⟩).state ≠ (1 : ℕ) ∧
    ((SkipK.skipZ 1).run i ⟨0, L, o, List.replicate a o ++ z :: Rest⟩).state ≠ (2 : ℕ) := by
  have h := Search5Run.skip_safe_tape 1 a [] (by simp) L Rest i (by simpa using hi)
  simpa [SkipK.groups] using h

/-- **`readDir` · `dir = 0`（向左 / 拒绝）**：`g1 + 5` 步。 -/
theorem readDir_run_left (g1 : ℕ) (L Rest : List ΓL) :
    readDir.run ((g1 + 2) + 1 + 2)
      ⟨Sum.inl 0, L, o, List.replicate g1 o ++ z :: (o :: (z :: Rest))⟩
      = ⟨Sum.inr (4 : Fin 5), o :: (z :: (List.replicate (g1 + 1) o ++ L)), z, Rest⟩ := by
  have h1 : (SkipK.skipZ 1).run (g1 + 2)
      ⟨0, L, o, List.replicate g1 o ++ z :: (o :: (z :: Rest))⟩
      = ⟨1, z :: (List.replicate (g1 + 1) o ++ L), o, z :: Rest⟩ :=
    SkipK.skip1_run g1 L o (z :: Rest)
  have h2 : readDirCore.run 2
      ⟨0, z :: (List.replicate (g1 + 1) o ++ L), o, z :: Rest⟩
      = ⟨4, o :: (z :: (List.replicate (g1 + 1) o ++ L)), z, Rest⟩ :=
    core_run_left _ _
  have h := (Search5Run.seq_round (SkipK.skipZ 1) readDirCore (rfl : z = z)
    ⟨0, L, o, List.replicate g1 o ++ z :: (o :: (z :: Rest))⟩ (g1 + 2) _
    h1 (fun i hi => skip1_safe g1 L (o :: (z :: Rest)) i (by omega))
    rfl 2 _ h2 (fun i hi => core_safe_left _ _ i (by omega))).1
  exact h

/-- **`readDir` · `dir = 1`（向右 / 接受）**：`g1 + 6` 步。 -/
theorem readDir_run_right (g1 : ℕ) (L Rest : List ΓL) :
    readDir.run ((g1 + 2) + 1 + 3)
      ⟨Sum.inl 0, L, o, List.replicate g1 o ++ z :: (o :: (o :: z :: Rest))⟩
      = ⟨Sum.inr (3 : Fin 5), o :: (o :: (z :: (List.replicate (g1 + 1) o ++ L))), z, Rest⟩ := by
  have h1 : (SkipK.skipZ 1).run (g1 + 2)
      ⟨0, L, o, List.replicate g1 o ++ z :: (o :: (o :: z :: Rest))⟩
      = ⟨1, z :: (List.replicate (g1 + 1) o ++ L), o, o :: z :: Rest⟩ :=
    SkipK.skip1_run g1 L o (o :: z :: Rest)
  have h2 : readDirCore.run 3
      ⟨0, z :: (List.replicate (g1 + 1) o ++ L), o, o :: z :: Rest⟩
      = ⟨3, o :: (o :: (z :: (List.replicate (g1 + 1) o ++ L))), z, Rest⟩ :=
    core_run_right _ _
  exact (Search5Run.seq_round (SkipK.skipZ 1) readDirCore (rfl : z = z)
    ⟨0, L, o, List.replicate g1 o ++ z :: (o :: (o :: z :: Rest))⟩ (g1 + 2) _
    h1 (fun i hi => skip1_safe g1 L (o :: (o :: z :: Rest)) i (by omega))
    rfl 3 _ h2 (fun i hi => core_safe_right _ _ i (by omega))).1

/-- **`readDir` 全程不停机**（左/右两条，各按自己的步数）。 -/
theorem readDir_run_state_left (g1 : ℕ) (L Rest : List ΓL) (i : ℕ)
    (hi : i < (g1 + 2) + 1 + 2) :
    (readDir.run i ⟨Sum.inl 0, L, o,
        List.replicate g1 o ++ z :: (o :: (z :: Rest))⟩).state ≠ readDir.accept ∧
    (readDir.run i ⟨Sum.inl 0, L, o,
        List.replicate g1 o ++ z :: (o :: (z :: Rest))⟩).state ≠ readDir.reject := by
  have h := (Search5Run.seq_round (SkipK.skipZ 1) readDirCore (rfl : z = z)
    ⟨0, L, o, List.replicate g1 o ++ z :: (o :: (z :: Rest))⟩ (g1 + 2) _
    (SkipK.skip1_run g1 L o (z :: Rest))
    (fun i hi2 => skip1_safe g1 L (o :: (z :: Rest)) i (by omega))
    rfl 2 _
    (core_run_left (z :: (List.replicate (g1 + 1) o ++ L)) Rest)
    (fun i hi2 => core_safe_left _ _ i (by omega))).2
  exact h i hi

theorem readDir_run_state_right (g1 : ℕ) (L Rest : List ΓL) (i : ℕ)
    (hi : i < (g1 + 2) + 1 + 3) :
    (readDir.run i ⟨Sum.inl 0, L, o,
        List.replicate g1 o ++ z :: (o :: (o :: z :: Rest))⟩).state ≠ readDir.accept ∧
    (readDir.run i ⟨Sum.inl 0, L, o,
        List.replicate g1 o ++ z :: (o :: (o :: z :: Rest))⟩).state ≠ readDir.reject := by
  have h := (Search5Run.seq_round (SkipK.skipZ 1) readDirCore (rfl : z = z)
    ⟨0, L, o, List.replicate g1 o ++ z :: (o :: (o :: z :: Rest))⟩ (g1 + 2) _
    (SkipK.skip1_run g1 L o (o :: z :: Rest))
    (fun i hi2 => skip1_safe g1 L (o :: (o :: z :: Rest)) i (by omega))
    rfl 3 _
    (core_run_right (z :: (List.replicate (g1 + 1) o ++ L)) Rest)
    (fun i hi2 => core_safe_right _ _ i (by omega))).2
  exact h i hi

/-! ## 3. `readDirFromItem`：从项首（跳过前四段） -/

/-- `skipZ 4` ▸ `readDirCore`：从 `q` 段第一个 `o` 出发，跳过 `q|g|q'|g'` 四段，落在 `dir` 段。 -/
def readDirFromItem : TM (ℕ ⊕ Fin 5) ΓL := (SkipK.skipZ 4).seq readDirCore

theorem readDirFromItem_start : readDirFromItem.start = Sum.inl 0 := rfl
theorem readDirFromItem_accept : readDirFromItem.accept = Sum.inr (3 : Fin 5) := rfl
theorem readDirFromItem_reject : readDirFromItem.reject = Sum.inr (4 : Fin 5) := rfl

/-- `skipZ 4` 在「四段凑够长度」形状上的前缀安全（四段之后是 `o :: Rest`）。 -/
theorem skip4_safe (q0 g0 q1 g1d : ℕ) (L : List ΓL) (Rest : List ΓL) (i : ℕ)
    (hi : i < q0 + g0 + q1 + g1d + 8) :
    ((SkipK.skipZ 4).run i ⟨0, L, o, List.replicate q0 o ++ z :: (o ::
        (List.replicate g0 o ++ z :: (o :: (List.replicate q1 o ++ z :: (o ::
          (List.replicate g1d o ++ z :: (o :: Rest)))))))⟩).state ≠ (4 : ℕ) ∧
    ((SkipK.skipZ 4).run i ⟨0, L, o, List.replicate q0 o ++ z :: (o ::
        (List.replicate g0 o ++ z :: (o :: (List.replicate q1 o ++ z :: (o ::
          (List.replicate g1d o ++ z :: (o :: Rest)))))))⟩).state ≠ (5 : ℕ) := by
  have h := Search5Run.skip_safe_tape 4 q0 [g0, q1, g1d] rfl L (o :: Rest) i (by
    simp only [List.sum_cons, List.sum_nil]
    omega)
  simpa [SkipK.groups, Lookup.encU_eq, List.append_assoc] using h

/-- **`readDirFromItem` · `dir = 0`（向左）**：`(q0+g0+q1+g1+8) + 1 + 2` 步。 -/
theorem readDirFromItem_run_left (q0 g0 q1 g1 : ℕ) (L Rest : List ΓL) :
    readDirFromItem.run ((q0 + g0 + q1 + g1 + 8) + 1 + 2)
      ⟨Sum.inl 0, L, o, List.replicate q0 o ++ z :: (o ::
        (List.replicate g0 o ++ z :: (o :: (List.replicate q1 o ++ z :: (o ::
          (List.replicate g1 o ++ z :: (o :: (z :: Rest))))))))⟩
      = ⟨Sum.inr (4 : Fin 5),
          o :: (rgroups [q0, g0, q1, g1] ++ L), z, Rest⟩ := by
  have h1 := SkipK.skip4_run q0 g0 q1 g1 L o (z :: Rest)
  have h2 := core_run_left (rgroups [q0, g0, q1, g1] ++ L) Rest
  have h := (Search5Run.seq_round (SkipK.skipZ 4) readDirCore (rfl : z = z)
    _ (q0 + g0 + q1 + g1 + 8) _ h1
    (fun i hi => skip4_safe q0 g0 q1 g1 L (z :: Rest) i (by omega))
    rfl 2 _ h2
    (fun i hi => core_safe_left _ _ i (by omega))).1
  exact h

/-- **`readDirFromItem` · `dir = 1`（向右）**：`(q0+g0+q1+g1+8) + 1 + 3` 步。 -/
theorem readDirFromItem_run_right (q0 g0 q1 g1 : ℕ) (L Rest : List ΓL) :
    readDirFromItem.run ((q0 + g0 + q1 + g1 + 8) + 1 + 3)
      ⟨Sum.inl 0, L, o, List.replicate q0 o ++ z :: (o ::
        (List.replicate g0 o ++ z :: (o :: (List.replicate q1 o ++ z :: (o ::
          (List.replicate g1 o ++ z :: (o :: (o :: z :: Rest))))))))⟩
      = ⟨Sum.inr (3 : Fin 5),
          o :: o :: (rgroups [q0, g0, q1, g1] ++ L), z, Rest⟩ := by
  have h1 := SkipK.skip4_run q0 g0 q1 g1 L o (o :: z :: Rest)
  have h2 := core_run_right (rgroups [q0, g0, q1, g1] ++ L) Rest
  have h := (Search5Run.seq_round (SkipK.skipZ 4) readDirCore (rfl : z = z)
    _ (q0 + g0 + q1 + g1 + 8) _ h1
    (fun i hi => skip4_safe q0 g0 q1 g1 L (o :: z :: Rest) i (by omega))
    rfl 3 _ h2
    (fun i hi => core_safe_right _ _ i (by omega))).1
  exact h

/-! ## 4. 「按 `dir` 分支」的落点 -/

/-- `readDir` 接受（`dir = 1`）之后，`branch` 下一步就是 `Nok.start`（右移那一支）。 -/
theorem readDir_branch_accept {Q₂ Q₃ : Type} [DecidableEq Q₂] [DecidableEq Q₃]
    (Nok : TM Q₂ ΓL) (Nno : TM Q₃ ΓL) (l : List ΓL) (a : ΓL) (r : List ΓL) :
    (readDir.branch Nok Nno).step ⟨Sum.inl readDir.accept, l, a, r⟩
      = ⟨Sum.inr (Sum.inl Nok.start), l, a, r⟩ :=
  TM.branch_step_accept readDir Nok Nno l a r

/-- `readDir` 拒绝（`dir = 0`）之后，`branch` 下一步就是 `Nno.start`（左移那一支）。 -/
theorem readDir_branch_reject {Q₂ Q₃ : Type} [DecidableEq Q₂] [DecidableEq Q₃]
    (Nok : TM Q₂ ΓL) (Nno : TM Q₃ ΓL) (l : List ΓL) (a : ΓL) (r : List ΓL) :
    (readDir.branch Nok Nno).step ⟨Sum.inl readDir.reject, l, a, r⟩
      = ⟨Sum.inr (Sum.inr Nno.start), l, a, r⟩ :=
  TM.branch_step_reject readDir Nok Nno (by decide) l a r

/-! ## 5. 具体验算 -/

-- `g' = o o z`（值 1）、`dir = o o z`（值 1 → 向右）：`7` 步到接受态
example : readDir.run 7 ⟨Sum.inl 0, [], o, [o, z, o, o, z]⟩
    = ⟨Sum.inr (3 : Fin 5), [o, o, z, o, o], z, []⟩ := by decide

-- `g' = o z`（值 0）、`dir = o z`（值 0 → 向左）：`5` 步到拒绝态
example : readDir.run 5 ⟨Sum.inl 0, [], o, [z, o, z]⟩
    = ⟨Sum.inr (4 : Fin 5), [o, z, o], z, []⟩ := by decide

-- 项首起跳（`q=g=q'=g'=0`）：跳过四段 `8` 步 + 交接 `1` + 读 `o z` `2` = `11` 步 → 拒绝
example : readDirFromItem.run 11 ⟨Sum.inl 0, [], o, [z, o, z, o, z, o, z, o, z]⟩
    = ⟨Sum.inr (4 : Fin 5), [o, z, o, z, o, z, o, z, o], z, []⟩ := by decide

end ReadDir
end PvsNP

#print axioms PvsNP.ReadDir.core_run_left
#print axioms PvsNP.ReadDir.core_run_right
#print axioms PvsNP.ReadDir.core_safe_left
#print axioms PvsNP.ReadDir.readDir_run_left
#print axioms PvsNP.ReadDir.readDir_run_right
#print axioms PvsNP.ReadDir.readDir_run_state_left
#print axioms PvsNP.ReadDir.readDirFromItem_run_left
#print axioms PvsNP.ReadDir.readDirFromItem_run_right
#print axioms PvsNP.ReadDir.readDir_branch_accept
#print axioms PvsNP.ReadDir.readDir_branch_reject
