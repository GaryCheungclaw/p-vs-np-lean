import PvsNP.StepSlotWrite
import PvsNP.ReadDir
import PvsNP.StepMove
import PvsNP.StepBSafety

/-!
# T3 · 缺件 D 装配第五、六步：`toSlot0`（回槽位）与 `dirStep`（按方向移头标记）

`NOTES_T3_gapD_design.md` §6 的第 5、6 行。

## 第 5 步 `toSlot0`

左扫 `{o, w, z, x}` 停在前地标 `s`，右 1 步落在第 0 格第一个 `o`；**扫过的 `x` 就地写成 `z`**。

```
入口（左→右）：L' ｜ s ｜ o ｜ A（只有 o/w/z/x） ｜ ⟨g⟩ ｜ R
出口（左→右）：L' ｜ s ｜ ⟨o⟩ ｜ (A 的 x 全成 z) ｜ g ｜ R
```

是 `StepBack.backToSep_run` 的同构推广（多带一条 `x ↦ z`，即 `slotId`）。
这条 `x ↦ z` 是第 4 步 `zMark` 的「另一条腿」：`slotWrite` 出口游标停在**源段终止符 `z`** 上，
新格里的 `x` 在它左边，左扫路过时顺手改掉，就不必再单独写一趟「挪游标」的机。

## 第 6 步 `dirStep`：`dirStepR` / `dirStepL`

`dir = 1` → `StepMove.moveRight`（`dirStepR`，陈述原样搬成同一形状）。
`dir = 0` → `StepMove.moveLeft ▸ eraseSlot ▸ pushSlot`（`dirStepL`）。
后两台是 `StepErase.eraseCell` / `StepWrite.pushx` 的「**无 `z`**」版：`moveLeft` 之后
游标正站在新头格的终止符位上（那个 `z` 已被吃成 `x`），所以左边界测试从 `z` 换成
前地标 / 分隔符 `s`。整台 `dirStepL` 的形状：

```
入口：o^(u+1)  w^npad  z  o^(v+1)  s :: L0   ⟨x⟩   R
出口：s :: L0                                ⟨x⟩   w^(v+1)  w^npad  o^(u+1)  z :: R
```

（往左挪一格 → 把新头格的 `o^(v+1)` 擦成 `w` → 把 `x` 推到格左端；空格全部聚到游标右边，
正是 `Carry.copyRun` 要的入口形状。）

判据：零 sorry、零新 axiom（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace StepB

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. `toSlot0`：左扫回槽位（`x ↦ z` 顺手做掉） -/

/-- 「扫得动」的符号：`{o, w, z, x}`（定宽格子的全部格内符号）。 -/
def slotAll (c : ΓL) : Prop := c = o ∨ c = w ∨ c = z ∨ c = x

theorem slotAll_ne_s (c : ΓL) (hc : slotAll c) : c ≠ s := by
  rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- 左扫时对 `x` 的处理：`x ↦ z`，其余原样。 -/
def slotId (c : ΓL) : ΓL := if c = x then z else c

theorem slotId_o : slotId o = o := by simp [slotId, show o ≠ x from by decide]
theorem slotId_w : slotId w = w := by simp [slotId, show w ≠ x from by decide]
theorem slotId_z : slotId z = z := by simp [slotId, show z ≠ x from by decide]
theorem slotId_x : slotId x = z := by simp [slotId]

/-- 往左走到第一个 `s`；站上 `s` 后右移一格并接受。扫过的 `x` 改写成 `z`。
状态：`0` 扫描、`1` 接受、`2` 拒绝。 -/
def toSlot0 : TM (Fin 4) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = s then (1, s, Dir.right)
       else if g = x then (0, z, Dir.left)
       else if g = o then (0, o, Dir.left)
       else if g = w then (0, w, Dir.left)
       else if g = z then (0, z, Dir.left)
       else (2, g, Dir.stay))
    else (q, g, Dir.stay)

theorem toSlot0_accept : toSlot0.accept = (1 : Fin 4) := rfl
theorem toSlot0_reject : toSlot0.reject = (2 : Fin 4) := rfl

/-! ### 单步 -/

theorem ts_step_o (a : ΓL) (L R : List ΓL) :
    toSlot0.run 1 ⟨0, a :: L, o, R⟩ = ⟨0, L, a, o :: R⟩ := by
  show toSlot0.step ⟨0, a :: L, o, R⟩ = _
  simp [TM.step, TM.halted, TM.move, toSlot0,
    show (0 : Fin 4) ≠ 1 from by decide, show (0 : Fin 4) ≠ 2 from by decide,
    show o ≠ s from by decide, show o ≠ x from by decide]

theorem ts_step_w (a : ΓL) (L R : List ΓL) :
    toSlot0.run 1 ⟨0, a :: L, w, R⟩ = ⟨0, L, a, w :: R⟩ := by
  show toSlot0.step ⟨0, a :: L, w, R⟩ = _
  simp [TM.step, TM.halted, TM.move, toSlot0,
    show (0 : Fin 4) ≠ 1 from by decide, show (0 : Fin 4) ≠ 2 from by decide,
    show w ≠ s from by decide, show w ≠ x from by decide, show w ≠ o from by decide]

theorem ts_step_z (a : ΓL) (L R : List ΓL) :
    toSlot0.run 1 ⟨0, a :: L, z, R⟩ = ⟨0, L, a, z :: R⟩ := by
  show toSlot0.step ⟨0, a :: L, z, R⟩ = _
  simp [TM.step, TM.halted, TM.move, toSlot0,
    show (0 : Fin 4) ≠ 1 from by decide, show (0 : Fin 4) ≠ 2 from by decide,
    show z ≠ s from by decide, show z ≠ x from by decide, show z ≠ o from by decide,
    show z ≠ w from by decide]

/-- 脚下是 `x`：改写成 `z`，左移一格（「顺手抹标记」那一步）。 -/
theorem ts_step_x (a : ΓL) (L R : List ΓL) :
    toSlot0.run 1 ⟨0, a :: L, x, R⟩ = ⟨0, L, a, z :: R⟩ := by
  show toSlot0.step ⟨0, a :: L, x, R⟩ = _
  simp [TM.step, TM.halted, TM.move, toSlot0,
    show (0 : Fin 4) ≠ 1 from by decide, show (0 : Fin 4) ≠ 2 from by decide,
    show x ≠ s from by decide]

/-- 撞上前地标 `s`：写回 `s`，右移一格，进接受态。 -/
theorem ts_step_s (L R : List ΓL) (b : ΓL) :
    toSlot0.run 1 ⟨0, L, s, b :: R⟩ = ⟨1, s :: L, b, R⟩ := by
  show toSlot0.step ⟨0, L, s, b :: R⟩ = _
  simp [TM.step, TM.halted, TM.move, toSlot0,
    show (0 : Fin 4) ≠ 1 from by decide, show (0 : Fin 4) ≠ 2 from by decide]

/-- 合起来的单步：`slotAll g` 的符号原样左移（`x` 走 `ts_step_x` 那支）。 -/
theorem ts_step (a : ΓL) (L R : List ΓL) (g : ΓL) (hg : slotAll g) :
    toSlot0.run 1 ⟨0, a :: L, g, R⟩ = ⟨0, L, a, slotId g :: R⟩ := by
  rcases hg with rfl | rfl | rfl | rfl
  · rw [slotId_o]; exact ts_step_o a L R
  · rw [slotId_w]; exact ts_step_w a L R
  · rw [slotId_z]; exact ts_step_z a L R
  · rw [slotId_x]; exact ts_step_x a L R

/-! ### 扫一段 -/

/-- 往左扫过 `A`（只有 `{o,w,z,x}`），`x` 就地改成 `z`。 -/
theorem ts_scan : ∀ (A : List ΓL), (∀ c ∈ A, slotAll c) →
    ∀ (L R : List ΓL) (g : ΓL), slotAll g →
    toSlot0.run (A.length + 1) ⟨0, A ++ o :: L, g, R⟩
      = ⟨0, L, o, (A.map slotId).reverse ++ slotId g :: R⟩
  | [], _, L, R, g, hg => by
    simpa using ts_step o L R g hg
  | c :: A', hA, L, R, g, hg => by
    have hc : slotAll c := hA c (by simp)
    have hA' : ∀ d ∈ A', slotAll d := fun d hd => hA d (by simp [hd])
    rw [show (c :: A').length + 1 = 1 + (A'.length + 1) by simp only [List.length_cons]; omega,
      TM.run_add]
    simp only [List.cons_append]
    rw [ts_step c (A' ++ o :: L) R g hg,
      ts_scan A' hA' L (slotId g :: R) c hc]
    simp [List.reverse_cons, List.append_assoc]

/-- **第 5 步主定理**：左扫到前地标 `s`，右 1 步落在第 0 格第一个 `o` 上；
扫过的 `x` 全变成 `z`。步数 `|A| + 3`。 -/
theorem toSlot0_run (A : List ΓL) (hA : ∀ c ∈ A, slotAll c) (L R : List ΓL) (g : ΓL)
    (hg : slotAll g) :
    toSlot0.run (A.length + 3) ⟨0, A ++ o :: s :: L, g, R⟩
      = ⟨1, s :: L, o, (A.map slotId).reverse ++ slotId g :: R⟩ := by
  have hscan : toSlot0.run (A.length + 1) ⟨0, A ++ o :: s :: L, g, R⟩
      = ⟨0, s :: L, o, (A.map slotId).reverse ++ slotId g :: R⟩ :=
    ts_scan A hA (s :: L) R g hg
  rw [show A.length + 3 = (A.length + 1) + 1 + 1 by omega, TM.run_add, TM.run_add, hscan,
    ts_step s L ((A.map slotId).reverse ++ slotId g :: R) o (Or.inl rfl),
    ts_step_s L ((A.map slotId).reverse ++ slotId g :: R) (slotId o),
    slotId_o]

/-- 扫的过程中状态一直是 `0`（站上 `s` 那一步才进 `1`）。 -/
theorem ts_run_zero : ∀ (A : List ΓL), (∀ c ∈ A, slotAll c) →
    ∀ (L R : List ΓL) (g : ΓL), slotAll g → ∀ i : ℕ, i ≤ A.length + 2 →
    (toSlot0.run i ⟨0, A ++ o :: s :: L, g, R⟩).state = (0 : Fin 4)
  | [], _, L, R, g, hg, i, hi => by
    have hi2 : i ≤ 2 := by simpa using hi
    simp only [List.nil_append]
    interval_cases i
    · rfl
    · rw [ts_step o (s :: L) R g hg]
    · rw [show (2 : ℕ) = 1 + 1 by omega, TM.run_add, ts_step o (s :: L) R g hg,
        ts_step s L (slotId g :: R) o (Or.inl rfl)]
  | c :: A', hA, L, R, g, hg, i, hi => by
    have hc : slotAll c := hA c (by simp)
    have hA' : ∀ d ∈ A', slotAll d := fun d hd => hA d (by simp [hd])
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j ≤ A'.length + 2 := by simp only [List.length_cons] at hi; omega
      rw [show j + 1 = 1 + j by omega, TM.run_add]
      simp only [List.cons_append]
      rw [ts_step c (A' ++ o :: s :: L) R g hg]
      exact ts_run_zero A' hA' L (slotId g :: R) c hc j hj

/-- **`toSlot0` 前缀安全**（接 `TM.seq` / `branch` 用）：`|A| + 3` 步之内不停机。 -/
theorem toSlot0_run_state (A : List ΓL) (hA : ∀ c ∈ A, slotAll c) (L R : List ΓL)
    (g : ΓL) (hg : slotAll g) (i : ℕ) (hi : i < A.length + 3) :
    (toSlot0.run i ⟨0, A ++ o :: s :: L, g, R⟩).state ≠ toSlot0.accept ∧
    (toSlot0.run i ⟨0, A ++ o :: s :: L, g, R⟩).state ≠ toSlot0.reject := by
  have h0 := ts_run_zero A hA L R g hg i (by omega)
  rw [toSlot0_accept, toSlot0_reject, h0]
  exact ⟨by decide, by decide⟩

/-! ## 2. `eraseSlot`：把一格的 `o^(v+1)` 擦成 `w`（左边界是 `s`）

`StepErase.eraseCell` 的镜像：入口的 `z` 换成前地标 / 分隔符 `s`。
「无 `z`」的确切含义：`StepMove.moveLeft` 之后游标站在新头格的终止符位上，
那个 `z` 已经被吃成 `x`，所以左边界只剩下 `s`。 -/

/-- 把游标左边那一格的 `o^(v+1)` 擦成 `w`（停在 `s` 上，再走回 `x`）。
状态：`0` 起点、`1` 抹、`2` 回来、`3` 接受、`4` 拒绝。 -/
def eraseSlot : TM (Fin 5) ΓL where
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
       else if g = s then (2, s, Dir.right) else (4, g, Dir.stay))
    else if q = 2 then
      (if g = w then (2, g, Dir.right)
       else if g = x then (3, x, Dir.stay) else (4, g, Dir.stay))
    else (q, g, Dir.stay)

theorem eraseSlot_accept : eraseSlot.accept = (3 : Fin 5) := rfl
theorem eraseSlot_reject : eraseSlot.reject = (4 : Fin 5) := rfl

theorem es_step0 (L R : List ΓL) :
    eraseSlot.run 1 ⟨0, o :: L, x, R⟩ = ⟨1, L, o, x :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, eraseSlot, TM.move]

theorem es_step_o (a : ΓL) (L' R : List ΓL) :
    eraseSlot.run 1 ⟨1, a :: L', o, R⟩ = ⟨1, L', a, w :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, eraseSlot, TM.move]

theorem es_step_s (L : List ΓL) (g : ΓL) (R : List ΓL) :
    eraseSlot.run 1 ⟨1, L, s, g :: R⟩ = ⟨2, s :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, eraseSlot, TM.move, show s ≠ o from by decide]

/-- 一串 `c` 再吞一个 `c`。 -/
theorem es_rep_shift : ∀ (k : ℕ) (c : ΓL) (R : List ΓL),
    List.replicate k c ++ c :: R = List.replicate (k + 1) c ++ R
  | 0, c, R => rfl
  | k + 1, c, R => by
    rw [List.replicate_succ]
    simp only [List.cons_append]
    rw [es_rep_shift k c R, show k + 1 + 1 = (k + 1) + 1 from rfl]
    simp [List.replicate_succ, List.cons_append]

/-- 撞到 `s`（右边写成先 `k` 个 `w` 再一个 `w`）。 -/
theorem es_step_s_rep (k : ℕ) (L R : List ΓL) :
    eraseSlot.run 1 ⟨1, L, s, List.replicate k w ++ w :: R⟩
      = ⟨2, s :: L, w, List.replicate k w ++ R⟩ := by
  rw [es_rep_shift k w R, List.replicate_succ, List.cons_append]
  exact es_step_s L w (List.replicate k w ++ R)

/-- 抹一串：`o^(k+1)` 全变成 `w^(k+1)`，停在 `s` 上（左移 `k+1` 步）。 -/
theorem es_erase (k : ℕ) (L R : List ΓL) :
    eraseSlot.run (k + 1) ⟨1, List.replicate k o ++ s :: L, o, R⟩
      = ⟨1, L, s, List.replicate k w ++ w :: R⟩ := by
  induction k generalizing L R with
  | zero => simpa using es_step_o s L R
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append,
      show k + 1 + 1 = 1 + (k + 1) by omega, TM.run_add,
      es_step_o o (List.replicate k o ++ s :: L) R, ih L (w :: R)]
    rw [es_rep_shift k w (w :: R)]

/-- 回来：从 `s` 往右走过 `k+1` 个 `w`，停在 `x` 上。 -/
theorem es_back (k : ℕ) (L R : List ΓL) (g : ΓL) (_hg : g ≠ w) :
    eraseSlot.run (k + 1) ⟨2, L, w, List.replicate k w ++ g :: R⟩
      = ⟨2, List.replicate k w ++ w :: L, g, R⟩ := by
  induction k generalizing L R with
  | zero =>
    rw [List.replicate_zero, List.nil_append,
      show eraseSlot.run 1 ⟨2, L, w, g :: R⟩ = ⟨2, w :: L, g, R⟩ by
        simp [TM.run, TM.step, TM.halted, eraseSlot, TM.move]]
    rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append,
      show k + 1 + 1 = 1 + (k + 1) by omega, TM.run_add,
      show eraseSlot.run 1 ⟨2, L, w, w :: (List.replicate k w ++ g :: R)⟩
        = ⟨2, w :: L, w, List.replicate k w ++ g :: R⟩ by
          simp [TM.run, TM.step, TM.halted, eraseSlot, TM.move],
      ih (w :: L) R]
    rw [es_rep_shift k w (w :: L)]
    simp [List.replicate_succ, List.cons_append]

theorem es_step_x (L R : List ΓL) :
    eraseSlot.run 1 ⟨2, L, x, R⟩ = ⟨3, L, x, R⟩ := by
  simp [TM.run, TM.step, TM.halted, eraseSlot, TM.move, show x ≠ w from by decide]

/-- **`eraseSlot` 主定理**：`o^(v+1) s` → `w^(v+1) s`，游标回到 `x` 上，走 `2v+5` 步。
右边 `R` 一个符号都不动。 -/
theorem eraseSlot_run (v : ℕ) (L R : List ΓL) :
    eraseSlot.run (2 * v + 5)
      ⟨0, List.replicate (v + 1) o ++ s :: L, x, R⟩
      = ⟨3, List.replicate (v + 1) w ++ s :: L, x, R⟩ := by
  rw [List.replicate_succ]
  simp only [List.cons_append]
  rw [show 2 * v + 5 = 1 + ((v + 1) + (1 + ((v + 1) + 1))) by omega, TM.run_add,
    es_step0 (List.replicate v o ++ s :: L) R,
    TM.run_add, es_erase v L (x :: R),
    TM.run_add, es_step_s_rep v L (x :: R),
    TM.run_add, es_back v (s :: L) R x (by decide),
    es_step_x (List.replicate v w ++ w :: s :: L) R,
    es_rep_shift v w (s :: L)]

/-! ### `eraseSlot` 前缀安全 -/

theorem es_erase_state (k i : ℕ) (L R : List ΓL) (hi : i ≤ k + 1) :
    (eraseSlot.run i ⟨1, List.replicate k o ++ s :: L, o, R⟩).state ≠ (3 : Fin 5) ∧
    (eraseSlot.run i ⟨1, List.replicate k o ++ s :: L, o, R⟩).state ≠ (4 : Fin 5) := by
  induction k generalizing L R i with
  | zero =>
    have hi1 : i ≤ 1 := by simpa using hi
    interval_cases i
    · exact ⟨by simp [TM.run], by simp [TM.run]⟩
    · have hstep := es_step_o s L R
      simp only [List.replicate_zero, List.nil_append] at hstep ⊢
      rw [hstep]
      exact ⟨by simp [TM.run], by simp [TM.run]⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    rcases Nat.lt_or_ge i 2 with h | h
    · interval_cases i
      · exact ⟨by simp [TM.run], by simp [TM.run]⟩
      · rw [show (1 : ℕ) = 1 from rfl,
          es_step_o o (List.replicate k o ++ s :: L) R]
        exact ⟨by simp [TM.run], by simp [TM.run]⟩
    · obtain ⟨i2, rfl⟩ : ∃ i2, i = 1 + i2 := ⟨i - 1, by omega⟩
      rw [TM.run_add, es_step_o o (List.replicate k o ++ s :: L) R]
      exact ih (i := i2) (L := L) (R := w :: R) (by omega)

theorem es_back_state (k i : ℕ) (L R : List ΓL) (g : ΓL) (hg : g ≠ w) (hi : i ≤ k + 1) :
    (eraseSlot.run i ⟨2, L, w, List.replicate k w ++ g :: R⟩).state ≠ (3 : Fin 5) ∧
    (eraseSlot.run i ⟨2, L, w, List.replicate k w ++ g :: R⟩).state ≠ (4 : Fin 5) := by
  induction k generalizing L R i with
  | zero =>
    have hi1 : i ≤ 1 := by simpa using hi
    interval_cases i
    · exact ⟨by simp [TM.run], by simp [TM.run]⟩
    · have hstep : eraseSlot.run 1 ⟨2, L, w, g :: R⟩ = ⟨2, w :: L, g, R⟩ := by
        simp [TM.run, TM.step, TM.halted, eraseSlot, TM.move]
      simp only [List.replicate_zero, List.nil_append] at hstep ⊢
      rw [hstep]
      exact ⟨by simp [TM.run], by simp [TM.run]⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    rcases Nat.lt_or_ge i 2 with h | h
    · interval_cases i
      · exact ⟨by simp [TM.run], by simp [TM.run]⟩
      · rw [show (1 : ℕ) = 1 from rfl,
          show eraseSlot.run 1 ⟨2, L, w, w :: (List.replicate k w ++ g :: R)⟩
            = ⟨2, w :: L, w, List.replicate k w ++ g :: R⟩ by
              simp [TM.run, TM.step, TM.halted, eraseSlot, TM.move]]
        exact ⟨by simp [TM.run], by simp [TM.run]⟩
    · obtain ⟨i2, rfl⟩ : ∃ i2, i = 1 + i2 := ⟨i - 1, by omega⟩
      rw [TM.run_add,
        show eraseSlot.run 1 ⟨2, L, w, w :: (List.replicate k w ++ g :: R)⟩
          = ⟨2, w :: L, w, List.replicate k w ++ g :: R⟩ by
            simp [TM.run, TM.step, TM.halted, eraseSlot, TM.move]]
      exact ih i2 (w :: L) R (by omega)

/-- **`eraseSlot` 全程不停机**：`2v+5` 步之内状态不撞 `accept` / `reject`。 -/
theorem eraseSlot_run_state (v : ℕ) (L R : List ΓL) (i : ℕ) (hi : i ≤ 2 * v + 4) :
    (eraseSlot.run i ⟨0, List.replicate (v + 1) o ++ s :: L, x, R⟩).state ≠ (3 : Fin 5) ∧
    (eraseSlot.run i ⟨0, List.replicate (v + 1) o ++ s :: L, x, R⟩).state ≠ (4 : Fin 5) := by
  rw [List.replicate_succ]
  simp only [List.cons_append]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact ⟨by simp [TM.run], by simp [TM.run]⟩
  · obtain ⟨i2, rfl⟩ : ∃ i2, i = 1 + i2 := ⟨i - 1, by omega⟩
    rw [TM.run_add, es_step0 (List.replicate v o ++ s :: L) R]
    by_cases h2 : i2 ≤ v + 1
    · exact es_erase_state v i2 L (x :: R) h2
    · push_neg at h2
      obtain ⟨i3, rfl⟩ : ∃ i3, i2 = (v + 1) + (1 + i3) := ⟨i2 - (v + 1) - 1, by omega⟩
      rw [TM.run_add, es_erase v L (x :: R), TM.run_add, es_step_s_rep v L (x :: R)]
      exact es_back_state v i3 (s :: L) R x (by decide) (by omega)

end StepB
end PvsNP

#print axioms PvsNP.StepB.toSlot0_run
#print axioms PvsNP.StepB.toSlot0_run_state
#print axioms PvsNP.StepB.eraseSlot_run
#print axioms PvsNP.StepB.eraseSlot_run_state
