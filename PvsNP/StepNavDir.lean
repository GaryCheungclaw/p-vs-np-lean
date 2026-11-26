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


/-! ## 3. `pushSlot`：把 `x` 推到格子左端（左边界是 `s`）

`StepWrite.pushx` 的镜像（`z` 换成 `s`）：把 `x` 与左边的 `w` 逐个对换，撞到 `s` 收工。
出口时所有空格都在游标右边 —— 正是 `Carry.copyRun` 的入口形状。 -/

/-- 把 `x` 推到格子左端（左边那一串 `w` 全部对换到右边），撞到 `s` 收工。 -/
def pushSlot : TM (Fin 6) ΓL where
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
       else if g = s then (1, s, Dir.right) else (5, g, Dir.stay))
    else if q = 3 then
      (if g = x then (4, w, Dir.stay) else (5, g, Dir.stay))
    else if q = 4 then
      (if g = w then (0, w, Dir.left) else (5, g, Dir.stay))
    else (q, g, Dir.stay)

theorem pushSlot_accept : pushSlot.accept = (1 : Fin 6) := rfl
theorem pushSlot_reject : pushSlot.reject = (5 : Fin 6) := rfl

/-- 起点：`x` 写回、左移一格（进状态 `2`）。 -/
theorem ps_step1 (a : ΓL) (L' R : List ΓL) :
    pushSlot.run 1 ⟨0, a :: L', x, R⟩ = ⟨2, L', a, x :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, pushSlot, TM.move]

/-- 一次对换（4 步）：`w^m ... x ...` → `w^(m-1) ... x ... w`（`m ≥ 1`）。 -/
theorem ps_move (m : ℕ) (L R : List ΓL) (hm : 1 ≤ m) :
    pushSlot.run 4 ⟨0, List.replicate m w ++ s :: L, x, R⟩
      = ⟨0, List.replicate (m - 1) w ++ s :: L, x, w :: R⟩ := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [show m' + 1 - 1 = m' from by omega, List.replicate_succ]
  simp only [List.cons_append]
  simp [TM.run, TM.step, TM.halted, pushSlot, TM.move, show (0 : Fin 6) ≠ 1 from by decide,
    show (0 : Fin 6) ≠ 5 from by decide, show (2 : Fin 6) ≠ 1 from by decide,
    show (2 : Fin 6) ≠ 5 from by decide, show (3 : Fin 6) ≠ 1 from by decide,
    show (3 : Fin 6) ≠ 5 from by decide, show (4 : Fin 6) ≠ 1 from by decide,
    show (4 : Fin 6) ≠ 5 from by decide]

/-- 走 `j` 次对换。 -/
theorem ps_iter (j m : ℕ) (L R : List ΓL) :
    pushSlot.run (4 * j) ⟨0, List.replicate (j + m) w ++ s :: L, x, R⟩
      = ⟨0, List.replicate m w ++ s :: L, x, List.replicate j w ++ R⟩ := by
  induction j generalizing m R with
  | zero => rw [Nat.mul_zero, Nat.zero_add]; rfl
  | succ j ih =>
    rw [show 4 * (j + 1) = 4 + 4 * j by omega, TM.run_add,
      show j + 1 + m = (j + m) + 1 by omega,
      ps_move (j + m + 1) L R (by omega),
      show j + m + 1 - 1 = j + m from by omega,
      ih m (w :: R), es_rep_shift j w R]

/-- 收尾：`x` 已在最左端（左边是 `s`），两步进接受态。 -/
theorem ps_finish (L R : List ΓL) :
    pushSlot.run 2 ⟨0, s :: L, x, R⟩ = ⟨1, s :: L, x, R⟩ := by
  show pushSlot.run 1 (pushSlot.run 1 ⟨0, s :: L, x, R⟩) = ⟨1, s :: L, x, R⟩
  simp [TM.run, TM.step, TM.halted, pushSlot, TM.move, show (0 : Fin 6) ≠ 1 from by decide,
    show (0 : Fin 6) ≠ 5 from by decide, show (2 : Fin 6) ≠ 1 from by decide,
    show (2 : Fin 6) ≠ 5 from by decide, show s ≠ w from by decide]

/-- **推 `x` 到格子左端**：`w^(v+1) s` → `s ... x w^(v+1)`，跑 `4*(v+1)+2` 步。 -/
theorem pushSlot_run (v : ℕ) (L R : List ΓL) :
    pushSlot.run (4 * (v + 1) + 2)
      ⟨0, List.replicate (v + 1) w ++ s :: L, x, R⟩
      = ⟨1, s :: L, x, List.replicate (v + 1) w ++ R⟩ := by
  rw [TM.run_add, ps_iter (v + 1) 0 L R,
    show v + 1 + 0 = v + 1 by omega, List.replicate_zero, List.nil_append,
    ps_finish L (List.replicate (v + 1) w ++ R)]

/-! ### `pushSlot` 前缀安全 -/

/-- 对换循环里的状态都在 `{0,2,3,4}`：`i ≤ 4*(v+1)+1` 时不撞 `accept` / `reject`。 -/
theorem pushSlot_run_state (v : ℕ) (L R : List ΓL) (i : ℕ) (hi : i ≤ 4 * (v + 1) + 1) :
    (pushSlot.run i ⟨0, List.replicate (v + 1) w ++ s :: L, x, R⟩).state ≠ (1 : Fin 6) ∧
    (pushSlot.run i ⟨0, List.replicate (v + 1) w ++ s :: L, x, R⟩).state ≠ (5 : Fin 6) := by
  obtain ⟨j, r, hr, hji⟩ : ∃ j r, r < 4 ∧ i = 4 * j + r :=
    ⟨i / 4, i % 4, Nat.mod_lt _ (by decide), by have := Nat.div_add_mod i 4; omega⟩
  have hj : j ≤ v + 1 := by omega
  rw [hji]
  have hstep : pushSlot.run (4 * j) ⟨0, List.replicate (v + 1) w ++ s :: L, x, R⟩
      = ⟨0, List.replicate ((v + 1) - j) w ++ s :: L, x, List.replicate j w ++ R⟩ := by
    have h := ps_iter j ((v + 1) - j) L R
    rwa [show j + ((v + 1) - j) = v + 1 by omega] at h
  rw [TM.run_add, hstep]
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl | rfl | rfl | rfl
  · exact ⟨by simp [TM.run], by simp [TM.run]⟩
  · -- 一步进状态 2
    rcases Nat.eq_zero_or_pos ((v + 1) - j) with h0 | h0
    · rw [show (v + 1) - j = 0 from h0, List.replicate_zero, List.nil_append,
        ps_step1 s L (List.replicate j w ++ R)]
      exact ⟨by simp, by simp⟩
    · obtain ⟨m', hm'⟩ : ∃ m', (v + 1) - j = m' + 1 := ⟨(v + 1) - j - 1, by omega⟩
      rw [hm', List.replicate_succ, List.cons_append,
        ps_step1 w (List.replicate m' w ++ s :: L) (List.replicate j w ++ R)]
      exact ⟨by simp, by simp⟩
  · -- 只有 `j < v+1` 才到得了这里：左边还有 `w`
    have hj' : j < v + 1 := by omega
    have hw : 1 ≤ (v + 1) - j := by omega
    obtain ⟨m', hm'⟩ : ∃ m', (v + 1) - j = m' + 1 := ⟨(v + 1) - j - 1, by omega⟩
    have h1 : pushSlot.run 1 ⟨0, List.replicate ((v + 1) - j) w ++ s :: L, x,
        List.replicate j w ++ R⟩
        = ⟨2, List.replicate m' w ++ s :: L, w, x :: List.replicate j w ++ R⟩ := by
      rw [hm', List.replicate_succ, List.cons_append]
      simp [TM.run, TM.step, TM.halted, pushSlot, TM.move,
        show (0 : Fin 6) ≠ 1 from by decide, show (0 : Fin 6) ≠ 5 from by decide]
    have h2 : pushSlot.run 2 ⟨0, List.replicate ((v + 1) - j) w ++ s :: L, x,
        List.replicate j w ++ R⟩
        = ⟨3, x :: (List.replicate m' w ++ s :: L), x, List.replicate j w ++ R⟩ := by
      rw [show (2 : ℕ) = 1 + 1 by omega, TM.run_add, h1]
      simp [TM.run, TM.step, TM.halted, pushSlot, TM.move,
        show (2 : Fin 6) ≠ 1 from by decide, show (2 : Fin 6) ≠ 5 from by decide]
    rw [h2]
    exact ⟨by simp, by simp⟩
  · have hj' : j < v + 1 := by omega
    have hw : 1 ≤ (v + 1) - j := by omega
    obtain ⟨m', hm'⟩ : ∃ m', (v + 1) - j = m' + 1 := ⟨(v + 1) - j - 1, by omega⟩
    have h1 : pushSlot.run 1 ⟨0, List.replicate ((v + 1) - j) w ++ s :: L, x,
        List.replicate j w ++ R⟩
        = ⟨2, List.replicate m' w ++ s :: L, w, x :: List.replicate j w ++ R⟩ := by
      rw [hm', List.replicate_succ, List.cons_append]
      simp [TM.run, TM.step, TM.halted, pushSlot, TM.move,
        show (0 : Fin 6) ≠ 1 from by decide, show (0 : Fin 6) ≠ 5 from by decide]
    have h3 : pushSlot.run 3 ⟨0, List.replicate ((v + 1) - j) w ++ s :: L, x,
        List.replicate j w ++ R⟩
        = ⟨4, x :: (List.replicate m' w ++ s :: L), w, List.replicate j w ++ R⟩ := by
      rw [show (3 : ℕ) = 1 + 1 + 1 by omega, TM.run_add, TM.run_add, h1]
      simp [TM.run, TM.step, TM.halted, pushSlot, TM.move,
        show (2 : Fin 6) ≠ 1 from by decide, show (2 : Fin 6) ≠ 5 from by decide,
        show (3 : Fin 6) ≠ 1 from by decide, show (3 : Fin 6) ≠ 5 from by decide]
    rw [h3]
    exact ⟨by simp, by simp⟩

/-! ## 4. `dirStep`：按方向移头标记（`dirStepR` / `dirStepL`） -/

/-- **`dir = 1`（右）**：`StepMove.moveRight` 的形状（正序写法）。 -/
theorem dirStepR_run (npad u : ℕ) (L R : List ΓL) :
    StepMove.moveRight.run (npad + u + 3)
      ⟨0, L, x, List.replicate npad w ++ List.replicate (u + 1) o ++ z :: R⟩
      = ⟨2, List.replicate (u + 1) o ++ List.replicate npad w ++ z :: L, x, R⟩ := by
  rw [StepMove.moveRight_run, List.reverse_append, List.reverse_replicate,
    List.reverse_replicate, List.append_assoc]

/-- `dirStepR` 的前缀安全（直接引 `PhaseSafe`）。 -/
theorem dirStepR_run_state (npad u : ℕ) (L R : List ΓL) (i : ℕ) (hi : i ≤ npad + u + 2) :
    (StepMove.moveRight.run i ⟨0, L, x, List.replicate npad w ++ List.replicate (u + 1) o
        ++ z :: R⟩).state ≠ StepMove.moveRight.accept ∧
    (StepMove.moveRight.run i ⟨0, L, x, List.replicate npad w ++ List.replicate (u + 1) o
        ++ z :: R⟩).state ≠ StepMove.moveRight.reject :=
  PhaseSafe.moveRight_run_state npad u L R i hi

/-- **`dir = 0`（左）**：`moveLeft ▸ eraseSlot ▸ pushSlot`。 -/
def dirStepL : TM (Fin 4 ⊕ (Fin 5 ⊕ Fin 6)) ΓL :=
  StepMove.moveLeft.seq (eraseSlot.seq pushSlot)

/-- `dirStepL` 的步数：三段之和 + 两次交接各 1 步。 -/
def dirStepLsteps (npad u v : ℕ) : ℕ :=
  (u + npad + 3) + 1 + (2 * v + 5 + 1 + (4 * (v + 1) + 2))

/-- **第 6 步 · 左分支主定理**：往左挪一格，把新头格的 `o^(v+1)` 擦成 `w`，
再把 `x` 推到格左端。入口 / 出口形状逐字见模块文档。 -/
theorem dirStepL_run (npad u v : ℕ) (L0 R : List ΓL) :
    dirStepL.run (dirStepLsteps npad u v)
      ⟨Sum.inl (0 : Fin 4), List.replicate (u + 1) o ++ (List.replicate npad w ++ z ::
          (List.replicate (v + 1) o ++ s :: L0)), x, R⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 6)), s :: L0, x,
          List.replicate (v + 1) w ++ (List.replicate npad w ++ List.replicate (u + 1) o
            ++ z :: R)⟩ := by
  have h1 : StepMove.moveLeft.run (u + npad + 3)
      ⟨0, List.replicate (u + 1) o ++ (List.replicate npad w ++ z ::
        (List.replicate (v + 1) o ++ s :: L0)), x, R⟩
      = ⟨2, List.replicate (v + 1) o ++ s :: L0, x,
          List.replicate npad w ++ List.replicate (u + 1) o ++ z :: R⟩ := by
    rw [StepMove.moveLeft_run, List.reverse_append,
      List.reverse_replicate, List.reverse_replicate]
    simp only [List.append_assoc]
    rw [StepErase.rep_shift u o (z :: R)]
  have h2 := eraseSlot_run v L0 (List.replicate npad w ++ List.replicate (u + 1) o ++ z :: R)
  have h3 := pushSlot_run v L0 (List.replicate npad w ++ List.replicate (u + 1) o ++ z :: R)
  have h23 := (seq_round eraseSlot pushSlot rfl _ (2 * v + 5) _ h2
    (fun i hi => eraseSlot_run_state v L0 _ i (by omega))
    rfl (4 * (v + 1) + 2) _ h3
    (fun i hi => pushSlot_run_state v L0 _ i (by omega))).1
  have hAll := (seq_round StepMove.moveLeft (eraseSlot.seq pushSlot) rfl _ (u + npad + 3) _ h1
    (fun i hi => StepBSafe.moveLeft_run_state npad u
      (List.replicate (v + 1) o ++ s :: L0) R i (by omega))
    rfl (2 * v + 5 + 1 + (4 * (v + 1) + 2)) _ h23
    (fun i hi => (seq_round eraseSlot pushSlot rfl _ (2 * v + 5) _ h2
      (fun i hi => eraseSlot_run_state v L0 _ i (by omega))
      rfl (4 * (v + 1) + 2) _ h3
      (fun i hi => pushSlot_run_state v L0 _ i (by omega))).2 i hi)).1
  simpa [dirStepL, dirStepLsteps, List.append_assoc] using hAll

end StepB
end PvsNP

#print axioms PvsNP.StepB.pushSlot_run
#print axioms PvsNP.StepB.pushSlot_run_state
#print axioms PvsNP.StepB.dirStepR_run
#print axioms PvsNP.StepB.dirStepL_run
