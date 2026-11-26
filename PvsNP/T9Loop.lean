import PvsNP.StepOneStep

/-!
# T9 · 总装第一批：源段改写的长度账、循环不变量、`k` 趟步数账

`PvsNP/StepOneStep.lean` 的 `oneStep` 出口右文逐字是

```
... | s | o^(k+1) | z | R6
```

（旧源段 `s :: encU k`，`encU k = o^(k+1) ++ [z]`）。本文件补齐 T9 总装的三件：

1. **源段改写的长度账**（`NOTES_STEP7.md` §7 口径 2）：`srcSeg k := s :: encU k`。
   * `srcSeg_rewrite_len`：后缀原样时，改写前后带长差**正好**是 `k' - k`；
   * `srcSeg_len_iff`：后缀原样时，**长度不变 ⟺ 符号不变**（`k' = k`）⇒ 真正「原地等长改写」
     必须让后缀吸收差额（`srcSeg_len_absorb`），也就是要一个 `w` 缓冲；
   * `srcGrow`：`k < c` 时吃掉 `z` 之后的 `w` 缓冲，把源段从 `k` 加长到 `c`，**带长不变**；
   * `srcShrink`：`c < k` 时把多出来的 `o` 涂成 `w`，把源段从 `k` 缩短到 `c`，**带长不变**。
   两台都只在源槽里改写，后缀 `R` 原样。
   **缺什么（没证，写清楚）**：`k' > k` 而缓冲不够时，`encU` 要变长，只能把 `z` 之后
   那一段整体右移（TM 不能插入格）⇒ 需要「搬段机」，代价 `O(后缀长度)`。本文件不给它：
   `srcGrow` 的前提逐字要求「`z` 后面正好躺着 `w^(c-k)`」。

2. **循环不变量**（`NOTES_STEP7.md` §7 口径 3）：镜像格每趟不被 `oneStep` 更新 ⇒ 不变量是
   「状态槽 = 当前状态 `q`、镜像格 = **下一状态** `m`（查表阶段填）、源槽 = `s :: encU k` + `w` 缓冲」。
   这里把它写成 `LoopInv`（Lean 命题，不是散文），并证 **`oneStep` 不让镜像格变**
   （`oneStep_mirror_stable`）与 **状态槽被换成 `m`**（`oneStep_state_takes_mirror`）。

3. **`k` 趟步数账**（照 `EnumLoop.loop_rounds` 的手法）：`rounds_run` 是机器无关的
   「`k` 趟串联」定理（总步数 = 各趟之和、中间不停机），`oneStep_rounds` 把它落到 `oneStep` 上
   （各趟入口格局与前提逐趟给）。

判据：零 sorry、零新 axiom（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepB (Qone oneStep oneStepIn oneStepOut oneStepSteps oneStep_run
  oneStep_run_state)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000

/-- 带长（左文 + 头 + 右文）。 -/
def tapeLen {Q : Type} (c : Cfg Q ΓL) : ℕ := c.left.length + 1 + c.right.length

/-! ## 1. 源段的长度账 -/

/-- 源段（物理序）：`s` 后面跟一元段 `o^(k+1) z`。 -/
def srcSeg (k : ℕ) : List ΓL := s :: encU k

theorem srcSeg_length (k : ℕ) : (srcSeg k).length = k + 3 := by
  simp [srcSeg, encU, List.length_append, List.length_replicate]

/-- **长度账（后缀原样）**：把源段从 `k` 改写成 `k'`，带长差正好是 `k' - k`。 -/
theorem srcSeg_rewrite_len (k k' : ℕ) (R : List ΓL) :
    (srcSeg k' ++ R).length + k = (srcSeg k ++ R).length + k' := by
  simp only [List.length_append, srcSeg_length]
  omega

/-- **长度不变 ⟺ 符号不变**：后缀原样时，等长改写只有 `k' = k`。 -/
theorem srcSeg_len_iff (k k' : ℕ) (R : List ΓL) :
    (srcSeg k' ++ R).length = (srcSeg k ++ R).length ↔ k' = k := by
  simp only [List.length_append, srcSeg_length]
  constructor <;> intro h <;> omega

/-- **长度账（后缀跟着改）**：若后缀吸收差额，带长可以不变。
这是「`w` 缓冲」那一套的算术依据。 -/
theorem srcSeg_len_absorb (k k' : ℕ) (R R' : List ΓL) :
    (srcSeg k' ++ R').length = (srcSeg k ++ R).length ↔ R'.length + k' = R.length + k := by
  simp only [List.length_append, srcSeg_length]
  constructor <;> intro h <;> omega

/-! ## 2. 源段改写机

两台机都只靠「数格子」，不讲算术；都不改后缀 `R`，带长不变。

* `srcGrow k c`（`k < c`）：入口 `z` 后面躺着 `w^(c-k)` 缓冲，把它们与 `z` 一起改写成 `o`，
  再在缓冲末尾重新落 `z`。出口物理序 = `s :: encU c ++ R`（缓冲被吃光）。
* `srcShrink c`（`c < k`）：`o^(k+1)` 里多出来的 `o` 涂成 `w`。出口物理序 =
  `s :: encU c ++ w^(k-c) :: R`。
-/

/-! ### 2.1 加长机 `srcGrow` -/

/-- 加长机状态：`inl j` = 还要原样放行 `j` 格；`inr (inl j)` = 还要写 `j` 个 `o`；
`inr (inr 0)` 接受、`inr (inr 1)` 拒绝。 -/
abbrev QGr : Type := ℕ ⊕ (ℕ ⊕ Fin 2)

instance : DecidableEq QGr := by unfold QGr; infer_instance

/-- 源段加长机：`s :: o^(k+1) z w^(c-k) R` → `s :: o^(c+1) z R`（`k < c`）。 -/
def srcGrow (k c : ℕ) : TM QGr ΓL where
  start := Sum.inl k
  accept := Sum.inr (Sum.inr 0)
  reject := Sum.inr (Sum.inr 1)
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    match q with
    | Sum.inl j =>
      if j = 0 then (Sum.inr (Sum.inl (c - k)), o, Dir.right)
      else (Sum.inl (j - 1), g, Dir.right)
    | Sum.inr (Sum.inl j) =>
      if j = 0 then (Sum.inr (Sum.inr 0), z, Dir.right)
      else (Sum.inr (Sum.inl (j - 1)), o, Dir.right)
    | Sum.inr (Sum.inr j) => (Sum.inr (Sum.inr j), g, Dir.stay)

theorem srcGrow_accept (k c : ℕ) : (srcGrow k c).accept = Sum.inr (Sum.inr (0 : Fin 2)) := rfl

theorem srcGrow_reject (k c : ℕ) : (srcGrow k c).reject = Sum.inr (Sum.inr (1 : Fin 2)) := rfl

/-- 保相段一步：原样写回、右移。 -/
theorem srcGrow_step_keep {k c j : ℕ} (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (srcGrow k c).step ⟨Sum.inl (j + 1), L, a, b :: R⟩ = ⟨Sum.inl j, a :: L, b, R⟩ := by
  have h1 : ¬ ((Sum.inl (j + 1) : QGr) = Sum.inr (Sum.inr (0 : Fin 2))) := by simp
  have h2 : ¬ ((Sum.inl (j + 1) : QGr) = Sum.inr (Sum.inr (1 : Fin 2))) := by simp
  have h3 : j + 1 ≠ 0 := by omega
  have h4 : j + 1 - 1 = j := by omega
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, srcGrow, h3, h4, TM.move]

/-- 保相段：走过 `j` 格（`o^j` 原样放行）——右文 `X` 任意。 -/
theorem srcGrow_walk (k c : ℕ) :
    ∀ (j : ℕ) (L : List ΓL) (X : List ΓL),
      (srcGrow k c).run j ⟨Sum.inl j, L, o, List.replicate j o ++ X⟩
        = ⟨Sum.inl 0, List.replicate j o ++ L, o, X⟩
  | 0, L, X => by
    show (⟨(Sum.inl 0 : QGr), L, o, X⟩ : Cfg QGr ΓL) = ⟨Sum.inl 0, [] ++ L, o, X⟩
    simp
  | j + 1, L, X => by
    show (srcGrow k c).run j ((srcGrow k c).step ⟨Sum.inl (j + 1), L, o,
        List.replicate (j + 1) o ++ X⟩)
      = ⟨Sum.inl 0, List.replicate (j + 1) o ++ L, o, X⟩
    rw [List.replicate_succ, List.cons_append, srcGrow_step_keep, srcGrow_walk k c j (o :: L) X]
    rw [replicate_append_cons, List.cons_append]

/-- 起吃相那一步：把最后一个 `o` 原样写回、右移，进吃相（还剩 `c-k` 个 `o` 要写）。 -/
theorem srcGrow_step_first {k c : ℕ} (L : List ΓL) (b : ΓL) (R : List ΓL) :
    (srcGrow k c).step ⟨Sum.inl 0, L, o, b :: R⟩
      = ⟨Sum.inr (Sum.inl (c - k)), o :: L, b, R⟩ := by
  have h1 : ¬ ((Sum.inl (0 : ℕ) : QGr) = Sum.inr (Sum.inr (0 : Fin 2))) := by simp
  have h2 : ¬ ((Sum.inl (0 : ℕ) : QGr) = Sum.inr (Sum.inr (1 : Fin 2))) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, srcGrow, ite_true, TM.move]

/-- 吃相一步（还有剩余）：写 `o`、右移。 -/
theorem srcGrow_step_eat {k c j : ℕ} (L : List ΓL) (a b : ΓL) (R : List ΓL) (hj : j ≠ 0) :
    (srcGrow k c).step ⟨Sum.inr (Sum.inl j), L, a, b :: R⟩
      = ⟨Sum.inr (Sum.inl (j - 1)), o :: L, b, R⟩ := by
  have h1 : ¬ ((Sum.inr (Sum.inl j) : QGr) = Sum.inr (Sum.inr (0 : Fin 2))) := by simp
  have h2 : ¬ ((Sum.inr (Sum.inl j) : QGr) = Sum.inr (Sum.inr (1 : Fin 2))) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, srcGrow, hj, TM.move]

/-- 吃相收尾：写 `z`、右移、进接受态。 -/
theorem srcGrow_step_fin {k c : ℕ} (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (srcGrow k c).step ⟨Sum.inr (Sum.inl 0), L, a, b :: R⟩
      = ⟨Sum.inr (Sum.inr 0), z :: L, b, R⟩ := by
  have h1 : ¬ ((Sum.inr (Sum.inl 0) : QGr) = Sum.inr (Sum.inr (0 : Fin 2))) := by simp
  have h2 : ¬ ((Sum.inr (Sum.inl 0) : QGr) = Sum.inr (Sum.inr (1 : Fin 2))) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, srcGrow, ite_true, TM.move]

/-- 吃相：写 `j` 个 `o`，再写 `z`（共 `j+1` 步），头落在 `b` 上。 -/
theorem srcGrow_eat (k c : ℕ) :
    ∀ (j : ℕ) (L : List ΓL) (g : ΓL) (b : ΓL) (R : List ΓL),
      (srcGrow k c).run (j + 1) ⟨Sum.inr (Sum.inl j), L, g, List.replicate j w ++ b :: R⟩
        = ⟨Sum.inr (Sum.inr 0), z :: (List.replicate j o ++ L), b, R⟩
  | 0, L, g, b, R => by
    show (srcGrow k c).run 1 ⟨Sum.inr (Sum.inl 0), L, g, b :: R⟩ = _
    rw [show (srcGrow k c).run 1 ⟨Sum.inr (Sum.inl 0), L, g, b :: R⟩
        = (srcGrow k c).step ⟨Sum.inr (Sum.inl 0), L, g, b :: R⟩ from rfl, srcGrow_step_fin]
    simp
  | j + 1, L, g, b, R => by
    show (srcGrow k c).run (j + 2) ⟨Sum.inr (Sum.inl (j + 1)), L, g,
        List.replicate (j + 1) w ++ b :: R⟩ = _
    rw [show j + 2 = 1 + (j + 1) by omega, TM.run_add]
    rw [show (srcGrow k c).run 1 ⟨Sum.inr (Sum.inl (j + 1)), L, g,
        List.replicate (j + 1) w ++ b :: R⟩
        = (srcGrow k c).step ⟨Sum.inr (Sum.inl (j + 1)), L, g,
            List.replicate (j + 1) w ++ b :: R⟩ from rfl]
    rw [List.replicate_succ, List.cons_append,
      srcGrow_step_eat L g w _ (by omega), show j + 1 - 1 = j by omega,
      srcGrow_eat k c j (o :: L) w b R]
    rw [PvsNP.replicate_append_cons, List.replicate_succ, List.cons_append]

/-- **加长机主定理**：`s :: o^(k+1) z w^(c-k) a::R` → `s :: o^(c+1) z a::R`，`c + 2` 步。 -/
theorem srcGrow_run (k c : ℕ) (hkc : k < c) (a : ΓL) (R : List ΓL) :
    (srcGrow k c).run (c + 2)
        ⟨Sum.inl k, [s], o, List.replicate k o ++ z :: (List.replicate (c - k) w ++ a :: R)⟩
      = ⟨Sum.inr (Sum.inr 0), z :: (List.replicate (c + 1) o ++ [s]), a, R⟩ := by
  have hw := srcGrow_walk k c k [s] (z :: (List.replicate (c - k) w ++ a :: R))
  have hh : (srcGrow k c).run 1 ⟨Sum.inl 0, List.replicate k o ++ [s], o,
      z :: (List.replicate (c - k) w ++ a :: R)⟩
      = (srcGrow k c).step ⟨Sum.inl 0, List.replicate k o ++ [s], o,
          z :: (List.replicate (c - k) w ++ a :: R)⟩ := rfl
  have hf := srcGrow_step_first (k := k) (c := c) (List.replicate k o ++ [s]) z
    (List.replicate (c - k) w ++ a :: R)
  have he := srcGrow_eat k c (c - k) (o :: (List.replicate k o ++ [s])) z a R
  have h1 : (srcGrow k c).run (1 + (c - k + 1)) ⟨Sum.inl 0, List.replicate k o ++ [s], o,
      z :: (List.replicate (c - k) w ++ a :: R)⟩
      = ⟨Sum.inr (Sum.inr 0),
          z :: (List.replicate (c - k) o ++ (o :: (List.replicate k o ++ [s]))), a, R⟩ := by
    rw [TM.run_add, hh, hf, he]
  have hsteps : c + 2 = k + (1 + (c - k + 1)) := by omega
  rw [hsteps, TM.run_add, hw, h1]
  rw [show c + 1 = (c - k) + (k + 1) by omega, List.replicate_add, List.replicate_succ,
    List.append_assoc, List.cons_append]

/-- 加长机的**带长不变**（不看状态）。 -/
theorem srcGrow_tape_len (k c : ℕ) (hkc : k < c) (a : ΓL) (R : List ΓL) :
    tapeLen (⟨Sum.inr (Sum.inr 0), z :: (List.replicate (c + 1) o ++ [s]), a, R⟩ : Cfg QGr ΓL)
      = tapeLen (⟨Sum.inl k, [s], o,
        List.replicate k o ++ z :: (List.replicate (c - k) w ++ a :: R)⟩ : Cfg QGr ΓL) := by
  simp [tapeLen, List.length_append, List.length_replicate]
  omega

/-! ### 2.2 缩短机 `srcShrink` -/

/-- 缩短机状态：`inl j` = 还要原样放行 `j` 格；`inr (inl j)` = 还要把 `j` 个 `o` 涂成 `w`；
`inr (inr 0)` 接受、`inr (inr 1)` 拒绝。 -/
abbrev QSR : Type := ℕ ⊕ (ℕ ⊕ Fin 2)

instance : DecidableEq QSR := by unfold QSR; infer_instance

/-- 源段缩短机：`s :: o^(k+1) z R` → `s :: o^(c+1) z w^(k-c) R`（`c < k`）。 -/
def srcShrink (c k : ℕ) : TM QSR ΓL where
  start := Sum.inl (c + 1)
  accept := Sum.inr (Sum.inr 0)
  reject := Sum.inr (Sum.inr 1)
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    match q with
    | Sum.inl j =>
      if j = 0 then (Sum.inr (Sum.inl (k - c - 1)), z, Dir.right)
      else (Sum.inl (j - 1), g, Dir.right)
    | Sum.inr (Sum.inl j) =>
      if j = 0 then (Sum.inr (Sum.inr 0), w, Dir.right)
      else (Sum.inr (Sum.inl (j - 1)), w, Dir.right)
    | Sum.inr (Sum.inr j) => (Sum.inr (Sum.inr j), g, Dir.stay)

theorem srcShrink_accept (c k : ℕ) : (srcShrink c k).accept = Sum.inr (Sum.inr (0 : Fin 2)) := rfl

theorem srcShrink_reject (c k : ℕ) : (srcShrink c k).reject = Sum.inr (Sum.inr (1 : Fin 2)) := rfl

/-- 保相段一步。 -/
theorem srcShrink_step_keep {c k j : ℕ} (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (srcShrink c k).step ⟨Sum.inl (j + 1), L, a, b :: R⟩ = ⟨Sum.inl j, a :: L, b, R⟩ := by
  have h1 : ¬ ((Sum.inl (j + 1) : QSR) = Sum.inr (Sum.inr (0 : Fin 2))) := by simp
  have h2 : ¬ ((Sum.inl (j + 1) : QSR) = Sum.inr (Sum.inr (1 : Fin 2))) := by simp
  have h3 : j + 1 ≠ 0 := by omega
  have h4 : j + 1 - 1 = j := by omega
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, srcShrink, h3, h4, TM.move]

/-- 保相段：走过 `j` 格。 -/
theorem srcShrink_walk (c k : ℕ) :
    ∀ (j : ℕ) (L : List ΓL) (X : List ΓL),
      (srcShrink c k).run j ⟨Sum.inl j, L, o, List.replicate j o ++ X⟩
        = ⟨Sum.inl 0, List.replicate j o ++ L, o, X⟩
  | 0, L, X => by
    show (⟨(Sum.inl 0 : QSR), L, o, X⟩ : Cfg QSR ΓL) = ⟨Sum.inl 0, [] ++ L, o, X⟩
    simp
  | j + 1, L, X => by
    show (srcShrink c k).run j ((srcShrink c k).step ⟨Sum.inl (j + 1), L, o,
        List.replicate (j + 1) o ++ X⟩)
      = ⟨Sum.inl 0, List.replicate (j + 1) o ++ L, o, X⟩
    rw [List.replicate_succ, List.cons_append, srcShrink_step_keep,
      srcShrink_walk c k j (o :: L) X]
    rw [replicate_append_cons, List.cons_append]

/-- 落 `z` 那一步：写 `z`、右移，进涂相（还剩 `k-c-1` 个 `o`）。 -/
theorem srcShrink_step_z {c k : ℕ} (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (srcShrink c k).step ⟨Sum.inl 0, L, a, b :: R⟩
      = ⟨Sum.inr (Sum.inl (k - c - 1)), z :: L, b, R⟩ := by
  have h1 : ¬ ((Sum.inl (0 : ℕ) : QSR) = Sum.inr (Sum.inr (0 : Fin 2))) := by simp
  have h2 : ¬ ((Sum.inl (0 : ℕ) : QSR) = Sum.inr (Sum.inr (1 : Fin 2))) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, srcShrink, ite_true, TM.move]

/-- 落 `z` 那一步（右文任意）。 -/
theorem srcShrink_step_z_g {c k : ℕ} (L : List ΓL) (a : ΓL) (R : List ΓL) :
    (srcShrink c k).step ⟨Sum.inl 0, L, a, R⟩
      = ⟨Sum.inr (Sum.inl (k - c - 1)), z :: L, R.headD z, R.tailD []⟩ := by
  have h1 : ¬ ((Sum.inl (0 : ℕ) : QSR) = Sum.inr (Sum.inr (0 : Fin 2))) := by simp
  have h2 : ¬ ((Sum.inl (0 : ℕ) : QSR) = Sum.inr (Sum.inr (1 : Fin 2))) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, srcShrink, ite_true, TM.move]
  cases R <;> simp

/-- 涂相一步（还有剩余）：涂 `w`、右移。 -/
theorem srcShrink_step_mark {c k j : ℕ} (L : List ΓL) (a b : ΓL) (R : List ΓL) (hj : j ≠ 0) :
    (srcShrink c k).step ⟨Sum.inr (Sum.inl j), L, a, b :: R⟩
      = ⟨Sum.inr (Sum.inl (j - 1)), w :: L, b, R⟩ := by
  have h1 : ¬ ((Sum.inr (Sum.inl j) : QSR) = Sum.inr (Sum.inr (0 : Fin 2))) := by simp
  have h2 : ¬ ((Sum.inr (Sum.inl j) : QSR) = Sum.inr (Sum.inr (1 : Fin 2))) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, srcShrink, hj, TM.move]

/-- 涂相收尾：涂 `w`（旧 `z`）、右移、进接受态。 -/
theorem srcShrink_step_fin {c k : ℕ} (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (srcShrink c k).step ⟨Sum.inr (Sum.inl 0), L, a, b :: R⟩
      = ⟨Sum.inr (Sum.inr 0), w :: L, b, R⟩ := by
  have h1 : ¬ ((Sum.inr (Sum.inl 0) : QSR) = Sum.inr (Sum.inr (0 : Fin 2))) := by simp
  have h2 : ¬ ((Sum.inr (Sum.inl 0) : QSR) = Sum.inr (Sum.inr (1 : Fin 2))) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, srcShrink, ite_true, TM.move]

/-- 一个 `w` 打头的段并到 `replicate` 里（纯清单簿记）。 -/
theorem rep_w_cons (n : ℕ) (L : List ΓL) :
    w :: (List.replicate n w ++ L) = List.replicate (n + 1) w ++ L := by
  rw [List.replicate_succ, List.cons_append]

/-- 两个 `w` 打头的一元段并到 `replicate` 里（纯清单簿记）。 -/
theorem rep_w_two (n : ℕ) (L : List ΓL) :
    w :: w :: (List.replicate n w ++ L) = List.replicate (n + 2) w ++ L := by
  rw [show n + 2 = (n + 1) + 1 by omega, List.replicate_succ, List.replicate_succ,
    List.cons_append, List.cons_append]

/-- 三个 `w` 打头的一元段并到 `replicate` 里（纯清单簿记）。 -/
theorem rep_w_three (n : ℕ) (L : List ΓL) :
    w :: w :: w :: (List.replicate n w ++ L) = List.replicate (n + 3) w ++ L := by
  rw [show n + 3 = (n + 2) + 1 by omega, List.replicate_succ,
    show n + 2 = (n + 1) + 1 by omega, List.replicate_succ, List.replicate_succ,
    List.cons_append, List.cons_append, List.cons_append]

/-- 涂相：涂 `j+1` 个 `o`，再涂旧 `z`（共 `j+2` 步），头落在 `b` 上。 -/
theorem srcShrink_mark (c k : ℕ) :
    ∀ (j : ℕ) (L : List ΓL) (b : ΓL) (R : List ΓL),
      (srcShrink c k).run (j + 2) ⟨Sum.inr (Sum.inl (j + 1)), L, o,
          List.replicate j o ++ z :: b :: R⟩
        = ⟨Sum.inr (Sum.inr 0), List.replicate (j + 2) w ++ L, b, R⟩
  | 0, L, b, R => by
    show (srcShrink c k).run 2 ⟨Sum.inr (Sum.inl 1), L, o, z :: b :: R⟩ = _
    rw [show (srcShrink c k).run 2 ⟨Sum.inr (Sum.inl 1), L, o, z :: b :: R⟩
        = (srcShrink c k).run 1 ((srcShrink c k).step ⟨Sum.inr (Sum.inl 1), L, o,
            z :: b :: R⟩) from rfl]
    rw [srcShrink_step_mark L o z _ (by omega)]
    rw [show (srcShrink c k).run 1 ⟨Sum.inr (Sum.inl 0), w :: L, z, b :: R⟩
        = (srcShrink c k).step ⟨Sum.inr (Sum.inl 0), w :: L, z, b :: R⟩ from rfl]
    rw [srcShrink_step_fin]
    simp
  | j + 1, L, b, R => by
    show (srcShrink c k).run (j + 3) ⟨Sum.inr (Sum.inl (j + 2)), L, o,
        List.replicate (j + 1) o ++ z :: b :: R⟩ = _
    rw [show j + 3 = 1 + (j + 2) by omega, TM.run_add]
    rw [show (srcShrink c k).run 1 ⟨Sum.inr (Sum.inl (j + 2)), L, o,
        List.replicate (j + 1) o ++ z :: b :: R⟩
        = (srcShrink c k).step ⟨Sum.inr (Sum.inl (j + 2)), L, o,
            List.replicate (j + 1) o ++ z :: b :: R⟩ from rfl]
    rw [List.replicate_succ, List.cons_append,
      srcShrink_step_mark L o o _ (by omega),
      show j + 2 - 1 = j + 1 by omega,
      srcShrink_mark c k j (w :: L) b R]
    rw [replicate_append_cons, show 1 + (j + 2) = (j + 2) + 1 by omega, rep_w_cons]

/-- **缩短机主定理**：`s :: o^(k+1) z a::R` → `s :: o^(c+1) z w^(k-c) a::R`，`k + 2` 步。 -/
theorem srcShrink_run (c k : ℕ) (hck : c < k) (a : ΓL) (R : List ΓL) :
    (srcShrink c k).run (k + 2)
        ⟨Sum.inl (c + 1), [s], o, List.replicate k o ++ z :: a :: R⟩
      = ⟨Sum.inr (Sum.inr 0),
          List.replicate (k - c) w ++ (z :: (List.replicate (c + 1) o ++ [s])), a, R⟩ := by
  have hw := srcShrink_walk c k (c + 1) [s] (List.replicate (k - (c + 1)) o ++ z :: a :: R)
  have hsteps : k + 2 = (c + 1) + 1 + (k - c) := by omega
  have hright : List.replicate k o ++ z :: a :: R
      = List.replicate (c + 1) o ++ (List.replicate (k - (c + 1)) o ++ z :: a :: R) := by
    conv_lhs => rw [show k = (c + 1) + (k - (c + 1)) by omega, List.replicate_add]
    rw [List.append_assoc]
  rw [hsteps, TM.run_add, TM.run_add, hright, hw]
  rcases Nat.eq_zero_or_pos (k - (c + 1)) with hm | hm
  · -- `k = c + 1`：落 `z` 后头直接压在旧 `z` 上
    have hz' : (srcShrink c k).run 1 ⟨Sum.inl 0, List.replicate (c + 1) o ++ [s], o,
        List.replicate (k - (c + 1)) o ++ z :: a :: R⟩
        = ⟨Sum.inr (Sum.inl (k - c - 1)), z :: (List.replicate (c + 1) o ++ [s]), z, a :: R⟩ := by
      rw [hm, List.replicate_zero, List.nil_append]
      rw [show (srcShrink c k).run 1 ⟨Sum.inl 0, List.replicate (c + 1) o ++ [s], o,
          z :: a :: R⟩ = (srcShrink c k).step ⟨Sum.inl 0, List.replicate (c + 1) o ++ [s],
            o, z :: a :: R⟩ from rfl]
      rw [srcShrink_step_z]
    rw [show k - c = 1 by omega, hz']
    rw [show (srcShrink c k).run 1 ⟨Sum.inr (Sum.inl (k - c - 1)),
        z :: (List.replicate (c + 1) o ++ [s]), z, a :: R⟩
        = (srcShrink c k).step ⟨Sum.inr (Sum.inl (k - c - 1)),
            z :: (List.replicate (c + 1) o ++ [s]), z, a :: R⟩ from rfl]
    rw [show k - c - 1 = 0 by omega, srcShrink_step_fin, List.replicate_one,
      List.singleton_append]
  · -- 涂相：`k-(c+1)` 个 `o` 再旧 `z`
    obtain ⟨m, hm'⟩ : ∃ m, k - (c + 1) = m + 1 := ⟨k - (c + 1) - 1, by omega⟩
    have hz' : (srcShrink c k).run 1 ⟨Sum.inl 0, List.replicate (c + 1) o ++ [s], o,
        List.replicate (m + 1) o ++ z :: a :: R⟩
        = ⟨Sum.inr (Sum.inl (k - c - 1)), z :: (List.replicate (c + 1) o ++ [s]), o,
            List.replicate m o ++ z :: a :: R⟩ := by
      rw [show (srcShrink c k).run 1 ⟨Sum.inl 0, List.replicate (c + 1) o ++ [s], o,
          List.replicate (m + 1) o ++ z :: a :: R⟩
          = (srcShrink c k).step ⟨Sum.inl 0, List.replicate (c + 1) o ++ [s], o,
              List.replicate (m + 1) o ++ z :: a :: R⟩ from rfl]
      rw [show List.replicate (m + 1) o = o :: List.replicate m o from rfl, List.cons_append]
      rw [srcShrink_step_z]
    rw [show k - c = m + 2 by omega, hm', hz', show k - c - 1 = m + 1 by omega]
    rw [srcShrink_mark c k m (z :: (List.replicate (c + 1) o ++ [s])) a R]

/-- 缩短机的**带长不变**（不看状态）。 -/
theorem srcShrink_tape_len (c k : ℕ) (hck : c < k) (a : ΓL) (R : List ΓL) :
    tapeLen (⟨Sum.inr (Sum.inr 0),
        List.replicate (k - c) w ++ (z :: (List.replicate (c + 1) o ++ [s])), a, R⟩ : Cfg QSR ΓL)
      = tapeLen (⟨Sum.inl (c + 1), [s], o, List.replicate k o ++ z :: a :: R⟩ : Cfg QSR ΓL) := by
  simp [tapeLen, List.length_append, List.length_replicate]
  omega

/-! ## 3. 循环不变量（口径 3）

镜像格每趟**不被** `oneStep` 更新（`oneStepIn` / `oneStepOut` 的格子串第 0 个都是 `m`），
所以不变量不能是「镜像格 = 当前状态」，只能是

> **状态槽 = 当前状态 `q`；镜像格 = 下一状态 `m`（由查表阶段填）；源槽 = `s :: encU k` + `w` 缓冲。**

下面把这条写成 `LoopInv`（`Prop`），再证 `oneStep` **不动镜像格**、并把状态槽换成镜像格里的 `m`。
全部用**原始列表**陈述（不引解码器），这样形状是逐字的、没有解码正确性的私货。
-/

/-- 入口的格子串：镜像格 `m`、`A` 的格、头格 `a`、被写格 `v`。 -/
def inCells (a v m : ℕ) (A : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (m, false) :: (A ++ (a, true) :: (v, false) :: [])

/-- 出口的格子串：镜像格 `m`（没变）、`A` 的格、头格变普通格 `a`、新格 `k` 带 `x` 标记。 -/
def outCells (a k m : ℕ) (A : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (m, false) :: (A ++ (a, false) :: (k, true) :: [])

/-- 状态格以 `o` 打头（所以头压在它第一个符号上时，`head :: right` 就是整格）。 -/
theorem encCellW_cons (W q : ℕ) : encCellW W q = o :: (encCellW W q).tail := by
  simp [encCellW, List.replicate_succ, List.cons_append]

/-- 去掉一格的第一个符号：`.tail` 穿过 `++`。 -/
theorem encCellW_tail_append (W q : ℕ) (Z : List ΓL) :
    (encCellW W q ++ Z).tail = (encCellW W q).tail ++ Z := by
  rw [encCellW_cons W q, List.cons_append]
  rfl

/-- 空格子串。 -/
theorem encCellsW_nil (W : ℕ) : encCellsW W [] = [] := rfl

/-- 格子串的**头一格**（= 镜像格）在入口与出口都是 `encCellW W m`。 -/
theorem inCells_mirror (W a v m : ℕ) (A : List (ℕ × Bool)) :
    encCellsW W (inCells a v m A) = encCellW W m ++ encCellsW W (A ++ (a, true) :: (v, false) :: []) := by
  rw [inCells, show (m, false) :: (A ++ (a, true) :: (v, false) :: [])
      = [] ++ (m, false) :: (A ++ (a, true) :: (v, false) :: []) from rfl,
    StepMove.encCellsW_cons_append]
  simp [encCellsW_nil]

theorem outCells_mirror (W a k m : ℕ) (A : List (ℕ × Bool)) :
    encCellsW W (outCells a k m A) = encCellW W m ++ encCellsW W (A ++ (a, false) :: (k, true) :: []) := by
  rw [outCells, show (m, false) :: (A ++ (a, false) :: (k, true) :: [])
      = [] ++ (m, false) :: (A ++ (a, false) :: (k, true) :: []) from rfl,
    StepMove.encCellsW_cons_append]
  simp [encCellsW_nil]

/-- 入口右文（逐字，定义展开）。 -/
theorem oneStepIn_right (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (oneStepIn W q m k a v A L R6).right
      = (encCfgW W q (inCells a v m A)).tail ++ (s :: encU k ++ R6) := by
  simp [oneStepIn, inCells, encU, List.append_assoc]

/-- 出口右文（逐字，定义展开）。 -/
theorem oneStepOut_right (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (oneStepOut W q m k a v A L R6).right
      = (encCfgW W m (outCells a k m A)).tail ++ (s :: encU k ++ R6) := by
  simp [oneStepOut, outCells, encU, List.append_assoc]

/-- 格子串的**头一格**（= 镜像格）。 -/
theorem encCellsW_mirror_head (W m : ℕ) (R0 : List (ℕ × Bool)) :
    encCellsW W ((m, false) :: R0) = encCellW W m ++ encCellsW W R0 := by
  rw [show (m, false) :: R0 = [] ++ (m, false) :: R0 from rfl, StepMove.encCellsW_cons_append]
  simp [encCellsW_nil]

/-- 把右文摊成「状态格 │ `s` │ 镜像格 `m` │ 其余」。 -/
theorem cfgW_right_shape (W q m : ℕ) (R0 : List (ℕ × Bool)) (X : List ΓL) :
    (encCfgW W q ((m, false) :: R0)).tail ++ X
      = (encCellW W q).tail ++ (s :: encCellW W m ++ (encCellsW W R0 ++ X)) := by
  rw [encCfgW, encCellsW_mirror_head]
  simp [encCellW_tail_append, List.append_assoc]

/-- **口径 3（镜像格不动）**：入口与出口的镜像格那一段 `s :: encCellW W m` **逐字相同**；
`oneStep` 只把**前**一格从 `encCellW W q` 换成 `encCellW W m`。 -/
theorem oneStep_mirror_stable (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    ∃ (B0 B1 : List ΓL),
      (oneStepIn W q m k a v A L R6).right = (encCellW W q).tail ++ (s :: encCellW W m ++ B0)
      ∧ (oneStepOut W q m k a v A L R6).right
          = (encCellW W m).tail ++ (s :: encCellW W m ++ B1) := by
  refine ⟨encCellsW W (A ++ (a, true) :: (v, false) :: []) ++ (s :: encU k ++ R6),
    encCellsW W (A ++ (a, false) :: (k, true) :: []) ++ (s :: encU k ++ R6), ?_, ?_⟩
  · rw [oneStepIn_right, inCells, cfgW_right_shape]
  · rw [oneStepOut_right, outCells, cfgW_right_shape]

/-- **状态槽吃镜像格**：出口第 0 格逐字 `encCellW W m`（= 入口镜像格那一格）⇒
下一步的「当前状态」正好是这一趟的「下一状态」，所以**查表阶段必须刷新镜像格**，
否则下一趟会在同一个状态上打转（这就是口径 3 的全部内容）。 -/
theorem oneStep_state_takes_mirror (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    ∃ (B1 : List ΓL),
      (oneStepOut W q m k a v A L R6).right = (encCellW W m).tail ++ (s :: encCellW W m ++ B1) := by
  obtain ⟨_, B1, _, h2⟩ := oneStep_mirror_stable W q m k a v A L R6
  exact ⟨B1, h2⟩

/-- **循环不变量**（`NOTES_STEP7.md` §7 口径 3 的 Lean 命题）：`c` 处于「第 i 趟入口」的规范形——
状态槽 = 当前状态 `q`、镜像格 = **下一状态** `m`（查表阶段填，`oneStep` 自己不改它）、
源槽 = `s :: encU k` 后面跟 `w` 缓冲 `P` 与残余 `R6`。 -/
def LoopInv (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L P R6 : List ΓL)
    (c : Cfg Qone ΓL) : Prop :=
  c = oneStepIn W q m k a v A L (P ++ R6)

/-- **一步之后「不变量半边」仍成立**：状态槽 = `m`（吃了镜像格）、镜像格 = `m`（没被更新）、
源槽 = `s :: encU k`（原样，缓冲 `P` 还在）。剩下的一半——把 `m'` 写进镜像格——是查表阶段的
义务（那台机还没有，见 `NOTES_STEP7.md` §7 口径 3，本文件不假装它已经存在）。 -/
theorem loopInv_step (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L P R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W)
    (c : Cfg Qone ΓL) (hinv : LoopInv W q m k a v A L P R6 c) :
    (oneStep.run (oneStepSteps W q m k a v A) c).right
      = (encCellW W m).tail
        ++ (s :: encCellW W m
          ++ (encCellsW W (A ++ (a, false) :: (k, true) :: [])
            ++ (s :: encU k ++ (P ++ R6)))) := by
  rw [hinv, oneStep_run W q m k a v A L (P ++ R6) hq haW hv hk hm hA]
  rw [oneStepOut_right, outCells, cfgW_right_shape]

/-! ## 4. `k` 趟步数账（照 `EnumLoop.loop_rounds` 的手法） -/

/-- `k` 趟的累计步数。 -/
def rsum (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rsum s k + s k

/-- **`k` 趟串联（机器无关）**：每趟 `s i` 步把 `c i` 送到 `c (i+1)`、且期间不停机
⇒ 总步数 = 各趟之和，且全程不停机。 -/
theorem rounds_run {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : ℕ → Cfg Q Γ) (s : ℕ → ℕ)
    (hstep : ∀ i, M.run (s i) (c i) = c (i + 1))
    (hsafe : ∀ i, ∀ j < s i, ¬ M.halted (M.run j (c i))) :
    ∀ k, M.run (rsum s k) (c 0) = c k ∧ ∀ j < rsum s k, ¬ M.halted (M.run j (c 0)) := by
  intro k
  induction k with
  | zero =>
    exact ⟨rfl, by intro j hj; rw [rsum] at hj; omega⟩
  | succ k ih =>
    obtain ⟨hrun, hsaf⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [rsum, TM.run_add, hrun, hstep]
    · intro j hj
      rw [rsum] at hj
      by_cases h : j < rsum s k
      · exact hsaf j h
      · obtain ⟨j', hj'⟩ : ∃ j', j = rsum s k + j' := ⟨j - rsum s k, by omega⟩
        rw [hj', TM.run_add, hrun]
        exact hsafe k j' (by omega)

/-- **`oneStep` 的 `k` 趟**：每趟入口给成 `oneStepIn`（参数随趟变），
只要「上一趟出口 = 下一趟入口」（`hlink`，这是查表阶段的义务）与每趟前提成立，
`k` 趟总步数 = `Σ oneStepSteps`，中间不停机。 -/
theorem oneStep_rounds (W : ℕ) (q m k a v : ℕ → ℕ) (A : ℕ → List (ℕ × Bool))
    (L R6 : ℕ → List ΓL)
    (hprem : ∀ i, (q i) + 2 ≤ W ∧ (m i) + 2 ≤ W - 1 ∧ (a i) + 2 = W ∧ (v i) + 2 ≤ W
      ∧ (k i) + 2 ≤ W - 1 ∧ ∀ p ∈ A i, p.2 = false ∧ p.1 + 2 ≤ W)
    (hlink : ∀ i, oneStepOut W (q i) (m i) (k i) (a i) (v i) (A i) (L i) (R6 i)
      = oneStepIn W (q (i + 1)) (m (i + 1)) (k (i + 1)) (a (i + 1)) (v (i + 1))
          (A (i + 1)) (L (i + 1)) (R6 (i + 1))) :
    ∀ n, oneStep.run (rsum (fun i => oneStepSteps W (q i) (m i) (k i) (a i) (v i) (A i)) n)
        (oneStepIn W (q 0) (m 0) (k 0) (a 0) (v 0) (A 0) (L 0) (R6 0))
        = oneStepIn W (q n) (m n) (k n) (a n) (v n) (A n) (L n) (R6 n)
      ∧ ∀ j < rsum (fun i => oneStepSteps W (q i) (m i) (k i) (a i) (v i) (A i)) n,
          ¬ oneStep.halted
            (oneStep.run j (oneStepIn W (q 0) (m 0) (k 0) (a 0) (v 0) (A 0) (L 0) (R6 0))) := by
  refine rounds_run oneStep (fun i => oneStepIn W (q i) (m i) (k i) (a i) (v i) (A i) (L i) (R6 i))
    (fun i => oneStepSteps W (q i) (m i) (k i) (a i) (v i) (A i)) ?_ ?_
  · intro i
    obtain ⟨hq, hm, haW, hv, hk, hA⟩ := hprem i
    rw [oneStep_run W (q i) (m i) (k i) (a i) (v i) (A i) (L i) (R6 i) hq haW hv hk hm hA]
    exact hlink i
  · intro i j hj
    obtain ⟨hq, hm, haW, hv, hk, hA⟩ := hprem i
    obtain ⟨hacc, hrej⟩ := oneStep_run_state W (q i) (m i) (k i) (a i) (v i) (A i) (L i) (R6 i)
      hq haW hv hk hm hA j hj
    rintro (h | h)
    · exact hacc h
    · exact hrej h


/-! ## 5. 实测（`#eval` 真跑，不是推） -/

-- **缩短机**：`c=1, k=2`，入口 `s o o o z y`（`k+1 = 3` 个 `o`）→ 出口 `s o o z w y`，共 `k+2 = 4` 步。
#eval (let c := (srcShrink 1 2).run 4 (⟨Sum.inl 2, [s], o, [o, o] ++ z :: y :: []⟩ : Cfg QSR ΓL)
  (c.left, c.head, c.right, repr c.state))

-- **加长机**：`k=1, c=3`，入口 `s o o z w w y` → 出口 `s o o o o z y`，共 `c+2 = 5` 步。
#eval (let c := (srcGrow 1 3).run 5 (⟨Sum.inl 1, [s], o, [o] ++ z :: (w :: w :: y :: [])⟩ : Cfg QGr ΓL)
  (c.left, c.head, c.right, repr c.state))

-- **长度账**：缩短 / 加长前后带长（左文长 + 1 + 右文长）应相等
#eval (let c := (srcShrink 1 2).run 4 (⟨Sum.inl 2, [s], o, [o, o] ++ z :: y :: []⟩ : Cfg QSR ΓL)
  (tapeLen c, tapeLen (⟨Sum.inl 2, [s], o, [o, o] ++ z :: y :: []⟩ : Cfg QSR ΓL)))
#eval (let c := (srcGrow 1 3).run 5 (⟨Sum.inl 1, [s], o, [o] ++ z :: (w :: w :: y :: [])⟩ : Cfg QGr ΓL)
  (tapeLen c, tapeLen (⟨Sum.inl 1, [s], o, [o] ++ z :: (w :: w :: y :: [])⟩ : Cfg QGr ΓL)))

-- **`oneStep` 的镜像格**：入口 / 出口右文（`s :: encCellW 5 2` 那一段两头逐字相同）
#eval ("in.right", (oneStepIn 5 1 2 1 3 2 [] [] []).right)
#eval ("out.right", (oneStep.run (oneStepSteps 5 1 2 1 3 2 []) (oneStepIn 5 1 2 1 3 2 [] [] [])).right)
#eval ("oneStepSteps", oneStepSteps 5 1 2 1 3 2 [])
#eval ("oneStep.accept", repr oneStep.accept)

-- **k 趟步数账**：`rsum`（1+2+3+4 = 10）
#eval ("rsum", T9.rsum (fun i => i + 1) 4)

end T9
end PvsNP
