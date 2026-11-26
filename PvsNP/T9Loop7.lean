import PvsNP.T9Loop6

/-!
# T9 · 总装第七批：`srcShrink` 不停机 + `k = 3` 真状态推进（源值 5 → 3 → 1）

## 这一批解决什么

第六批（`PvsNP/T9Loop6.lean`）把 `oneStep ▸ roundTM` 那一缝判清楚了（纯置换、格块恒非空），
并给出结论：**「真 `k` 轮状态推进」不需要搬段机**——`roundGen` 一轮只把源段的值抄进镜像格，
所以「状态推进」= 换源段的值，而换源段值项目里已有**原地**机器 `srcShrink` / `srcGrow`（带长不变）。

第六批留下的唯一硬卡点：`srcShrink` 只有 `run` 定理（`srcShrink_run_g`），**没有「全程不停机」引理**，
而 `Search5Run.seq_round` 要这个参数。本文件：

1. **`srcShrink_safe`**：`k + 2` 步之内不进接受/拒绝态（真参数：入口左文任意）。
2. **`advTM`**：`一轮 ▸ walkR ▸ srcShrink ▸ walkL` 的复合机，一条定理说明它把
   `源段 = src` 的轮入口搬到 `源段 = c` 的轮入口（`mirror → src`，`R` 前插 `w^(src-c)` 缓冲），
   **带长逐字不变、全程不停机、步数逐字给**。
3. **`k = 3` 真状态推进**：`advTM(5→3) ▸ advTM(3→1) ▸ 一轮`，镜像格依次读到 `5 / 3 / 1`
   三个**互不相同**的状态（`encCellW_inj`）。`#eval` 真跑。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9F

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000
set_option linter.unusedVariables false

open PvsNP.T9 (QSR srcShrink srcShrink_accept srcShrink_reject srcShrink_walk srcShrink_step_keep
  srcShrink_step_z srcShrink_step_mark srcShrink_step_fin srcShrink_mark srcShrink_run
  rep_w_cons rep_w_two rep_w_three)
open PvsNP.T9E (walkR walkL walkR_run walkL_run srcShrink_run_g)
open PvsNP.Search5Run (seq_round)
open PvsNP.T9C (QMW roundMid roundSuf roundTM roundSteps roundOut roundIn roundMid_eq encCellW_inj)
open PvsNP.T9D (roundGenIn roundGenOut roundGenOutC roundGenSteps roundGenInv roundGen_run
  roundGenIn_right roundGenOut_right roundGen_feeds_next)

/-! ## 1. `srcShrink` 三个相位的**状态**（只看状态机，与带子无关）

`srcShrink c k` 的相位：`Sum.inl j`（原样放行 `j` 格）→ `Sum.inl 0` 落 `z` → `Sum.inr (Sum.inl j)`
（涂 `j` 个 `w`）→ `Sum.inr (Sum.inr 0)` 接受。三个 `step` 引理都**只陈述状态**，
所以带子可以是任意形状（这是不停机引理不需要再跑一遍带子的原因）。 -/

/-- 保相一步的状态：`Sum.inl (m+1) → Sum.inl m`（带子任意）。 -/
theorem srcShrink_step_inl {c k : ℕ} (m : ℕ) (L : List ΓL) (g : ΓL) (R : List ΓL) :
    ((srcShrink c k).step ⟨Sum.inl (m + 1), L, g, R⟩).state = Sum.inl m := by
  have hnh : ¬ (srcShrink c k).halted ⟨Sum.inl (m + 1), L, g, R⟩ := by
    simp only [TM.halted]
    rintro (h | h) <;> (simp [srcShrink] at h)
  have hδ : (srcShrink c k).δ (Sum.inl (m + 1)) g = (Sum.inl m, g, Dir.right) := by
    simp [srcShrink]
  rw [TM.step, if_neg hnh, hδ]
  cases R <;> rfl

/-- 落 `z` 那一步的状态：`Sum.inl 0 → Sum.inr (Sum.inl (k-c-1))`（带子任意）。 -/
theorem srcShrink_step_z_inl {c k : ℕ} (L : List ΓL) (g : ΓL) (R : List ΓL) :
    ((srcShrink c k).step ⟨Sum.inl 0, L, g, R⟩).state = Sum.inr (Sum.inl (k - c - 1)) := by
  have hnh : ¬ (srcShrink c k).halted ⟨Sum.inl 0, L, g, R⟩ := by
    simp only [TM.halted]
    rintro (h | h) <;> (simp [srcShrink] at h)
  have hδ : (srcShrink c k).δ (Sum.inl 0) g = (Sum.inr (Sum.inl (k - c - 1)), z, Dir.right) := by
    simp [srcShrink]
  rw [TM.step, if_neg hnh, hδ]
  cases R <;> rfl

/-- 涂相一步的状态：`Sum.inr (Sum.inl (n+1)) → Sum.inr (Sum.inl n)`（带子任意）。 -/
theorem srcShrink_step_mark_inl {c k n : ℕ} (L : List ΓL) (g : ΓL) (R : List ΓL) :
    ((srcShrink c k).step ⟨Sum.inr (Sum.inl (n + 1)), L, g, R⟩).state = Sum.inr (Sum.inl n) := by
  have hnh : ¬ (srcShrink c k).halted ⟨Sum.inr (Sum.inl (n + 1)), L, g, R⟩ := by
    simp only [TM.halted]
    rintro (h | h) <;> (simp [srcShrink] at h)
  have hδ : (srcShrink c k).δ (Sum.inr (Sum.inl (n + 1))) g
      = (Sum.inr (Sum.inl n), w, Dir.right) := by
    simp [srcShrink]
  rw [TM.step, if_neg hnh, hδ]
  cases R <;> rfl

/-- **保相段的状态轨迹**：从 `Sum.inl m` 出发，`j ≤ m` 步后状态是 `Sum.inl (m-j)`。 -/
theorem srcShrink_state_walk (c k : ℕ) :
    ∀ (j : ℕ) (cfg : Cfg QSR ΓL) (m : ℕ), cfg.state = Sum.inl m → j ≤ m →
      ((srcShrink c k).run j cfg).state = Sum.inl (m - j) := by
  intro j
  induction j with
  | zero => intro cfg m hh _; show cfg.state = Sum.inl (m - 0); rw [Nat.sub_zero]; exact hh
  | succ j ih =>
    intro cfg m hh hj
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨st, l, a, r⟩ := cfg
    simp only at hh
    have hstep : ((srcShrink c k).step ⟨st, l, a, r⟩).state = Sum.inl m' := by
      rw [show st = Sum.inl (m' + 1) from hh]
      exact srcShrink_step_inl m' l a r
    show ((srcShrink c k).run j ((srcShrink c k).step ⟨st, l, a, r⟩)).state
      = Sum.inl (m' + 1 - (j + 1))
    rw [ih _ m' hstep (by omega)]
    rw [show m' + 1 - (j + 1) = m' - j by omega]

/-- **涂相段的状态轨迹**：从 `Sum.inr (Sum.inl n)` 出发，`j ≤ n` 步后状态是 `Sum.inr (Sum.inl (n-j))`。 -/
theorem srcShrink_state_mark (c k : ℕ) :
    ∀ (j : ℕ) (cfg : Cfg QSR ΓL) (n : ℕ), cfg.state = Sum.inr (Sum.inl n) → j ≤ n →
      ((srcShrink c k).run j cfg).state = Sum.inr (Sum.inl (n - j)) := by
  intro j
  induction j with
  | zero => intro cfg n hh _; show cfg.state = Sum.inr (Sum.inl (n - 0)); rw [Nat.sub_zero]; exact hh
  | succ j ih =>
    intro cfg n hh hj
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨st, l, a, r⟩ := cfg
    simp only at hh
    have hstep : ((srcShrink c k).step ⟨st, l, a, r⟩).state = Sum.inr (Sum.inl n') := by
      rw [show st = Sum.inr (Sum.inl (n' + 1)) from hh]
      exact srcShrink_step_mark_inl (n := n') l a r
    show ((srcShrink c k).run j ((srcShrink c k).step ⟨st, l, a, r⟩)).state
      = Sum.inr (Sum.inl (n' + 1 - (j + 1)))
    rw [ih _ n' hstep (by omega)]
    rw [show n' + 1 - (j + 1) = n' - j by omega]

/-! ## 2. **`srcShrink` 全程不停机**（`seq_round` 缺的那个参数） -/

/-- 入口格局（= `srcShrink_run_g` 的入口，逐字）。 -/
def srcShrinkIn (c k : ℕ) (L0 : List ΓL) (a : ΓL) (R : List ΓL) : Cfg QSR ΓL :=
  ⟨Sum.inl (c + 1), s :: L0, o, List.replicate k o ++ z :: a :: R⟩

/-- 入口带子（左文任意，= 缩短机主定理的入口）。 -/
theorem srcShrinkIn_unfold (c k : ℕ) (L0 : List ΓL) (a : ΓL) (R : List ΓL) :
    (srcShrinkIn c k L0 a R).left = s :: L0 := rfl

/-- **倒数第二步的状态**：`k + 1` 步之后停在涂相最后一格（`Sum.inr (Sum.inl 0)`）。 -/
theorem srcShrink_pred_state (c k : ℕ) (hck : c < k) (L0 : List ΓL) (a : ΓL) (R : List ΓL) :
    ((srcShrink c k).run (k + 1) (srcShrinkIn c k L0 a R)).state = Sum.inr (Sum.inl 0) := by
  have hwalk : (srcShrink c k).run (c + 1) (srcShrinkIn c k L0 a R)
      = ⟨Sum.inl 0, List.replicate (c + 1) o ++ s :: L0, o,
          List.replicate (k - (c + 1)) o ++ z :: a :: R⟩ := by
    have hright : List.replicate k o ++ z :: a :: R
        = List.replicate (c + 1) o ++ (List.replicate (k - (c + 1)) o ++ z :: a :: R) := by
      conv_lhs => rw [show k = (c + 1) + (k - (c + 1)) by omega, List.replicate_add]
      rw [List.append_assoc]
    rw [show srcShrinkIn c k L0 a R
        = ⟨Sum.inl (c + 1), s :: L0, o, List.replicate (c + 1) o
            ++ (List.replicate (k - (c + 1)) o ++ z :: a :: R)⟩ from by
      simp only [srcShrinkIn, hright]]
    exact srcShrink_walk c k (c + 1) (s :: L0) _
  have hstep : ((srcShrink c k).step ((srcShrink c k).run (c + 1) (srcShrinkIn c k L0 a R))).state
      = Sum.inr (Sum.inl (k - c - 1)) := by
    rw [hwalk]
    exact srcShrink_step_z_inl _ o _
  have hmain : ((srcShrink c k).run (k - (c + 1))
      ((srcShrink c k).step ((srcShrink c k).run (c + 1) (srcShrinkIn c k L0 a R)))).state
      = Sum.inr (Sum.inl 0) := by
    have h := srcShrink_state_mark c k (k - (c + 1))
      ((srcShrink c k).step ((srcShrink c k).run (c + 1) (srcShrinkIn c k L0 a R)))
      (k - c - 1) hstep (by omega)
    rw [h]
    rw [show k - c - 1 - (k - (c + 1)) = 0 by omega]
  have hsteps : k + 1 = (c + 1) + (1 + (k - (c + 1))) := by omega
  rw [hsteps, TM.run_add, TM.run_add]
  exact hmain

/-- **`srcShrink` 全程不停机**：`k + 2` 步之内除终点外都不进接受 / 拒绝态。
（这是 `seq_round` 要的那个参数；参数与 `srcShrink_run_g` 逐字一致。） -/
theorem srcShrink_safe (c k : ℕ) (hck : c < k) (L0 : List ΓL) (a : ΓL) (R : List ΓL) :
    ∀ i < k + 2,
      ((srcShrink c k).run i (srcShrinkIn c k L0 a R)).state ≠ (srcShrink c k).accept
        ∧ ((srcShrink c k).run i (srcShrinkIn c k L0 a R)).state ≠ (srcShrink c k).reject := by
  intro i hi
  have hst := srcShrink_pred_state c k hck L0 a R
  have hnh : ¬ (srcShrink c k).halted ((srcShrink c k).run (k + 1) (srcShrinkIn c k L0 a R)) := by
    simp only [TM.halted, hst]
    rintro (h | h) <;> exact absurd h.symm (by simp [srcShrink])
  have h := TM.not_halted_run_le (srcShrink c k) (c := srcShrinkIn c k L0 a R)
    (i := i) (k := k + 1) (by omega) hnh
  simp only [TM.halted] at h
  exact ⟨fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩

/-! ## 3. 两台导航机（`walkR` / `walkL`）的不停机

第六批只证了 `walkR_run` / `walkL_run`（`run`）。`seq_round` 还要「全程不停机」，
同样只靠状态轨迹（导航机的状态与带子无关）。 -/

/-- `walkR` 保相一步的状态：`Sum.inl (m+1) → Sum.inl m`（带子任意）。 -/
theorem walkR_step_state (n m : ℕ) (L : List ΓL) (g : ΓL) (R : List ΓL) :
    ((walkR n).step ⟨Sum.inl (m + 1), L, g, R⟩).state = Sum.inl m := by
  have hnh : ¬ (walkR n).halted ⟨Sum.inl (m + 1), L, g, R⟩ := by
    simp only [TM.halted]
    rintro (h | h) <;> (simp [walkR] at h)
  have hδ : (walkR n).δ (Sum.inl (m + 1)) g = (Sum.inl m, g, Dir.right) := by
    simp [walkR]
  rw [TM.step, if_neg hnh, hδ]
  cases R <;> rfl

/-- `walkL` 保相一步的状态：`Sum.inl (m+1) → Sum.inl m`（带子任意）。 -/
theorem walkL_step_state (n m : ℕ) (L : List ΓL) (g : ΓL) (R : List ΓL) :
    ((walkL n).step ⟨Sum.inl (m + 1), L, g, R⟩).state = Sum.inl m := by
  have hnh : ¬ (walkL n).halted ⟨Sum.inl (m + 1), L, g, R⟩ := by
    simp only [TM.halted]
    rintro (h | h) <;> (simp [walkL] at h)
  have hδ : (walkL n).δ (Sum.inl (m + 1)) g = (Sum.inl m, g, Dir.left) := by
    simp [walkL]
  rw [TM.step, if_neg hnh, hδ]
  cases L <;> rfl

/-- **`walkR` 的状态轨迹**：`j ≤ m` 步后状态 `Sum.inl (m-j)`。 -/
theorem walkR_state (n : ℕ) :
    ∀ (j : ℕ) (cfg : Cfg (ℕ ⊕ Fin 2) ΓL) (m : ℕ), cfg.state = Sum.inl m → j ≤ m →
      ((walkR n).run j cfg).state = Sum.inl (m - j) := by
  intro j
  induction j with
  | zero => intro cfg m hh _; show cfg.state = Sum.inl (m - 0); rw [Nat.sub_zero]; exact hh
  | succ j ih =>
    intro cfg m hh hj
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨st, l, a, r⟩ := cfg
    simp only at hh
    have hstep : ((walkR n).step ⟨st, l, a, r⟩).state = Sum.inl m' := by
      rw [show st = Sum.inl (m' + 1) from hh]
      exact walkR_step_state n m' l a r
    show ((walkR n).run j ((walkR n).step ⟨st, l, a, r⟩)).state = Sum.inl (m' + 1 - (j + 1))
    rw [ih _ m' hstep (by omega)]
    rw [show m' + 1 - (j + 1) = m' - j by omega]

/-- **`walkL` 的状态轨迹**：`j ≤ m` 步后状态 `Sum.inl (m-j)`。 -/
theorem walkL_state (n : ℕ) :
    ∀ (j : ℕ) (cfg : Cfg (ℕ ⊕ Fin 2) ΓL) (m : ℕ), cfg.state = Sum.inl m → j ≤ m →
      ((walkL n).run j cfg).state = Sum.inl (m - j) := by
  intro j
  induction j with
  | zero => intro cfg m hh _; show cfg.state = Sum.inl (m - 0); rw [Nat.sub_zero]; exact hh
  | succ j ih =>
    intro cfg m hh hj
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨st, l, a, r⟩ := cfg
    simp only at hh
    have hstep : ((walkL n).step ⟨st, l, a, r⟩).state = Sum.inl m' := by
      rw [show st = Sum.inl (m' + 1) from hh]
      exact walkL_step_state n m' l a r
    show ((walkL n).run j ((walkL n).step ⟨st, l, a, r⟩)).state = Sum.inl (m' + 1 - (j + 1))
    rw [ih _ m' hstep (by omega)]
    rw [show m' + 1 - (j + 1) = m' - j by omega]

/-- **`walkR` 全程不停机**：`m + 1` 步之内（走完 `m` 格、最后一步进接受）不进接受 / 拒绝态。 -/
theorem walkR_safe (n m : ℕ) (L : List ΓL) (g : ΓL) (R : List ΓL) :
    ∀ i < m + 1, ((walkR n).run i ⟨Sum.inl m, L, g, R⟩).state ≠ (walkR n).accept
      ∧ ((walkR n).run i ⟨Sum.inl m, L, g, R⟩).state ≠ (walkR n).reject := by
  intro i hi
  have hst : ((walkR n).run m ⟨Sum.inl m, L, g, R⟩).state = Sum.inl 0 := by
    have h := walkR_state n m ⟨Sum.inl m, L, g, R⟩ m rfl (le_refl m)
    simpa [Nat.sub_self] using h
  have hnh : ¬ (walkR n).halted ((walkR n).run m ⟨Sum.inl m, L, g, R⟩) := by
    simp only [TM.halted, hst]
    rintro (h | h) <;> exact absurd h.symm (by simp [walkR])
  have h := TM.not_halted_run_le (walkR n) (c := ⟨Sum.inl m, L, g, R⟩)
    (i := i) (k := m) (by omega) hnh
  simp only [TM.halted] at h
  exact ⟨fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩

/-- **`walkL` 全程不停机**：`m + 1` 步之内（走完 `m` 格、最后一步进接受）不进接受 / 拒绝态。 -/
theorem walkL_safe (n m : ℕ) (L : List ΓL) (g : ΓL) (R : List ΓL) :
    ∀ i < m + 1, ((walkL n).run i ⟨Sum.inl m, L, g, R⟩).state ≠ (walkL n).accept
      ∧ ((walkL n).run i ⟨Sum.inl m, L, g, R⟩).state ≠ (walkL n).reject := by
  intro i hi
  have hst : ((walkL n).run m ⟨Sum.inl m, L, g, R⟩).state = Sum.inl 0 := by
    have h := walkL_state n m ⟨Sum.inl m, L, g, R⟩ m rfl (le_refl m)
    simpa [Nat.sub_self] using h
  have hnh : ¬ (walkL n).halted ((walkL n).run m ⟨Sum.inl m, L, g, R⟩) := by
    simp only [TM.halted, hst]
    rintro (h | h) <;> exact absurd h.symm (by simp [walkL])
  have h := TM.not_halted_run_le (walkL n) (c := ⟨Sum.inl m, L, g, R⟩)
    (i := i) (k := m) (by omega) hnh
  simp only [TM.halted] at h
  exact ⟨fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩

/-! ## 4. 走右机在「一轮出口」带子上的作用

一轮出口（`roundGenOut_right`，第六批量过）：

```
s │ L  <o>  roundMid W q │ encCellW W src │ s │ o^(src+1) z │ R
```

夹在游标与源段首之间的恰好 `|roundMid| + |encCellW| + 1 = 2W + 1` 个符号（`X`），
所以 `walkR (2W+2)` 走 `2W+3` 步落在源段首 `o` 上，左文首符号恰好是源段前那个 `s`。 -/

/-- `roundMid` 长度 = `W`（`q + 2 ≤ W`）。 -/
theorem roundMid_length (W q : ℕ) (hqW : q + 2 ≤ W) : (roundMid W q).length = W := by
  rw [roundMid, List.length_append, List.length_singleton, List.length_tail,
    encCellW_length W q hqW]
  omega

/-- **走右机：游标 → 源段首**（在一轮出口带子上，`2W + 3` 步）。 -/
theorem walkR_adv (W q src : ℕ) (hqW : q + 2 ≤ W) (hsW : src + 2 ≤ W) (L R : List ΓL) :
    (walkR (2 * W + 2)).run (2 * W + 3)
      ⟨Sum.inl (2 * W + 2), s :: L, o,
        roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU src ++ R)))⟩
      = ⟨Sum.inr 1,
          s :: ((roundMid W q ++ encCellW W src).reverse ++ o :: s :: L), o,
          List.replicate src o ++ z :: R⟩ := by
  have hmid : (roundMid W q).length = W := roundMid_length W q hqW
  have hcell : (encCellW W src).length = W := encCellW_length W src hsW
  have hX : (roundMid W q ++ encCellW W src ++ [s]).length = 2 * W + 1 := by
    simp only [List.length_append, List.length_singleton, hmid, hcell]; omega
  have hright : roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU src ++ R)))
      = (roundMid W q ++ encCellW W src ++ [s]) ++ o :: (List.replicate src o ++ z :: R) := by
    simp [Lookup.encU, List.replicate_succ, List.append_assoc]
  have hrun := walkR_run (2 * W + 2) (roundMid W q ++ encCellW W src ++ [s]) (s :: L) o o
    (List.replicate src o ++ z :: R)
  rw [hX] at hrun
  have hrev : (roundMid W q ++ encCellW W src ++ [s]).reverse
      = s :: (roundMid W q ++ encCellW W src).reverse := by
    simp
  rw [hrev] at hrun
  rw [hright]
  rw [show 2 * W + 3 = 2 * W + 1 + 2 from by omega,
    show 2 * W + 2 = 2 * W + 1 + 1 from by omega]
  exact hrun

/-! ## 5. 拼起来：`一轮 ▸ walkR ▸ srcShrink ▸ walkL`（源值 `src ↦ c`，带长不变）

全程的形状（逐字，均为 `#eval` 量过）：

```
入： s │ L  <o>  roundMid W q │ encCellW W src │ s │ o^(src+1) z │ b :: R1
     └─ round ─┘（镜像格 ← src）
出： s │ L  <o>  roundMid W q │ encCellW W src │ s │ o^(src+1) z │ b :: R1   （= `skOut` 形）
     └─ walkR 2W+3 步 ┘（头到源段首 `o`，左文首 = 源段前那个 `s`）
     └─ srcShrink src+2 步 ┘（`o^(src+1) z` → `o^(c+1) z w^(src-c)`）
     └─ walkL 2W+src+5 步 ┘（头回游标，左文首 = 右侧那个 `s`）
出： s │ L  <o>  roundMid W q │ encCellW W src │ s │ o^(c+1) z w^(src-c) │ b :: R1
```

最后一行恰好是 `roundGenIn W q src c L (w^(src-c) ++ b :: R1)` 的入口（镜像格 `src`、源段 `c`，
后缀前插 `w^(src-c)` 缓冲，**带长逐字不变**）。 -/

/-- 复合机状态类型：`walkR ▸ (srcShrink ▸ walkL)`。 -/
abbrev QAdv2 : Type := (ℕ ⊕ Fin 2) ⊕ (QSR ⊕ (ℕ ⊕ Fin 2))

/-- `srcShrink` 出口左文里「区」那一段（走左机的 `U`；头落在它右边的 `o` 上）。 -/
def advU (W q src c : ℕ) : List ΓL :=
  List.replicate (src - c) w ++ (z :: (List.replicate (c + 1) o
    ++ ([s] ++ (roundMid W q ++ encCellW W src).reverse)))

theorem advU_length (W q src c : ℕ) (hqW : q + 2 ≤ W) (hsW : src + 2 ≤ W)
    (hck : c < src) : (advU W q src c).length = 2 * W + src + 3 := by
  have hA : (roundMid W q ++ encCellW W src).reverse.length = 2 * W := by
    rw [List.length_reverse, List.length_append, roundMid_length W q hqW,
      encCellW_length W src hsW]
    omega
  have h : (advU W q src c).length = (src - c) + (1 + ((c + 1) + (1 + 2 * W))) := by
    simp only [advU, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, hA]
    omega
  rw [h]; omega

/-- **走左机：源段后 → 游标**（`2W + src + 5` 步）。 -/
theorem walkL_adv (W q src c : ℕ) (hqW : q + 2 ≤ W) (hsW : src + 2 ≤ W) (hck : c < src)
    (L : List ΓL) (b : ΓL) (R1 : List ΓL) :
    (walkL (2 * W + src + 4)).run (2 * W + src + 5)
      ⟨Sum.inl (2 * W + src + 4), advU W q src c ++ o :: s :: L, b, R1⟩
      = ⟨Sum.inr 1, s :: L, o,
          roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU c
            ++ (List.replicate (src - c) w ++ b :: R1))))⟩ := by
  have hU : (advU W q src c).length = 2 * W + src + 3 := advU_length W q src c hqW hsW hck
  have hrev : (advU W q src c).reverse
      = roundMid W q ++ (encCellW W src ++ (s :: (List.replicate (c + 1) o
          ++ (z :: List.replicate (src - c) w)))) := by
    simp [advU, List.append_assoc]
  have hrun := walkL_run (2 * W + src + 4) (advU W q src c) o s L b R1
  rw [hU] at hrun
  rw [hrev] at hrun
  have hUrev : roundMid W q ++ (encCellW W src ++ (s :: (List.replicate (c + 1) o
        ++ (z :: List.replicate (src - c) w)))) ++ b :: R1
      = roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU c
          ++ (List.replicate (src - c) w ++ b :: R1)))) := by
    simp [Lookup.encU, List.append_assoc]
  rw [hUrev] at hrun
  rw [show 2 * W + src + 5 = 2 * W + src + 3 + 2 from by omega,
    show 2 * W + src + 4 = 2 * W + src + 3 + 1 from by omega]
  exact hrun

/-- 缩短机在「走右机出口」上的作用（= `srcShrink_run_g` 的逐字实例）。 -/
theorem srcShrink_adv (W q src c : ℕ) (hck : c < src) (L : List ΓL) (b : ΓL)
    (R1 : List ΓL) :
    (srcShrink c src).run (src + 2)
      ⟨Sum.inl (c + 1), s :: ((roundMid W q ++ encCellW W src).reverse ++ o :: s :: L), o,
        List.replicate src o ++ z :: b :: R1⟩
      = ⟨Sum.inr (Sum.inr 0),
          advU W q src c ++ o :: s :: L, b, R1⟩ := by
  have h := srcShrink_run_g c src hck ((roundMid W q ++ encCellW W src).reverse ++ o :: s :: L)
    b R1
  have hleft : List.replicate (src - c) w ++ (z :: (List.replicate (c + 1) o
      ++ s :: ((roundMid W q ++ encCellW W src).reverse ++ o :: s :: L)))
      = advU W q src c ++ o :: s :: L := by
    simp [advU, List.append_assoc]
  rw [hleft] at h
  exact h

/-- 缩短机在「走右机出口」上的不停机（= `srcShrink_safe` 的逐字实例）。 -/
theorem srcShrink_adv_safe (W q src c : ℕ) (hck : c < src) (L : List ΓL) (b : ΓL)
    (R1 : List ΓL) :
    ∀ i < src + 2,
      ((srcShrink c src).run i
        ⟨Sum.inl (c + 1), s :: ((roundMid W q ++ encCellW W src).reverse ++ o :: s :: L), o,
          List.replicate src o ++ z :: b :: R1⟩).state ≠ (srcShrink c src).accept
      ∧ ((srcShrink c src).run i
        ⟨Sum.inl (c + 1), s :: ((roundMid W q ++ encCellW W src).reverse ++ o :: s :: L), o,
          List.replicate src o ++ z :: b :: R1⟩).state ≠ (srcShrink c src).reject :=
  srcShrink_safe c src hck _ b R1

/-! ## 6. 三段复合机（`walkR ▸ (srcShrink ▸ walkL)`） -/

/-- 复合机 `walkR ▸ (srcShrink ▸ walkL)`。 -/
def advTM2 (W src c : ℕ) : TM QAdv2 ΓL :=
  (walkR (2 * W + 2)).seq ((srcShrink c src).seq (walkL (2 * W + src + 4)))

/-- `shrink ▸ walkL` 那一半的入口（`srcShrink` 那一半边）。 -/
def swIn (W q src c : ℕ) (L : List ΓL) (b : ΓL) (R1 : List ΓL) : Cfg QSR ΓL :=
  ⟨Sum.inl (c + 1),
    s :: ((roundMid W q ++ encCellW W src).reverse ++ o :: s :: L), o,
    List.replicate src o ++ z :: b :: R1⟩

/-- 复合机意义上的 `shrink ▸ walkL` 入口。 -/
def swInC (W q src c : ℕ) (L : List ΓL) (b : ΓL) (R1 : List ΓL) :
    Cfg (QSR ⊕ (ℕ ⊕ Fin 2)) ΓL :=
  ⟨Sum.inl (swIn W q src c L b R1).state, (swIn W q src c L b R1).left,
    (swIn W q src c L b R1).head, (swIn W q src c L b R1).right⟩

/-- `shrink ▸ walkL` 那一半的出口（`walkL` 自己那一半边）。 -/
def swOut (W q src c : ℕ) (L : List ΓL) (b : ΓL) (R1 : List ΓL) : Cfg (ℕ ⊕ Fin 2) ΓL :=
  ⟨Sum.inr 1, s :: L, o,
    roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU c
      ++ (List.replicate (src - c) w ++ b :: R1))))⟩

/-- 复合机意义上的 `shrink ▸ walkL` 出口。 -/
def swOutC (W q src c : ℕ) (L : List ΓL) (b : ΓL) (R1 : List ΓL) :
    Cfg (QSR ⊕ (ℕ ⊕ Fin 2)) ΓL :=
  ⟨Sum.inr (swOut W q src c L b R1).state, (swOut W q src c L b R1).left,
    (swOut W q src c L b R1).head, (swOut W q src c L b R1).right⟩

/-- 步数：`srcShrink` + 交接 + `walkL`。 -/
def swSteps (W src : ℕ) : ℕ := (src + 2) + 1 + (2 * W + src + 5)

/-- **`srcShrink ▸ walkL`**：源段 `src → c`，头回游标（`swSteps` 步，全程不停机）。 -/
theorem sw_run (W q src c : ℕ) (hqW : q + 2 ≤ W) (hsW : src + 2 ≤ W) (hck : c < src)
    (L : List ΓL) (b : ΓL) (R1 : List ΓL) :
    ((srcShrink c src).seq (walkL (2 * W + src + 4))).run (swSteps W src)
        (swInC W q src c L b R1) = swOutC W q src c L b R1
      ∧ ∀ i < swSteps W src,
          (((srcShrink c src).seq (walkL (2 * W + src + 4))).run i
              (swInC W q src c L b R1)).state ≠ Sum.inr (Sum.inr 1)
            ∧ (((srcShrink c src).seq (walkL (2 * W + src + 4))).run i
              (swInC W q src c L b R1)).state ≠ Sum.inr (Sum.inr 0) := by
  have h1 := srcShrink_adv W q src c hck L b R1
  have h2 := srcShrink_adv_safe W q src c hck L b R1
  have h3 := walkL_adv W q src c hqW hsW hck L b R1
  have h4 := walkL_safe (2 * W + src + 4) (2 * W + src + 4) (advU W q src c ++ o :: s :: L) b R1
  have h4' : ∀ i < 2 * W + src + 5,
      ((walkL (2 * W + src + 4)).run i
        ⟨Sum.inl (2 * W + src + 4), advU W q src c ++ o :: s :: L, b, R1⟩).state
          ≠ (walkL (2 * W + src + 4)).accept
        ∧ ((walkL (2 * W + src + 4)).run i
        ⟨Sum.inl (2 * W + src + 4), advU W q src c ++ o :: s :: L, b, R1⟩).state
          ≠ (walkL (2 * W + src + 4)).reject := by
    simpa [show 2 * W + src + 4 + 1 = 2 * W + src + 5 from by omega] using h4
  exact seq_round (srcShrink c src) (walkL (2 * W + src + 4)) (by rfl)
    (swIn W q src c L b R1) (src + 2)
    ⟨Sum.inr (Sum.inr 0), advU W q src c ++ o :: s :: L, b, R1⟩
    h1 h2
    (by rfl)
    (2 * W + src + 5) (swOut W q src c L b R1)
    h3 h4'

/-! ## 7. 加上走右机：`walkR ▸ (srcShrink ▸ walkL)` -/

/-- 走右机那一半边的入口（一轮出口的带子 + `walkR.start`）。 -/
def advIn2W (W q src : ℕ) (L : List ΓL) (b : ΓL) (R1 : List ΓL) : Cfg (ℕ ⊕ Fin 2) ΓL :=
  ⟨Sum.inl (2 * W + 2), s :: L, o,
    roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU src ++ b :: R1)))⟩

/-- 复合机入口。 -/
def advIn2 (W q src : ℕ) (L : List ΓL) (b : ΓL) (R1 : List ΓL) : Cfg QAdv2 ΓL :=
  ⟨Sum.inl (advIn2W W q src L b R1).state, (advIn2W W q src L b R1).left,
    (advIn2W W q src L b R1).head, (advIn2W W q src L b R1).right⟩

/-- 走右机交接点（`shrink ▸ walkL` 的入口提进复合机）。 -/
def advMid2 (W q src c : ℕ) (L : List ΓL) (b : ΓL) (R1 : List ΓL) : Cfg QAdv2 ΓL :=
  ⟨Sum.inr (swInC W q src c L b R1).state, (swInC W q src c L b R1).left,
    (swInC W q src c L b R1).head, (swInC W q src c L b R1).right⟩

/-- 复合机出口（走完左走机、头回游标、源段已改成 `c`）。 -/
def advOut2 (W q src c : ℕ) (L : List ΓL) (b : ΓL) (R1 : List ΓL) : Cfg QAdv2 ΓL :=
  ⟨Sum.inr (swOutC W q src c L b R1).state, (swOutC W q src c L b R1).left,
    (swOutC W q src c L b R1).head, (swOutC W q src c L b R1).right⟩

/-- **走右机 + 改源段 + 走回游标**（总步数）。 -/
def adv2Steps (W src : ℕ) : ℕ := (2 * W + 3) + 1 + swSteps W src

/-- **`walkR ▸ (srcShrink ▸ walkL)`**：一轮出口 → 新轮入口（源值 `src ↦ c`）。 -/
theorem adv2_run (W q src c : ℕ) (hqW : q + 2 ≤ W) (hsW : src + 2 ≤ W) (hck : c < src)
    (L : List ΓL) (b : ΓL) (R1 : List ΓL) :
    (advTM2 W src c).run (adv2Steps W src) (advIn2 W q src L b R1)
        = advOut2 W q src c L b R1
      ∧ ∀ i < adv2Steps W src,
          ((advTM2 W src c).run i (advIn2 W q src L b R1)).state
              ≠ Sum.inr (Sum.inr (Sum.inr 1))
            ∧ ((advTM2 W src c).run i (advIn2 W q src L b R1)).state
              ≠ Sum.inr (Sum.inr (Sum.inr 0)) := by
  have h1 := walkR_adv W q src hqW hsW L (b :: R1)
  have h2 := walkR_safe (2 * W + 2) (2 * W + 2) (s :: L) o
    (roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU src ++ b :: R1))))
  have h2' : ∀ i < 2 * W + 3,
      ((walkR (2 * W + 2)).run i
        ⟨Sum.inl (2 * W + 2), s :: L, o,
          roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU src ++ b :: R1)))⟩).state
          ≠ (walkR (2 * W + 2)).accept
        ∧ ((walkR (2 * W + 2)).run i
        ⟨Sum.inl (2 * W + 2), s :: L, o,
          roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU src ++ b :: R1)))⟩).state
          ≠ (walkR (2 * W + 2)).reject := by
    have := h2
    simpa [show 2 * W + 2 + 1 = 2 * W + 3 from by omega] using this
  have h3 := (sw_run W q src c hqW hsW hck L b R1).1
  have h4 := (sw_run W q src c hqW hsW hck L b R1).2
  refine seq_round (walkR (2 * W + 2)) ((srcShrink c src).seq (walkL (2 * W + src + 4)))
    (by rfl) (advIn2W W q src L b R1) (2 * W + 3)
    ⟨Sum.inr 1, s :: ((roundMid W q ++ encCellW W src).reverse ++ o :: s :: L), o,
      List.replicate src o ++ z :: b :: R1⟩
    h1 h2' rfl (swSteps W src) (swOutC W q src c L b R1) ?_ ?_
  · show ((srcShrink c src).seq (walkL (2 * W + src + 4))).run (swSteps W src)
        (swInC W q src c L b R1) = swOutC W q src c L b R1
    exact h3
  · intro i hi
    exact h4 i hi

/-! ## 8. 加上一轮：`advTM = 一轮 ▸ walkR ▸ srcShrink ▸ walkL`

入口 `roundGenIn W q mir src L R`（`R ≠ []`，源段 `o^(src+1) z` 后面必须有东西），
出口 `roundGenIn W q src c L (w^(src-c) ++ R)`：**镜像格变成旧源值 `src`、源段变成新值 `c`**，
带长逐字不变（`w^(src-c)` 缓冲吸收了 `src - c` 个格子）。 -/

/-- 整台复合机的状态类型。 -/
abbrev QAdv : Type := (QMW ⊕ Fin 5) ⊕ QAdv2

/-- `advTM = 一轮 ▸ walkR ▸ srcShrink ▸ walkL`。 -/
def advTM (W src c : ℕ) : TM QAdv ΓL := roundTM.seq (advTM2 W src c)

/-- 整台机器的入口（状态提进它的状态类型；`R` 整段任意，只要非空）。 -/
def advIn (W q mir src : ℕ) (L R : List ΓL) : Cfg QAdv ΓL :=
  ⟨Sum.inl (roundGenIn W q mir src L R).state, (roundGenIn W q mir src L R).left,
    (roundGenIn W q mir src L R).head, (roundGenIn W q mir src L R).right⟩

/-- 整台机器的出口（停在接受态；带子 = 源值已改成 `c` 的轮入口带子）。 -/
def advOut (W q src c : ℕ) (L R : List ΓL) : Cfg QAdv ΓL :=
  ⟨(advTM W src c).accept, s :: L, o,
    roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU c
      ++ (List.replicate (src - c) w ++ R))))⟩

/-- **出口带子 = 换参数的轮入口带子**（下一台 `advTM` 接得上）。 -/
theorem advOut_tape (W q src c : ℕ) (L R : List ΓL) :
    (advOut W q src c L R).left = (roundGenIn W q src c L (List.replicate (src - c) w ++ R)).left
      ∧ (advOut W q src c L R).head
          = (roundGenIn W q src c L (List.replicate (src - c) w ++ R)).head
      ∧ (advOut W q src c L R).right
          = (roundGenIn W q src c L (List.replicate (src - c) w ++ R)).right := by
  refine ⟨rfl, rfl, ?_⟩
  show roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU c
      ++ (List.replicate (src - c) w ++ R))))
      = (roundGenIn W q src c L (List.replicate (src - c) w ++ R)).right
  rw [roundGenIn_right]
  simp [roundSuf]

/-- 步数：一轮 + 交接 + 三段。 -/
def advSteps (W mir src : ℕ) : ℕ := roundGenSteps W mir src + 1 + adv2Steps W src

/-- `R ≠ []` 的 `cons` 展开。 -/
theorem exists_cons_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) :
    ∃ (a : α) (t : List α), l = a :: t := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨a, t, rfl⟩

/-- **一整台 `advTM`**：源值 `src ↦ c`，镜像格 `mir ↦ src`，头回游标，全程不停机。 -/
theorem adv_run (W q mir src c : ℕ) (hqW : q + 2 ≤ W) (hmW : mir + 2 ≤ W)
    (hsW : src + 2 ≤ W - 1) (hck : c < src) (L : List ΓL) (R : List ΓL) (hR : R ≠ []) :
    (advTM W src c).run (advSteps W mir src) (advIn W q mir src L R)
        = advOut W q src c L R
      ∧ ∀ i < advSteps W mir src,
          ((advTM W src c).run i (advIn W q mir src L R)).state ≠ (advTM W src c).accept
            ∧ ((advTM W src c).run i (advIn W q mir src L R)).state ≠ (advTM W src c).reject := by
  obtain ⟨b, R1, rfl⟩ := exists_cons_of_ne_nil hR
  have hsrcW : src + 2 ≤ W := by omega
  have h1 := roundGen_run W q mir src hqW hmW hsW L (b :: R1)
  have h2 := adv2_run W q src c hqW hsrcW hck L b R1
  -- 一轮出口 → 走右机入口：只有右文需要重新关联
  have hseam : (⟨(advTM2 W src c).start,
      (roundGenOutC W q mir src L (b :: R1)).left,
      (roundGenOutC W q mir src L (b :: R1)).head,
      (roundGenOutC W q mir src L (b :: R1)).right⟩ : Cfg QAdv2 ΓL)
      = advIn2 W q src L b R1 := by
    have hs : (advTM2 W src c).start = (advIn2 W q src L b R1).state := rfl
    have hl : (roundGenOutC W q mir src L (b :: R1)).left
        = (advIn2 W q src L b R1).left := rfl
    have hh : (roundGenOutC W q mir src L (b :: R1)).head
        = (advIn2 W q src L b R1).head := rfl
    have hr : (roundGenOutC W q mir src L (b :: R1)).right
        = (advIn2 W q src L b R1).right := by
      show (roundGenOut W q mir src L (b :: R1)).right = _
      rw [roundGenOut_right]
      rfl
    rw [hs, hl, hh, hr]
  have hacc : (roundGenOutC W q mir src L (b :: R1)).state = roundTM.accept := rfl
  have hstep : advSteps W mir src = roundGenSteps W mir src + 1 + adv2Steps W src := rfl
  refine seq_round roundTM (advTM2 W src c) (by rfl) (roundGenIn W q mir src L (b :: R1))
    (roundGenSteps W mir src) (roundGenOutC W q mir src L (b :: R1)) h1.1 h1.2 hacc
    (adv2Steps W src) (advOut2 W q src c L b R1) ?_ ?_
  · rw [hseam]; exact h2.1
  · rw [hseam]; exact h2.2

/-! ## 9. `k = 3` 真状态推进：`adv(5→3) ▸ adv(3→1) ▸ 一轮`

镜像格依次读到 **`s1 / s2 / s3`**（源值 `s1 → s2 → s3`），三值两两不同（下面
`mirror_states_ne` 用 `encCellW_inj` 硬证，不是只算。）。 -/

abbrev QChain2 : Type := QAdv ⊕ QAdv

/-- 两台 `advTM` 串联。 -/
def chain2TM (W s1 s2 s3 : ℕ) : TM QChain2 ΓL := (advTM W s1 s2).seq (advTM W s2 s3)

def chain2Steps (W mir s1 s2 : ℕ) : ℕ := advSteps W mir s1 + 1 + advSteps W s1 s2

def ch2In (W q mir s1 : ℕ) (L R : List ΓL) : Cfg QChain2 ΓL :=
  ⟨Sum.inl (advIn W q mir s1 L R).state, (advIn W q mir s1 L R).left,
    (advIn W q mir s1 L R).head, (advIn W q mir s1 L R).right⟩

def ch2Out (W q s1 s2 s3 : ℕ) (L R : List ΓL) : Cfg QChain2 ΓL :=
  ⟨Sum.inr (advOut W q s2 s3 L (List.replicate (s1 - s2) w ++ R)).state,
    (advOut W q s2 s3 L (List.replicate (s1 - s2) w ++ R)).left,
    (advOut W q s2 s3 L (List.replicate (s1 - s2) w ++ R)).head,
    (advOut W q s2 s3 L (List.replicate (s1 - s2) w ++ R)).right⟩

/-- **两台 `advTM` 串联**：源值 `s1 → s2 → s3`（两轮真换状态）。 -/
theorem chain2_run (W q mir s1 s2 s3 : ℕ) (hqW : q + 2 ≤ W) (hmW : mir + 2 ≤ W)
    (hs1W : s1 + 2 ≤ W - 1) (hs2W : s2 + 2 ≤ W - 1) (h21 : s2 < s1) (h32 : s3 < s2)
    (L : List ΓL) (R : List ΓL) (hR : R ≠ []) :
    (chain2TM W s1 s2 s3).run (chain2Steps W mir s1 s2) (ch2In W q mir s1 L R)
        = ch2Out W q s1 s2 s3 L R
      ∧ ∀ i < chain2Steps W mir s1 s2,
          ((chain2TM W s1 s2 s3).run i (ch2In W q mir s1 L R)).state
              ≠ (chain2TM W s1 s2 s3).accept
            ∧ ((chain2TM W s1 s2 s3).run i (ch2In W q mir s1 L R)).state
              ≠ (chain2TM W s1 s2 s3).reject := by
  have hs1W' : s1 + 2 ≤ W := by omega
  have hR1 : List.replicate (s1 - s2) w ++ R ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
    omega
  have h1 := adv_run W q mir s1 s2 hqW hmW hs1W h21 L R hR
  have h2 := adv_run W q s1 s2 s3 hqW hs1W' hs2W h32 L (List.replicate (s1 - s2) w ++ R) hR1
  have hseam : (⟨(advTM W s2 s3).start, (advOut W q s1 s2 L R).left,
      (advOut W q s1 s2 L R).head, (advOut W q s1 s2 L R).right⟩ : Cfg QAdv ΓL)
      = advIn W q s1 s2 L (List.replicate (s1 - s2) w ++ R) := by
    have hs : (advTM W s2 s3).start
        = (advIn W q s1 s2 L (List.replicate (s1 - s2) w ++ R)).state := rfl
    have ht := advOut_tape W q s1 s2 L R
    rw [hs, ht.1, ht.2.1, ht.2.2]
    rfl
  exact seq_round (advTM W s1 s2) (advTM W s2 s3) (by rfl) (advIn W q mir s1 L R)
    (advSteps W mir s1) (advOut W q s1 s2 L R) h1.1 h1.2 rfl (advSteps W s1 s2)
    (advOut W q s2 s3 L (List.replicate (s1 - s2) w ++ R)) (by rw [hseam]; exact h2.1)
    (by rw [hseam]; exact h2.2)

/-! ## 10. 第三轮（普通一轮）+ 三个状态互不相同 -/

abbrev QFull3 : Type := QChain2 ⊕ (QMW ⊕ Fin 5)

/-- 完整机器：`adv(s1→s2) ▸ adv(s2→s3) ▸ 一轮`（共三轮）。 -/
def full3TM (W s1 s2 s3 : ℕ) : TM QFull3 ΓL := (chain2TM W s1 s2 s3).seq roundTM

def full3Steps (W mir s1 s2 s3 : ℕ) : ℕ := chain2Steps W mir s1 s2 + 1 + roundGenSteps W s2 s3

/-- 最后一轮的后缀：两个 `w` 缓冲都在最前。 -/
def f3Suf (s1 s2 s3 : ℕ) (R : List ΓL) : List ΓL :=
  List.replicate (s2 - s3) w ++ (List.replicate (s1 - s2) w ++ R)

def f3In (W q mir s1 : ℕ) (L R : List ΓL) : Cfg QFull3 ΓL :=
  ⟨Sum.inl (ch2In W q mir s1 L R).state, (ch2In W q mir s1 L R).left,
    (ch2In W q mir s1 L R).head, (ch2In W q mir s1 L R).right⟩

def f3Out (W q s1 s2 s3 : ℕ) (L R : List ΓL) : Cfg QFull3 ΓL :=
  ⟨Sum.inr (roundGenOutC W q s2 s3 L (f3Suf s1 s2 s3 R)).state,
    (roundGenOutC W q s2 s3 L (f3Suf s1 s2 s3 R)).left,
    (roundGenOutC W q s2 s3 L (f3Suf s1 s2 s3 R)).head,
    (roundGenOutC W q s2 s3 L (f3Suf s1 s2 s3 R)).right⟩

/-- **`k = 3` 真状态推进（全链）**：`mir → s1 → s2 → s3`，三轮全部跑完，全程不停机。 -/
theorem full3_run (W q mir s1 s2 s3 : ℕ) (hqW : q + 2 ≤ W) (hmW : mir + 2 ≤ W)
    (hs1W : s1 + 2 ≤ W - 1) (hs2W : s2 + 2 ≤ W - 1) (hs3W : s3 + 2 ≤ W - 1)
    (h21 : s2 < s1) (h32 : s3 < s2) (L : List ΓL) (R : List ΓL) (hR : R ≠ []) :
    (full3TM W s1 s2 s3).run (full3Steps W mir s1 s2 s3) (f3In W q mir s1 L R)
        = f3Out W q s1 s2 s3 L R
      ∧ ∀ i < full3Steps W mir s1 s2 s3,
          ((full3TM W s1 s2 s3).run i (f3In W q mir s1 L R)).state
              ≠ (full3TM W s1 s2 s3).accept
            ∧ ((full3TM W s1 s2 s3).run i (f3In W q mir s1 L R)).state
              ≠ (full3TM W s1 s2 s3).reject := by
  have hs2W' : s2 + 2 ≤ W := by omega
  have hs3W' : s3 + 2 ≤ W := by omega
  have hR1 : List.replicate (s1 - s2) w ++ R ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
    omega
  have h1 := chain2_run W q mir s1 s2 s3 hqW hmW hs1W hs2W h21 h32 L R hR
  have h2 := roundGen_run W q s2 s3 hqW hs2W' hs3W L (f3Suf s1 s2 s3 R)
  have hseam : (⟨roundTM.start, (ch2Out W q s1 s2 s3 L R).left,
      (ch2Out W q s1 s2 s3 L R).head, (ch2Out W q s1 s2 s3 L R).right⟩
        : Cfg (QMW ⊕ Fin 5) ΓL) = roundGenIn W q s2 s3 L (f3Suf s1 s2 s3 R) := by
    have ht := advOut_tape W q s2 s3 L (List.replicate (s1 - s2) w ++ R)
    show (⟨roundTM.start, (advOut W q s2 s3 L (List.replicate (s1 - s2) w ++ R)).left,
        (advOut W q s2 s3 L (List.replicate (s1 - s2) w ++ R)).head,
        (advOut W q s2 s3 L (List.replicate (s1 - s2) w ++ R)).right⟩
          : Cfg (QMW ⊕ Fin 5) ΓL) = roundGenIn W q s2 s3 L (f3Suf s1 s2 s3 R)
    rw [ht.1, ht.2.1, ht.2.2]
    rfl
  exact seq_round (chain2TM W s1 s2 s3) roundTM (by rfl) (ch2In W q mir s1 L R)
    (chain2Steps W mir s1 s2) (ch2Out W q s1 s2 s3 L R) h1.1 h1.2 rfl
    (roundGenSteps W s2 s3) (roundGenOutC W q s2 s3 L (f3Suf s1 s2 s3 R))
    (by rw [hseam]; exact h2.1) (by rw [hseam]; exact h2.2)

/-! ### 10.1 三个状态**两两不同**（不是只算，是证）

镜像格里的值逐轮是 `mir → s1 → s2 → s3`。下面这条说：两个不同的值在镜像格里
对应的带子（同一 `roundMid` 前缀、任意后缀）不可能相等。 -/

/-- **镜像值不同 ⇒ 带子不同**：`encCellW` 在 `roundMid` 后面是单射。 -/
theorem mirror_states_ne (W q : ℕ) {v v' : ℕ} (hne : v ≠ v') (Z Z' : List ΓL) :
    roundMid W q ++ (encCellW W v ++ Z) ≠ roundMid W q ++ (encCellW W v' ++ Z') := by
  intro h
  have h1 : encCellW W v ++ Z = encCellW W v' ++ Z' := List.append_cancel_left h
  exact hne (encCellW_inj h1)

/-- **`5 / 3 / 1` 三个状态两两不同**（每条都以「镜像格 + 任意后缀」的形式说）。 -/
theorem states_531_distinct (W q : ℕ) (Z1 Z2 Z3 : List ΓL) :
    (roundMid W q ++ (encCellW W 5 ++ Z1) ≠ roundMid W q ++ (encCellW W 3 ++ Z2))
      ∧ (roundMid W q ++ (encCellW W 3 ++ Z2) ≠ roundMid W q ++ (encCellW W 1 ++ Z3))
      ∧ (roundMid W q ++ (encCellW W 5 ++ Z1) ≠ roundMid W q ++ (encCellW W 1 ++ Z3)) :=
  ⟨mirror_states_ne W q (by decide) Z1 Z2, mirror_states_ne W q (by decide) Z2 Z3,
    mirror_states_ne W q (by decide) Z1 Z3⟩

/-- 一轮 / 两台 `adv` 之后，镜像格确实写成了旧源值（逐字）：
`adv(5→3)` 出口镜像 = `5`，`adv(3→1)` 出口镜像 = `3`，最后一轮出口镜像 = `1`。 -/
theorem advOut_mirror (W q src c : ℕ) (L R : List ΓL) :
    (advOut W q src c L R).right
      = roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU c
          ++ (List.replicate (src - c) w ++ R)))) := rfl

theorem roundOut_mirror (W q src : ℕ) (L R : List ΓL) :
    (roundGenOut W q q src L R).right
      = roundMid W q ++ (encCellW W src ++ (s :: (Lookup.encU src ++ R))) := by
  rw [roundGenOut_right]
  rfl

/-- **三轮的镜像值就是 `5 / 3 / 1`**（第一轮 `mir ↦ 5`、第二轮 `5 ↦ 3`、第三轮 `3 ↦ 1`）。 -/
theorem three_round_mirrors (W q mir : ℕ) (L R : List ΓL) :
    (advOut W q 5 3 L R).right
        = roundMid W q ++ (encCellW W 5 ++ (s :: (Lookup.encU 3
            ++ (List.replicate (5 - 3) w ++ R))))
      ∧ (advOut W q 3 1 L (List.replicate (5 - 3) w ++ R)).right
        = roundMid W q ++ (encCellW W 3 ++ (s :: (Lookup.encU 1
            ++ (List.replicate (3 - 1) w ++ (List.replicate (5 - 3) w ++ R)))))
      ∧ (roundGenOut W q q 1 L (f3Suf 5 3 1 R)).right
        = roundMid W q ++ (encCellW W 1 ++ (s :: (Lookup.encU 1 ++ f3Suf 5 3 1 R))) :=
  ⟨advOut_mirror W q 5 3 L R, advOut_mirror W q 3 1 L _, roundOut_mirror W q 1 L _⟩

/-! ## 11. 真跑（`#eval`） -/

/-- 字母表里的符号名（`z=0 o=1 s=2 x=3 w=4 y=5 t=6`）。 -/
def sym (g : ΓL) : String :=
  if g = z then "z" else if g = o then "o" else if g = s then "s"
  else if g = x then "x" else if g = w then "w" else if g = (5 : ΓL) then "y" else "t"

def lst (l : List ΓL) : String := String.intercalate " " (l.map sym)

def showTape {Q : Type} (name : String) (c : Cfg Q ΓL) : IO Unit :=
  IO.println s!"{name} L=[{lst c.left.reverse}] <{sym c.head}> R=[{lst c.right}]"

-- 步数表：总步数 / 两台 adv / 最后一轮
#eval (full3Steps 8 0 5 3 1, advSteps 8 0 5, advSteps 8 5 3, roundGenSteps 8 3 1)
-- 步数上界：每轮（含交接）不超过 `R + 1` ⇒ 不超过 `5 × (R+1)`
#eval (5 * (roundGenSteps 8 0 5 + 1))

-- 第 1 轮出口（镜像应当 = 5，源段还是 5）
#eval showTape "round1 " (roundTM.run (roundGenSteps 8 0 5) (roundGenIn 8 1 0 5 [] [x]))
-- adv(5→3) 出口 = 第 2 轮入口（镜像 = 5、源段已改成 3、缓冲 w w）
#eval showTape "adv1   " ((advTM 8 5 3).run (advSteps 8 0 5) (advIn 8 1 0 5 [] [x]))
-- 第 2 轮跑完（镜像变成 3）
#eval showTape "round2 " (roundTM.run (roundGenSteps 8 5 3) (roundGenIn 8 1 5 3 [] [w, w, x]))
-- adv(3→1) 出口 = 第 3 轮入口（镜像 = 3、源段 = 1、缓冲四个 w）
#eval showTape "adv2   " ((chain2TM 8 5 3 1).run (chain2Steps 8 0 5 3) (ch2In 8 1 0 5 [] [x]))
-- 第 3 轮出口（镜像 = 1）
#eval showTape "round3 " ((full3TM 8 5 3 1).run (full3Steps 8 0 5 3 1) (f3In 8 1 0 5 [] [x]))
-- 出口确实是全机的接受态
#eval (decide (((full3TM 8 5 3 1).run (full3Steps 8 0 5 3 1) (f3In 8 1 0 5 [] [x])).state
  = (full3TM 8 5 3 1).accept))
-- 三个镜像格（`encCellW 8 v`）两两不同
#eval (decide (encCellW 8 5 ≠ encCellW 8 3), decide (encCellW 8 3 ≠ encCellW 8 1),
  decide (encCellW 8 5 ≠ encCellW 8 1))

/-- **带长不变**（硬要求）：`advTM` 入口与出口带长逐字相等。 -/
theorem adv_tape_len (W q mir src c : ℕ) (hqW : q + 2 ≤ W) (hmW : mir + 2 ≤ W)
    (hsW : src + 2 ≤ W) (hck : c < src) (L R : List ΓL) :
    PvsNP.T9.tapeLen (advOut W q src c L R) = PvsNP.T9.tapeLen (advIn W q mir src L R) := by
  have hmid : (roundMid W q).length = W := roundMid_length W q hqW
  have hc1 : (encCellW W mir).length = W := encCellW_length W mir hmW
  have hc2 : (encCellW W src).length = W := encCellW_length W src hsW
  have henc : (Lookup.encU src).length = src + 2 := by
    simp [Lookup.encU, List.length_append, List.length_replicate]
  have henc2 : (Lookup.encU c).length = c + 2 := by
    simp [Lookup.encU, List.length_append, List.length_replicate]
  have hsub : src - c + c = src := by omega
  have hlen1 : (roundGenIn W q mir src L R).right.length = 2 * W + 3 + src + R.length := by
    rw [roundGenIn_right]
    simp only [List.length_append, roundSuf, List.length_cons, hmid, hc1, henc]
    omega
  have hlen2 : (advOut W q src c L R).right.length = 2 * W + 3 + src + R.length := by
    simp only [advOut, List.length_append, List.length_cons, hmid, hc2, henc2,
      List.length_replicate]
    omega
  simp only [advIn, PvsNP.T9.tapeLen]
  rw [hlen2, hlen1]
  rfl

/-- **步数表（`W = 8`、源值 5 / 3 / 1）**：总 641 步。 -/
theorem full3Steps_8_5_3_1 : full3Steps 8 0 5 3 1 = 641 := by decide

end T9F
end PvsNP
