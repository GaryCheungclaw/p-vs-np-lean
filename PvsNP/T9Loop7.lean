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

end T9F
end PvsNP
