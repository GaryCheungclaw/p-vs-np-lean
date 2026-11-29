import PvsNP.DeviceFull

/-!
# T23 · 收口 `four_run` 的两条非停机前提（`hNH₂` / `hNH₃`），并给 3 段版

`DeviceFull.lean` 的 `four_run` 带两条显式前提：

* `hNH₂ : ∀ j < n₁+1+n₂, ¬ S₂.halted (S₂.run j (encL c₁))`，`S₂ = segmentTM M₁ M₂`；
* `hNH₃ : ∀ j < n₁+1+n₂+1+n₃, ¬ S₃.halted (S₃.run j (encL (encL c₁)))`，`S₃ = segmentTM S₂ M₃`。

本文件把它们机械化（`segment_noHalt`：`j ≤ n₁` 走 `segment_run_left` + `not_halted_inl`；
`j = n₁+1+k` 走 `segment_run_to_M₂` + `segment_run_right` + `halted_inr` + `k` 项的 `h2`），
于是：

1. `four_run'`：`hNH₂`/`hNH₃` 全消，无条件；
2. `three_run`：**3 段 2 接缝**（`n₁+n₂+n₃+2` 步）——`prefix_zone_entry` 说 `prefixTM` 落点
   带子逐字就是 `zoneTM2` 入口（0 步接缝），故 `shiftOneTM` 那段是冗余的；
3. `threeTM`：`segment(segment(prefixTM, zoneTM2), loopTM)`（去掉 `shiftOneTM`）；
4. `deviceLayer_inst'` / `hsem_inst'`：时间字段不再当假设给，而是**定义**成
   `Tp + LoopBudget`，段长由 `n₁+n₂+n₃+n₄+3` 的分解压（`hTp4`）。

判据：零 sorry/admit；公理 ⊆ {propext, Quot.sound, Classical.choice}。
-/

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace DevFourN

open TM
open PvsNP.DevFour (nextCfg fourTM)

variable {Q₁ Q₂ Q₃ Q₄ : Type}
  [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Q₃] [DecidableEq Q₄]
  {Γ : Type} [DecidableEq Γ]

/-! ## 1. 段内不停机：把「复合机沿途不停机」从各段的 `h1/h2` 推导出来 -/

omit [DecidableEq Γ] in
/-- **`segmentTM M₁ M₂` 沿途不停机**（`n₁` 步跑 `M₁` 到停机 + 1 步接缝 + `n₂` 步跑 `M₂`）。

三段拆分：
* `j ≤ n₁` ⇒ 在 `Sum.inl` 半边（`segment_run_left`），`not_halted_inl`；
* `j = n₁+1+k` ⇒ `segment_run_to_M₂` 后进 `Sum.inr` 半边（`segment_run_right`），
  `halted_inr` 转成 `M₂.halted`，`h2 k` 否掉。 -/
theorem segment_noHalt (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (hb : M₂.blank = M₁.blank)
    (n₁ n₂ : ℕ) (c₁ : Cfg Q₁ Γ)
    (h1 : ∀ j < n₁, ¬ M₁.halted (M₁.run j c₁))
    (hn : M₁.halted (M₁.run n₁ c₁))
    (h2 : ∀ j < n₂, ¬ M₂.halted (M₂.run j (nextCfg M₂.start (M₁.run n₁ c₁)))) :
    ∀ j < n₁ + 1 + n₂, ¬ (DevStage.segmentTM M₁ M₂).halted
      ((DevStage.segmentTM M₁ M₂).run j (DevStage.encL c₁)) := by
  intro j hj
  by_cases hj₁ : j ≤ n₁
  · rw [DevStage.segment_run_left M₁ M₂ hb j c₁
      (fun k hk => h1 k (lt_of_lt_of_le hk hj₁))]
    exact DevStage.not_halted_inl M₁ M₂ _ _ _ _
  · have hj' : n₁ + 1 ≤ j := by omega
    obtain ⟨k, rfl⟩ : ∃ k, j = n₁ + 1 + k := ⟨j - (n₁ + 1), by omega⟩
    have hk : k < n₂ := by omega
    rw [TM.run_add, DevStage.segment_run_to_M₂ M₁ M₂ hb n₁ c₁ h1 hn,
      DevStage.segment_run_right M₁ M₂ hb k]
    simp only [DevStage.encR]
    rw [DevStage.halted_inr]
    exact h2 k hk

/-! ## 2. 回填：`four_run'`（无条件版） -/

/-- **4 段主定理（无条件版）**：`hNH₂`/`hNH₃` 由 `segment_noHalt` 自动给出。 -/
theorem four_run' (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (M₃ : TM Q₃ Γ) (M₄ : TM Q₄ Γ)
    (hb21 : M₂.blank = M₁.blank) (hb32 : M₃.blank = M₂.blank) (hb43 : M₄.blank = M₃.blank)
    (n₁ n₂ n₃ n₄ : ℕ) (c₁ : Cfg Q₁ Γ) (d₂ : Cfg Q₂ Γ) (d₃ : Cfg Q₃ Γ) (d₄ : Cfg Q₄ Γ)
    (h1 : ∀ j < n₁, ¬ M₁.halted (M₁.run j c₁)) (hn1 : M₁.halted (M₁.run n₁ c₁))
    (h2 : ∀ j < n₂, ¬ M₂.halted (M₂.run j (nextCfg M₂.start (M₁.run n₁ c₁))))
    (hn2 : M₂.halted (M₂.run n₂ (nextCfg M₂.start (M₁.run n₁ c₁))))
    (hd₂ : d₂ = M₂.run n₂ (nextCfg M₂.start (M₁.run n₁ c₁)))
    (h3 : ∀ j < n₃, ¬ M₃.halted (M₃.run j (nextCfg M₃.start d₂)))
    (hn3 : M₃.halted (M₃.run n₃ (nextCfg M₃.start d₂)))
    (hd₃ : d₃ = M₃.run n₃ (nextCfg M₃.start d₂))
    (h4 : ∀ j < n₄, ¬ M₄.halted (M₄.run j (nextCfg M₄.start d₃)))
    (hd₄ : d₄ = M₄.run n₄ (nextCfg M₄.start d₃)) :
    (fourTM M₁ M₂ M₃ M₄).run (n₁ + n₂ + n₃ + n₄ + 3)
        (DevStage.encL (DevStage.encL (DevStage.encL c₁))) = DevStage.encR d₄ := by
  have h₂run : (DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)
      = DevStage.encR d₂ := DevFour.chain2 M₁ M₂ hb21 n₁ n₂ c₁ d₂ h1 hn1 h2 hd₂
  have hh₂ : (DevStage.segmentTM M₁ M₂).halted
      ((DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)) := by
    rw [h₂run]
    exact (DevStage.halted_inr M₁ M₂ d₂.state d₂.left d₂.right d₂.head).mpr
      (by rw [← hd₂] at hn2; simpa [nextCfg] using hn2)
  have hNH₂ : ∀ j < n₁ + 1 + n₂,
      ¬ (DevStage.segmentTM M₁ M₂).halted
        ((DevStage.segmentTM M₁ M₂).run j (DevStage.encL c₁)) :=
    segment_noHalt M₁ M₂ hb21 n₁ n₂ c₁ h1 hn1 h2
  have hNH₃ : ∀ j < n₁ + 1 + n₂ + 1 + n₃,
      ¬ (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).halted
        ((DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).run j
          (DevStage.encL (DevStage.encL c₁))) := by
    refine segment_noHalt (DevStage.segmentTM M₁ M₂) M₃ hb32 (n₁ + 1 + n₂) n₃
      (DevStage.encL c₁) hNH₂ hh₂ ?_
    intro j hj
    rw [h₂run]
    simp only [DevStage.encR]
    exact h3 j hj
  exact DevFour.four_run M₁ M₂ M₃ M₄ hb21 hb32 hb43 n₁ n₂ n₃ n₄ c₁ d₂ d₃ d₄
    h1 hn1 h2 hn2 hd₂ h3 hn3 hd₃ h4 hd₄ hNH₂ hNH₃

/-! ## 3. 3 段版：`segment(segment(M₁, M₂), M₃)`，2 个接缝 ⇒ `n₁+n₂+n₃+2` 步

`prefix_zone_entry` 已证：`prefixTM` 的落点带子（`n ≥ 1`）逐字就是 `zoneTM2` 的入口带子，
只差状态那格 ⇒ 「前缀 → 区段」是 **0 步接缝**，`shiftOneTM` 段在链上冗余。
`threeTM` 就是去掉它的结构机；`three_run` 是它的通用运行定理。 -/

/-- **3 段运行**：`n₁ + n₂ + n₃ + 2` 步（2 个 1 步接缝）。 -/
theorem three_run (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (M₃ : TM Q₃ Γ)
    (hb21 : M₂.blank = M₁.blank) (hb32 : M₃.blank = M₂.blank)
    (n₁ n₂ n₃ : ℕ) (c₁ : Cfg Q₁ Γ) (d₂ : Cfg Q₂ Γ) (d₃ : Cfg Q₃ Γ)
    (h1 : ∀ j < n₁, ¬ M₁.halted (M₁.run j c₁)) (hn1 : M₁.halted (M₁.run n₁ c₁))
    (h2 : ∀ j < n₂, ¬ M₂.halted (M₂.run j (nextCfg M₂.start (M₁.run n₁ c₁))))
    (hn2 : M₂.halted (M₂.run n₂ (nextCfg M₂.start (M₁.run n₁ c₁))))
    (hd₂ : d₂ = M₂.run n₂ (nextCfg M₂.start (M₁.run n₁ c₁)))
    (_h3 : ∀ j < n₃, ¬ M₃.halted (M₃.run j (nextCfg M₃.start d₂)))
    (hd₃ : d₃ = M₃.run n₃ (nextCfg M₃.start d₂)) :
    (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).run (n₁ + n₂ + n₃ + 2)
        (DevStage.encL (DevStage.encL c₁)) = DevStage.encR d₃ := by
  have h₂run : (DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)
      = DevStage.encR d₂ := DevFour.chain2 M₁ M₂ hb21 n₁ n₂ c₁ d₂ h1 hn1 h2 hd₂
  have hh₂ : (DevStage.segmentTM M₁ M₂).halted
      ((DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)) := by
    rw [h₂run]
    exact (DevStage.halted_inr M₁ M₂ d₂.state d₂.left d₂.right d₂.head).mpr
      (by rw [← hd₂] at hn2; simpa [nextCfg] using hn2)
  have hNH₂ : ∀ j < n₁ + 1 + n₂,
      ¬ (DevStage.segmentTM M₁ M₂).halted
        ((DevStage.segmentTM M₁ M₂).run j (DevStage.encL c₁)) :=
    segment_noHalt M₁ M₂ hb21 n₁ n₂ c₁ h1 hn1 h2
  have hnest := DevFour.nested_run M₁ M₂ M₃ hb32 (n₁ + 1 + n₂) n₃
    (DevStage.encL c₁) d₃ hNH₂ hh₂ ?_
  · rw [show n₁ + n₂ + n₃ + 2 = (n₁ + 1 + n₂) + 1 + n₃ from by ring]
    exact hnest
  · rw [h₂run]
    simp only [DevStage.encR]
    exact hd₃.symm

/-- **3 段结构机**：`segment(segment(prefixTM, zoneTM2), loopTM)`——去掉 `shiftOneTM` 的冗余段。

（与 `demoTM` 一样是**结构装配**：各段入口带子由 `nextCfg` 传；语义串接见 `three_run`。） -/
def threeTM {Q Qb : Type} [DecidableEq Q] [DecidableEq Qb] (q : Q) (t : ℕ)
    (B : TM Qb (Option Bool)) :
    TM (((Q ⊕ DevPrefix.PS) ⊕ (Q ⊕ CandZone.WS)) ⊕ (Qb ⊕ Fin 6)) (Option Bool) :=
  DevStage.segmentTM (DevStage.segmentTM (DevPrefix.prefixTM q) (ZoneCtl2.zoneTM2 t q))
    (EnumLoop.loopTM B)

/-- 3 段机的步数就是 `n₁+n₂+n₃+2`；与 4 段版（`+3`）差一个接缝，
差的正是 `shiftOneTM` 那段的接缝（其段长取 0 时仍多一个 1 步接缝）。 -/
theorem three_steps (n₁ n₂ n₃ : ℕ) : n₁ + n₂ + n₃ + 2 = (n₁ + 1 + n₂) + 1 + n₃ := by ring

/-! ## 4. 具体实例（无条件版）：时间字段改成定义，段长由 4 段步数分解给出 -/

namespace DevInstN

open Polynomial

variable {k K : ℕ} {Q : Type} [DecidableEq Q]

/-- 时间函数 `T := Tp + LoopBudget`（定义，不是假设）。 -/
noncomputable def Tfour (Tp : List Bool → ℕ) (bb : ℕ → ℕ) (t : ℕ) : List Bool → ℕ :=
  fun x => Tp x +
    HSemAssembly.LoopBudget (bb ((DevInstance.qFixed t).eval x.length))
      ((DevInstance.qFixed t).eval x.length)

/-- **4 段步数落到时间函数**：`Tfour` 的值逐字 = `n₁+n₂+n₃+n₄+3` + 环预算
（这就是 `four_run'` 的步数进 `DeviceLayer.T` 的接口）。 -/
theorem Tfour_steps (Tp : List Bool → ℕ) (bb : ℕ → ℕ) (t : ℕ)
    (n₁ n₂ n₃ n₄ : List Bool → ℕ)
    (hTp4 : ∀ x : List Bool, Tp x = n₁ x + n₂ x + n₃ x + n₄ x + 3) (x : List Bool) :
    Tfour Tp bb t x = (n₁ x + n₂ x + n₃ x + n₄ x + 3) +
      HSemAssembly.LoopBudget (bb ((DevInstance.qFixed t).eval x.length))
        ((DevInstance.qFixed t).eval x.length) := by
  simp only [Tfour, hTp4 x]

/-- **`deviceLayer_inst'`**：`T` 用 `Tfour`，`hT` 不再当假设；步数与时间的对应见
`Tfour_steps`（`hTp4` 那条）。其余字段照 `deviceLayer_inst`。 -/
theorem deviceLayer_inst' (M : TM (Fin k) (Fin K)) (B : TM Q (Option Bool)) (bb : ℕ → ℕ)
    (t : ℕ) (hInner : ∀ m : ℕ, EnumLoop.InnerOK B m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (sim : Cfg (Fin k) (Fin K) → Cfg (Q ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, sim (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM B).start
        (List.replicate ((DevInstance.qFixed t).eval x.length) false)))
    (hsim : ∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
      ((EnumLoop.loopTM B).run j
        (EnumLoop.homeAt (EnumLoop.loopTM B).start
          (List.replicate ((DevInstance.qFixed t).eval x.length) false))))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Q ⊕ Fin 6) (Option Bool)), sim c c' →
      (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM B).accept)) :
    HSemAssembly.DeviceLayer M (Tfour Tp bb t) B (DevInstance.qFixed t) bb :=
  DevInstance.deviceLayer_inst M (Tfour Tp bb t) B bb t hInner Tp tp hTp sim hpre hsim hacc
    (fun _ => rfl)

/-- **`hsem_inst'`**：同上，再套 `hsem_from_param`。 -/
theorem hsem_inst' (M : TM (Fin k) (Fin K)) (B : TM Q (Option Bool)) (bb : ℕ → ℕ)
    (t : ℕ)
    (hflip : ∀ m : ℕ, ∀ s : List Bool, s.length = m →
      ((∃ t' : ℕ, B.run t' (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s)
        ↔ SelfRefSem.OtmAccept 0 s))
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK B m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (sim : Cfg (Fin k) (Fin K) → Cfg (Q ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, sim (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM B).start
        (List.replicate ((DevInstance.qFixed t).eval x.length) false)))
    (hsim : ∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
      ((EnumLoop.loopTM B).run j
        (EnumLoop.homeAt (EnumLoop.loopTM B).start
          (List.replicate ((DevInstance.qFixed t).eval x.length) false))))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Q ⊕ Fin 6) (Option Bool)), sim c c' →
      (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM B).accept)) :
    SelfRefSem.HSem 0 (DevInstance.qFixed t) M (Tfour Tp bb t) :=
  DevInstance.hsem_inst M (Tfour Tp bb t) B bb t hflip hInner Tp tp hTp sim hpre hsim hacc
    (fun _ => rfl)

end DevInstN

end DevFourN

#print axioms PvsNP.DevFourN.segment_noHalt
#print axioms PvsNP.DevFourN.four_run'
#print axioms PvsNP.DevFourN.three_run
#print axioms PvsNP.DevFourN.DevInstN.Tfour_steps
#print axioms PvsNP.DevFourN.DevInstN.deviceLayer_inst'
#print axioms PvsNP.DevFourN.DevInstN.hsem_inst'

end PvsNP
