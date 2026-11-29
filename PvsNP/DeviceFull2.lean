import PvsNP.DeviceFull

/-!
# T23 · 消掉 `four_run` 的 `hNH₂`/`hNH₃` + 3 段版（2 接缝）

`DeviceFull.lean` 的 `four_run` 有两条显式前提：左半边复合机「沿途不停机」
（`hNH₂` 覆盖前两层、`hNH₃` 覆盖前三层）。本文件把它们机械化，并给出更紧的 3 段装配：

1. **`noHalt_seg`**（§1）：`M₁` 前 `n₁` 步不停机、第 `n₁` 步停机，`M₂` 从 `nextCfg` 入口起
   `n₂` 步不停机 ⇒ 分段机在 `n₁+1+n₂` 步内一直不停机。
   证明按 T20 给的路子分三段：`j ≤ n₁` 用 `segment_run_left` + `not_halted_inl`；
   `j = n₁+1+k` 用 `segment_run_to_M₂`（落 `encR (nextCfg …)`）+ `segment_run_right` + `halted_inr`。
2. **`four_run'`**（§2）：`hNH₂`/`hNH₃` 用 `noHalt_seg` 两次代入 ⇒ 无条件 4 段主定理。
3. **3 段版**（§3）：`threeTM = segment(segment(M₁,M₂),M₃)`，`three_run`（`n₁+n₂+n₃+2`，2 个接缝），
   并证与 4 段版落点一致（`four_run_prefix3`：4 段机跑前 3 段 = 3 段结果嵌进 4 段类型）。
   §语义：`prefixTM` 出口 `1^n` 直接接 `zoneTM2`（`prefix_zone_entry` 0 步），
   `shiftOneTM` 是冗余段 ⇒ 真接法是 3 段 2 接缝。
4. **`hsem_inst'`**（§4）：3 段机 fin 编码后的 `HSem` 实例（无 `hNH₂`/`hNH₃` 前提）。

判据：零 sorry/admit；公理 ⊆ {propext, Quot.sound, Classical.choice}；不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP
namespace DevFour

open TM

variable {Q₁ Q₂ Q₃ Q₄ : Type} [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Q₃] [DecidableEq Q₄]
  {Γ : Type} [DecidableEq Γ]

/-! ## 1. 分段机的「沿途不停机」机械化 -/

/-- `encR c` 的停机性 ⇔ `M₂` 在 `c` 上停机（`halted_inr` 的格局形）。 -/
theorem halted_encR (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (c : Cfg Q₂ Γ) :
    (DevStage.segmentTM M₁ M₂).halted (DevStage.encR c) ↔ M₂.halted c := by
  obtain ⟨s, l, a, r⟩ := c
  exact DevStage.halted_inr M₁ M₂ s l r a

/-- 前 `n₁+1` 步：左段跑满 + 1 步接缝 ⇒ 落到 `M₂` 的 `nextCfg` 入口。 -/
theorem segment_run_to_nextCfg (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (hblank : M₂.blank = M₁.blank)
    (n₁ : ℕ) (c₁ : Cfg Q₁ Γ)
    (h1 : ∀ j < n₁, ¬ M₁.halted (M₁.run j c₁)) (hn1 : M₁.halted (M₁.run n₁ c₁)) :
    (DevStage.segmentTM M₁ M₂).run (n₁ + 1) (DevStage.encL c₁)
      = DevStage.encR (nextCfg M₂.start (M₁.run n₁ c₁)) := by
  rw [DevStage.segment_run_to_M₂ M₁ M₂ hblank n₁ c₁ h1 hn1]
  obtain ⟨s, l, a, r⟩ := M₁.run n₁ c₁
  rfl

/-- **分段机沿途不停机**：`M₁` 前 `n₁` 步不停机、第 `n₁` 步停机；`M₂` 从 `nextCfg` 入口
起跑 `n₂` 步不停机 ⇒ 分段机在 `n₁+1+n₂` 步内一直不停机。 -/
theorem noHalt_seg (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (hblank : M₂.blank = M₁.blank)
    (n₁ n₂ : ℕ) (c₁ : Cfg Q₁ Γ)
    (h1 : ∀ j < n₁, ¬ M₁.halted (M₁.run j c₁)) (hn1 : M₁.halted (M₁.run n₁ c₁))
    (h2 : ∀ j < n₂, ¬ M₂.halted (M₂.run j (nextCfg M₂.start (M₁.run n₁ c₁)))) :
    ∀ j < n₁ + 1 + n₂,
      ¬ (DevStage.segmentTM M₁ M₂).halted ((DevStage.segmentTM M₁ M₂).run j (DevStage.encL c₁)) := by
  intro j hj
  by_cases hlt : j < n₁ + 1
  · -- 左段生涯：`j ≤ n₁`
    have hjle : j ≤ n₁ := by omega
    rw [DevStage.segment_run_left M₁ M₂ hblank j c₁
      (fun i hi => h1 i (lt_of_lt_of_le hi hjle))]
    exact DevStage.not_halted_inl M₁ M₂ _ _ _ _
  · -- 右段生涯：`j = n₁+1+k`，`k < n₂`
    set k := j - (n₁ + 1) with hkdef
    have hj_eq : j = n₁ + 1 + k := by omega
    have hk : k < n₂ := by omega
    rw [hj_eq, TM.run_add, segment_run_to_nextCfg M₁ M₂ hblank n₁ c₁ h1 hn1,
      DevStage.segment_run_right M₁ M₂ hblank k (nextCfg M₂.start (M₁.run n₁ c₁))]
    exact fun hh => h2 k hk ((halted_encR M₁ M₂ _).mp hh)

/-! ## 2. 无条件的 4 段主定理 -/

/-- **4 段主定理（无条件版）**：`hNH₂`/`hNH₃` 由 `noHalt_seg` 机械给出，其余同 `four_run`。 -/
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
  -- 层 2 的沿途不停机（消 `hNH₂`）
  have hNH₂ := noHalt_seg M₁ M₂ hb21 n₁ n₂ c₁ h1 hn1 h2
  -- 层 2 跑满 + 停机
  have h₂run : (DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)
      = DevStage.encR d₂ := chain2 M₁ M₂ hb21 n₁ n₂ c₁ d₂ h1 hn1 h2 hd₂
  have hh₂ : (DevStage.segmentTM M₁ M₂).halted
      ((DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)) := by
    rw [h₂run]
    exact (halted_encR M₁ M₂ d₂).mpr (by rw [← hd₂] at hn2; simpa [nextCfg] using hn2)
  -- 层 3 的 `h2`（起点换成层 2 的落点）
  have h3' : ∀ j < n₃, ¬ M₃.halted
      (M₃.run j (nextCfg M₃.start
        ((DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)))) := by
    intro j hj
    rw [h₂run]
    simpa [nextCfg, DevStage.encR] using h3 j hj
  -- 层 3 的沿途不停机（消 `hNH₃`）
  have hNH₃ : ∀ j < n₁ + 1 + n₂ + 1 + n₃,
      ¬ (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).halted
        ((DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).run j
          (DevStage.encL (DevStage.encL c₁))) :=
    noHalt_seg (DevStage.segmentTM M₁ M₂) M₃ hb32 (n₁ + 1 + n₂) n₃
      (DevStage.encL c₁) hNH₂ hh₂ h3'
  exact four_run M₁ M₂ M₃ M₄ hb21 hb32 hb43 n₁ n₂ n₃ n₄ c₁ d₂ d₃ d₄
    h1 hn1 h2 hn2 hd₂ h3 hn3 hd₃ h4 hd₄ hNH₂ hNH₃

/-! ## 3. 3 段版（2 接缝，`n₁+n₂+n₃+2`）

`prefixTM` 出口直接接 `zoneTM2`（`prefix_zone_entry` 0 步），`shiftOneTM` 是冗余段 ⇒
真接法是 3 段 2 接缝。`three_run` 给步数，`four_run_prefix3` 给与 4 段版的一致性。 -/

/-- **3 段机**：`segment(segment(M₁,M₂),M₃)`，状态 `((Q₁ ⊕ Q₂) ⊕ Q₃)`。 -/
def threeTM (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (M₃ : TM Q₃ Γ) : TM ((Q₁ ⊕ Q₂) ⊕ Q₃) Γ :=
  DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃

/-- **3 段主定理**：`n₁+n₂+n₃+2` 步（2 个 1 步接缝）。 -/
theorem three_run (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (M₃ : TM Q₃ Γ)
    (hb21 : M₂.blank = M₁.blank) (hb32 : M₃.blank = M₂.blank)
    (n₁ n₂ n₃ : ℕ) (c₁ : Cfg Q₁ Γ) (d₂ : Cfg Q₂ Γ) (d₃ : Cfg Q₃ Γ)
    (h1 : ∀ j < n₁, ¬ M₁.halted (M₁.run j c₁)) (hn1 : M₁.halted (M₁.run n₁ c₁))
    (h2 : ∀ j < n₂, ¬ M₂.halted (M₂.run j (nextCfg M₂.start (M₁.run n₁ c₁))))
    (hn2 : M₂.halted (M₂.run n₂ (nextCfg M₂.start (M₁.run n₁ c₁))))
    (hd₂ : d₂ = M₂.run n₂ (nextCfg M₂.start (M₁.run n₁ c₁)))
    (hd₃ : d₃ = M₃.run n₃ (nextCfg M₃.start d₂)) :
    (threeTM M₁ M₂ M₃).run (n₁ + n₂ + n₃ + 2) (DevStage.encL (DevStage.encL c₁))
      = DevStage.encR d₃ := by
  have hNH₂ := noHalt_seg M₁ M₂ hb21 n₁ n₂ c₁ h1 hn1 h2
  have h₂run : (DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)
      = DevStage.encR d₂ := chain2 M₁ M₂ hb21 n₁ n₂ c₁ d₂ h1 hn1 h2 hd₂
  have hh₂ : (DevStage.segmentTM M₁ M₂).halted
      ((DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)) := by
    rw [h₂run]
    exact (halted_encR M₁ M₂ d₂).mpr (by rw [← hd₂] at hn2; simpa [nextCfg] using hn2)
  rw [show n₁ + n₂ + n₃ + 2 = n₁ + 1 + n₂ + 1 + n₃ from by ring]
  refine nested_run M₁ M₂ M₃ hb32 (n₁ + 1 + n₂) n₃ (DevStage.encL c₁) d₃ hNH₂ hh₂ ?_
  rw [h₂run]
  simpa [nextCfg, DevStage.encR] using hd₃.symm

/-- **3 段 = 4 段前 3 段**（落点一致）：4 段机跑前 `n₁+n₂+n₃+2` 步，等于 3 段机结果
嵌进 4 段类型（`encL (encR d₃)`，状态 `Sum.inl (Sum.inr ·)`）。 -/
theorem four_run_prefix3 (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (M₃ : TM Q₃ Γ) (M₄ : TM Q₄ Γ)
    (hb21 : M₂.blank = M₁.blank) (hb32 : M₃.blank = M₂.blank) (hb43 : M₄.blank = M₃.blank)
    (n₁ n₂ n₃ : ℕ) (c₁ : Cfg Q₁ Γ) (d₂ : Cfg Q₂ Γ) (d₃ : Cfg Q₃ Γ)
    (h1 : ∀ j < n₁, ¬ M₁.halted (M₁.run j c₁)) (hn1 : M₁.halted (M₁.run n₁ c₁))
    (h2 : ∀ j < n₂, ¬ M₂.halted (M₂.run j (nextCfg M₂.start (M₁.run n₁ c₁))))
    (hn2 : M₂.halted (M₂.run n₂ (nextCfg M₂.start (M₁.run n₁ c₁))))
    (hd₂ : d₂ = M₂.run n₂ (nextCfg M₂.start (M₁.run n₁ c₁)))
    (h3 : ∀ j < n₃, ¬ M₃.halted (M₃.run j (nextCfg M₃.start d₂)))
    (hd₃ : d₃ = M₃.run n₃ (nextCfg M₃.start d₂)) :
    (fourTM M₁ M₂ M₃ M₄).run (n₁ + n₂ + n₃ + 2)
        (DevStage.encL (DevStage.encL (DevStage.encL c₁))) = DevStage.encL (DevStage.encR d₃) := by
  -- 层 3 的沿途不停机（同 `four_run'` 的两次 `noHalt_seg`）
  have hNH₂ := noHalt_seg M₁ M₂ hb21 n₁ n₂ c₁ h1 hn1 h2
  have h₂run : (DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)
      = DevStage.encR d₂ := chain2 M₁ M₂ hb21 n₁ n₂ c₁ d₂ h1 hn1 h2 hd₂
  have hh₂ : (DevStage.segmentTM M₁ M₂).halted
      ((DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)) := by
    rw [h₂run]
    exact (halted_encR M₁ M₂ d₂).mpr (by rw [← hd₂] at hn2; simpa [nextCfg] using hn2)
  have h3' : ∀ j < n₃, ¬ M₃.halted
      (M₃.run j (nextCfg M₃.start
        ((DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)))) := by
    intro j hj
    rw [h₂run]
    simpa [nextCfg, DevStage.encR] using h3 j hj
  have hNH₃ := noHalt_seg (DevStage.segmentTM M₁ M₂) M₃ hb32 (n₁ + 1 + n₂) n₃
    (DevStage.encL c₁) hNH₂ hh₂ h3'
  have hNH : ∀ j < n₁ + n₂ + n₃ + 2,
      ¬ (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).halted
        ((DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).run j
          (DevStage.encL (DevStage.encL c₁))) :=
    fun j hj => hNH₃ j (by omega)
  show (DevStage.segmentTM (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃) M₄).run
      (n₁ + n₂ + n₃ + 2) (DevStage.encL (DevStage.encL (DevStage.encL c₁))) = _
  rw [DevStage.segment_run_left (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃) M₄ hb43
    (n₁ + n₂ + n₃ + 2) (DevStage.encL (DevStage.encL c₁)) hNH]
  exact congrArg (DevStage.encL (Q₂ := Q₄))
    (three_run M₁ M₂ M₃ hb21 hb32 n₁ n₂ n₃ c₁ d₂ d₃ h1 hn1 h2 hn2 hd₂ hd₃)

end DevFour

/-! ## 4. 干净版 `HSem` 实例（3 段机 · fin 编码 · 无 `hNH`）

3 段机 `threeTM M₁ M₂ M₃` 状态是 `((Q₁ ⊕ Q₂) ⊕ Q₃)`；用 §1 的 `DevFin.finTM` 搬进
`Fin k` / `Fin K` 即满足 `HSem` 的 `TM (Fin k) (Fin K)` 形状。4 段嵌套的
`hNH₂`/`hNH₃` 已在 `four_run'`/`three_run` 内部消掉，本实例不再有该类前提。
其余字段（`Tp`/`tp`/`sim`/`bb`）仍由调用方给 —— 它们是 `DeviceLayer` 的字段，
不是本实例要证的数学内容。 -/

namespace DevInstance2

open Polynomial

variable {k K : ℕ} {Q Qb : Type} [DecidableEq Q] [DecidableEq Qb]

/-- **`hsem_inst'`**：3 段装配机（fin 编码）的 `HSem 0 (qFixed t)` 干净实例。 -/
theorem hsem_inst' (M₁ : TM Qb (Option Bool)) (M₂ : TM Qb (Option Bool))
    (M₃ : TM Qb (Option Bool))
    (eQ : ((Qb ⊕ Qb) ⊕ Qb) ≃ Fin k) (eΓ : Option Bool ≃ Fin K)
    (T : List Bool → ℕ) (B : TM Q (Option Bool)) (bb : ℕ → ℕ) (t : ℕ)
    (hflip : ∀ m : ℕ, ∀ s : List Bool, s.length = m →
      ((∃ t' : ℕ, B.run t' (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s)
        ↔ SelfRefSem.OtmAccept 0 s))
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK B m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (sim : Cfg (Fin k) (Fin K) → Cfg (Q ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, sim
      ((DevFin.finTM (DevFour.threeTM M₁ M₂ M₃) eQ eΓ).run (Tp x)
        ((DevFin.finTM (DevFour.threeTM M₁ M₂ M₃) eQ eΓ).init x))
      (EnumLoop.homeAt (EnumLoop.loopTM B).start
        (List.replicate ((DevInstance.qFixed t).eval x.length) false)))
    (hsim : ∀ (x : List Bool) (j : ℕ), sim
      ((DevFin.finTM (DevFour.threeTM M₁ M₂ M₃) eQ eΓ).run (Tp x + j)
        ((DevFin.finTM (DevFour.threeTM M₁ M₂ M₃) eQ eΓ).init x))
      ((EnumLoop.loopTM B).run j
        (EnumLoop.homeAt (EnumLoop.loopTM B).start
          (List.replicate ((DevInstance.qFixed t).eval x.length) false))))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Q ⊕ Fin 6) (Option Bool)), sim c c' →
      (c.state = (DevFin.finTM (DevFour.threeTM M₁ M₂ M₃) eQ eΓ).accept
        ↔ c'.state = (EnumLoop.loopTM B).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb ((DevInstance.qFixed t).eval x.length))
        ((DevInstance.qFixed t).eval x.length)) :
    SelfRefSem.HSem 0 (DevInstance.qFixed t)
      (DevFin.finTM (DevFour.threeTM M₁ M₂ M₃) eQ eΓ) T :=
  DevInstance.hsem_inst (DevFin.finTM (DevFour.threeTM M₁ M₂ M₃) eQ eΓ) T B bb t
    hflip hInner Tp tp hTp sim hpre hsim hacc hT

end DevInstance2

#print axioms PvsNP.DevFour.noHalt_seg
#print axioms PvsNP.DevFour.four_run'
#print axioms PvsNP.DevFour.three_run
#print axioms PvsNP.DevFour.four_run_prefix3
#print axioms PvsNP.DevInstance2.hsem_inst'

end PvsNP
