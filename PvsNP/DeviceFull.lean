import PvsNP.DeviceLayerInst

/-!
# T20 · 四段嵌套设备机装配（`DeviceLayer` 实例收口）

`DeviceLayerInst.lean` 已交付：前缀机 `prefixTM`、codec 引擎（`encode_run`/`sim_run`）、
两相位分段机 `segmentTM`（1 步接缝）、参数版装配。本文件收口 `NOTES_T17_DEVICE.md §5` 的 4 件：

1. **Fin 嵌入**（§1）：给定状态/字母表到 `Fin k` / `Fin K` 的等价，把 `TM Q Γ` 搬到
   `TM (Fin k) (Fin K)`，并证单步同步 ⇒ 全轨迹同步（`finEnc_run`）。Fintype 版给 `finTM_of_fintype`。
2. **4 段嵌套**（§3）：`fourTM = segment(segment(segment(M₁,M₂),M₃),M₄)`，链式定理
   `chain2`（2 段）、`nested_run`（嵌套 1 层）、`four_run`（4 段，总步数 `n₁+n₂+n₃+n₄+3`）。
3. **非停机事实**（§2）：`prefixTM` 的 `p1/w/back`、`shiftOneTM` 的 `p1/c/back` 全非停机。
4. **接缝步数**（§3）：`segment_seam` 是 1 步，4 段 = 3 个接缝 ⇒ `+3`（`four_run` 的步数已含）。

§4 给固定 `t`、`q := X + C (2(t+1))` 的具体实例 `deviceLayer_inst` / `hsem_inst`
（`q.eval n = n + 2(t+1)` 作为已证事实 `qFixed_eval`）。

判据：零 sorry/admit；公理 ⊆ {propext, Quot.sound, Classical.choice}。
-/

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace DevFin

open TM

/-! ## 1. Fin 嵌入：`TM Q Γ → TM (Fin k) (Fin K)`

状态/字母表各给一个到 `Fin _` 的等价 `eQ`、`eΓ`；转移表逐项搬运。
格局编码 `finEnc` 把带子逐格映射。单步同步（`finTM_step`）⇒ 全轨迹（`finEnc_run`）。
-/

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-- 状态/字母表搬到 `Fin k` / `Fin K` 的同一台机。 -/
def finTM (M : TM Q Γ) {k K : ℕ} (eQ : Q ≃ Fin k) (eΓ : Γ ≃ Fin K) : TM (Fin k) (Fin K) where
  start := eQ M.start
  accept := eQ M.accept
  reject := eQ M.reject
  blank := eΓ M.blank
  inp b := eΓ (M.inp b)
  δ s a :=
    let p := M.δ (eQ.symm s) (eΓ.symm a)
    (eQ p.1, eΓ p.2.1, p.2.2)

/-- 格局编码（带子逐格 `eΓ`）。 -/
def finEnc {k K : ℕ} (eQ : Q ≃ Fin k) (eΓ : Γ ≃ Fin K) (c : Cfg Q Γ) : Cfg (Fin k) (Fin K) :=
  ⟨eQ c.state, c.left.map eΓ, eΓ c.head, c.right.map eΓ⟩

/-- 停机性在编码下不变。 -/
theorem finTM_halted_iff (M : TM Q Γ) {k K : ℕ} (eQ : Q ≃ Fin k) (eΓ : Γ ≃ Fin K)
    (c : Cfg Q Γ) :
    (finTM M eQ eΓ).halted (finEnc eQ eΓ c) ↔ M.halted c := by
  simp only [TM.halted, finTM, finEnc, eQ.injective.eq_iff]

/-- `move` 与编码交换（只需 `finTM.blank = eΓ M.blank`，定义即此）。 -/
theorem finTM_move (M : TM Q Γ) {k K : ℕ} (eQ : Q ≃ Fin k) (eΓ : Γ ≃ Fin K)
    (s : Q) (l r : List Γ) (a : Γ) (d : Dir) :
    (finTM M eQ eΓ).move (eQ s) (l.map eΓ) (eΓ a) (r.map eΓ) d
      = finEnc eQ eΓ (M.move s l a r d) := by
  cases d <;> cases l <;> cases r <;> simp [TM.move, finEnc, finTM, List.map_cons]

/-- **单步同步**：`step (enc c) = enc (step c)`。 -/
theorem finTM_step (M : TM Q Γ) {k K : ℕ} (eQ : Q ≃ Fin k) (eΓ : Γ ≃ Fin K)
    (c : Cfg Q Γ) :
    (finTM M eQ eΓ).step (finEnc eQ eΓ c) = finEnc eQ eΓ (M.step c) := by
  obtain ⟨s, l, a, r⟩ := c
  by_cases hh : M.halted ⟨s, l, a, r⟩
  · have hh' : (finTM M eQ eΓ).halted (finEnc eQ eΓ ⟨s, l, a, r⟩) :=
      (finTM_halted_iff M eQ eΓ _).mpr hh
    rw [TM.step_of_halted _ hh', TM.step_of_halted _ hh]
  · have hh' : ¬ (finTM M eQ eΓ).halted (finEnc eQ eΓ ⟨s, l, a, r⟩) :=
      fun hx => hh ((finTM_halted_iff M eQ eΓ _).mp hx)
    rw [TM.step, if_neg hh', TM.step, if_neg hh]
    simpa [finEnc, finTM] using
      finTM_move M eQ eΓ (M.δ s a).1 l r (M.δ s a).2.1 (M.δ s a).2.2

/-- 初始形同步。 -/
theorem finEnc_init (M : TM Q Γ) {k K : ℕ} (eQ : Q ≃ Fin k) (eΓ : Γ ≃ Fin K)
    (x : List Bool) :
    finEnc eQ eΓ (M.init x) = (finTM M eQ eΓ).init x := by
  cases x with
  | nil => rfl
  | cons b bs => simp [TM.init, finEnc, finTM, List.map_map]

/-- **全轨迹同步**：`run n (init x)` 的编码逐字成立（`DevCodec.encode_run_init` 直接套）。 -/
theorem finEnc_run (M : TM Q Γ) {k K : ℕ} (eQ : Q ≃ Fin k) (eΓ : Γ ≃ Fin K)
    (x : List Bool) (n : ℕ) :
    (finTM M eQ eΓ).run n ((finTM M eQ eΓ).init x) = finEnc eQ eΓ (M.run n (M.init x)) :=
  DevCodec.encode_run_init M (finTM M eQ eΓ) (finEnc eQ eΓ)
    (finTM_step M eQ eΓ) (finEnc_init M eQ eΓ) x n

/-- 接受性在编码下不变（`DeviceLayer.hacc` 的形状）。 -/
theorem finTM_accept_iff (M : TM Q Γ) {k K : ℕ} (eQ : Q ≃ Fin k) (eΓ : Γ ≃ Fin K)
    (c : Cfg Q Γ) :
    (c.state = M.accept) ↔ ((finEnc eQ eΓ c).state = (finTM M eQ eΓ).accept) := by
  show c.state = M.accept ↔ eQ c.state = eQ M.accept
  exact eQ.injective.eq_iff.symm

/-- **Fintype 版**：状态/字母表有限（`Γ = Option Bool` 时 `K = 2`）就直接编到 `Fin _`。 -/
noncomputable def finTM_of_fintype (M : TM Q Γ) [Fintype Q] [Fintype Γ] :
    TM (Fin (Fintype.card Q)) (Fin (Fintype.card Γ)) :=
  finTM M (Fintype.equivFin Q) (Fintype.equivFin Γ)

end DevFin

/-! ## 2. 非停机事实（`segment_step_inl` 的前提）

`prefixTM q` 的停机态是 `Sum.inl q`（accept）与 `Sum.inr PS.rej`（reject）；
`shiftOneTM q` 同形。于是内部态 `p1 / w / back / c v` 全非停机。 -/

namespace DevNoHalt

open TM

variable {Q : Type} [DecidableEq Q]

omit [DecidableEq Q] in
theorem prefix_p1 (q : Q) (l r : List (Option Bool)) (a : Option Bool) :
    ¬ (DevPrefix.prefixTM q).halted ⟨Sum.inr DevPrefix.PS.p1, l, a, r⟩ := by
  rintro (h | h)
  · exact Sum.inr_ne_inl h
  · have := Sum.inr.inj h
    cases this

omit [DecidableEq Q] in
theorem prefix_w (q : Q) (l r : List (Option Bool)) (a : Option Bool) :
    ¬ (DevPrefix.prefixTM q).halted ⟨Sum.inr DevPrefix.PS.w, l, a, r⟩ := by
  rintro (h | h)
  · exact Sum.inr_ne_inl h
  · have := Sum.inr.inj h
    cases this

omit [DecidableEq Q] in
theorem prefix_back (q : Q) (l r : List (Option Bool)) (a : Option Bool) :
    ¬ (DevPrefix.prefixTM q).halted ⟨Sum.inr DevPrefix.PS.back, l, a, r⟩ := by
  rintro (h | h)
  · exact Sum.inr_ne_inl h
  · have := Sum.inr.inj h
    cases this

omit [DecidableEq Q] in
theorem shift_p1 (q : Q) (l r : List (Option Bool)) (a : Option Bool) :
    ¬ (ShiftOne.shiftOneTM q).halted ⟨Sum.inr ShiftOne.WS.p1, l, a, r⟩ := by
  rintro (h | h)
  · exact Sum.inr_ne_inl h
  · have := Sum.inr.inj h
    cases this

omit [DecidableEq Q] in
theorem shift_c (q : Q) (v : Option Bool) (l r : List (Option Bool)) (a : Option Bool) :
    ¬ (ShiftOne.shiftOneTM q).halted ⟨Sum.inr (ShiftOne.WS.c v), l, a, r⟩ := by
  rintro (h | h)
  · exact Sum.inr_ne_inl h
  · have := Sum.inr.inj h
    cases this

omit [DecidableEq Q] in
theorem shift_back (q : Q) (l r : List (Option Bool)) (a : Option Bool) :
    ¬ (ShiftOne.shiftOneTM q).halted ⟨Sum.inr ShiftOne.WS.back, l, a, r⟩ := by
  rintro (h | h)
  · exact Sum.inr_ne_inl h
  · have := Sum.inr.inj h
    cases this

end DevNoHalt

/-! ## 3. 4 段嵌套装配

`segmentTM` 的接缝 **1 步**（`segment_seam`）。把四段
`segment(segment(segment(M₁,M₂),M₃),M₄)` 逐步算出：每段后 +1 步 ⇒ 总步数 `n₁+n₂+n₃+n₄+3`。

* `nextCfg`：段间重贴后的下一段入口（带子取前段结果，只换状态那个「起点」）；
* `chain2`：两段（`n₁ + 1 + n₂` 步）—— 4 段的每一层都是它（左半边复合机当一台机用）；
* `nested_run`：嵌套一层（左半边显式是 `segmentTM`，`chain2` 的展开形）；
* `four_run`：4 段（`n₁+n₂+n₃+n₄+3`）；
* `demoTM`：真实四段机 `segment(segment(segment(prefixTM, shiftOneTM), zoneTM2), loopTM)`。

左半边复合机的「沿途不停机」假设（`hNH₂`/`hNH₃`）留作显式前提：它由 §2 的逐态事实 +
「前段状态一直是 `Sum.inl`」的轨迹归纳给出（见 `NOTES_T20_DEVICEFULL.md`）。 -/

namespace DevFour

open TM

variable {Q₁ Q₂ Q₃ Q₄ : Type} [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Q₃] [DecidableEq Q₄]
  {Γ : Type} [DecidableEq Γ]

/-- 段间重贴后的下一段入口：状态换成新起点 `s`，带子逐字照搬。 -/
def nextCfg {Q Q' Γ : Type} (s : Q') (c : Cfg Q Γ) : Cfg Q' Γ :=
  ⟨s, c.left, c.head, c.right⟩

/-- **两段**：`n₁` 步跑完 `M₁`（停机）→ 1 步接缝 → `n₂` 步跑 `M₂`。 -/
theorem chain2 (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (hb : M₂.blank = M₁.blank)
    (n₁ n₂ : ℕ) (c₁ : Cfg Q₁ Γ) (d₂ : Cfg Q₂ Γ)
    (h1 : ∀ j < n₁, ¬ M₁.halted (M₁.run j c₁)) (hn1 : M₁.halted (M₁.run n₁ c₁))
    (h2 : ∀ j < n₂, ¬ M₂.halted (M₂.run j (nextCfg M₂.start (M₁.run n₁ c₁))))
    (hd₂ : d₂ = M₂.run n₂ (nextCfg M₂.start (M₁.run n₁ c₁))) :
    (DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁) = DevStage.encR d₂ := by
  simp only [nextCfg] at h2 hd₂ ⊢
  rw [show n₁ + 1 + n₂ = (n₁ + 1) + n₂ from rfl, TM.run_add,
    DevStage.segment_run_to_M₂ M₁ M₂ hb n₁ c₁ h1 hn1]
  rw [DevStage.segment_run_right M₁ M₂ hb n₂ _, hd₂]

/-- **嵌套一层**：左半边 `segmentTM M₁ M₂` 跑 `n` 步到停机 → 1 步接缝 → `M₃` 跑 `m` 步。 -/
theorem nested_run (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (M₃ : TM Q₃ Γ) (hb : M₃.blank = M₂.blank)
    (n m : ℕ) (c : Cfg (Q₁ ⊕ Q₂) Γ) (d : Cfg Q₃ Γ)
    (hNH : ∀ j < n, ¬ (DevStage.segmentTM M₁ M₂).halted
      ((DevStage.segmentTM M₁ M₂).run j c))
    (hH : (DevStage.segmentTM M₁ M₂).halted ((DevStage.segmentTM M₁ M₂).run n c))
    (hrun : M₃.run m (nextCfg M₃.start ((DevStage.segmentTM M₁ M₂).run n c)) = d) :
    (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).run (n + 1 + m) (DevStage.encL c)
      = DevStage.encR d := by
  simp only [nextCfg] at hrun ⊢
  rw [show n + 1 + m = (n + 1) + m from rfl, TM.run_add,
    DevStage.segment_run_to_M₂ (DevStage.segmentTM M₁ M₂) M₃ hb n c hNH hH]
  rw [DevStage.segment_run_right (DevStage.segmentTM M₁ M₂) M₃ hb m _, hrun]

/-- **4 段嵌套机**。 -/
def fourTM (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (M₃ : TM Q₃ Γ) (M₄ : TM Q₄ Γ) :
    TM (((Q₁ ⊕ Q₂) ⊕ Q₃) ⊕ Q₄) Γ :=
  DevStage.segmentTM (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃) M₄

/-- **4 段主定理**：`n₁+n₂+n₃+n₄+3` 步（3 个 1 步接缝）。 -/
theorem four_run (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) (M₃ : TM Q₃ Γ) (M₄ : TM Q₄ Γ)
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
    (hd₄ : d₄ = M₄.run n₄ (nextCfg M₄.start d₃))
    (hNH₂ : ∀ j < n₁ + 1 + n₂,
      ¬ (DevStage.segmentTM M₁ M₂).halted ((DevStage.segmentTM M₁ M₂).run j (DevStage.encL c₁)))
    (hNH₃ : ∀ j < n₁ + 1 + n₂ + 1 + n₃,
      ¬ (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).halted
        ((DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).run j
          (DevStage.encL (DevStage.encL c₁)))) :
    (fourTM M₁ M₂ M₃ M₄).run (n₁ + n₂ + n₃ + n₄ + 3)
        (DevStage.encL (DevStage.encL (DevStage.encL c₁))) = DevStage.encR d₄ := by
  -- 层 2：`M₁` + 接缝 + `M₂`
  have h₂run : (DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)
      = DevStage.encR d₂ := chain2 M₁ M₂ hb21 n₁ n₂ c₁ d₂ h1 hn1 h2 hd₂
  -- 层 2 停机（`Sum.inr` 半边 ⇒ 看 `M₂`）
  have hh₂ : (DevStage.segmentTM M₁ M₂).halted
      ((DevStage.segmentTM M₁ M₂).run (n₁ + 1 + n₂) (DevStage.encL c₁)) := by
    rw [h₂run]
    exact (DevStage.halted_inr M₁ M₂ d₂.state d₂.left d₂.right d₂.head).mpr
      (by rw [← hd₂] at hn2; simpa [nextCfg] using hn2)
  -- 层 3：`S₂` 当一台机 + 接缝 + `M₃`
  have h₃run : (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).run
      (n₁ + 1 + n₂ + 1 + n₃) (DevStage.encL (DevStage.encL c₁)) = DevStage.encR d₃ := by
    refine chain2 (DevStage.segmentTM M₁ M₂) M₃ hb32 (n₁ + 1 + n₂) n₃
      (DevStage.encL c₁) d₃ hNH₂ hh₂ ?_
      (by rw [h₂run]; simp only [nextCfg, DevStage.encR]; exact hd₃)
    intro j hj
    rw [h₂run]
    simp only [DevStage.encR]
    exact h3 j hj
  have hh₃ : (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).halted
      ((DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃).run
        (n₁ + 1 + n₂ + 1 + n₃) (DevStage.encL (DevStage.encL c₁))) := by
    rw [h₃run]
    exact (DevStage.halted_inr (DevStage.segmentTM M₁ M₂) M₃ d₃.state d₃.left d₃.right d₃.head).mpr
      (by rw [← hd₃] at hn3; simpa [nextCfg] using hn3)
  -- 层 4：`S₃` 当一台机 + 接缝 + `M₄`
  have h₄run : (fourTM M₁ M₂ M₃ M₄).run
      (n₁ + 1 + n₂ + 1 + n₃ + 1 + n₄)
        (DevStage.encL (DevStage.encL (DevStage.encL c₁))) = DevStage.encR d₄ := by
    refine chain2 (DevStage.segmentTM (DevStage.segmentTM M₁ M₂) M₃) M₄ hb43
      (n₁ + 1 + n₂ + 1 + n₃) n₄ (DevStage.encL (DevStage.encL c₁)) d₄ hNH₃ hh₃ ?_
      (by rw [h₃run]; simp only [nextCfg, DevStage.encR]; exact hd₄)
    intro j hj
    rw [h₃run]
    simp only [DevStage.encR]
    exact h4 j hj
  rw [show n₁ + n₂ + n₃ + n₄ + 3 = n₁ + 1 + n₂ + 1 + n₃ + 1 + n₄ from by ring]
  exact h₄run

/-- **真实四段机**：`segment(segment(segment(prefixTM, shiftOneTM), zoneTM2), loopTM)`。
（前缀/迁移/区段的语义串接见 NOTES：本机是结构装配，各段入口带子由 `nextCfg` 传。） -/
def demoTM {Q Qb : Type} [DecidableEq Q] [DecidableEq Qb] (q : Q) (t : ℕ)
    (B : TM Qb (Option Bool)) :
    TM ((((Q ⊕ DevPrefix.PS) ⊕ (Q ⊕ ShiftOne.WS)) ⊕ (Q ⊕ CandZone.WS)) ⊕ (Qb ⊕ Fin 6))
      (Option Bool) :=
  fourTM (DevPrefix.prefixTM q) (ShiftOne.shiftOneTM q) (ZoneCtl2.zoneTM2 t q)
    (EnumLoop.loopTM B)

end DevFour

/-! ## 4. 具体实例：`q := X + C (2(t+1))`

固定 `t`、取 `q := X + C (2(t+1))`，则 `q.eval n = n + 2(t+1)`（`qFixed_eval`）。
把它喂进参数版装配（`DevLayer.deviceLayer_param` / `hsem_from_param`）即得
`deviceLayer_inst` / `hsem_inst` —— 机器 `M` 见 `demoTM`，`sim`/`Tp` 由调用方给（它们是
`DeviceLayer` 的字段，不是本实例要证的数学内容）。 -/

namespace DevInstance

open Polynomial

variable {k K : ℕ} {Q : Type} [DecidableEq Q]

/-- 固定的 `q`：`q.eval n = n + 2(t+1)`。 -/
noncomputable def qFixed (t : ℕ) : ℕ[X] := X + C (2 * (t + 1))

theorem qFixed_eval (t n : ℕ) : (qFixed t).eval n = n + 2 * (t + 1) := by
  rw [qFixed]; simp

/-- **`deviceLayer_inst`**：固定 `q = X + C(2(t+1))` 的 `DeviceLayer` 实例。 -/
theorem deviceLayer_inst (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
    (B : TM Q (Option Bool)) (bb : ℕ → ℕ) (t : ℕ)
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK B m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (sim : Cfg (Fin k) (Fin K) → Cfg (Q ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, sim (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM B).start
        (List.replicate ((qFixed t).eval x.length) false)))
    (hsim : ∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
      ((EnumLoop.loopTM B).run j
        (EnumLoop.homeAt (EnumLoop.loopTM B).start
          (List.replicate ((qFixed t).eval x.length) false))))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Q ⊕ Fin 6) (Option Bool)), sim c c' →
      (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM B).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb ((qFixed t).eval x.length)) ((qFixed t).eval x.length)) :
    HSemAssembly.DeviceLayer M T B (qFixed t) bb :=
  DevLayer.deviceLayer_param M T B (qFixed t) bb hInner Tp tp hTp sim hpre hsim hacc hT

/-- **`hsem_inst`**：固定 `q = X + C(2(t+1))` 的 `HSem` 实例（`hsem_from_param` 直接套）。 -/
theorem hsem_inst (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ)
    (B : TM Q (Option Bool)) (bb : ℕ → ℕ) (t : ℕ)
    (hflip : ∀ m : ℕ, ∀ s : List Bool, s.length = m →
      ((∃ t' : ℕ, B.run t' (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s)
        ↔ SelfRefSem.OtmAccept 0 s))
    (hInner : ∀ m : ℕ, EnumLoop.InnerOK B m (bb m))
    (Tp : List Bool → ℕ) (tp : ℕ[X]) (hTp : ∀ x : List Bool, Tp x ≤ tp.eval x.length)
    (sim : Cfg (Fin k) (Fin K) → Cfg (Q ⊕ Fin 6) (Option Bool) → Prop)
    (hpre : ∀ x : List Bool, sim (M.run (Tp x) (M.init x))
      (EnumLoop.homeAt (EnumLoop.loopTM B).start
        (List.replicate ((qFixed t).eval x.length) false)))
    (hsim : ∀ (x : List Bool) (j : ℕ), sim (M.run (Tp x + j) (M.init x))
      ((EnumLoop.loopTM B).run j
        (EnumLoop.homeAt (EnumLoop.loopTM B).start
          (List.replicate ((qFixed t).eval x.length) false))))
    (hacc : ∀ (c : Cfg (Fin k) (Fin K)) (c' : Cfg (Q ⊕ Fin 6) (Option Bool)), sim c c' →
      (c.state = M.accept ↔ c'.state = (EnumLoop.loopTM B).accept))
    (hT : ∀ x : List Bool,
      T x = Tp x + HSemAssembly.LoopBudget (bb ((qFixed t).eval x.length)) ((qFixed t).eval x.length)) :
    SelfRefSem.HSem 0 (qFixed t) M T :=
  DevLayer.hsem_from_param M T B (qFixed t) bb hflip hInner Tp tp hTp sim hpre hsim hacc hT

end DevInstance

#print axioms PvsNP.DevFin.finTM_step
#print axioms PvsNP.DevFin.finEnc_run
#print axioms PvsNP.DevFour.chain2
#print axioms PvsNP.DevFour.nested_run
#print axioms PvsNP.DevFour.four_run
#print axioms PvsNP.DevInstance.deviceLayer_inst
#print axioms PvsNP.DevInstance.hsem_inst

end PvsNP
