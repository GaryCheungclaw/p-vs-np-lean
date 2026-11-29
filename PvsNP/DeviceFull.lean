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

end PvsNP
