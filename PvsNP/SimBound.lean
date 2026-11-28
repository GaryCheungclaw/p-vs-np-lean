import PvsNP.SimInit

/-!
# D6 右垫与 `n` 轮总步数界

## ① 右垫

`SimInit.sim_init_halts` 之前还挂着一条前提：被仿真机 `M` 的右带**全程非空**（右带空时编码里
没有前瞻格）。本文件照 `PadL` 对称补上右垫：

* `PadR`：`c₁.right = c₂.right ++ replicate j blank`（`Cfg.right` 也是最近在前 ⇒ 垫在尾部）；
* `padR_step` / `padR_run`：走 `t` 步后剩余垫宽 `j'` 满足 `j - t ≤ j' ≤ j`，`PadR` 保持；
* `Pad2`：左右同时垫（左 `jl`、右 `jr`），`pad2_step` / `pad2_run` 各自单调不增；
* `initPadR`：`initPad` 之上再给右带垫 `n+1` 格；
* `sim_init_halts2`：删掉右带非空前提，结论多一条两边垫宽的余量估计。

内部迭代用的是 `SimRel.Rep` 本身（右垫就是被仿真配置 `c₁` 真实的右带，`rc c₁` 自带那几格），
只有「去垫」的对外陈述用到新关系 `RepR`（`vsR = rc c ++ replicate jr blank`）。

## ② `n` 轮总步数

* `left_len_step` / `left_len_run`：每步左带至多多一格 ⇒ 跑 `t` 步后 `|left| ≤ |left₀| + t`；
* 配合 `SimIterate.costOf_le` 与 `Pad2` 的垫宽单调性 ⇒ `sim_steps_bound`（显式常数，无 Big-O）；
* `sim_init_steps_poly`：把 `sim_init_halts2` 与 `sim_steps_bound` 拼成一条「在本机
  `n*(…) + 1` 步内停机」的陈述。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SimBound

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.RoundDyn
open PvsNP.StepDyn
open PvsNP.SimRel
open PvsNP.SimIterate
open PvsNP.SimInit

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

variable {k K : ℕ}

/-! ## 1. 右垫：`PadR` -/

/-- `c₁` 是 `c₂` 的同一条带子，右端多写了 `j` 格空白（`right` 最近在前 ⇒ 垫在尾部）。 -/
def PadR (M : TM (Fin k) (Fin K)) (j : ℕ) (c₁ c₂ : Cfg (Fin k) (Fin K)) : Prop :=
  c₁.state = c₂.state ∧ c₁.head = c₂.head ∧ c₁.left = c₂.left ∧
    c₁.right = c₂.right ++ List.replicate j M.blank

/-- 走一步：剩余右垫宽掉至多 1 格，`PadR` 保持。 -/
theorem padR_step (M : TM (Fin k) (Fin K)) {j : ℕ} {c₁ c₂ : Cfg (Fin k) (Fin K)}
    (h : PadR M j c₁ c₂) :
    ∃ j' : ℕ, j - 1 ≤ j' ∧ j' ≤ j ∧ PadR M j' (M.step c₁) (M.step c₂) := by
  obtain ⟨hst, hhd, hlf, hrt⟩ := h
  by_cases hhalt : M.halted c₂
  · have hhalt₁ : M.halted c₁ := by
      unfold TM.halted at *
      rw [hst]; exact hhalt
    refine ⟨j, by omega, le_rfl, ?_⟩
    rw [TM.step_of_halted M hhalt₁, TM.step_of_halted M hhalt]
    exact ⟨hst, hhd, hlf, hrt⟩
  · have hnh₁ : ¬ M.halted c₁ := by
      unfold TM.halted at *
      rw [hst]; exact hhalt
    rcases hd : M.δ c₂.state c₂.head with ⟨q', g', dir⟩
    have hd₁ : M.δ c₁.state c₁.head = (q', g', dir) := by rw [hst, hhd, hd]
    have hs₂ : M.step c₂ = M.move q' c₂.left g' c₂.right dir := by
      simp only [TM.step, hhalt, ↓reduceIte, hd]
    have hs₁ : M.step c₁ = M.move q' c₁.left g' c₁.right dir := by
      simp only [TM.step, hnh₁, ↓reduceIte, hd₁]
    rw [hs₁, hs₂]
    cases dir with
    | stay =>
        refine ⟨j, by omega, le_rfl, ?_⟩
        rw [mv_stay, mv_stay]
        exact ⟨rfl, rfl, hlf, hrt⟩
    | left =>
        cases hl : c₂.left with
        | nil =>
            have hl₁ : c₁.left = [] := by rw [hlf, hl]
            refine ⟨j, by omega, le_rfl, ?_⟩
            rw [hl₁, mv_left_nil M q' g' c₁.right, mv_left_nil M q' g' c₂.right]
            refine ⟨rfl, rfl, rfl, ?_⟩
            rw [hrt, List.cons_append]
        | cons w ls =>
            have hl₁ : c₁.left = w :: ls := by rw [hlf, hl]
            refine ⟨j, by omega, le_rfl, ?_⟩
            rw [hl₁, mv_left_cons M q' w ls c₁.right g', mv_left_cons M q' w ls c₂.right g']
            refine ⟨rfl, rfl, rfl, ?_⟩
            rw [hrt, List.cons_append]
    | right =>
        cases hr : c₂.right with
        | nil =>
            rw [hr] at hrt
            cases j with
            | zero =>
                have h0 : c₁.right = [] := by simpa using hrt
                refine ⟨0, by omega, by omega, ?_⟩
                rw [h0, mv_right_nil M q' c₁.left g', mv_right_nil M q' c₂.left g']
                refine ⟨rfl, rfl, by rw [hlf], by simp⟩
            | succ j₀ =>
                have hS : c₁.right = M.blank :: List.replicate j₀ M.blank := by
                  rw [hrt]; simp [List.replicate_succ]
                refine ⟨j₀, by omega, by omega, ?_⟩
                rw [hS, mv_right_cons M q' c₁.left g' M.blank (List.replicate j₀ M.blank),
                  mv_right_nil M q' c₂.left g']
                refine ⟨rfl, rfl, by rw [hlf], by simp⟩
        | cons u rs =>
            rw [hr] at hrt
            have hr₁ : c₁.right = u :: (rs ++ List.replicate j M.blank) := by
              simpa using hrt
            refine ⟨j, by omega, le_rfl, ?_⟩
            rw [hr₁, mv_right_cons M q' c₁.left g' u (rs ++ List.replicate j M.blank),
              mv_right_cons M q' c₂.left g' u rs]
            exact ⟨rfl, rfl, by rw [hlf], rfl⟩

/-- 跑 `t` 步：`j - t ≤ j' ≤ j`，`PadR` 保持。 -/
theorem padR_run (M : TM (Fin k) (Fin K)) {j : ℕ} {c₁ c₂ : Cfg (Fin k) (Fin K)}
    (h : PadR M j c₁ c₂) :
    ∀ t : ℕ, ∃ j' : ℕ, j - t ≤ j' ∧ j' ≤ j ∧ PadR M j' (M.run t c₁) (M.run t c₂)
  | 0 => ⟨j, by omega, le_rfl, h⟩
  | t + 1 => by
      obtain ⟨j₁, hb₁, hb₂, h₁⟩ := padR_step M h
      obtain ⟨j₂, hb₁', hb₂', h₂⟩ := padR_run M h₁ t
      exact ⟨j₂, by omega, by omega, h₂⟩

/-! ## 2. 两侧同时垫：`Pad2` -/

/-- 两侧都垫：左带尾部多 `jl` 格、右带尾部多 `jr` 格空白。 -/
def Pad2 (M : TM (Fin k) (Fin K)) (jl jr : ℕ) (c₁ c₂ : Cfg (Fin k) (Fin K)) : Prop :=
  c₁.state = c₂.state ∧ c₁.head = c₂.head ∧
    c₁.left = c₂.left ++ List.replicate jl M.blank ∧
    c₁.right = c₂.right ++ List.replicate jr M.blank

/-- 走一步：两边垫宽各自掉至多 1 格，`Pad2` 保持。 -/
theorem pad2_step (M : TM (Fin k) (Fin K)) {jl jr : ℕ} {c₁ c₂ : Cfg (Fin k) (Fin K)}
    (h : Pad2 M jl jr c₁ c₂) :
    ∃ jl' jr' : ℕ, jl - 1 ≤ jl' ∧ jl' ≤ jl ∧ jr - 1 ≤ jr' ∧ jr' ≤ jr ∧
      Pad2 M jl' jr' (M.step c₁) (M.step c₂) := by
  obtain ⟨hst, hhd, hlf, hrt⟩ := h
  by_cases hhalt : M.halted c₂
  · have hhalt₁ : M.halted c₁ := by
      unfold TM.halted at *
      rw [hst]; exact hhalt
    refine ⟨jl, jr, by omega, le_rfl, by omega, le_rfl, ?_⟩
    rw [TM.step_of_halted M hhalt₁, TM.step_of_halted M hhalt]
    exact ⟨hst, hhd, hlf, hrt⟩
  · have hnh₁ : ¬ M.halted c₁ := by
      unfold TM.halted at *
      rw [hst]; exact hhalt
    rcases hd : M.δ c₂.state c₂.head with ⟨q', g', dir⟩
    have hd₁ : M.δ c₁.state c₁.head = (q', g', dir) := by rw [hst, hhd, hd]
    have hs₂ : M.step c₂ = M.move q' c₂.left g' c₂.right dir := by
      simp only [TM.step, hhalt, ↓reduceIte, hd]
    have hs₁ : M.step c₁ = M.move q' c₁.left g' c₁.right dir := by
      simp only [TM.step, hnh₁, ↓reduceIte, hd₁]
    rw [hs₁, hs₂]
    cases dir with
    | stay =>
        refine ⟨jl, jr, by omega, le_rfl, by omega, le_rfl, ?_⟩
        rw [mv_stay, mv_stay]
        exact ⟨rfl, rfl, hlf, hrt⟩
    | left =>
        cases hl : c₂.left with
        | nil =>
            rw [hl] at hlf
            cases jl with
            | zero =>
                have h0 : c₁.left = [] := by simpa using hlf
                refine ⟨0, jr, by omega, by omega, by omega, le_rfl, ?_⟩
                rw [h0, mv_left_nil M q' g' c₁.right, mv_left_nil M q' g' c₂.right]
                refine ⟨rfl, rfl, by simp, ?_⟩
                rw [hrt, List.cons_append]
            | succ j₀ =>
                have hS : c₁.left = M.blank :: List.replicate j₀ M.blank := by
                  rw [hlf]; simp [List.replicate_succ]
                refine ⟨j₀, jr, by omega, by omega, by omega, le_rfl, ?_⟩
                rw [hS, mv_left_cons M q' M.blank (List.replicate j₀ M.blank) c₁.right g',
                  mv_left_nil M q' g' c₂.right]
                refine ⟨rfl, rfl, by simp, ?_⟩
                rw [hrt, List.cons_append]
        | cons w ls =>
            rw [hl] at hlf
            have hl₁ : c₁.left = w :: (ls ++ List.replicate jl M.blank) := by
              simpa using hlf
            refine ⟨jl, jr, by omega, le_rfl, by omega, le_rfl, ?_⟩
            rw [hl₁, mv_left_cons M q' w (ls ++ List.replicate jl M.blank) c₁.right g',
              mv_left_cons M q' w ls c₂.right g']
            exact ⟨rfl, rfl, rfl, by rw [hrt, List.cons_append]⟩
    | right =>
        cases hr : c₂.right with
        | nil =>
            rw [hr] at hrt
            cases jr with
            | zero =>
                have h0 : c₁.right = [] := by simpa using hrt
                refine ⟨jl, 0, by omega, le_rfl, by omega, by omega, ?_⟩
                rw [h0, mv_right_nil M q' c₁.left g', mv_right_nil M q' c₂.left g']
                refine ⟨rfl, rfl, ?_, by simp⟩
                rw [hlf, List.cons_append]
            | succ j₀ =>
                have hS : c₁.right = M.blank :: List.replicate j₀ M.blank := by
                  rw [hrt]; simp [List.replicate_succ]
                refine ⟨jl, j₀, by omega, le_rfl, by omega, by omega, ?_⟩
                rw [hS, mv_right_cons M q' c₁.left g' M.blank (List.replicate j₀ M.blank),
                  mv_right_nil M q' c₂.left g']
                refine ⟨rfl, rfl, ?_, by simp⟩
                rw [hlf, List.cons_append]
        | cons u rs =>
            rw [hr] at hrt
            have hr₁ : c₁.right = u :: (rs ++ List.replicate jr M.blank) := by
              simpa using hrt
            refine ⟨jl, jr, by omega, le_rfl, by omega, le_rfl, ?_⟩
            rw [hr₁, mv_right_cons M q' c₁.left g' u (rs ++ List.replicate jr M.blank),
              mv_right_cons M q' c₂.left g' u rs]
            exact ⟨rfl, rfl, by rw [hlf, List.cons_append], rfl⟩

/-- 跑 `t` 步：两边垫宽各自单调不增，`Pad2` 保持。 -/
theorem pad2_run (M : TM (Fin k) (Fin K)) {jl jr : ℕ} {c₁ c₂ : Cfg (Fin k) (Fin K)}
    (h : Pad2 M jl jr c₁ c₂) :
    ∀ t : ℕ, ∃ jl' jr' : ℕ, jl - t ≤ jl' ∧ jl' ≤ jl ∧ jr - t ≤ jr' ∧ jr' ≤ jr ∧
      Pad2 M jl' jr' (M.run t c₁) (M.run t c₂)
  | 0 => ⟨jl, jr, by omega, le_rfl, by omega, le_rfl, h⟩
  | t + 1 => by
      obtain ⟨jl₁, jr₁, a₁, b₁, c₁', d₁, h₁⟩ := pad2_step M h
      obtain ⟨jl₂, jr₂, a₂, b₂, c₂', d₂, h₂⟩ := pad2_run M h₁ t
      exact ⟨jl₂, jr₂, by omega, by omega, by omega, by omega, h₂⟩

/-- `t` 步后：`state`/`head` 相等，左右带各只差尾部若干格空白，垫宽单调不增。 -/
theorem pad2_run_info (M : TM (Fin k) (Fin K)) {jl jr : ℕ} {c₁ c₂ : Cfg (Fin k) (Fin K)}
    (h : Pad2 M jl jr c₁ c₂) (t : ℕ) :
    (M.run t c₁).state = (M.run t c₂).state ∧
    (M.run t c₁).head = (M.run t c₂).head ∧
    ∃ jl' jr' : ℕ, jl - t ≤ jl' ∧ jl' ≤ jl ∧ jr - t ≤ jr' ∧ jr' ≤ jr ∧
      (M.run t c₁).left = (M.run t c₂).left ++ List.replicate jl' M.blank ∧
      (M.run t c₁).right = (M.run t c₂).right ++ List.replicate jr' M.blank := by
  obtain ⟨jl', jr', hb₁, hb₂, hb₃, hb₄, hst, hhd, hlf, hrt⟩ := pad2_run M h t
  exact ⟨hst, hhd, jl', jr', hb₁, hb₂, hb₃, hb₄, hlf, hrt⟩

/-! ## 3. 垫过的初始配置（两侧） -/

/-- `initPad` 之上再给右带垫 `j` 格空白。 -/
def initPadR (M : TM (Fin k) (Fin K)) (j : ℕ) (x : List Bool) : Cfg (Fin k) (Fin K) :=
  { initPad M j x with right := (M.init x).right ++ List.replicate j M.blank }

theorem initPadR_state (M : TM (Fin k) (Fin K)) (j : ℕ) (x : List Bool) :
    (initPadR M j x).state = M.start := by
  cases x <;> rfl

theorem initPadR_head (M : TM (Fin k) (Fin K)) (j : ℕ) (x : List Bool) :
    (initPadR M j x).head = (M.init x).head := rfl

theorem initPadR_left (M : TM (Fin k) (Fin K)) (j : ℕ) (x : List Bool) :
    (initPadR M j x).left = List.replicate j M.blank := rfl

theorem initPadR_right (M : TM (Fin k) (Fin K)) (j : ℕ) (x : List Bool) :
    (initPadR M j x).right = (M.init x).right ++ List.replicate j M.blank := rfl

/-- 垫过的初始配置与真实 `M.init x` 的关系（两边都垫 `j` 格）。 -/
theorem pad2_initPadR (M : TM (Fin k) (Fin K)) (j : ℕ) (x : List Bool) :
    Pad2 M j j (initPadR M j x) (M.init x) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · cases x <;> rfl
  · rw [initPadR_left, init_left]; simp
  · rw [initPadR_right]

/-! ## 4. 逐点几何前提（两侧垫版） -/

/-- 垫过的配置（两侧各剩 `≥ 2` / `≥ 1` 格垫）满足 `StepOk`，**不需要**右带非空前提：
右垫至少一格就够 `move` 的 `right` 分支。 -/
theorem stepOk_pad2 (M : TM (Fin k) (Fin K)) (W P : ℕ) {c₁ c₂ : Cfg (Fin k) (Fin K)}
    {jl jr : ℕ} (h : Pad2 M jl jr c₁ c₂) (hj : 2 ≤ jl) (hjr : 1 ≤ jr)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P) (hnh : ¬ M.halted c₂) :
    StepOk M W P c₁ := by
  obtain ⟨hst, hhd, hlf, hrt⟩ := h
  have hq1 : c₁.state ≠ M.accept := by
    intro hcon
    exact hnh (show M.halted c₂ from by
      unfold TM.halted
      rw [← hst]
      exact Or.inl hcon)
  have hq2 : c₁.state ≠ M.reject := by
    intro hcon
    exact hnh (show M.halted c₂ from by
      unfold TM.halted
      rw [← hst]
      exact Or.inr hcon)
  refine ⟨hq1, hq2, ?_, ?_, ?_, ?_, ?_⟩
  · have := (M.δ c₁.state c₁.head).2.1.isLt
    omega
  · have := c₁.head.isLt
    omega
  · have := (M.δ c₁.state c₁.head).1.isLt
    have := c₁.state.isLt
    omega
  · have hlen : 1 ≤ c₁.right.length := by
      rw [hrt, List.length_append, List.length_replicate]
      omega
    cases hcr : c₁.right with
    | nil => rw [hcr] at hlen; simp at hlen
    | cons u rs => exact ⟨u, rs, rfl, by have := u.isLt; omega⟩
  · have hlen : 2 ≤ c₁.left.length := by
      rw [hlf, List.length_append, List.length_replicate]
      omega
    cases hcl : c₁.left with
    | nil => rw [hcl] at hlen; simp at hlen
    | cons w ls =>
        rw [hcl] at hlen
        simp only [List.length_cons] at hlen
        refine ⟨w, ls, rfl, by have := w.isLt; omega, ?_⟩
        intro hnil
        have h0 : ((ls.map Fin.val).reverse).length = 0 := by rw [hnil]; rfl
        rw [List.length_reverse, List.length_map] at h0
        omega

/-! ## 5. 编码与 `RepR` -/

/-- 两侧垫过的初始带子编码（右格区多 `pad` 格空白）。 -/
def initEncR (M : TM (Fin k) (Fin K)) (W n' pad : ℕ) (x : List Bool) : List ΓH :=
  EncTape W n' M.start (M.init x).head
    (List.replicate pad M.blank.val)
    ((M.init x).right.map Fin.val ++ List.replicate pad M.blank.val) []

/-- 编码关系（右格区多带 `jr` 格空白）：与 `SimRel.Rep` 的区别只在 `vsR` 的尾部。 -/
def RepR (M : TM (Fin k) (Fin K)) (W n' jr : ℕ) (c : Cfg (Fin k) (Fin K))
    (L1 T : List ΓH) : Prop :=
  ∃ (vsL vsR : List ℕ) (rest : List ΓH),
    vsL = lc c ∧ vsR = rc c ++ List.replicate jr M.blank.val ∧
      T = EncTape W n' c.state c.head vsL vsR rest

/-- `initEncR` 就是垫过配置的编码。 -/
theorem initEncR_rep (M : TM (Fin k) (Fin K)) (W P n : ℕ) (x : List Bool) :
    Rep W (P - (initPadR M (n + 1) x).state.val) (initPadR M (n + 1) x) []
      (initEncR M W (P - M.start.val) (n + 1) x) := by
  refine ⟨List.replicate (n + 1) M.blank.val,
    (M.init x).right.map Fin.val ++ List.replicate (n + 1) M.blank.val, [], ?_, ?_, ?_⟩
  · cases x <;> simp [initPadR, initPad, lc, List.map_replicate, List.reverse_replicate]
  · cases x <;> simp [initPadR, initPad, rc, List.map_append, List.map_replicate]
  · cases x <;> simp [initEncR, EncTape, initPadR, initPad, TM.init]

/-- 垫过的左带 ⇒ 编码的左格区前面多 `jl` 格空白。 -/
theorem lc_pad2 (M : TM (Fin k) (Fin K)) {jl jr : ℕ} {c₁ c₂ : Cfg (Fin k) (Fin K)}
    (h : Pad2 M jl jr c₁ c₂) :
    lc c₁ = List.replicate jl M.blank.val ++ lc c₂ := by
  obtain ⟨-, -, hlf, -⟩ := h
  simp [lc, hlf, List.map_replicate, List.reverse_replicate, List.reverse_append,
    List.map_append]

/-- 垫过的右带 ⇒ 编码的右格区后面多 `jr` 格空白。 -/
theorem rc_pad2 (M : TM (Fin k) (Fin K)) {jl jr : ℕ} {c₁ c₂ : Cfg (Fin k) (Fin K)}
    (h : Pad2 M jl jr c₁ c₂) :
    rc c₁ = rc c₂ ++ List.replicate jr M.blank.val := by
  obtain ⟨-, -, -, hrt⟩ := h
  simp [rc, hrt, List.map_append, List.map_replicate]

/-! ## 6. 主定理：去掉右带非空前提 -/

/-- **从输入出发（内部形式，右垫版）**：机器索引与入口态用垫过配置自己的 `state` 写。 -/
theorem sim_init_halts2_core (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P n : ℕ)
    (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x)))
    (hstop : (M.run n (M.init x)).state = M.accept ∨
      (M.run n (M.init x)).state = M.reject) :
    ∃ T_final : List ΓH,
      (stepDynTM M dflt W (P - (initPadR M (n + 1) x).state.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPadR M (n + 1) x))) + 1)
        ⟨StR.entry (initPadR M (n + 1) x).state (initPadR M (n + 1) x).head, [], hs,
          initEncR M W (P - M.start.val) (n + 1) x⟩
      = ⟨StR.halt, [], hs, T_final⟩ ∧
      Rep W (P - (M.run n (initPadR M (n + 1) x)).state.val)
        (M.run n (initPadR M (n + 1) x)) [] T_final ∧
      ∃ jl jr : ℕ, 1 ≤ jl ∧ jl ≤ n + 1 ∧ 1 ≤ jr ∧ jr ≤ n + 1 ∧
        Pad2 M jl jr (M.run n (initPadR M (n + 1) x)) (M.run n (M.init x)) := by
  have hbase : Pad2 M (n + 1) (n + 1) (initPadR M (n + 1) x) (M.init x) :=
    pad2_initPadR M (n + 1) x
  have hok : ∀ i < n, StepOk M W P (M.run i (initPadR M (n + 1) x)) := by
    intro i hi
    obtain ⟨hst, hhd, jl', jr', hjb, hjb', hjr, hjr', hlf, hrt⟩ :=
      pad2_run_info M hbase i
    have hj2 : 2 ≤ jl' := by omega
    have hjr1 : 1 ≤ jr' := by omega
    have hstop_i : ¬ M.halted (M.run i (M.init x)) := hnh i hi
    have hpad : Pad2 M jl' jr' (M.run i (initPadR M (n + 1) x)) (M.run i (M.init x)) :=
      ⟨hst, hhd, hlf, hrt⟩
    exact stepOk_pad2 M W P hpad hj2 hjr1 hW hK hP hstop_i
  obtain ⟨T', hrep', heq'⟩ :=
    sim_iterate M dflt W P (initPadR M (n + 1) x) []
      (initEncR M W (P - M.start.val) (n + 1) x) n (initEncR_rep M W P n x) hW hok
  have hstn : (M.run n (initPadR M (n + 1) x)).state = (M.run n (M.init x)).state :=
    (pad2_run_info M hbase n).1
  have hstop' : (M.run n (initPadR M (n + 1) x)).state = M.accept ∨
      (M.run n (initPadR M (n + 1) x)).state = M.reject := by
    rw [hstn]; exact hstop
  have hhalt := stepDyn_run_halt M dflt W (P - (M.run n (initPadR M (n + 1) x)).state.val)
    (M.run n (initPadR M (n + 1) x)).state (M.run n (initPadR M (n + 1) x)).head []
    T' hstop'
  refine ⟨T', ?_, hrep', ?_⟩
  · rw [TM.run_add (M := stepDynTM M dflt W (P - (initPadR M (n + 1) x).state.val))]
    rw [heq']
    rw [stepDynTM_run_nirrel M dflt W (P - (initPadR M (n + 1) x).state.val)
      (P - (M.run n (initPadR M (n + 1) x)).state.val)]
    exact hhalt
  · obtain ⟨hstn', hhdn, jl', jr', hjb, hjb', hjr, hjr', hlf, hrt⟩ := pad2_run_info M hbase n
    exact ⟨jl', jr', by omega, hjb', by omega, hjr', ⟨hstn', hhdn, hlf, hrt⟩⟩

/-- **从输入出发的最终定理（右垫版）**：删掉「右带全程非空」这一前提。 -/
theorem sim_init_halts2 (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P n : ℕ) (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x)))
    (hstop : (M.run n (M.init x)).state = M.accept ∨
      (M.run n (M.init x)).state = M.reject) :
    ∃ T_final : List ΓH,
      (stepDynTM M dflt W (P - M.start.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPadR M (n + 1) x))) + 1)
        ⟨StR.entry M.start (M.init x).head, [], hs, initEncR M W (P - M.start.val) (n + 1) x⟩
      = ⟨StR.halt, [], hs, T_final⟩ ∧
      Rep W (P - (M.run n (initPadR M (n + 1) x)).state.val)
        (M.run n (initPadR M (n + 1) x)) [] T_final ∧
      ∃ jl jr : ℕ, 1 ≤ jl ∧ jl ≤ n + 1 ∧ 1 ≤ jr ∧ jr ≤ n + 1 ∧
        Pad2 M jl jr (M.run n (initPadR M (n + 1) x)) (M.run n (M.init x)) := by
  obtain ⟨T, h1, h2, h3⟩ := sim_init_halts2_core M dflt W P n x hW hK hP hnh hstop
  exact ⟨T, by simpa [initPadR_state, initPadR_head] using h1, h2, h3⟩

/-- **去垫后的显式形式**：终态带子就是真实配置 `M.run n (M.init x)` 的编码，左格区前多
`jl` 格、右格区后多 `jr` 格空白。 -/
theorem sim_init_halts2_enc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P n : ℕ)
    (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x)))
    (hstop : (M.run n (M.init x)).state = M.accept ∨
      (M.run n (M.init x)).state = M.reject) :
    ∃ (T_final : List ΓH) (jl jr : ℕ) (rest : List ΓH), 1 ≤ jl ∧ jl ≤ n + 1 ∧
      1 ≤ jr ∧ jr ≤ n + 1 ∧
      (stepDynTM M dflt W (P - M.start.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPadR M (n + 1) x))) + 1)
        ⟨StR.entry M.start (M.init x).head, [], hs, initEncR M W (P - M.start.val) (n + 1) x⟩
      = ⟨StR.halt, [], hs, T_final⟩ ∧
      T_final = EncTape W (P - (M.run n (M.init x)).state.val)
        (M.run n (M.init x)).state (M.run n (M.init x)).head
        (List.replicate jl M.blank.val ++ lc (M.run n (M.init x)))
        (rc (M.run n (M.init x)) ++ List.replicate jr M.blank.val) rest := by
  obtain ⟨T, hrun, hrep, jl, jr, hjl1, hjl2, hjr1, hjr2, hpad⟩ :=
    sim_init_halts2 M dflt W P n x hW hK hP hnh hstop
  obtain ⟨vsL, vsR, rest, hvsL, hvsR, hT⟩ := hrep
  refine ⟨T, jl, jr, rest, hjl1, hjl2, hjr1, hjr2, hrun, ?_⟩
  rw [hT, hvsL, hvsR, lc_pad2 M hpad, rc_pad2 M hpad, hpad.1, hpad.2.1]

/-! ## 7. 左带长度的线性增长 -/

/-- 一步后左带至多多一格。 -/
theorem left_len_step (M : TM (Fin k) (Fin K)) (c : Cfg (Fin k) (Fin K)) :
    (M.step c).left.length ≤ c.left.length + 1 := by
  by_cases h : M.halted c
  · rw [TM.step_of_halted M h]; omega
  · rcases hd : M.δ c.state c.head with ⟨q', g', d⟩
    simp only [TM.step, h, ↓reduceIte, hd]
    cases d with
    | stay => rw [mv_stay]; simp
    | right =>
        cases c.right with
        | nil => rw [mv_right_nil]; simp
        | cons u rs => rw [mv_right_cons]; simp
    | left =>
        cases c.left with
        | nil => rw [mv_left_nil]; simp
        | cons w ls => rw [mv_left_cons]; simp only [List.length_cons]; omega

/-- 跑 `t` 步后左带至多长 `t` 格。 -/
theorem left_len_run (M : TM (Fin k) (Fin K)) :
    ∀ (t : ℕ) (c : Cfg (Fin k) (Fin K)), (M.run t c).left.length ≤ c.left.length + t
  | 0, c => by simp [TM.run]
  | t + 1, c => by
      have h := left_len_run M t (M.step c)
      have h1 := left_len_step M c
      rw [show M.run (t + 1) c = M.run t (M.step c) from rfl]
      omega

/-- 垫过配置（两侧各垫 `n+1`）跑 `i ≤ n` 步后左带长度不超过 `n+1+|x|+n`。 -/
theorem padded_left_len (M : TM (Fin k) (Fin K)) (n i : ℕ) (x : List Bool) (hi : i ≤ n) :
    (M.run i (initPadR M (n + 1) x)).left.length ≤ n + 1 + x.length + n := by
  obtain ⟨-, -, jl', jr', -, hjb', -, -, hlf, -⟩ :=
    pad2_run_info M (pad2_initPadR M (n + 1) x) i
  have h1 := left_len_run M i (M.init x)
  rw [init_left, List.length_nil] at h1
  rw [hlf, List.length_append, List.length_replicate]
  omega

/-- 任何配置的左格区每格都塞得进 `W`（`K + 3 ≤ W`）。 -/
theorem lc_width (W : ℕ) (hK : K + 3 ≤ W) (c : Cfg (Fin k) (Fin K)) :
    ∀ v ∈ lc c, v + 2 ≤ W := by
  intro v hv
  rw [lc, List.mem_reverse] at hv
  obtain ⟨w, -, hw⟩ := List.mem_map.mp hv
  subst hw
  have := w.isLt
  omega

/-- 垫过轨迹上逐点的 `StepOk`（`i < n` 时两侧垫宽各还剩 `≥ 2` / `≥ 1`）。 -/
theorem stepOk_initPadR (M : TM (Fin k) (Fin K)) (W P n : ℕ) (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x))) :
    ∀ i < n, StepOk M W P (M.run i (initPadR M (n + 1) x)) := by
  intro i hi
  obtain ⟨hst, hhd, jl', jr', hjb, hjb', hjr, hjr', hlf, hrt⟩ :=
    pad2_run_info M (pad2_initPadR M (n + 1) x) i
  have hpad : Pad2 M jl' jr' (M.run i (initPadR M (n + 1) x)) (M.run i (M.init x)) :=
    ⟨hst, hhd, hlf, hrt⟩
  exact stepOk_pad2 M W P hpad (by omega) (by omega) hW hK hP (hnh i hi)

/-! ## 8. `n` 轮总步数的显式上界 -/

/-- **`n` 轮总步数的多项式上界**（显式常数，无 Big-O）：

`Σ_{i<n} costOf + 1 ≤ n * (6P + 4W(n+1+|x|+n) + 4W + 2k + 2K + 47) + 1`。 -/
theorem sim_steps_bound (M : TM (Fin k) (Fin K)) (W P n : ℕ) (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hok : ∀ i < n, StepOk M W P (M.run i (initPadR M (n + 1) x))) :
    (∑ i ∈ Finset.range n, costOf W P M (M.run i (initPadR M (n + 1) x))) + 1
      ≤ n * (6 * P + 4 * (W * (n + 1 + x.length + n)) + 4 * W + 2 * k + 2 * K + 47) + 1 := by
  have hterm : ∀ i ∈ Finset.range n,
      costOf W P M (M.run i (initPadR M (n + 1) x))
        ≤ 6 * P + 4 * (W * (n + 1 + x.length + n)) + 4 * W + 2 * k + 2 * K + 47 := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have hs := hok i hi'
    have hL := padded_left_len M n i x (le_of_lt hi')
    have hqP : (M.run i (initPadR M (n + 1) x)).state.val ≤ P := by
      have := hs.he
      omega
    have hWg : (M.δ (M.run i (initPadR M (n + 1) x)).state
        (M.run i (initPadR M (n + 1) x)).head).2.1.val + 2 ≤ W := by
      have := hs.hWg
      omega
    have hlc := lc_width (k := k) (K := K) W hK (M.run i (initPadR M (n + 1) x))
    have hbound := costOf_le M W P _ hW hqP hlc hWg
    have hmul : W * (M.run i (initPadR M (n + 1) x)).left.length
        ≤ W * (n + 1 + x.length + n) := Nat.mul_le_mul_left W hL
    omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  omega

/-- **P vs NP 的载荷**：`M` 从 `M.init x` 跑 `n` 步进 accept/reject（前 `n` 步未停）⇒
本机从两侧垫过的初始编码出发，跑 `Σ costOf + 1` 步停在 `.halt`，且该步数
`≤ n * (6P + 4W(n+1+|x|+n) + 4W + 2k + 2K + 47) + 1`。 -/
theorem sim_init_steps_poly (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P n : ℕ)
    (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x)))
    (hstop : (M.run n (M.init x)).state = M.accept ∨
      (M.run n (M.init x)).state = M.reject) :
    ∃ (T_final : List ΓH) (jl jr : ℕ),
      1 ≤ jl ∧ jl ≤ n + 1 ∧ 1 ≤ jr ∧ jr ≤ n + 1 ∧
      Pad2 M jl jr (M.run n (initPadR M (n + 1) x)) (M.run n (M.init x)) ∧
      ((stepDynTM M dflt W (P - M.start.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPadR M (n + 1) x))) + 1)
        ⟨StR.entry M.start (M.init x).head, [], hs,
          initEncR M W (P - M.start.val) (n + 1) x⟩
        = ⟨StR.halt, [], hs, T_final⟩) ∧
      ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPadR M (n + 1) x))) + 1
        ≤ n * (6 * P + 4 * (W * (n + 1 + x.length + n)) + 4 * W + 2 * k + 2 * K + 47) + 1) := by
  obtain ⟨T, hrun, -, jl, jr, hjl1, hjl2, hjr1, hjr2, hpad⟩ :=
    sim_init_halts2 M dflt W P n x hW hK hP hnh hstop
  have hbound := sim_steps_bound M W P n x hW hK hP (stepOk_initPadR M W P n x hW hK hP hnh)
  exact ⟨T, jl, jr, hjl1, hjl2, hjr1, hjr2, hpad, hrun, hbound⟩

/-! ## 9. 实测（`demoInp`、`x = [false, true]`、`n = 2`、`W = P = 5`） -/

open PvsNP.SimInit in
/-- 同一台玩具机/输入/参数满足 `sim_init_steps_poly` 的**全部**前提（垫宽 1..n+1）。 -/
example : ∃ (T : List ΓH) (jl jr : ℕ), 1 ≤ jl ∧ jl ≤ 2 + 1 ∧ 1 ≤ jr ∧ jr ≤ 2 + 1 := by
  obtain ⟨T, jl, jr, h1, h2, h3, h4, -⟩ :=
    sim_init_steps_poly demoInp 0 5 5 2 [false, true] (by decide) (by decide) (by decide)
      (by intro i hi; interval_cases i <;> decide) (by decide)
  exact ⟨T, jl, jr, h1, h2, h3, h4⟩

open PvsNP.SimInit in
/-- 数值：`Σ costOf + 1` 就是 279。 -/
example :
    (∑ i ∈ Finset.range 2, costOf 5 5 demoInp
      (demoInp.run i (initPadR demoInp 3 [false, true]))) + 1 = 279 := by
  set_option maxRecDepth 1000000 in
  decide

open PvsNP.SimInit in
/-- 数值：279 落在 `sim_steps_bound` 给的 491 以内。 -/
example :
    (∑ i ∈ Finset.range 2, costOf 5 5 demoInp
      (demoInp.run i (initPadR demoInp 3 [false, true]))) + 1
      ≤ 2 * (6 * 5 + 4 * (5 * (2 + 1 + 2 + 2)) + 4 * 5 + 2 * 2 + 2 * 2 + 47) + 1 := by
  set_option maxRecDepth 1000000 in
  decide

end SimBound
end PvsNP
