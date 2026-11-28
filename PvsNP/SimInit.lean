import PvsNP.SimIterate

/-!
# D5 初始带子：从输入 `x` 出发

`SimRel` / `SimIterate` 里的 `sim_halts` 只对「任意满足 `Rep` 的配置」成立，前提里有一条
`StepOk.hl`：**被仿真配置的左带至少两格**。但真实初始配置 `M.init x` 的左带是空的 ——
`TM.move` 在左带走空时会自动补一格空白（语义没问题），编码里却没有那格。

本文件把这块补上。

## 路线 A：预分配左边距

已知仿真步数 `n`，起始就给左带备 `n + 1` 格空白（`initPad M (n+1) x`）。剩余垫宽 `j`
每步最多消耗 1 格，所以前 `n` 轮里 `j ≥ (n+1) - i ≥ 2`，`StepOk.hl` 全程有见证；
代价是左带多算 `n+1` 格、`costOf` 每轮多一项 `O(W·n)`，总步数 `O(n²)` —— 仍是多项式。

选 A 而不选 B（先证「垫过与没垫跑出来一样」再回接）的理由：B 也得证明「空白垫不改变
行为」，只是把负担挪到「去垫」那一步；A 的垫宽在迭代里是单调不增的（每步至多掉 1），
`PadL` 一保持就把 `state`/`head`/`right` 全钉死，比 B 的等价关系更好用。本文件末尾
（`sim_init_halts_enc`）照样把「去掉多少格」写成精确等式。

## 空白垫等价引理（`PadL` / `pad_run`）

`PadL M j c₁ c₂`：`c₁` 与 `c₂` 是同一条带子，只是 `c₁` 把最左那 `j` 格空白**显式写出来**：

```
c₁.left = c₂.left ++ List.replicate j M.blank
```

⚠️ `Cfg.left` 最近在前，垫在**尾部**才是带子最左端。若写成 `replicate j blank ++ c₂.left`，
等于把内容整体右移，左走一步就等价不起来了（`head` 会错一格）。

`pad_run`：跑任意 `t` 步后，剩余垫宽 `j'` 满足 `j - t ≤ j' ≤ j`，`PadL` 保持。于是
`state`/`head`/`right` 逐字相等，`left` 只差尾部 `j'` 格空白。`j` 只在「左走且被仿真机
左带已空」时掉 1（正是 `TM.move` 自动补的那格）。

## 主结论

* `initEnc`：`x` 的初始带子编码（`q = M.start`，头格 `M.inp b` 或 `M.blank`，右带
  `bs.map M.inp`，左带 `n+1` 格空白，状态段 `hz :: ho^(q+1) ++ hz^n' ++ hs :: …`）；
* `sim_init_halts`：`M` 从 `M.init x` 跑 `n` 步进 accept/reject（前 `n` 步没停、右带
  始终非空）⇒ 本机从 `initEnc` 出发跑 `Σ costOf + 1` 步停在 `.halt`；
* `sim_init_halts_enc`：同上，并把终态带子写成 `EncTape` 的显式形式 —— 左格区正好是
  「真实配置的左格区」前面多 `j` 格空白。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SimInit

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2
open PvsNP.RoundDyn
open PvsNP.StepDyn
open PvsNP.SimRel
open PvsNP.SimIterate

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

variable {k K : ℕ}

/-! ## 1. 垫过的初始配置 -/

/-- `M.init x`，左带预分配 `j` 格空白。 -/
def initPad (M : TM (Fin k) (Fin K)) (j : ℕ) (x : List Bool) : Cfg (Fin k) (Fin K) :=
  { M.init x with left := List.replicate j M.blank }

theorem initPad_state (M : TM (Fin k) (Fin K)) (j : ℕ) (x : List Bool) :
    (initPad M j x).state = M.start := by
  cases x <;> rfl

theorem initPad_head (M : TM (Fin k) (Fin K)) (j : ℕ) (x : List Bool) :
    (initPad M j x).head = (M.init x).head := rfl

theorem initPad_right (M : TM (Fin k) (Fin K)) (j : ℕ) (x : List Bool) :
    (initPad M j x).right = (M.init x).right := rfl

theorem initPad_left (M : TM (Fin k) (Fin K)) (j : ℕ) (x : List Bool) :
    (initPad M j x).left = List.replicate j M.blank := rfl

/-- `c₁` 是 `c₂` 的同一条带子，左端多写了 `j` 格空白（`left` 最近在前 ⇒ 垫在尾部）。 -/
def PadL (M : TM (Fin k) (Fin K)) (j : ℕ) (c₁ c₂ : Cfg (Fin k) (Fin K)) : Prop :=
  c₁.state = c₂.state ∧ c₁.head = c₂.head ∧ c₁.right = c₂.right ∧
    c₁.left = c₂.left ++ List.replicate j M.blank

theorem init_left (M : TM (Fin k) (Fin K)) (x : List Bool) : (M.init x).left = [] := by
  cases x <;> rfl

theorem padL_initPad (M : TM (Fin k) (Fin K)) (n : ℕ) (x : List Bool) :
    PadL M (n + 1) (initPad M (n + 1) x) (M.init x) :=
  ⟨rfl, rfl, rfl, by rw [initPad_left, init_left]; simp⟩

/-! ## 2. `move` 的具体形状（全 `rfl`） -/

theorem mv_stay (M : TM (Fin k) (Fin K)) (s : Fin k) (l r : List (Fin K)) (a : Fin K) :
    M.move s l a r Dir.stay = ⟨s, l, a, r⟩ := rfl

theorem mv_right_nil (M : TM (Fin k) (Fin K)) (s : Fin k) (l : List (Fin K)) (a : Fin K) :
    M.move s l a [] Dir.right = ⟨s, a :: l, M.blank, []⟩ := rfl

theorem mv_right_cons (M : TM (Fin k) (Fin K)) (s : Fin k) (l : List (Fin K))
    (a u : Fin K) (rs : List (Fin K)) :
    M.move s l a (u :: rs) Dir.right = ⟨s, a :: l, u, rs⟩ := rfl

theorem mv_left_nil (M : TM (Fin k) (Fin K)) (s : Fin k) (a : Fin K) (r : List (Fin K)) :
    M.move s [] a r Dir.left = ⟨s, [], M.blank, a :: r⟩ := rfl

theorem mv_left_cons (M : TM (Fin k) (Fin K)) (s : Fin k) (w : Fin K) (ls r : List (Fin K))
    (a : Fin K) : M.move s (w :: ls) a r Dir.left = ⟨s, ls, w, a :: r⟩ := rfl

/-! ## 3. 一步保持 `PadL` -/

/-- 走一步：剩余垫宽掉至多 1 格，`PadL` 保持。 -/
theorem pad_step (M : TM (Fin k) (Fin K)) {j : ℕ} {c₁ c₂ : Cfg (Fin k) (Fin K)}
    (h : PadL M j c₁ c₂) :
    ∃ j' : ℕ, j - 1 ≤ j' ∧ j' ≤ j ∧ PadL M j' (M.step c₁) (M.step c₂) := by
  obtain ⟨hst, hhd, hrt, hlf⟩ := h
  by_cases hhalt : M.halted c₂
  · have hhalt₁ : M.halted c₁ := by
      unfold TM.halted at *
      rw [hst]; exact hhalt
    refine ⟨j, by omega, le_rfl, ?_⟩
    rw [TM.step_of_halted M hhalt₁, TM.step_of_halted M hhalt]
    exact ⟨hst, hhd, hrt, hlf⟩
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
        exact ⟨rfl, rfl, hrt, hlf⟩
    | right =>
        cases hc : c₂.right with
        | nil =>
            have hc₁ : c₁.right = [] := by rw [hrt, hc]
            refine ⟨j, by omega, le_rfl, ?_⟩
            rw [hc₁, mv_right_nil M q' c₁.left g', mv_right_nil M q' c₂.left g']
            refine ⟨rfl, rfl, rfl, ?_⟩
            rw [hlf, List.cons_append]
        | cons u rs =>
            have hc₁ : c₁.right = u :: rs := by rw [hrt, hc]
            refine ⟨j, by omega, le_rfl, ?_⟩
            rw [hc₁, mv_right_cons M q' c₁.left g' u rs, mv_right_cons M q' c₂.left g' u rs]
            refine ⟨rfl, rfl, rfl, ?_⟩
            rw [hlf, List.cons_append]
    | left =>
        cases hc : c₂.left with
        | nil =>
            rw [hc] at hlf
            cases j with
            | zero =>
                have h0 : c₁.left = [] := by simpa using hlf
                refine ⟨0, by omega, by omega, ?_⟩
                rw [h0, mv_left_nil M q' g' c₁.right, mv_left_nil M q' g' c₂.right]
                refine ⟨rfl, rfl, by rw [hrt], by simp⟩
            | succ j₀ =>
                have hS : c₁.left = M.blank :: List.replicate j₀ M.blank := by
                  rw [hlf]; simp [List.replicate_succ]
                refine ⟨j₀, by omega, by omega, ?_⟩
                rw [hS, mv_left_cons M q' M.blank (List.replicate j₀ M.blank) c₁.right g',
                  mv_left_nil M q' g' c₂.right]
                refine ⟨rfl, rfl, by rw [hrt], by simp⟩
        | cons w ls =>
            rw [hc] at hlf
            have hc₁ : c₁.left = w :: (ls ++ List.replicate j M.blank) := by
              simpa using hlf
            refine ⟨j, by omega, le_rfl, ?_⟩
            rw [hc₁, mv_left_cons M q' w (ls ++ List.replicate j M.blank) c₁.right g',
              mv_left_cons M q' w ls c₂.right g']
            exact ⟨rfl, rfl, by rw [hrt], rfl⟩

/-! ## 4. `t` 步后的垫宽与三处相等 -/

/-- 跑 `t` 步：`j - t ≤ j' ≤ j`，`PadL` 保持。 -/
theorem pad_run (M : TM (Fin k) (Fin K)) {j : ℕ} {c₁ c₂ : Cfg (Fin k) (Fin K)}
    (h : PadL M j c₁ c₂) :
    ∀ t : ℕ, ∃ j' : ℕ, j - t ≤ j' ∧ j' ≤ j ∧ PadL M j' (M.run t c₁) (M.run t c₂)
  | 0 => ⟨j, by omega, le_rfl, h⟩
  | t + 1 => by
      obtain ⟨j₁, hb₁, hb₂, h₁⟩ := pad_step M h
      obtain ⟨j₂, hb₁', hb₂', h₂⟩ := pad_run M h₁ t
      exact ⟨j₂, by omega, by omega, h₂⟩

/-- `t` 步后：`state`/`head`/`right` 逐字相等，`left` 只差尾部垫宽 `j'`，且 `j - t ≤ j'`。 -/
theorem pad_run_info (M : TM (Fin k) (Fin K)) {j : ℕ} {c₁ c₂ : Cfg (Fin k) (Fin K)}
    (h : PadL M j c₁ c₂) (t : ℕ) :
    (M.run t c₁).state = (M.run t c₂).state ∧
    (M.run t c₁).head = (M.run t c₂).head ∧
    (M.run t c₁).right = (M.run t c₂).right ∧
    ∃ j' : ℕ, j - t ≤ j' ∧
      (M.run t c₁).left = (M.run t c₂).left ++ List.replicate j' M.blank := by
  obtain ⟨j', hb, _, hst, hhd, hrt, hlf⟩ := pad_run M h t
  exact ⟨hst, hhd, hrt, j', hb, hlf⟩

/-! ## 5. 逐点几何前提：垫过的配置满足 `StepOk` -/

/-- 垫过的配置（剩余 `≥ 2` 格垫）满足 `StepOk`：宽度由 `K + 3 ≤ W` 兜住，状态段由
`2k ≤ P` 兜住，左带两格由垫宽兜住，右带非空是前提。 -/
theorem stepOk_pad (M : TM (Fin k) (Fin K)) (W P : ℕ) {c₁ c₂ : Cfg (Fin k) (Fin K)} {j : ℕ}
    (h : PadL M j c₁ c₂) (hj : 2 ≤ j) (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ¬ M.halted c₂) (hrt : c₂.right ≠ []) :
    StepOk M W P c₁ := by
  obtain ⟨hst, hhd, hrt', hlf⟩ := h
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
  · have hr : c₁.right ≠ [] := by rw [hrt']; exact hrt
    cases hcr : c₁.right with
    | nil => exact absurd hcr hr
    | cons u rs => exact ⟨u, rs, rfl, by have := u.isLt; omega⟩
  · have hlen : 2 ≤ c₁.left.length := by
      rw [hlf]
      simp only [List.length_append, List.length_replicate]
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

/-! ## 6. 初始带子编码 -/

/-- `x` 的初始带子编码：`q = M.start`，头格 `M.inp b`（空输入时为空白），右带
`bs.map M.inp`，左带预分配 `pad` 格空白，状态段 `hz :: ho^(q+1) ++ hz^n' ++ hs :: …`。 -/
def initEnc (M : TM (Fin k) (Fin K)) (W n' pad : ℕ) (x : List Bool) : List ΓH :=
  EncTape W n' M.start (M.init x).head
    (List.replicate pad M.blank.val) ((M.init x).right.map Fin.val) []

/-- `initEnc` 就是垫过配置的编码（`L1 = []`）。 -/
theorem initEnc_rep (M : TM (Fin k) (Fin K)) (W P n : ℕ) (x : List Bool) :
    Rep W (P - (initPad M (n + 1) x).state.val) (initPad M (n + 1) x) []
      (initEnc M W (P - M.start.val) (n + 1) x) := by
  refine ⟨List.replicate (n + 1) M.blank.val, (M.init x).right.map Fin.val, [], ?_, rfl, ?_⟩
  · cases x <;> simp [initPad, lc, List.map_replicate, List.reverse_replicate]
  · cases x <;> simp [initEnc, EncTape, initPad, TM.init]

/-- 垫过的左带 ⇒ 编码的左格区前面多 `j` 格空白。 -/
theorem lc_padL (M : TM (Fin k) (Fin K)) {j : ℕ} {c₁ c₂ : Cfg (Fin k) (Fin K)}
    (h : PadL M j c₁ c₂) :
    lc c₁ = List.replicate j M.blank.val ++ lc c₂ := by
  obtain ⟨_, _, _, hlf⟩ := h
  simp [lc, hlf, List.map_replicate, List.reverse_replicate, List.reverse_append,
    List.map_append]

/-! ## 7. 主定理 -/

/-- **从输入出发（内部形式）**：机器索引与入口态用垫过配置自己的 `state` 写，方便证明；
对外用 `sim_init_halts`。 -/
theorem sim_init_halts_core (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P n : ℕ)
    (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x)))
    (hrt : ∀ i < n, (M.run i (M.init x)).right ≠ [])
    (hstop : (M.run n (M.init x)).state = M.accept ∨
      (M.run n (M.init x)).state = M.reject) :
    ∃ T_final : List ΓH,
      (stepDynTM M dflt W (P - (initPad M (n + 1) x).state.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPad M (n + 1) x))) + 1)
        ⟨StR.entry (initPad M (n + 1) x).state (initPad M (n + 1) x).head, [], hs,
          initEnc M W (P - M.start.val) (n + 1) x⟩
      = ⟨StR.halt, [], hs, T_final⟩ ∧
      Rep W (P - (M.run n (initPad M (n + 1) x)).state.val)
        (M.run n (initPad M (n + 1) x)) [] T_final ∧
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ n + 1 ∧
        PadL M j (M.run n (initPad M (n + 1) x)) (M.run n (M.init x)) := by
  have hbase : PadL M (n + 1) (initPad M (n + 1) x) (M.init x) := padL_initPad M n x
  have hok : ∀ i < n, StepOk M W P (M.run i (initPad M (n + 1) x)) := by
    intro i hi
    obtain ⟨hst, hhd, hrt', j', hjb, hlf⟩ := pad_run_info M hbase i
    have hj2 : 2 ≤ j' := by omega
    have hstop_i : ¬ M.halted (M.run i (M.init x)) := hnh i hi
    have hrt_i : (M.run i (M.init x)).right ≠ [] := hrt i hi
    have hpad : PadL M j' (M.run i (initPad M (n + 1) x)) (M.run i (M.init x)) :=
      ⟨hst, hhd, hrt', hlf⟩
    exact stepOk_pad M W P hpad hj2 hW hK hP hstop_i hrt_i
  obtain ⟨T', hrep', heq'⟩ :=
    sim_iterate M dflt W P (initPad M (n + 1) x) [] (initEnc M W (P - M.start.val) (n + 1) x)
      n (initEnc_rep M W P n x) hW hok
  have hstn : (M.run n (initPad M (n + 1) x)).state = (M.run n (M.init x)).state :=
    (pad_run_info M hbase n).1
  have hstop' : (M.run n (initPad M (n + 1) x)).state = M.accept ∨
      (M.run n (initPad M (n + 1) x)).state = M.reject := by
    rw [hstn]; exact hstop
  have hhalt := stepDyn_run_halt M dflt W (P - (M.run n (initPad M (n + 1) x)).state.val)
    (M.run n (initPad M (n + 1) x)).state (M.run n (initPad M (n + 1) x)).head [] T' hstop'
  refine ⟨T', ?_, hrep', ?_⟩
  · rw [TM.run_add (M := stepDynTM M dflt W (P - (initPad M (n + 1) x).state.val))]
    rw [heq']
    rw [stepDynTM_run_nirrel M dflt W (P - (initPad M (n + 1) x).state.val)
      (P - (M.run n (initPad M (n + 1) x)).state.val)]
    exact hhalt
  · obtain ⟨j, hb1, hb2, hpad⟩ := pad_run M hbase n
    exact ⟨j, by omega, hb2, hpad⟩

/-- **从输入出发的最终定理**：`M` 从 `M.init x` 跑 `n` 步进 accept/reject（前 `n` 步都没停、
右带始终非空），则本机从 `initEnc` 出发跑 `Σ costOf + 1` 步停在 `.halt`；终态带子是
「垫过的配置」跑 `n` 步后的编码，而它与真实 `M.run n (M.init x)` 只差左带尾部 `j` 格空白
（`1 ≤ j ≤ n + 1`）。 -/
theorem sim_init_halts (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P n : ℕ) (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x)))
    (hrt : ∀ i < n, (M.run i (M.init x)).right ≠ [])
    (hstop : (M.run n (M.init x)).state = M.accept ∨
      (M.run n (M.init x)).state = M.reject) :
    ∃ T_final : List ΓH,
      (stepDynTM M dflt W (P - M.start.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPad M (n + 1) x))) + 1)
        ⟨StR.entry M.start (M.init x).head, [], hs, initEnc M W (P - M.start.val) (n + 1) x⟩
      = ⟨StR.halt, [], hs, T_final⟩ ∧
      Rep W (P - (M.run n (initPad M (n + 1) x)).state.val)
        (M.run n (initPad M (n + 1) x)) [] T_final ∧
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ n + 1 ∧
        PadL M j (M.run n (initPad M (n + 1) x)) (M.run n (M.init x)) := by
  obtain ⟨T, h1, h2, h3⟩ := sim_init_halts_core M dflt W P n x hW hK hP hnh hrt hstop
  exact ⟨T, by simpa [initPad_state, initPad_head] using h1, h2, h3⟩

/-- **去垫后的显式形式**：终态带子就是真实配置 `M.run n (M.init x)` 的编码，左格区前面
多出恰好 `j` 格空白（`EncTape` 的第一段 `vsL` 是 `replicate j blank.val ++ lc c`）。 -/
theorem sim_init_halts_enc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W P n : ℕ)
    (x : List Bool)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hP : 2 * k ≤ P)
    (hnh : ∀ i < n, ¬ M.halted (M.run i (M.init x)))
    (hrt : ∀ i < n, (M.run i (M.init x)).right ≠ [])
    (hstop : (M.run n (M.init x)).state = M.accept ∨
      (M.run n (M.init x)).state = M.reject) :
    ∃ (T_final : List ΓH) (j : ℕ) (rest : List ΓH), 1 ≤ j ∧ j ≤ n + 1 ∧
      (stepDynTM M dflt W (P - M.start.val)).run
        ((∑ i ∈ Finset.range n, costOf W P M (M.run i (initPad M (n + 1) x))) + 1)
        ⟨StR.entry M.start (M.init x).head, [], hs, initEnc M W (P - M.start.val) (n + 1) x⟩
      = ⟨StR.halt, [], hs, T_final⟩ ∧
      T_final = EncTape W (P - (M.run n (M.init x)).state.val)
        (M.run n (M.init x)).state (M.run n (M.init x)).head
        (List.replicate j M.blank.val ++ lc (M.run n (M.init x)))
        (rc (M.run n (M.init x))) rest := by
  obtain ⟨T, hrun, hrep, j, hj1, hj2, hpad⟩ :=
    sim_init_halts M dflt W P n x hW hK hP hnh hrt hstop
  obtain ⟨vsL, vsR, rest, hvsL, hvsR, hT⟩ := hrep
  obtain ⟨hst, hhd, hrt', hlf⟩ := hpad
  refine ⟨T, j, rest, hj1, hj2, hrun, ?_⟩
  rw [hT]
  have hlc : lc (M.run n (initPad M (n + 1) x))
      = List.replicate j M.blank.val ++ lc (M.run n (M.init x)) :=
    lc_padL M ⟨hst, hhd, hrt', hlf⟩
  rw [hvsL, hvsR, hlc, hst, hhd]
  simp only [rc, hrt']

/-! ## 8. 实测：`x` 走两步进 accept -/

/-- 玩具机：`start = 0`、`accept = reject = 1`；读 `0` 写 `1` 不动，读别的转 `1`。 -/
def demoInp : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q g => match q, g with
    | 0, 0 => (0, 1, Dir.stay)
    | _, _ => (1, 1, Dir.stay)

open PvsNP.StepDyn in
/-- **端到端实测**：`x = [false, true]` 走两步进 accept，本机跑 `Σ costOf + 1` 步停在
`.halt`；终态带子 = 第 2 轮后的编码（`q = 1`、`ho^2 · hz^4`、左格区三格空白）。 -/
example :
    (stepDynTM demoInp 0 5 5).run
      ((∑ i ∈ Finset.range 2, costOf 5 5 demoInp
        (demoInp.run i (initPad demoInp 3 [false, true]))) + 1)
      ⟨StR.entry 0 0, [], hs, initEnc demoInp 5 5 3 [false, true]⟩
    = ⟨StR.halt, [], hs,
        hz :: (List.replicate 2 ho ++ (List.replicate (5 - 1) hz
          ++ (hs :: (cellsOf 5 [0, 0, 0] ++ headcell 5 1 ++ cell 5 1 ++ [] ++ hm :: []))))⟩ := by
  set_option maxRecDepth 1000000 in
  decide

/-- **定理非空**：同一台 `demoInp`、`x = [false, true]`、`W = 5`、`P = 5` 满足
`sim_init_halts` 的 **全部前提**（前两条对 `i` 逐个展开后 `decide`）。 -/
example : ∃ T_final : List ΓH,
    (stepDynTM demoInp 0 5 5).run
      ((∑ i ∈ Finset.range 2, costOf 5 5 demoInp
        (demoInp.run i (initPad demoInp 3 [false, true]))) + 1)
      ⟨StR.entry 0 0, [], hs, initEnc demoInp 5 5 3 [false, true]⟩
    = ⟨StR.halt, [], hs, T_final⟩ := by
  obtain ⟨T, h1, -⟩ :=
    sim_init_halts demoInp 0 5 5 2 [false, true]
      (by decide) (by decide) (by decide)
      (by intro i hi; interval_cases i <;> decide)
      (by intro i hi; interval_cases i <;> decide)
      (by decide)
  exact ⟨T, h1⟩

end SimInit
end PvsNP

#print axioms PvsNP.SimInit.initPad_state
#print axioms PvsNP.SimInit.padL_initPad
#print axioms PvsNP.SimInit.pad_step
#print axioms PvsNP.SimInit.pad_run
#print axioms PvsNP.SimInit.pad_run_info
#print axioms PvsNP.SimInit.stepOk_pad
#print axioms PvsNP.SimInit.initEnc_rep
#print axioms PvsNP.SimInit.lc_padL
#print axioms PvsNP.SimInit.sim_init_halts_core
#print axioms PvsNP.SimInit.sim_init_halts
#print axioms PvsNP.SimInit.sim_init_halts_enc
