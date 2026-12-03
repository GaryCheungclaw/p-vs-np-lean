import PvsNP.VerdictSimMachine

/-!
# E5 限步模拟器：`Fin` 版单步解释器（缺口 (a) 的正面补丁）

`Clock.tableTMOf M d : TM ℕ ℕ` 是「读表机」的值层实现，`Clock.tableTM_step` 已证
它单步 == 原机单步的抹索引。缺的是把它落回 `TM (Fin K) (Fin M')`。

本文件的观察：**完全不需要去 `Finitize.finitize` 那条路**（它只吃 `TM ℕ ΓH`，
且要 `StateBounded`）。因为 `tableTMOf` 的可达状态/符号本来就是 `Fin k` / `Fin m`
的像（`castCfg`），所以我们直接**按 `Fin` 重写转移表**：

* `finUp`：`Fin k ↪ Fin K`（`k ≤ K`）；
* `stepFin M d K M' hK hM : TM (Fin K) (Fin M')`：δ 在「界内」查 `M` 的表，
  界外原地不动（界外永远到不了，见 `cfgUp_reach`——本文件只用得到 `cfgUp_step`）；
* `cfgUp`：配置层面的同一嵌入；
* `cfgUp_move` / `cfgUp_step`：**单步交换图**（语义不重证：`TM.move` 逐分支，
  空白符号靠 `Fin` 由 `val` 决定而相等）；
* `cfgUp_run` / `stepFin_run_init`：抬到 `t` 步；
* `cfgUp_space`：格数逐点相等。

然后给 `StepTrace` 的**接口修正**：原 `StepTrace.trace` 要求
`N.run (t*L) = f (s.M.run t)`，`f` 与 `t` 无关 —— 这与「步数计数器」不相容
（计数器在时刻 `t` 的值必须是 `t` 的函数，而 `f` 只看配置）。所以本文件给出
`StepTraceLoose`：把 `f` 改成 `ℕ → Cfg → Cfg`（按时刻），其余字段逐字不变，
并证明 `StepTraceLoose s → VerdictSimulates s`（`trace` 在旧证明里本来就没被用到，
所以这条规约的证明与原 `verdictSimulates_of_stepTrace` 同构）。

零 sorry / 零 admit / 零新 axiom。
-/

set_option autoImplicit false
set_option linter.deprecated false

namespace PvsNP

/-! ## §1 `Fin` 嵌入与 `Fin` 版读表机 -/

/-- `Fin k ↪ Fin K`（`h : k ≤ K`）。 -/
def finUp {k K : ℕ} (h : k ≤ K) (x : Fin k) : Fin K := ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩

@[simp] theorem finUp_val {k K : ℕ} (h : k ≤ K) (x : Fin k) : (finUp h x).val = x.val := rfl

theorem finUp_injective {k K : ℕ} (h : k ≤ K) : Function.Injective (finUp h) :=
  fun _ _ hab => Fin.ext (by simpa using congrArg Fin.val hab)

/-- `Fin` 版读表机：界内查 `M` 的表，界外原地不动。 -/
def stepFin {k m : ℕ} (M : TM (Fin k) (Fin m)) (_d : ℕ) (K M' : ℕ)
    (hK : k ≤ K) (hM : m ≤ M') : TM (Fin K) (Fin M') where
  start := finUp hK M.start
  accept := finUp hK M.accept
  reject := finUp hK M.reject
  blank := finUp hM M.blank
  inp := fun b => finUp hM (M.inp b)
  δ := fun q g =>
    if h : q.val < k ∧ g.val < m then
      (finUp hK (M.δ ⟨q.val, h.1⟩ ⟨g.val, h.2⟩).1,
        finUp hM (M.δ ⟨q.val, h.1⟩ ⟨g.val, h.2⟩).2.1,
        (M.δ ⟨q.val, h.1⟩ ⟨g.val, h.2⟩).2.2)
    else (q, g, Dir.stay)

/-- 配置层面的嵌入。 -/
def cfgUp {k m K M' : ℕ} (hK : k ≤ K) (hM : m ≤ M') (c : Cfg (Fin k) (Fin m)) :
    Cfg (Fin K) (Fin M') :=
  ⟨finUp hK c.state, c.left.map (finUp hM), finUp hM c.head, c.right.map (finUp hM)⟩

@[simp] theorem cfgUp_state {k m K M' : ℕ} (hK : k ≤ K) (hM : m ≤ M')
    (c : Cfg (Fin k) (Fin m)) : (cfgUp hK hM c).state = finUp hK c.state := rfl

@[simp] theorem cfgUp_left {k m K M' : ℕ} (hK : k ≤ K) (hM : m ≤ M')
    (c : Cfg (Fin k) (Fin m)) : (cfgUp hK hM c).left = c.left.map (finUp hM) := rfl

@[simp] theorem cfgUp_head {k m K M' : ℕ} (hK : k ≤ K) (hM : m ≤ M')
    (c : Cfg (Fin k) (Fin m)) : (cfgUp hK hM c).head = finUp hM c.head := rfl

@[simp] theorem cfgUp_right {k m K M' : ℕ} (hK : k ≤ K) (hM : m ≤ M')
    (c : Cfg (Fin k) (Fin m)) : (cfgUp hK hM c).right = c.right.map (finUp hM) := rfl

/-- 嵌入不改格数。 -/
@[simp] theorem cfgUp_space {k m K M' : ℕ} (hK : k ≤ K) (hM : m ≤ M')
    (c : Cfg (Fin k) (Fin m)) : (cfgUp hK hM c).space = c.space := by
  simp [Cfg.space]

/-- **停机判定交换图**。 -/
theorem cfgUp_halted_iff {k m K M' : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (hK : k ≤ K) (hM : m ≤ M') (c : Cfg (Fin k) (Fin m)) :
    (stepFin M d K M' hK hM).halted (cfgUp hK hM c) ↔ M.halted c := by
  simp only [TM.halted, cfgUp, stepFin, finUp, Fin.ext_iff]

/-! ## §2 单步交换图 -/

/-- 界内时 `stepFin` 的转移就是 `M` 的转移（值层搬过来，不重证）。 -/
theorem stepFin_delta {k m K M' : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (hK : k ≤ K) (hM : m ≤ M') (c : Cfg (Fin k) (Fin m)) :
    (stepFin M d K M' hK hM).δ (finUp hK c.state) (finUp hM c.head)
      = (finUp hK (M.δ c.state c.head).1, finUp hM (M.δ c.state c.head).2.1,
          (M.δ c.state c.head).2.2) := by
  have hlt : (finUp hK c.state).val < k ∧ (finUp hM c.head).val < m :=
    ⟨c.state.isLt, c.head.isLt⟩
  have hq : (⟨(finUp hK c.state).val, hlt.1⟩ : Fin k) = c.state := Fin.ext rfl
  have hg : (⟨(finUp hM c.head).val, hlt.2⟩ : Fin m) = c.head := Fin.ext rfl
  simp only [stepFin, dif_pos hlt, hq, hg]

/-- **移动交换图**：`TM.move` 只用到 `blank`，嵌进去逐分支相等。 -/
theorem cfgUp_move {k m K M' : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (hK : k ≤ K) (hM : m ≤ M') (s : Fin k) (l : List (Fin m)) (a : Fin m)
    (r : List (Fin m)) (dir : Dir) :
    TM.move (M := stepFin M d K M' hK hM) (finUp hK s) (l.map (finUp hM)) (finUp hM a)
        (r.map (finUp hM)) dir
      = cfgUp hK hM (TM.move (M := M) s l a r dir) := by
  cases dir with
  | stay => rfl
  | left =>
    cases l with
    | nil => simp [TM.move, cfgUp, stepFin]
    | cons x xs => simp [TM.move, cfgUp]
  | right =>
    cases r with
    | nil => simp [TM.move, cfgUp, stepFin]
    | cons y ys => simp [TM.move, cfgUp]

/-- **单步交换图**（未停机时）：`stepFin` 走一步 = 原机走一步的嵌入。 -/
theorem cfgUp_step {k m K M' : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (hK : k ≤ K) (hM : m ≤ M') (c : Cfg (Fin k) (Fin m)) (hc : ¬ M.halted c) :
    (stepFin M d K M' hK hM).step (cfgUp hK hM c) = cfgUp hK hM (M.step c) := by
  have hch : ¬ (stepFin M d K M' hK hM).halted (cfgUp hK hM c) :=
    fun h => hc ((cfgUp_halted_iff M d hK hM c).1 h)
  simp only [TM.step, if_neg hch, if_neg hc, cfgUp_state, cfgUp_head, cfgUp_left, cfgUp_right]
  have hlt : (finUp hK c.state).val < k ∧ (finUp hM c.head).val < m :=
    ⟨c.state.isLt, c.head.isLt⟩
  simp only [stepFin, dif_pos hlt]
  exact cfgUp_move M d hK hM (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
    (M.δ c.state c.head).2.2

/-! ## §3 抬到 `run` -/

theorem cfgUp_run {k m K M' : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (hK : k ≤ K) (hM : m ≤ M') (t : ℕ) (c : Cfg (Fin k) (Fin m)) :
    (stepFin M d K M' hK hM).run t (cfgUp hK hM c) = cfgUp hK hM (M.run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [TM.run, TM.run]
    by_cases hc : M.halted c
    · have h1 : (stepFin M d K M' hK hM).step (cfgUp hK hM c) = cfgUp hK hM c :=
        TM.step_of_halted _ ((cfgUp_halted_iff M d hK hM c).2 hc)
      have h2 : M.step c = c := TM.step_of_halted M hc
      rw [h1, h2]
      exact ih c
    · rw [cfgUp_step M d hK hM c hc]
      exact ih (M.step c)

/-- 初始格局交换图。 -/
theorem stepFin_init {k m K M' : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (hK : k ≤ K) (hM : m ≤ M') (x : List Bool) :
    (stepFin M d K M' hK hM).init x = cfgUp hK hM (M.init x) := by
  match x with
  | [] => rfl
  | b :: bs => simp only [TM.init, cfgUp, stepFin, List.map_map, List.map_nil, Function.comp_def]

/-- **轨迹账（`Fin` 层，缺口 (a) 的交付物）**：`t` 步 = 原机 `t` 步的嵌入。 -/
theorem stepFin_run_init {k m K M' : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (hK : k ≤ K) (hM : m ≤ M') (x : List Bool) (t : ℕ) :
    (stepFin M d K M' hK hM).run t ((stepFin M d K M' hK hM).init x)
      = cfgUp hK hM (M.run t (M.init x)) := by
  rw [stepFin_init, cfgUp_run]

/-- 空间账（等式，不是上界）。 -/
theorem stepFin_run_space {k m K M' : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (hK : k ≤ K) (hM : m ≤ M') (x : List Bool) (t : ℕ) :
    ((stepFin M d K M' hK hM).run t ((stepFin M d K M' hK hM).init x)).space
      = (M.run t (M.init x)).space := by
  rw [stepFin_run_init, cfgUp_space]

/-- 停机账：两边同真同假。 -/
theorem stepFin_run_halted_iff {k m K M' : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (hK : k ≤ K) (hM : m ≤ M') (x : List Bool) (t : ℕ) :
    (stepFin M d K M' hK hM).halted
        ((stepFin M d K M' hK hM).run t ((stepFin M d K M' hK hM).init x))
      ↔ M.halted (M.run t (M.init x)) := by
  rw [stepFin_run_init]
  exact cfgUp_halted_iff M d hK hM _

/-! ## §4 `StepTrace` 的接口修正：`trace` 必须按时刻索引

原 `StepTrace.trace` 的形状是 `N.run (t*L) (N.init x) = f (s.M.run t)`，`f` 与 `t` 无关。
但限步模拟器必须带一个**步数计数器**，而计数器在时刻 `t` 的读数就是 `t` 的函数：
只要被模拟机在 `[0,T]` 内出现重复配置（`configCount` 步内必然如此——鸽笼），
同一个 `f (cfg)` 就被要求同时等于两个计数器读数不同的格局，矛盾。
所以正确的接口是 `f : ℕ → Cfg → Cfg`（按时刻给编码）。其余五条账逐字不动。

（原证明里 `trace` 根本没被用到：`verdictSimulates_of_stepTrace` 解构时写成 `_f, … htrace`，
两个都没进证明体。所以放宽它不影响任何已证结论，只是把「不可满足的接口」改成
「可满足的接口」。） -/

/-- 与 `StepTrace` 只差 `trace` 的时刻索引：`f : ℕ → Cfg → Cfg`。 -/
structure StepTraceLoose (s : SpaceDecider) where
  K : ℕ
  M' : ℕ
  N : TM (Fin K) (Fin M')
  L : ℕ
  hL : 0 < L
  /-- **按时刻的**轨迹映射（计数器在时刻 `t` 的读数就编码在这里） -/
  f : ℕ → Cfg (Fin s.k) (Fin s.m) → Cfg (Fin K) (Fin M')
  d' : ℕ
  hK : L * (s.k + 1) ≤ K
  hm : s.m ≤ M'
  hd : s.d ≤ d'
  trace : ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
    N.run (t * L) (N.init x) = f t (s.M.run t (s.M.init x))
  halts : ∀ x : List Bool, N.halted (N.run (Tbudget s x * L) (N.init x))
  spaceLe : ∀ (x : List Bool) (i : ℕ), i ≤ Tbudget s x * L →
    (N.run i (N.init x)).space ≤ x.length ^ d' + d'
  stateProj : ∀ x : List Bool,
    (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      ((N.run (Tbudget s x * L) (N.init x)).state = N.accept ↔
        (s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept)
  overflowKill : ∀ x : List Bool,
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      (N.run (Tbudget s x * L) (N.init x)).state ≠ N.accept

/-- **`StepTraceLoose` ⇒ `VerdictSimulates`**（与 `verdictSimulates_of_stepTrace` 同构）。 -/
theorem verdictSimulates_of_stepTraceLoose {s : SpaceDecider} (h : StepTraceLoose s) :
    VerdictSimulates s := by
  obtain ⟨K, M', N, L, _hL, _f, d', hK, hm, hd, _htrace, hhalts, hspace, hstate, hover⟩ := h
  refine ⟨K, M', N, d', ?_, ?_⟩
  · intro x
    have hSS : Mbudget s x ≤ x.length ^ d' + d' := pow_add_le_Mbudget hd
    have hfit : Tbudget s x * L ≤ configCount K M' (x.length ^ d' + d') :=
      configCount_mul_le hK hm hSS
    exact haltsInSpace_of_haltsInTime N x hfit (hhalts x) (fun i hi => hspace x i hi)
  · intro x
    have hSS : Mbudget s x ≤ x.length ^ d' + d' := pow_add_le_Mbudget hd
    have hfit : Tbudget s x * L ≤ configCount K M' (x.length ^ d' + d') :=
      configCount_mul_le hK hm hSS
    have hspN : ∀ i ≤ configCount K M' (x.length ^ d' + d'),
        (N.run i (N.init x)).space ≤ x.length ^ d' + d' := by
      intro i hi
      by_cases hle : i ≤ Tbudget s x * L
      · exact hspace x i hle
      · rw [TM.run_stable N (hhalts x) (by omega)]
        exact hspace x (Tbudget s x * L) le_rfl
    have haccN : acceptsInSpace N x (x.length ^ d' + d')
        = decide ((N.run (configCount K M' (x.length ^ d' + d')) (N.init x)).state = N.accept) :=
      acceptsInSpace_eq_state N x (x.length ^ d' + d') (configCount K M' (x.length ^ d' + d'))
        le_rfl hspN
    have hrunN : N.run (configCount K M' (x.length ^ d' + d')) (N.init x)
        = N.run (Tbudget s x * L) (N.init x) :=
      TM.run_stable N (hhalts x) hfit
    by_cases hov : ∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x
    · have haccM : acceptsInSpace s.M x (x.length ^ s.d + s.d)
          = decide ((s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept) :=
        acceptsInSpace_eq_state s.M x (Mbudget s x) (Tbudget s x) le_rfl hov
      rw [haccN, haccM, hrunN]
      rw [decide_eq_decide.mpr (hstate x hov)]
    · have hfalseM : acceptsInSpace s.M x (x.length ^ s.d + s.d) = false :=
        acceptsInSpace_false_of_overflow s.M x (Mbudget s x) hov
      have hfalseN : acceptsInSpace N x (x.length ^ d' + d') = false := by
        rw [haccN, hrunN]
        simp [hover x hov]
      rw [hfalseM, hfalseN]

/-- 修正后的缺口（应当是**可满足的**那一条）。 -/
def StepSimGapLoose : Prop := ∀ s : SpaceDecider, Nonempty (StepTraceLoose s)

theorem pspaceVerdictSim_of_stepSimGapLoose (h : StepSimGapLoose) : PSPACEVerdictSim :=
  fun s => verdictSimulates_of_stepTraceLoose (Classical.choice (h s))


/-! ## §5 与旧接口的关系：`StepTrace ⇒ StepTraceLoose`，以及到 `PSPACE ⊆ DSPACEStrict` 的推论 -/

/-- **旧 ⇒ 新**：`f` 与 `t` 无关的 `trace` 特例是「按时刻」的特例（`f t := f`）。 -/
def stepTrace_to_loose {s : SpaceDecider} (h : StepTrace s) : StepTraceLoose s := by
  obtain ⟨K, M', N, L, hL, f, d', hK, hm, hd, trace, halts, spaceLe, stateProj, overflowKill⟩ := h
  exact ⟨K, M', N, L, hL, fun _ c => f c, d', hK, hm, hd,
    fun x t ht => trace x t ht, halts, spaceLe, stateProj, overflowKill⟩

/-- 修正后的接口在「真停机」机器上仍然可满足（不是把缺口定义成空）。 -/
theorem stepTraceLoose_of_halting (s : SpaceDecider)
    (h : ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    Nonempty (StepTraceLoose s) := by
  obtain ⟨ht⟩ := stepTrace_of_halting s h
  exact ⟨stepTrace_to_loose ht⟩

/-- **修正后的缺口 ⇒ `PSPACE ⊆ DSPACEStrict`**。 -/
theorem pspace_subset_dspaceStrict_of_stepSimGapLoose (h : StepSimGapLoose) :
    PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_verdictSim (pspaceVerdictSim_of_stepSimGapLoose h)

/-! ## §6 旧接口 `trace` 的一条硬推论（为什么计数器必须走 `StepTraceLoose`）

`StepTrace.trace` 的 `f` 与 `t` 无关，于是「`s.M` 回到它在 `T` 步时的配置」会强制
`N` 在**更早的**时刻就已经停机。这一条把「计数器」和旧接口的矛盾说清楚了：
计数器的读数在时刻 `t` 是 `t` 的函数，所以带计数器的 `N` 在 `t·L` 与 `T·L`
不可能停机/不停机状态相同 —— 除非 `s.M` 在那两点配置相同。

（鸽笼：`s.M` 在 `configCount` 步内、不超空间时必出现重复配置。所以对「不超空间的
非停机机」来说，旧接口要求 `N` 在第一次重复之前就停机，也就是要求在重复时刻前
**不看计数器**就给出判定。这正是把 `f` 改成 `ℕ → Cfg → Cfg` 的动机。） -/

/-- **旧接口的早停约束**：`s.M` 在 `t` 步的配置等于它在 `T` 步的配置（`t ≤ T`）时，
`StepTrace` 的 `N` 在 `t·L` 步就已经停机。 -/
theorem stepTrace_early_halt {s : SpaceDecider} (h : StepTrace s) (x : List Bool) (t : ℕ)
    (ht : t ≤ Tbudget s x)
    (hrep : s.M.run t (s.M.init x) = s.M.run (Tbudget s x) (s.M.init x)) :
    h.N.halted (h.N.run (t * h.L) (h.N.init x)) := by
  have h1 : h.N.run (t * h.L) (h.N.init x) = h.f (s.M.run (Tbudget s x) (s.M.init x)) := by
    rw [h.trace x t ht, hrep]
  have h2 : h.N.run (Tbudget s x * h.L) (h.N.init x)
      = h.f (s.M.run (Tbudget s x) (s.M.init x)) := h.trace x (Tbudget s x) le_rfl
  have e : h.N.run (t * h.L) (h.N.init x)
      = h.N.run (Tbudget s x * h.L) (h.N.init x) := by rw [h1, h2]
  rw [e]
  exact h.halts x


/-- **一般形式**：`s.M` 的两步配置相同 ⇒ `N` 在这两步的 `L` 倍时刻格局相同；
于是「后一刻已停机」⇒「前一小时刻已停机」（停机是吸收态）。 -/
theorem stepTrace_halted_at_earlier {s : SpaceDecider} (h : StepTrace s) (x : List Bool)
    {t₁ t₂ : ℕ} (h1 : t₁ ≤ Tbudget s x) (h2 : t₂ ≤ Tbudget s x)
    (hrep : s.M.run t₁ (s.M.init x) = s.M.run t₂ (s.M.init x))
    (hhalts : h.N.halted (h.N.run (t₂ * h.L) (h.N.init x))) :
    h.N.halted (h.N.run (t₁ * h.L) (h.N.init x)) := by
  have e : h.N.run (t₁ * h.L) (h.N.init x) = h.N.run (t₂ * h.L) (h.N.init x) := by
    rw [h.trace x t₁ h1, hrep, ← h.trace x t₂ h2]
  rw [e]
  exact hhalts


/-! ## §7 端到端：`stepFin` 真的插进 `StepTraceLoose`（不用 `padTM` / `mapTM`）

只给「被模拟机自己停机」这一种情形做实例（这正是缺口之外的部分），
目的是验证 `stepFin` 的界面（`K = s.k+1`、`M' = s.m`、`L = 1`、`f t = cfgUp`）
与 `StepTraceLoose` 的六条账**逐条对得上**。 -/

/-- **`stepFin` 版 `StepTraceLoose`**（真停机的机器上）。 -/
theorem stepTraceLoose_of_halting_via_stepFin (s : SpaceDecider)
    (h : ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    Nonempty (StepTraceLoose s) := by
  classical
  have hk : s.k ≤ s.k + 1 := Nat.le_succ _
  have hm : s.m ≤ s.m := le_rfl
  have hdata : ∀ x : List Bool, ∃ t ≤ Tbudget s x,
      s.M.halted (s.M.run t (s.M.init x)) ∧
      ∀ i ≤ t, (s.M.run i (s.M.init x)).space ≤ Mbudget s x := by
    intro x
    obtain ⟨t, ht, hhalt, hspace⟩ :=
      (haltsInSpace_iff_steps s.M x (Mbudget s x)).1 (h x)
    exact ⟨t, ht, hhalt, hspace⟩
  refine ⟨{
    K := s.k + 1
    M' := s.m
    N := stepFin s.M s.d (s.k + 1) s.m hk hm
    L := 1
    hL := by omega
    f := fun _ => cfgUp hk hm
    d' := s.d
    hK := by omega
    hm := le_rfl
    hd := le_rfl
    trace := ?_
    halts := ?_
    spaceLe := ?_
    stateProj := ?_
    overflowKill := ?_ }⟩
  · -- trace
    intro x t _
    rw [Nat.mul_one, stepFin_run_init]
  · -- halts
    intro x
    obtain ⟨t, ht, hhalt, -⟩ := hdata x
    have hT : s.M.halted (s.M.run (Tbudget s x) (s.M.init x)) := by
      rw [TM.run_stable s.M hhalt ht]; exact hhalt
    rw [Nat.mul_one, stepFin_run_halted_iff]
    exact hT
  · -- spaceLe
    intro x i hi
    rw [Nat.mul_one] at hi
    obtain ⟨t, ht, hhalt, hspace⟩ := hdata x
    rw [stepFin_run_space]
    by_cases hit : i ≤ t
    · exact hspace i hit
    · rw [TM.run_stable s.M hhalt (by omega)]
      exact hspace t le_rfl
  · -- stateProj
    intro x _
    rw [Nat.mul_one, stepFin_run_init]
    show finUp hk (s.M.run (Tbudget s x) (s.M.init x)).state = finUp hk s.M.accept ↔
      (s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept
    exact ⟨fun hh => finUp_injective hk hh, fun hh => by rw [hh]⟩
  · -- overflowKill
    intro x hov
    obtain ⟨t, ht, hhalt, hspace⟩ := hdata x
    rw [Nat.mul_one, stepFin_run_init]
    intro he
    exact hov (fun i hi => by
      by_cases hit : i ≤ t
      · exact hspace i hit
      · rw [TM.run_stable s.M hhalt (by omega)]
        exact hspace t le_rfl)

end PvsNP
