import PvsNP.AskBranch
import PvsNP.SpaceSim

/-!
# G2 · `ComputesBoolInSpace` 的组合引理（洞#2）

`GAP_AUDIT_2_20261128.md` §4 洞#2：把「布局机 ▸ 核心机 ⇒ 一台机」写死，
并把「爆空间 ⇒ `false`」这条**语义**显式成定理（它不是免费的：`acceptsInSpaceBound`
在 `runInSpace` 返回 `none` 时给 `false`，见 `SpaceSim.lean:58-66`）。

## 三条

1. `computesBool_overflow_false`：空间爆了 ⇒ 答案 `false`（口径逐字）。
2. `computesBool_of_prepend`：**G3 不并行** —— 布局机是同一台机的**前缀**：
   复合机的初始格局 = 布局机的初始格局，跑 `k+1` 步后落在核心机的初始格局
   `M.init (layout x)`，此后核心机原样接管。没有第二台机、没有第二张带。
3. `computesBool_transfer_pad`：把上面这条 + 空间账（`Cfg.space` 逐点 ≤ 预算、
   步数 ≤ `configCount`）打包成「复合机算同一个布尔函数」的 `∃ c, runInSpace = some c` 口径。
   状态数取 `Fintype.card (Q1 ⊕ Q2)`、字母表 `Fintype.card Γ`（与 `ComputesBoolInSpace`
   的 `configCount k m S` 同一算式；`Q1 ⊕ Q2 ≃ Fin _` 的重标号是洞#3 的 `finitize` 的活）。

零 sorry / 零 admit；公理 ⊆ `propext / Quot.sound / Classical.choice`；未改任何已有 `.lean`。
-/

namespace PvsNP
namespace ComputesCompose

open PvsNP.AskBranch

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 400000

/-! ## 1. 爆空间 ⇒ `false`（语义，必须显式写） -/

/-- `M` 在预算 `S`、步数 `tmax` 内**跑爆了空间**（`runInSpace` 返回 `none`）⇒
`acceptsInSpaceBound` 给 `false`。这是 `SpaceSim.lean` 里 `match ... | none => false`
那一支的显式陈述：**不是**「答案错」，而是「空间超了就报 false」的口径。 -/
theorem computesBool_overflow_false {Q Γ : Type} [DecidableEq Q]
    (M : TM Q Γ) (x : List Bool) (S tmax : ℕ)
    (h : M.runInSpace S tmax (M.init x) = none) :
    M.acceptsInSpaceBound x S tmax = false := by
  simp [TM.acceptsInSpaceBound, h]

/-- 「空间预算内没停机」也一样落 `false`（`runInSpace` 只可能 `some` / `none`）：
这是上一条的配套口径，防止有人把 `none` 读成「未知」。 -/
theorem computesBool_no_output_false {Q Γ : Type} [DecidableEq Q]
    (M : TM Q Γ) (x : List Bool) (S tmax : ℕ)
    (h : ∀ c, M.runInSpace S tmax (M.init x) ≠ some c) :
    M.acceptsInSpaceBound x S tmax = false := by
  cases hr : M.runInSpace S tmax (M.init x) with
  | none => exact computesBool_overflow_false M x S tmax hr
  | some c => exact absurd hr (h c)

/-! ## 2. 复合机：布局机作前缀（G3） -/

/-- 「布局机 `L` + 核心机 `M`，一台机」：`L` 接受 ⇒ 一步换到 `M` 的起始态（同带子继续）；
`L` 拒绝 ⇒ 直接落到 `M` 的拒绝态（整机拒绝）。 -/
def padCompose {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    (L : TM Q1 Γ) (M : TM Q2 Γ) : TM (Q1 ⊕ Q2) Γ :=
  seqBranch L M M.start M.reject

/-- 复合机的初始格局**就是**布局机的初始格局（换标号）。 -/
theorem padCompose_init {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    (L : TM Q1 Γ) (M : TM Q2 Γ) (x : List Bool) :
    (padCompose L M).init x = mapSt Sum.inl (L.init x) := by
  cases x with
  | nil => rfl
  | cons b bs => rfl

/-- 核心机 `M` 段整段搬运：`M` 沿途不停机 ⇒ 复合机就是 `M` 的镜像（`Sum.inr` 侧）。 -/
theorem padCompose_run_inr {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    (L : TM Q1 Γ) (M : TM Q2 Γ) (hblank : L.blank = M.blank)
    (c0 : Cfg Q2 Γ) (t : ℕ)
    (h : ∀ j, j < t → ¬ M.halted (M.run j c0)) :
    (padCompose L M).run t (mapSt Sum.inr c0) = mapSt Sum.inr (M.run t c0) := by
  induction t generalizing c0 with
  | zero => rfl
  | succ t ih =>
    have hc0 : ¬ M.halted c0 := h 0 (by omega)
    have hna : c0.state ≠ M.accept := fun he => hc0 (Or.inl he)
    have hnr : c0.state ≠ M.reject := fun he => hc0 (Or.inr he)
    have hstep : (padCompose L M).step (mapSt Sum.inr c0) =
        mapSt Sum.inr (M.step c0) :=
      seqBranch_step_inr L M M.start M.reject hblank hna hnr c0.left c0.head c0.right
    have hshift : ∀ j, j < t → ¬ M.halted (M.run j (M.step c0)) := by
      intro j hj
      exact h (j + 1) (by omega)
    show (padCompose L M).run t ((padCompose L M).step (mapSt Sum.inr c0)) =
      mapSt Sum.inr (M.run t (M.step c0))
    rw [hstep, ih (M.step c0) hshift]

/-! ## 3. 前缀 + 交接：`k+1` 步从裸串到核心机初始格局 -/

/-- **G3 不并行**：同一台机、同一条输入。`L` 沿途不进自己的接受/拒绝态、跑 `k` 步后在接受态
停到「核心机初始格局」上 ⇒ 复合机跑 `k+1` 步到达 `M.init (layout x)` 的换标号形。
没有第二张带、没有并行；布局段就是这台机的前缀。 -/
theorem computesBool_of_prepend {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    (L : TM Q1 Γ) (M : TM Q2 Γ)
    (x : List Bool) (layout : List Bool) (k : ℕ)
    (hL : ∀ j, j < k → (L.run j (L.init x)).state ≠ L.accept ∧
      (L.run j (L.init x)).state ≠ L.reject)
    (hLout : L.run k (L.init x) =
      ⟨L.accept, (M.init layout).left, (M.init layout).head, (M.init layout).right⟩) :
    (padCompose L M).init x = mapSt Sum.inl (L.init x) ∧
      (padCompose L M).run (k + 1) ((padCompose L M).init x) =
        ⟨Sum.inr M.start, (M.init layout).left, (M.init layout).head,
          (M.init layout).right⟩ := by
  refine ⟨padCompose_init L M x, ?_⟩
  rw [padCompose_init L M x]
  unfold padCompose
  have hpre := seqBranch_run_inl L M M.start M.reject (L.init x) k hL
  have hbridge : (padCompose L M).step (mapSt Sum.inl (L.run k (L.init x))) =
      Cfg.mk (Sum.inr M.start) (M.init layout).left (M.init layout).head
        (M.init layout).right := by
    have : mapSt Sum.inl (L.run k (L.init x)) =
        (Cfg.mk (Sum.inl L.accept) (M.init layout).left (M.init layout).head
          (M.init layout).right : Cfg (Q1 ⊕ Q2) Γ) := by
      rw [hLout]; rfl
    rw [this]
    exact seqBranch_step_bridgeA L M M.start M.reject _ _ _
  rw [TM.run_add (m := k) (n := 1), hpre]
  exact hbridge

/-! ## 4. 空间账的转移：复合机算同一个布尔函数 -/

/-- 复合机的整段 `run`：`k+1` 步布局 + `t` 步核心，终点是核心机终态的换标号形。 -/
theorem padCompose_run_layout {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    (L : TM Q1 Γ) (M : TM Q2 Γ) (hblank : L.blank = M.blank)
    (x : List Bool) (layout : List Bool) (k t : ℕ)
    (hL : ∀ j, j < k → (L.run j (L.init x)).state ≠ L.accept ∧
      (L.run j (L.init x)).state ≠ L.reject)
    (hLout : L.run k (L.init x) =
      ⟨L.accept, (M.init layout).left, (M.init layout).head, (M.init layout).right⟩)
    (hM : ∀ j, j < t → ¬ M.halted (M.run j (M.init layout))) :
    (padCompose L M).run (k + 1 + t) ((padCompose L M).init x) =
      mapSt Sum.inr (M.run t (M.init layout)) := by
  obtain ⟨-, hpre1⟩ := computesBool_of_prepend L M x layout k hL hLout
  have hstep1 : (padCompose L M).run (k + 1) ((padCompose L M).init x) =
      ⟨Sum.inr M.start, (M.init layout).left, (M.init layout).head,
        (M.init layout).right⟩ := hpre1
  have hmi : (Cfg.mk (Sum.inr M.start) (M.init layout).left (M.init layout).head
      (M.init layout).right : Cfg (Q1 ⊕ Q2) Γ) = mapSt Sum.inr (M.init layout) := by
    cases hl : layout <;> rfl
  rw [show k + 1 + t = (k + 1) + t from by omega, TM.run_add (m := k + 1) (n := t),
    hstep1, hmi]
  exact padCompose_run_inr L M hblank (M.init layout) t hM

/-- **洞#2 主定理**：若

* 布局机 `L` 从 `L.init x` 在 `k x` 步内（沿途不触接受/拒绝）落到核心机初始格局 `M.init (layout x)`；
* 核心机 `M` 从 `M.init (layout x)` 在 `t x` 步内（沿途不停机）给出答案 `b`；
* 复合机全程（到 `k+1+t` 步）空间逐点 ≤ `S |x|`，且 `k+1+t ≤ configCount` 的步数账；

则**同一台**复合机 `padCompose L M` 在预算 `S`、`configCount (card (Q1⊕Q2)) (card Γ) (S |x|)`
内停下并给出同一个 `b` —— 这正是 `ComputesBoolInSpace` 的 `∃ c, runInSpace = some c` 口径
（`Fin` 重标号由洞#3 补齐）。 -/
theorem computesBool_transfer_pad {Q1 Q2 Γ : Type}
    [DecidableEq Q1] [DecidableEq Q2] [Fintype Q1] [Fintype Q2] [Fintype Γ]
    (L : TM Q1 Γ) (M : TM Q2 Γ) (hblank : L.blank = M.blank)
    (layout : List Bool → List Bool) (f : List Bool → Bool) (S : ℕ → ℕ)
    (k t : List Bool → ℕ)
    (hL : ∀ x j, j < k x → (L.run j (L.init x)).state ≠ L.accept ∧
      (L.run j (L.init x)).state ≠ L.reject)
    (hLout : ∀ x, L.run (k x) (L.init x) =
      ⟨L.accept, (M.init (layout x)).left, (M.init (layout x)).head,
        (M.init (layout x)).right⟩)
    (hM : ∀ x j, j < t x → ¬ M.halted (M.run j (M.init (layout x))))
    (hMout : ∀ x, ((M.run (t x) (M.init (layout x))).state = M.accept ∧ f x = true) ∨
      ((M.run (t x) (M.init (layout x))).state = M.reject ∧ f x = false))
    (hspace : ∀ x i, i ≤ k x + 1 + t x →
      ((padCompose L M).run i ((padCompose L M).init x)).space ≤ S x.length)
    (hbig : ∀ x, k x + 1 + t x ≤
      configCount (Fintype.card (Q1 ⊕ Q2)) (Fintype.card Γ) (S x.length)) :
    ∀ x, ∃ c : Cfg (Q1 ⊕ Q2) Γ,
      (padCompose L M).runInSpace (S x.length)
          (configCount (Fintype.card (Q1 ⊕ Q2)) (Fintype.card Γ) (S x.length))
          ((padCompose L M).init x) = some c ∧
        ((c.state = (padCompose L M).accept ∧ f x = true) ∨
          (c.state = (padCompose L M).reject ∧ f x = false)) := by
  intro x
  have hy : ∀ j, j < t x → ¬ M.halted (M.run j (M.init (layout x))) := hM x
  have hrun := padCompose_run_layout L M hblank x (layout x) (k x) (t x)
    (hL x) (hLout x) hy
  -- 复合机在 `k+1+t` 步已停机（终态就是核心机终态的换标号）
  have hhalt : (padCompose L M).haltsWithin x (k x + 1 + t x) := by
    unfold TM.haltsWithin
    rw [hrun]
    rcases hMout x with ⟨h1, -⟩ | ⟨h1, -⟩
    · refine Or.inl ?_
      show Sum.inr (M.run (t x) (M.init (layout x))).state = Sum.inr M.accept
      rw [h1]
    · refine Or.inr ?_
      show Sum.inr (M.run (t x) (M.init (layout x))).state = Sum.inr M.reject
      rw [h1]
  -- 停机后格局不变 ⇒ 全段空间账从 `k+1+t` 步抬到 `configCount` 步
  have hfull : ∀ i, i ≤ configCount (Fintype.card (Q1 ⊕ Q2)) (Fintype.card Γ) (S x.length) →
      ((padCompose L M).run i ((padCompose L M).init x)).space ≤ S x.length := by
    intro i hi
    by_cases hle : i ≤ k x + 1 + t x
    · exact hspace x i hle
    · push Not at hle
      have hstab : (padCompose L M).run i ((padCompose L M).init x) =
          (padCompose L M).run (k x + 1 + t x) ((padCompose L M).init x) :=
        TM.run_stable (padCompose L M) hhalt (le_of_lt hle)
      rw [hstab]
      exact hspace x _ (le_refl _)
  have hri := TM.runInSpace_eq_run (padCompose L M) (S x.length)
    (configCount (Fintype.card (Q1 ⊕ Q2)) (Fintype.card Γ) (S x.length))
    ((padCompose L M).init x) hfull
  refine ⟨mapSt Sum.inr (M.run (t x) (M.init (layout x))), ?_, ?_⟩
  · rw [hri]
    have hstab2 : (padCompose L M).run
        (configCount (Fintype.card (Q1 ⊕ Q2)) (Fintype.card Γ) (S x.length))
        ((padCompose L M).init x) =
        (padCompose L M).run (k x + 1 + t x) ((padCompose L M).init x) :=
      TM.run_stable (padCompose L M) hhalt (hbig x)
    rw [hstab2, hrun]
  · rcases hMout x with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, h2⟩
      show Sum.inr (M.run (t x) (M.init (layout x))).state = Sum.inr M.accept
      rw [h1]
    · refine Or.inr ⟨?_, h2⟩
      show Sum.inr (M.run (t x) (M.init (layout x))).state = Sum.inr M.reject
      rw [h1]

end ComputesCompose
end PvsNP
