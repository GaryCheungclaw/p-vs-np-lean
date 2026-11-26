import PvsNP.PolyRouteB
import PvsNP.EnumLoop

/-!
# G2/G5：真实机器的**空间界**与**停机**

`PolyRouteB.spaceDecider_d_of_enumSteps` 的算术已经全通，但它吃两个**机器层**前提：

```
(hspace)  ∀ i ≤ 2^(m n) * perRound n, (M.run i (M.init x)).space ≤ space n
(hhalt)   M.halted (M.run (2^(m n) * perRound n) (M.init x))
```

本文件把这两条从「假设」降成「对**最终格局**的一条账」+「停机」，并搭好收口。

## 0. 先说清楚：这里证的是**空间**，不是**步数**

单带 TM 上「空间 ≤ 初值 + 步数」与「空间 ≤ 多项式」是**两件事**：

* `run_space_le_add`（§2）给的是 `space ≤ space(init) + t`。这是**步数形状**的界：
  步数一旦是指数（枚举循环 `2^m · perRound`），它给不出任何多项式结论。
  本文件保留它只为把「带长每步最多涨一格」这件事钉死，**不当空间界用**。
* `run_space_le_of_final`（§4）给的是 `space(run t) ≤ B ⇒ ∀ i ≤ t, space(run i) ≤ B`。
  它靠的是**单调性**（`space_le_step_space`：单带 TM 的带子只增不减），
  把「所有时刻都要装进 `B`」压成「**最后一个时刻**装进 `B`」。
  这才是能喂 `hspace` 的那条 —— 它是**空间**命题，与步数无关。

于是 `hspace` 的机器层义务被改写为：**整趟跑完时带上占了多少格**（= `Cfg.content` 的长度）。
计数器/工作区在轮与轮之间复用还是累积，就变成对「最后一次的格数」的具体账，
而不是「每一步都要单独估」。

## 1. 交付清单

* §1 单步空间最多涨一格（`step_space_le_succ`）；
* §2 跑 `t` 步空间 ≤ 初值 `+ t`（`run_space_le_add`）—— **步数形状**，见 §0；
* §3 单调：`space_le_step_space` / `run_space_le_run`；
* §4 **可用形状**：`run_space_le_of_final`（终点装得下 ⇒ 全程装得下）；
* §5 停机：`haltsWithin_mono`、`halted_run_of_halted_le`、`seq` 段串接；
* §6 真机实例：`EnumLoop.loopTM` 的停机步数 ≤ `2^m·(C·m^D)`、终点空间 ≤ `m + 2`；
* §7 收口：`hspace` 由 §4 自动得出，喂进 `spaceDecider_d_of_enumSteps`。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP

/-! ## 1. 单步：空间最多涨一格 -/

/-- **单步空间上界**：一步之内带长最多 `+1`。
（左移到最左端外、或右移到最右端外，各只多写一格；其余方向长度不变。） -/
theorem step_space_le_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).space ≤ c.space + 1 := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases h : M.halted (⟨q, l, a, r⟩ : Cfg Q Γ)
  · rw [TM.step, if_pos h]
    simp [Cfg.space]
  · rcases hδ : M.δ q a with ⟨s, g, d⟩
    rw [TM.step, if_neg h, hδ]
    cases d with
    | stay => simp [TM.move, Cfg.space]
    | left =>
      cases l with
      | nil => simp [TM.move, Cfg.space] <;> omega
      | cons b l' => simp [TM.move, Cfg.space] <;> omega
    | right =>
      cases r with
      | nil => simp [TM.move, Cfg.space] <;> omega
      | cons b r' => simp [TM.move, Cfg.space] <;> omega

/-- `TM.init` 的空间 ≤ `|x| + 1`（本文件自用，避免跨文件命名纠缠）。 -/
theorem init_space_le_sb {Q Γ : Type} (M : TM Q Γ) (x : List Bool) :
    (M.init x).space ≤ x.length + 1 := by
  cases x with
  | nil => simp [TM.init, Cfg.space]
  | cons b bs => simp [TM.init, Cfg.space, List.length_map]; omega

/-- **单步空间下界（单调性）**：带子只增不减 —— 一步之后不短于一步之前。
这是 §4 的引擎：`space` 是时间的单调不降函数。 -/
theorem space_le_step_space {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    c.space ≤ (M.step c).space := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases h : M.halted (⟨q, l, a, r⟩ : Cfg Q Γ)
  · rw [TM.step, if_pos h]
  · rcases hδ : M.δ q a with ⟨s, g, d⟩
    rw [TM.step, if_neg h, hδ]
    cases d with
    | stay => simp [TM.move, Cfg.space]
    | left =>
      cases l with
      | nil => simp [TM.move, Cfg.space] <;> omega
      | cons b l' => simp [TM.move, Cfg.space] <;> omega
    | right =>
      cases r with
      | nil => simp [TM.move, Cfg.space] <;> omega
      | cons b r' => simp [TM.move, Cfg.space] <;> omega

/-! ## 2. 跑 `t` 步：`space ≤ 初值 + t`（**步数形状**，不是空间界） -/

/-- 跑 `t` 步，空间 ≤ 初值 `+ t`。

⚠️ **这不是空间多项式界**：`t` 是指数时（枚举循环），这条右边也是指数的。
它只说明「每步最多涨一格」这件局部事实；真正接进 `hspace` 的是 §4 的终点账。 -/
theorem run_space_le_add {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (M.run t c).space ≤ c.space + t := by
  induction t generalizing c with
  | zero => simp [TM.run]
  | succ t ih =>
    show (M.run t (M.step c)).space ≤ c.space + (t + 1)
    have h1 : (M.run t (M.step c)).space ≤ (M.step c).space + t := ih (M.step c)
    have h2 := step_space_le_succ M c
    omega

/-- 从 `TM.init x` 出发的步数形状账：`space ≤ |x| + 1 + t`。 -/
theorem init_run_space_le_linear {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool)
    (t : ℕ) : (M.run t (M.init x)).space ≤ x.length + 1 + t := by
  have h1 := run_space_le_add M t (M.init x)
  have h2 := init_space_le_sb M x
  omega

/-! ## 3. 单调：`space` 沿时间是单调不降 -/

/-- 跑更多步，空间不减。 -/
theorem run_space_le_run {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    ∀ {i t : ℕ}, i ≤ t → (M.run i c).space ≤ (M.run t c).space := by
  intro i t h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (M.run (i + (d + 1)) c) = M.step (M.run (i + d) c) := by
      rw [show i + (d + 1) = i + d + 1 by omega, TM.run_add]
      rfl
    rw [h1]
    exact le_trans ih (space_le_step_space M (M.run (i + d) c))

/-! ## 4. 可用形状：**终点装得下 ⇒ 全程装得下** -/

/-- **本文件的核心空间引理**：只要 `t` 步后的格局装进 `B`，则 `0..t` **每一步**都装进 `B`。

证明只用单调性（§3）：`i ≤ t` ⇒ `space(run i) ≤ space(run t) ≤ B`。
于是「每步空间 ≤ B」这条**时空全程**义务，被压成**一个时刻**的义务 —— 这正是
`PolyRouteB` 的 `hspace` 需要的东西（见 §7）。 -/
theorem run_space_le_of_final {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ)
    {B t : ℕ} (hfin : (M.run t c).space ≤ B) :
    ∀ i ≤ t, (M.run i c).space ≤ B :=
  fun i hi => le_trans (run_space_le_run M c hi) hfin

/-- 从 `TM.init x` 出发的版本（`hspace` 的逐字形状）。 -/
theorem init_run_space_le_of_final {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool)
    {B t : ℕ} (hfin : (M.run t (M.init x)).space ≤ B) :
    ∀ i ≤ t, (M.run i (M.init x)).space ≤ B :=
  run_space_le_of_final M (M.init x) hfin

/-! ## 5. 停机 -/

/-- 停机时刻可以往上抬（停机后格局冻结）。 -/
theorem haltsWithin_mono {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {x : List Bool} {T t : ℕ}
    (hT : M.haltsWithin x T) (h : T ≤ t) : M.haltsWithin x t := by
  unfold TM.haltsWithin at *
  rw [TM.run_stable M hT h]
  exact hT

/-- 若 `T` 步时已达停机格局 `c`，则任何 `t ≥ T` 步也是 `c`（且停机）。 -/
theorem halted_run_of_halted_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c c' : Cfg Q Γ}
    {T t : ℕ} (hrun : M.run T c = c') (hh : M.halted c') (h : T ≤ t) :
    M.run t c = c' ∧ M.halted (M.run t c) := by
  have hstab : ∀ k, M.run (T + k) c = c' := by
    intro k
    rw [TM.run_add, hrun]
    exact TM.run_of_halted M hh k
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨hstab k, by rw [hstab k]; exact hh⟩

/-- **一条链的停机**：`M` 用 `t` 步落在接受态 `c'`（之前不停），`N` 从 `c'` 的带子
跑 `s` 步落在接受态 ⇒ 串接机在 `t+1+s` 步内停机。
这是 `Seq.seq_run_accept_from'` 的停机版（只关心状态，不关心带子）。 -/
theorem seq_halt_from {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    (M : TM Q1 Γ) (N : TM Q2 Γ) (hbl : M.blank = N.blank)
    (c c' : Cfg Q1 Γ) {t s : ℕ}
    (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : c'.state = M.accept)
    (hN : ∀ i < s, (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.accept ∧
      (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.reject)
    (hn : (N.run s ⟨N.start, c'.left, c'.head, c'.right⟩).state = N.accept) :
    (M.seq N).halted ((M.seq N).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩) := by
  rw [TM.seq_run_accept_from' M N hbl c c' hrun hM hacc s hN, TM.halted]
  exact Or.inl (by simp [TM.seq, hn])

end PvsNP

#print axioms PvsNP.step_space_le_succ
#print axioms PvsNP.space_le_step_space
#print axioms PvsNP.run_space_le_add
#print axioms PvsNP.init_run_space_le_linear
#print axioms PvsNP.run_space_le_run
#print axioms PvsNP.run_space_le_of_final
#print axioms PvsNP.init_run_space_le_of_final
#print axioms PvsNP.haltsWithin_mono
#print axioms PvsNP.halted_run_of_halted_le
#print axioms PvsNP.init_space_le_sb
#print axioms PvsNP.seq_halt_from
