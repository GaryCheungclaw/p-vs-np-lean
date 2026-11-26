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
* §7 收口：`hspace` 由 §4 自动得出，喂进 `spaceDecider_d_of_enumSteps`
  （`spaceDecider_d_of_finalSpace` / `spaceDecider_d_of_halt_le`）。

## 2. 还差什么（别哄）

`spaceDecider_d_of_halt_le` 的外部前提只剩三条，逐条写明：

1. **`m n ≤ n`**（枚举趟数 `2^(m n)` 的指数 ≤ 输入长）。这条 G1 已证（`candLen_le_input`，
   口径是 `encInput m tab y`），不是新假设。
2. **`hfin`：跑完时带上占多少格 ≤ `space |x|` 的多项式**。这是**空间**陈述（`Cfg.space`
   = 表段 + 计数器 + 工作区的编码长度）。仓库里对**逐段**有长度界（`tabBits ≤ |A|·W`、
   计数器 `2m+6`、`oneStep` 的 `W` 行等），但**没有**把它们加成整链的一行 —— 这是 G5 剩下的活。
3. **`hh`：在 `T x ≤ 2^(m x.length)·perRound` 步内停机**。对 `loopTM` 已在 §6 证掉；
   整链还缺前段（剥段机 / 铺带机）的同样两条。

而且还有个**结构性的**遗留（不在上面的前提里，而是「`M` 是不是真机器」这一层）：
**从 `TM.init x` 到枚举机起点「在家」格局的铺带机仍然不存在**（`EnumStrip` 只把剥段机的
出口���到 `Padded` 等价）。所以本文件的定理是**对任意 `M`** 的（前提如上三条），
不是「已经有一台现成的整机」。把这三条对接上，就得到一条真正的 `SpaceDecider`。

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

/-! ## 6. 真机实例：`EnumLoop.loopTM` 的终点空间与停机

`loopTM` 是**真实存在**的那台枚举循环机（`EnumLoop.lean`）。它从「在家」格局
`homeAt (Sum.inl B.start) (List.replicate m false)` 出发；把 §4 的终点账一接，就有它
**全程**（不只终点）的空间界 `≤ m + 2`。这证明 §4 的形状对真机不是空的。 -/

open EnumLoop

/-- 「在家」格局的空间 ≤ `|候选| + 2`（左边一格空白 + 最低位那一格）。 -/
theorem homeAt_space_le {Q : Type} (q : Q) (bs : List Bool) :
    (homeAt q bs).space ≤ bs.length + 2 := by
  cases bs with
  | nil => simp [homeAt, homeT, Cfg.space]
  | cons b rest =>
    have hsp : (homeAt q (b :: rest)).space = 2 + (Count.pack rest).length := by
      simp [homeAt, homeT, Cfg.space, Count.pack]
    have hpl : (Count.pack rest).length = rest.length := by simp [Count.pack]
    rw [hsp, hpl]
    simp only [List.length_cons]
    omega

/-- 计数器溢出后（本机拒绝态）的格局：右文是 `m` 个 `1` 加一格空白。空间恰为 `m+2`。 -/
theorem loopRejectCfg_space {Q : Type} (m : ℕ) :
    (⟨(Sum.inr 2 : Q ⊕ Fin 6), List.replicate m (some false) ++ [none], none, []⟩ :
      Cfg (Q ⊕ Fin 6) (Option Bool)).space = m + 2 := by
  have h : (List.replicate m (some false) ++ [none] : List (Option Bool)).length = m + 1 := by
    simp
  simp only [Cfg.space, List.length_nil, h]

/-- `loopTM` 走完全部 `2^m` 个候选（每个都接受）⇒ **停机**（拒绝）且终点空间 ≤ `m+2`。 -/
theorem loopTM_none_halt_space {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (hblank : B.blank = none) (b m C D : ℕ) (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      (loopTM B).halted ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))) ∧
      ∀ i ≤ K, ((loopTM B).run i
        (homeAt (Sum.inl B.start) (List.replicate m false))).space ≤ m + 2 := by
  obtain ⟨K, hK, hrun, -⟩ := loop_none_poly B hblank b m C D hb hacc
  have hhalt : (loopTM B).halted ((loopTM B).run K
      (homeAt (Sum.inl B.start) (List.replicate m false))) := by
    rw [hrun]
    exact Or.inr rfl
  have hfin : ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))).space
      ≤ m + 2 := by
    rw [hrun]
    exact le_of_eq (loopRejectCfg_space m)
  exact ⟨K, hK, hhalt, run_space_le_of_final (loopTM B) _ hfin⟩

/-- 找到被拒候选 ⇒ `loopTM` **停机**（接受）且终点空间 ≤ `m+2`。 -/
theorem loopTM_found_halt_space {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (b m C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : Count.incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      (loopTM B).halted ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))) ∧
      ∀ i ≤ K, ((loopTM B).run i
        (homeAt (Sum.inl B.start) (List.replicate m false))).space ≤ m + 2 := by
  obtain ⟨K, hK, hrun, -⟩ :=
    loop_found_poly B hblank hne b m C D hb hacc hk₀ hs₀ ht hbody hsafe
  have hlen : s₀.length = m := by
    have h := Count.incN_length k₀ (List.replicate m false) s₀ hs₀
    simpa using h
  have hhalt : (loopTM B).halted ((loopTM B).run K
      (homeAt (Sum.inl B.start) (List.replicate m false))) := by
    rw [hrun]
    exact Or.inl (homeAt_state_self _ _)
  have hfin : ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))).space
      ≤ m + 2 := by
    rw [hrun]
    have h2 := homeAt_space_le (Sum.inr 4 : Qb ⊕ Fin 6) s₀
    omega
  exact ⟨K, hK, hhalt, run_space_le_of_final (loopTM B) _ hfin⟩

/-! ## 7. 收口：把 §4 的终点账直接喂进 `PolyRouteB`

`PolyRouteB.spaceDecider_d_of_enumSteps` 要的 `hspace` 是「**每一步**都 ≤ `space n`」。
下面这条把它换成「**最后一步** ≤ `space n`」：两个前提不再是同类假设，而是一个具体账
（跑完时带上占了多少格）加一条停机。`d` 不变，仍是 `routeBd` 的显式值。 -/

/-- **主定理（终点空间版）**：内层机每趟步数 `≤ C1(n+1)^D1`、枚举 `2^m` 趟（`m ≤ n`）、
终点（即预算时刻）空间 `≤ Cs(n+1)^Ds` 且已停机 ⇒ `acceptsInSpace` 在预算
`n^d + d`（`d = routeBd`）上给出真跑结果。

**注意**：`hfin` 是**空间**陈述（终点带上多少格），不是步数；`hspace` 已被 §4 消掉。 -/
theorem spaceDecider_d_of_finalSpace {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (M : TM (Fin k) (Fin K)) (space perRound : ℕ → ℕ) (m : ℕ → ℕ)
    {Cs Ds C1 D1 : ℕ}
    (hsp : ∀ n, space n ≤ Cs * (n + 1) ^ Ds)
    (hpr : ∀ n, perRound n ≤ C1 * (n + 1) ^ D1)
    (hm : ∀ n, m n ≤ n) :
    ∀ x : List Bool,
      (M.run (2 ^ (m x.length) * perRound x.length) (M.init x)).space ≤ space x.length →
      M.halted (M.run (2 ^ (m x.length) * perRound x.length) (M.init x)) →
      acceptsInSpace M x (x.length ^ routeBd Cs Ds C1 D1 + routeBd Cs Ds C1 D1)
        = decide ((M.run (2 ^ (m x.length) * perRound x.length) (M.init x)).state
            = M.accept) := by
  intro x hfin hhalt
  exact spaceDecider_d_of_enumSteps hk hK M space perRound m hsp hpr hm x
    (fun i hi => run_space_le_of_final M (M.init x) hfin i hi) hhalt

/-- **主定理（更贴真机的形）**：把「预算时刻」换成「**某个** `T x ≤ 预算` 的时刻」——
真机只保证「在 `T` 步内跑完」，不保证恰好走满 `2^m·perRound` 步。
（§5 的 `run_stable` 把剩下的步数吸收掉。） -/
theorem spaceDecider_d_of_halt_le {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (M : TM (Fin k) (Fin K)) (space perRound : ℕ → ℕ) (m : ℕ → ℕ)
    {Cs Ds C1 D1 : ℕ}
    (hsp : ∀ n, space n ≤ Cs * (n + 1) ^ Ds)
    (hpr : ∀ n, perRound n ≤ C1 * (n + 1) ^ D1)
    (hm : ∀ n, m n ≤ n) (T : List Bool → ℕ)
    (hT : ∀ x, T x ≤ 2 ^ (m x.length) * perRound x.length)
    (hfin : ∀ x, (M.run (T x) (M.init x)).space ≤ space x.length)
    (hh : ∀ x, M.halted (M.run (T x) (M.init x))) :
    ∀ x : List Bool,
      acceptsInSpace M x (x.length ^ routeBd Cs Ds C1 D1 + routeBd Cs Ds C1 D1)
        = decide ((M.run (T x) (M.init x)).state = M.accept) := by
  intro x
  have heq : M.run (2 ^ (m x.length) * perRound x.length) (M.init x)
      = M.run (T x) (M.init x) := TM.run_stable M (hh x) (hT x)
  have h := spaceDecider_d_of_finalSpace hk hK M space perRound m hsp hpr hm x
    (by rw [heq]; exact hfin x) (by rw [heq]; exact hh x)
  rw [heq] at h
  exact h

/-- **工作区口径（最好用的形）**：终点带上的东西 = 输入（`n+1` 格，单带 TM 永不擦）
`+` 一个多项式工作区 `work n`。这时空间多项式的系数不用另造：
`space n := n+1+work n ≤ (Cw+1)·(n+1)^(max Dw 1)`。 -/
theorem spaceDecider_d_of_workspace {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (M : TM (Fin k) (Fin K)) (work perRound : ℕ → ℕ) (m : ℕ → ℕ)
    {Cw Dw C1 D1 : ℕ}
    (hw : ∀ n, work n ≤ Cw * (n + 1) ^ Dw)
    (hpr : ∀ n, perRound n ≤ C1 * (n + 1) ^ D1)
    (hm : ∀ n, m n ≤ n) :
    ∀ x : List Bool,
      (M.run (2 ^ (m x.length) * perRound x.length) (M.init x)).space
          ≤ x.length + 1 + work x.length →
      M.halted (M.run (2 ^ (m x.length) * perRound x.length) (M.init x)) →
      acceptsInSpace M x (x.length ^ routeBd (Cw + 1) (max Dw 1) C1 D1
          + routeBd (Cw + 1) (max Dw 1) C1 D1)
        = decide ((M.run (2 ^ (m x.length) * perRound x.length) (M.init x)).state
            = M.accept) := by
  intro x hfin hhalt
  refine spaceDecider_d_of_finalSpace hk hK M (fun n => n + 1 + work n) perRound m ?_
    hpr hm x hfin hhalt
  intro n
  have h1 : n + 1 ≤ (n + 1) ^ max Dw 1 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ max Dw 1 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h2 : work n ≤ Cw * (n + 1) ^ max Dw 1 :=
    le_trans (hw n)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  calc n + 1 + work n ≤ (n + 1) ^ max Dw 1 + Cw * (n + 1) ^ max Dw 1 :=
        Nat.add_le_add h1 h2
    _ = (Cw + 1) * (n + 1) ^ max Dw 1 := by ring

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
#print axioms PvsNP.homeAt_space_le
#print axioms PvsNP.loopRejectCfg_space
#print axioms PvsNP.loopTM_none_halt_space
#print axioms PvsNP.loopTM_found_halt_space
#print axioms PvsNP.spaceDecider_d_of_finalSpace
#print axioms PvsNP.spaceDecider_d_of_halt_le
#print axioms PvsNP.spaceDecider_d_of_workspace
