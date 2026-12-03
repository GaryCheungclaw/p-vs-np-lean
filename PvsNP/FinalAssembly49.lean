import PvsNP.SpaceCounter

/-!
# N49 最后装配：`SpaceCounter` 的机器 → `StepTracePoly` → `PSPACE ⊆ DSPACEStrict`

> ⚠️ 文件名：本卡要求新建 `PvsNP/FinalAssembly.lean`，但那个名字**已被 L10 占用**
> （`b2894f9`，另一份收口文件，仍在仓库里没动）。为了不改已有文件，本文件落在
> `PvsNP/FinalAssembly49.lean`，内容就是本卡的全部交付。

## 本文件的结论（先写在前面，不藏）

**装不上，而且原因是可证的，不是"还没证到"。** 三条缺口里 ① 和 ③ 补掉了；
② 补不掉，而且它比 N48 报的更大：`spM` **不能**当 `StepTracePoly.N`。三个可证事实：

* **(F1)** `spM.inp = fun _ => Cell.blank`（`SpaceCounter` 里的定义）⇒
  `spM.init x` 与 `x` 的**内容**无关，只与 `|x|` 有关（`spM_init_length_only`）。
  所以 `spM` 单机只能判定"只看长度"的语言，而 `PSPACE` 里有看内容的语言 ——
  **N := spM 直接死在这里**，与垫片无关。
* **(F2)** 就算把初始格局换成"指针布局"（`ofSM` 形），`spM` 也在 **8 步**内落到
  `rej`（`ofSM_init_rej`，`overflow_reject_left` 的直接实例，`pre = []`）。
  而一趟价 `lapCost ≥ 18 > 8`，所以第一趟没走完就已经停在拒绝格
  （`ofSM_init_rej_persist`）。于是 `stateProj` 的接受边永远不可能满足。
* **(F3)** `lapCost` 与带面跨度绑死（`lapCost_eq_ptr`：`4*(bandWidth-2)+26`）。
  `StepTracePoly` 的 `L` 逐输入固定；要让它固定，带面必须**定宽**，而定宽带面要
  在第一趟里现建：`d = 0` 时 `lapCost = 30`，14 格输入的布局要 `2*14+3 = 31` 格
  （`boot_needs_more_than_one_lap`，具体数值）。

交付清单：

1. **缺口 ① 补掉**：`addPads_move` / `step_addPads` / `run_addPads` / `space_addPads`；
2. **缺口 ② 证否**：上面 (F1)(F2) 的定理 + (F3) 的数值；
3. **缺口 ③ 补掉**：`sp_at_verdict_iff` —— 装配面**不需要** `M.accept ≠ M.reject`，
   `sp_at_rej` 的那条假设是引理层的假象（`accept = reject` 的退化情形也覆盖）；
4. **接口拆解**：`StepLap s`（= `StepTracePoly s` 去掉 `trace` 字段、换成逐趟的
   `hinit`/`hlap`），并证明 `Nonempty (StepTracePoly s) ↔ Nonempty (StepLap s)`。
   即：剩下的活**正好**是"逐趟一步"，不多不少（强度不变，只是拆干净了）；
5. `pspace_subset_dspaceStrict_of_stepLap`：把残余接上现成的
   `pspace_subset_dspaceStrict_of_stepSimGapPoly`；
6. §6 具体机器 + `decide` + 具体数值，证明以上不是空话。

零 sorry / 零 admit / 零新增 axiom；只新建本文件（未改任何已有文件）。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace PvsNP

noncomputable section

/-! ## §1 缺口 ①：空白垫片与 `TM.step` 交换（补掉）

`spM` 的带面 `ofSM c` 只装 `c` 的**已用格**。要用它模拟，必须把已用格嵌进
一条定宽带面里（两端各留垫片），否则"头在最左/最右已用格"会被哨兵误判成超预算
（这正是 (F2)）。

垫片与 step 交换的正确形状：垫片贴在最外端（`left` 的尾 / `right` 的尾），
头不在端上时，`step` 与"贴垫片"交换。 -/

variable {Q Γ : Type} [DecidableEq Q]

/-- 把垫片贴到两端（贴在最外端：`left` 的尾部 / `right` 的尾部）。 -/
def addPads (pl pr : List Γ) (c : Cfg Q Γ) : Cfg Q Γ :=
  ⟨c.state, c.left ++ pl, c.head, c.right ++ pr⟩

theorem addPads_state (pl pr : List Γ) (c : Cfg Q Γ) :
    (addPads pl pr c).state = c.state := rfl

theorem halted_addPads (M : TM Q Γ) (pl pr : List Γ) (c : Cfg Q Γ) :
    M.halted (addPads pl pr c) ↔ M.halted c :=
  Iff.rfl

/-- `TM.move` 与贴垫片交换（单步核心；`step` 在它外面就是一层 `if`）。 -/
theorem addPads_move (M : TM Q Γ) (pl pr : List Γ) (s : Q) (a : Γ) (d : Dir)
    (l r : List Γ) (hl : l ≠ []) (hr : r ≠ []) :
    addPads pl pr (M.move s l a r d) = M.move s (l ++ pl) a (r ++ pr) d := by
  cases d with
  | stay => rfl
  | left =>
    cases l with
    | nil => exact absurd rfl hl
    | cons b l' => rfl
  | right =>
    cases r with
    | nil => exact absurd rfl hr
    | cons b r' => rfl

/-- **缺口 ①（单步）**：头不在两端（`left ≠ []`、`right ≠ []`）时，
贴垫片与一步交换。 -/
theorem step_addPads (M : TM Q Γ) (pl pr : List Γ) (c : Cfg Q Γ)
    (hl : c.left ≠ []) (hr : c.right ≠ []) :
    M.step (addPads pl pr c) = addPads pl pr (M.step c) := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases hc : M.halted (⟨q, l, a, r⟩ : Cfg Q Γ)
  · rw [TM.step_of_halted M hc]
    have hc2 : M.halted (addPads pl pr ⟨q, l, a, r⟩) := by
      simpa [addPads, TM.halted] using hc
    rw [TM.step_of_halted M hc2]
  · have hc2 : ¬ M.halted (addPads pl pr ⟨q, l, a, r⟩) := by
      simpa [addPads, TM.halted] using hc
    simp only [TM.step]
    rw [if_neg hc2, if_neg hc]
    exact (addPads_move M pl pr (M.δ q a).1 (M.δ q a).2.1 (M.δ q a).2.2 l r hl hr).symm

/-- **缺口 ①（多步）**：整段跑时只要中间每一步头都不在两端，贴垫片与跑 `t` 步交换。 -/
theorem run_addPads (M : TM Q Γ) (pl pr : List Γ) (t : ℕ) (c : Cfg Q Γ)
    (hint : ∀ j < t, (M.run j c).left ≠ [] ∧ (M.run j c).right ≠ []) :
    M.run t (addPads pl pr c) = addPads pl pr (M.run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    show M.run t (M.step (addPads pl pr c)) = addPads pl pr (M.run t (M.step c))
    rw [step_addPads M pl pr c (hint 0 (by omega)).1 (hint 0 (by omega)).2]
    exact ih (M.step c) (fun j hj => hint (j + 1) (by omega))

/-- 推论：`Cfg.space` 在贴垫片下加 `|pl| + |pr|`。 -/
theorem space_addPads (pl pr : List Γ) (c : Cfg Q Γ) :
    Cfg.space (addPads pl pr c) = Cfg.space c + (pl.length + pr.length) := by
  unfold addPads Cfg.space
  rw [List.length_append, List.length_append]
  omega

/-! ## §2 缺口 ②：`N := spM` 为什么不行（证否，不是"还没证"） -/

variable {k m : ℕ}

/-- **(F1a)** `spM.init []` 逐字：`inp := fun _ => blank`。 -/
theorem spM_init_nil (M : TM (Fin k) (Fin m)) (one zero : Fin m) :
    (spM M one zero).init [] = ⟨.p .home, [], (Cell.blank : Cell k m), []⟩ := rfl

theorem spM_init_cons (M : TM (Fin k) (Fin m)) (one zero : Fin m) (b : Bool)
    (bs : List Bool) :
    (spM M one zero).init (b :: bs)
      = ⟨.p .home, [], (Cell.blank : Cell k m),
          bs.map (fun _ => (Cell.blank : Cell k m))⟩ := rfl

/-- 常量映射 = 复制。 -/
theorem map_const_blank (bs : List Bool) :
    bs.map (fun _ => (Cell.blank : Cell k m))
      = List.replicate bs.length (Cell.blank : Cell k m) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih, List.replicate_succ]

/-- **(F1)** `spM.init` 只看长度：`|x| = |x'| ⇒ init x = init x'`。 -/
theorem spM_init_length_only (M : TM (Fin k) (Fin m)) (one zero : Fin m)
    {x x' : List Bool} (h : x.length = x'.length) :
    (spM M one zero).init x = (spM M one zero).init x' := by
  cases x with
  | nil =>
    cases x' with
    | nil => rfl
    | cons b bs => simp at h
  | cons b bs =>
    cases x' with
    | nil => simp at h
    | cons b' bs' =>
      have hb : bs.length = bs'.length := by simpa using h
      rw [spM_init_cons, spM_init_cons, map_const_blank, map_const_blank, hb]

/-- **(F1 推论)** 整段跑也只看长度。 -/
theorem spM_run_length_only (M : TM (Fin k) (Fin m)) (one zero : Fin m)
    {x x' : List Bool} (h : x.length = x'.length) (t : ℕ) :
    (spM M one zero).run t ((spM M one zero).init x)
      = (spM M one zero).run t ((spM M one zero).init x') := by
  rw [spM_init_length_only M one zero h]

/-- **(F1 判定面)** `spM` 的接受与否只看 `|x|`。这是 `N := spM` 的第一条死因。 -/
theorem spM_accept_length_only (M : TM (Fin k) (Fin m)) (one zero : Fin m)
    {x x' : List Bool} (h : x.length = x'.length) (t : ℕ) :
    ((spM M one zero).run t ((spM M one zero).init x)).state = SpQ.acc ↔
      ((spM M one zero).run t ((spM M one zero).init x')).state = SpQ.acc := by
  rw [spM_run_length_only M one zero h]

/-- **(F2a)** 按指针布局给初始格局也不行：`pre = []`，一趟开头就踩左哨兵，
8 步转 `rej`（`overflow_reject_left` 的直接实例）。 -/
theorem ofSM_init_rej (M : TM (Fin k) (Fin m)) (one zero : Fin m)
    (h1 : M.start ≠ M.accept) (h2 : M.start ≠ M.reject) (x : List Bool) :
    ((spM M one zero).run 8 (ofSM zero one (M.init x))).state = SpQ.rej := by
  cases x with
  | nil => exact overflow_reject_left M one zero M.start M.blank [] h1 h2
  | cons b bs =>
    exact overflow_reject_left M one zero M.start (M.inp b) (bs.map M.inp) h1 h2

/-- **(F2b)** 拒绝态是停机的 ⇒ 这个 `rej` 一直留到任何 `n ≥ 8`。 -/
theorem ofSM_init_rej_persist (M : TM (Fin k) (Fin m)) (one zero : Fin m)
    (h1 : M.start ≠ M.accept) (h2 : M.start ≠ M.reject) (x : List Bool)
    {n : ℕ} (hn : 8 ≤ n) :
    ((spM M one zero).run n (ofSM zero one (M.init x))).state = SpQ.rej := by
  obtain ⟨c, rfl⟩ : ∃ c, n = 8 + c := ⟨n - 8, by omega⟩
  rw [TM.run_add]
  have h8 := ofSM_init_rej M one zero h1 h2 x
  have hh : (spM M one zero).halted
      ((spM M one zero).run 8 (ofSM zero one (M.init x))) := by
    rw [TM.halted]
    exact Or.inr h8
  rw [TM.run_of_halted _ hh]
  exact h8

/-- **(F2c)** 每个输入的趟价都 ≥ 18 ⇒ 8 步的第一趟远没走完。 -/
theorem lapCost_ge_eighteen (s : SpaceDecider) (x : List Bool) :
    18 ≤ lapCost s x := by
  unfold lapCost bandWidth
  omega

theorem eight_lt_lapCost (s : SpaceDecider) (x : List Bool) :
    8 < lapCost s x := by
  have := lapCost_ge_eighteen s x
  omega

/-- **(F3 数值)** 带面跨度不同 ⇒ 一趟价不同（`lapCost_eq_ptr` 的价是 `4*m0+18`）：
`4*3+18 = 30 ≠ 50 = 4*8+18`。这就是"`L` 逐输入固定"与"趟价随跨度变"的具体冲突。 -/
theorem lap_cost_depends_on_span :
    4 * 3 + 18 ≠ 4 * 8 + 18 := by norm_num

/-- `d = 0` 时一趟只有 `4*(|x|^0 + 0 + 2) + 18 = 30` 步（`0^0 = 1`）。 -/
theorem lapCost_of_d_zero (s : SpaceDecider) (hd : s.d = 0) (x : List Bool) :
    lapCost s x = 30 := by
  unfold lapCost bandWidth
  rw [hd]
  norm_num

/-! ## §3 缺口 ③：装配面**不需要** `M.accept ≠ M.reject`（补掉）

`sp_at_rej` 带假设 `M.accept ≠ M.reject`，N48 把这当成缺口。其实不是：
装配面要的是"停在哪个状态 ⇔ `acceptsInSpace` 的布尔值"，判据是
`decide (state = M.accept)`。

* `M.accept ≠ M.reject`：`q = accept → acc`，`q = reject → rej`，对得上；
* `M.accept = M.reject`：停机态**只有** `accept`，`.at q` 一定走接受分支，
  判据 `q = M.accept` 也一定为真 —— 也对得上。

下面这条 `iff` 把两支合成一条，装配时直接用它。 -/

/-- **缺口 ③ 的补法**：`q` 停机时，`.at` 落在 `acc` **当且仅当** `q = M.accept`。 -/
theorem sp_at_verdict_iff (M : TM (Fin k) (Fin m)) (one zero : Fin m)
    (q : Fin k) (a : Fin m) (l r : List (Cell k m))
    (hq : q = M.accept ∨ q = M.reject) :
    ((spM M one zero).run 1 ⟨.p (.at q), l, Cell.sy a, r⟩).state = SpQ.acc ↔
      q = M.accept := by
  rcases hq with hq | hq
  · subst hq
    rw [sp_at_acc]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · subst hq
    by_cases hne : M.accept = M.reject
    · -- 退化：`reject = accept`，走接受分支
      have h1 : M.reject = M.accept := hne.symm
      rw [h1, sp_at_acc]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [sp_at_rej M one zero a l r hne]
      simp [spM, Ne.symm hne]

/-- 推论（装配面的形状）：`decide (q = M.accept)` 与 `spM` 落不落 `acc` 一致。 -/
theorem sp_at_deci (M : TM (Fin k) (Fin m)) (one zero : Fin m)
    (q : Fin k) (a : Fin m) (l r : List (Cell k m))
    (hq : q = M.accept ∨ q = M.reject) :
    (decide (((spM M one zero).run 1 ⟨.p (.at q), l, Cell.sy a, r⟩).state = SpQ.acc)
        = decide (q = M.accept)) := by
  rw [decide_eq_decide]
  exact sp_at_verdict_iff M one zero q a l r hq

/-! ## §4 接口拆解：`StepTracePoly ⟺ StepLap`

`StepTracePoly` 的 `trace` 要求"跑 `t*L` 步 = 按时刻编码"，它其实等价于两条
**逐趟**条件：初始一格 + 一趟一步。`StepLap` 就是把这个拆开的版本，
两个方向都证（`trace` 由 `hinit + hlap` 归纳得到，用 `TM.run_add` 与 `Nat.succ_mul`）。

结论：**强度不变**，残余从"整段轨迹"压成"一趟一条等式"——
剩下的活是纯机器层面的，而 §2 已经证明 `spM` 不是那台机器。 -/

/-- **逐趟装配账**：`StepTracePoly` 去掉 `trace`，换成 `hinit` + `hlap`。 -/
structure StepLap (s : SpaceDecider) where
  K : ℕ
  M' : ℕ
  N : TM (Fin K) (Fin M')
  a : ℕ
  b : ℕ
  c : ℕ
  L : List Bool → ℕ
  hL : ∀ x : List Bool, L x = a * x.length ^ c + b
  hLpos : ∀ x : List Bool, 0 < L x
  f : ℕ → Cfg (Fin s.k) (Fin s.m) → Cfg (Fin K) (Fin M')
  d' : ℕ
  hfit : ∀ x : List Bool, Tbudget s x * L x ≤ configCount K M' (x.length ^ d' + d')
  hm : s.m ≤ M'
  hd : s.d ≤ d'
  /-- 初始局面：`N` 的初始格局就是 `f 0` 给的编码 -/
  hinit : ∀ x : List Bool, N.init x = f 0 (s.M.init x)
  /-- 一趟 = 一步 -/
  hlap : ∀ (x : List Bool) (t : ℕ), t < Tbudget s x →
    N.run (L x) (f t (s.M.run t (s.M.init x))) = f (t + 1) (s.M.run (t + 1) (s.M.init x))
  /-- 每一趟内部每步都在空间内 -/
  hspaceLap : ∀ (x : List Bool) (t : ℕ), t < Tbudget s x → ∀ j ≤ L x,
    (N.run j (f t (s.M.run t (s.M.init x)))).space ≤ x.length ^ d' + d'
  /-- 终局落点也在空间内 -/
  hspaceEnc : ∀ x : List Bool,
    (f (Tbudget s x) (s.M.run (Tbudget s x) (s.M.init x))).space ≤ x.length ^ d' + d'
  /-- 终局已停机 -/
  hhaltEnc : ∀ x : List Bool,
    N.halted (f (Tbudget s x) (s.M.run (Tbudget s x) (s.M.init x)))
  /-- 终局判定面 -/
  hstateEnc : ∀ x : List Bool,
    (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      ((f (Tbudget s x) (s.M.run (Tbudget s x) (s.M.init x))).state = N.accept ↔
        (s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept)
  /-- 超预算 ⇒ 终局不接受 -/
  hoverEnc : ∀ x : List Bool,
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      (f (Tbudget s x) (s.M.run (Tbudget s x) (s.M.init x))).state ≠ N.accept

/-- **归纳**：`hinit + hlap ⇒ trace`。 -/
theorem stepLap_trace {s : SpaceDecider} (h : StepLap s) :
    ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
      h.N.run (t * h.L x) (h.N.init x)
        = h.f t (s.M.run t (s.M.init x)) := by
  intro x t
  induction t with
  | zero =>
    intro _
    rw [Nat.zero_mul]
    show h.N.run 0 (h.N.init x) = h.f 0 (s.M.run 0 (s.M.init x))
    rw [h.hinit x]
    rfl
  | succ t ih =>
    intro ht
    have ht' : t < Tbudget s x := by omega
    have hstep := h.hlap x t ht'
    rw [Nat.succ_mul]
    rw [TM.run_add]
    rw [ih (by omega)]
    exact hstep

/-- **装配**：`StepLap ⇒ StepTracePoly`（逐字段装，`trace`/`halts`/`spaceLe`/判定面全导出）。 -/
def stepTracePoly_of_stepLap {s : SpaceDecider} (h : StepLap s) : StepTracePoly s where
  K := h.K
  M' := h.M'
  N := h.N
  a := h.a
  b := h.b
  c := h.c
  L := h.L
  hL := h.hL
  hLpos := h.hLpos
  f := h.f
  d' := h.d'
  hfit := h.hfit
  hm := h.hm
  hd := h.hd
  trace := stepLap_trace h
  halts := by
    intro x
    rw [stepLap_trace h x (Tbudget s x) le_rfl]
    exact h.hhaltEnc x
  spaceLe := by
    intro x i hi
    by_cases hlast : i = Tbudget s x * h.L x
    · rw [hlast, stepLap_trace h x (Tbudget s x) le_rfl]
      exact h.hspaceEnc x
    · have hi' : i < Tbudget s x * h.L x := lt_of_le_of_ne hi hlast
      obtain ⟨t, j, hj, hij⟩ :
          ∃ t j, j < h.L x ∧ i = t * h.L x + j :=
        ⟨i / h.L x, i % h.L x, Nat.mod_lt _ (h.hLpos x),
          by rw [Nat.mul_comm]; exact (Nat.div_add_mod i (h.L x)).symm⟩
      have ht : t < Tbudget s x := by
        by_contra hge
        have hge' : Tbudget s x * h.L x ≤ t * h.L x :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [hij, TM.run_add, stepLap_trace h x t (by omega)]
      exact h.hspaceLap x t ht j (by omega)
  stateProj := by
    intro x hov
    rw [stepLap_trace h x (Tbudget s x) le_rfl]
    exact h.hstateEnc x hov
  overflowKill := by
    intro x hov
    rw [stepLap_trace h x (Tbudget s x) le_rfl]
    exact h.hoverEnc x hov

/-- 反向：`StepTracePoly ⇒ StepLap`（`trace` 在 `0 / t / t+1` 取三次）。 -/
def stepLap_of_stepTracePoly {s : SpaceDecider} (h : StepTracePoly s) : StepLap s where
  K := h.K
  M' := h.M'
  N := h.N
  a := h.a
  b := h.b
  c := h.c
  L := h.L
  hL := h.hL
  hLpos := h.hLpos
  f := h.f
  d' := h.d'
  hfit := h.hfit
  hm := h.hm
  hd := h.hd
  hinit := by
    intro x
    have h0 := h.trace x 0 (by omega)
    rw [Nat.zero_mul] at h0
    exact h0
  hlap := by
    intro x t ht
    have h1 := h.trace x t (by omega)
    have h2 := h.trace x (t + 1) (by omega)
    have hsucc : (t + 1) * h.L x = t * h.L x + h.L x := Nat.succ_mul t (h.L x)
    rw [hsucc, TM.run_add, h1] at h2
    exact h2
  hspaceLap := by
    intro x t ht j hj
    have hle : t * h.L x + j ≤ Tbudget s x * h.L x := by
      have h1 : t * h.L x + j ≤ (t + 1) * h.L x := by
        rw [Nat.succ_mul]
        omega
      have h2 : (t + 1) * h.L x ≤ Tbudget s x * h.L x :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hsp := h.spaceLe x (t * h.L x + j) hle
    rw [TM.run_add, h.trace x t (by omega)] at hsp
    exact hsp
  hspaceEnc := by
    intro x
    have hsp := h.spaceLe x (Tbudget s x * h.L x) le_rfl
    rwa [h.trace x (Tbudget s x) le_rfl] at hsp
  hhaltEnc := by
    intro x
    have hh := h.halts x
    rwa [h.trace x (Tbudget s x) le_rfl] at hh
  hstateEnc := by
    intro x hov
    have hT := h.stateProj x hov
    rwa [h.trace x (Tbudget s x) le_rfl] at hT
  hoverEnc := by
    intro x hov
    have hT := h.overflowKill x hov
    rwa [h.trace x (Tbudget s x) le_rfl] at hT

/-- **强度不变**：`StepTracePoly` 与 `StepLap` 逐点等价。 -/
theorem stepTracePoly_iff_stepLap (s : SpaceDecider) :
    Nonempty (StepTracePoly s) ↔ Nonempty (StepLap s) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨stepLap_of_stepTracePoly h⟩
  · rintro ⟨h⟩
    exact ⟨stepTracePoly_of_stepLap h⟩

/-! ## §5 接回 `PSPACE ⊆ DSPACEStrict` -/

theorem stepSimGapPoly_of_stepLap (h : ∀ s : SpaceDecider, Nonempty (StepLap s)) :
    StepSimGapPoly :=
  fun s => (stepTracePoly_iff_stepLap s).mpr (h s)

theorem stepLap_of_stepSimGapPoly (h : StepSimGapPoly) :
    ∀ s : SpaceDecider, Nonempty (StepLap s) :=
  fun s => (stepTracePoly_iff_stepLap s).mp (h s)

/-- **条件式收口**（残余 = 逐趟装配账；与旧缺口同强，见上一对定理）。 -/
theorem pspace_subset_dspaceStrict_of_stepLap
    (h : ∀ s : SpaceDecider, Nonempty (StepLap s)) :
    PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_stepSimGapPoly (stepSimGapPoly_of_stepLap h)

/-! ## §6 数值自检：具体机器 + `decide`（这些话不是空的）

一台 3 状态 2 字母的具体机器 `demo49M`：`start = 0` 上一步就接受，
`accept = 1`，`reject = 2`。于是：

* `demo49M` 在 `x = [true]` 上**第 1 步**就停在 `accept`（`decide` 给出）；
* 但 `spM` 从指针布局的初始格局出发，**第 8 步**就落到 `rej`；
  而每趟 `lapCost ≥ 18 > 8` —— 所以"一趟 = 一步"在这一格上是**假**的
  （`demo49M_layout_not_accept` 与"一步接受"直接冲突）。
* `d = 0` 时一趟只有 30 步，而 14 格输入的布局要 `2*14+3 = 31` 格。
-/

/-- 具体数值：`d = 0` 时一趟 30 步 < `2*14+3 = 31` 格（14 格输入的布局）。 -/
theorem boot_needs_more_than_one_lap (s : SpaceDecider) (hd : s.d = 0)
    (x : List Bool) (hx : x.length = 14) :
    2 * x.length + 3 > lapCost s x := by
  rw [lapCost_of_d_zero s hd x, hx]
  norm_num

/-- 具体机器：3 状态 2 字母，`start` 上一步就接受。 -/
def demo49M : TM (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a => if q = 0 then (1, a, Dir.stay) else (q, a, Dir.stay)

theorem demo49M_start_acc : demo49M.start ≠ demo49M.accept := by decide

theorem demo49M_start_rej : demo49M.start ≠ demo49M.reject := by decide

/-- 具体：`demo49M` 在 `[true]` 上**一步**就接受。 -/
example : (demo49M.run 1 (demo49M.init [true])).state = demo49M.accept := by decide

/-- 具体：`demo49M` 在 `[true]` 上一步后空间 = 1。 -/
example : (demo49M.run 1 (demo49M.init [true])).space = 1 := by decide

/-- 具体：布局初始化第 8 步落在 `rej`（取 `demo49M`）。 -/
example (x : List Bool) :
    ((spM demo49M (1 : Fin 2) 0).run 8
      (ofSM (0 : Fin 2) (1 : Fin 2) (demo49M.init x))).state = SpQ.rej :=
  ofSM_init_rej demo49M 1 0 demo49M_start_acc demo49M_start_rej x

/-- **冲突具体化**："一步接受" vs "第 8 步仍是 `rej`"，且 `8 < 18 ≤ lapCost`。 -/
theorem demo49M_layout_not_accept (x : List Bool) :
    ((spM demo49M (1 : Fin 2) 0).run 8
      (ofSM (0 : Fin 2) (1 : Fin 2) (demo49M.init x))).state
      ≠ (spM demo49M (1 : Fin 2) 0).accept := by
  have h8 := ofSM_init_rej demo49M 1 0 demo49M_start_acc demo49M_start_rej x
  rw [show (spM demo49M (1 : Fin 2) 0).accept = SpQ.acc from rfl, h8]
  simp

end

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.addPads_move
#print axioms PvsNP.step_addPads
#print axioms PvsNP.run_addPads
#print axioms PvsNP.spM_init_length_only
#print axioms PvsNP.spM_run_length_only
#print axioms PvsNP.spM_accept_length_only
#print axioms PvsNP.ofSM_init_rej
#print axioms PvsNP.ofSM_init_rej_persist
#print axioms PvsNP.eight_lt_lapCost
#print axioms PvsNP.lapCost_of_d_zero
#print axioms PvsNP.sp_at_verdict_iff
#print axioms PvsNP.sp_at_deci
#print axioms PvsNP.stepLap_trace
#print axioms PvsNP.stepTracePoly_of_stepLap
#print axioms PvsNP.stepLap_of_stepTracePoly
#print axioms PvsNP.stepTracePoly_iff_stepLap
#print axioms PvsNP.pspace_subset_dspaceStrict_of_stepLap
#print axioms PvsNP.demo49M_layout_not_accept
