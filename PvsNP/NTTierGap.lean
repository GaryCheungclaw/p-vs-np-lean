import PvsNP.NTMonotone
import PvsNP.TimeHierarchyGeneral
import PvsNP.RouteWilliams3

/-!
# M1d — `hTier` 的可证一档：非确定时间类的具体严格分离

## 干了什么（先说结论）

`RouteWilliams3.NEXPTierGap NT`（Williams 里的 `hTier`）说的是

  `∀ c k ≥ 1, ¬ InFast NT (fun n => 2^(n^c) / (n^c+2)^k)`，

其中 `InFast NT fast := ∀ L, NEXP NT L → NT fast L`。**完整的非确定时间层级定理**
（两个指数档之间的分离、通用模拟 + 补零）本轮**没证**（见 §6 的账：卡在哪、
缺什么）。本轮证掉的是**同一形状**、**同一模型**里、**无条件**的第一档：

* `NTIME`（`PvsNP.NTMonotone.lean` 的 `DecidesWithin` 版本，真 `NondetTM` 模型）；
* 确定机嵌入非确定机 `ofTM`（单点转移、停机态无出边），并证明
  **`ofTM M` 的 `reach` 是单点**（`reach_ofTM_singleton`）——
  非确定机的分支语义在这里退化成确定机的一条路径，这是后面所有具体计算的基础；
* `ntimeZero_eq_empty_or_univ`：**`NTIME(0)` 里只有 `∅` 与全集**
  （0 步预算只能看起始状态；非确定分支再多也没用）；
* `Lnonempty_mem_ntime_lin`：`scanTM` 的嵌入在 **`|x| + 1`** 步内判定非空语言，
  且**任何步数上的接受都可靠**（`DecidesWithin` 的第二支，
  靠 `ofTM` 的「停机态无出边 + `reach` 单点」保证）；
* `ntime_zero_ssubset_lin`：**`NTIME(0) ⊊ NTIME(fun n => n + 1)`**（无条件）；
* `hTier_first_rung`：**`¬ RouteWilliams3.InFast NTIME (fun _ => 0)`**
  —— `NEXPTierGap` 的结论**逐字形状**，时间界换成 `0`。
  它不是空真：`Lnonempty` 是见证（`NEXP NTIME Lnonempty` 且 `¬ NTIME 0 Lnonempty`）。

## 口径

零 `sorry` / 零 `admit` / 零新增 `axiom`；只新建本文件；不改任何已有文件。
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP
namespace NTTier

open NondetTM

/-! ## §1 确定机 → 非确定机（单点转移，停机态无出边） -/

/-- 把确定机 `M` 嵌入非确定机：每个（状态，符号）恰有一条出边；
    接受/拒绝态**没有出边**（标准停机假设，也是 `NTMonotone` 里 `slowDown` 的前提）。

    注意：`TM` 的转移是 `Q × Γ × Dir`（先状态、后写什么），
    而 `NondetTM` 的三元组是 `Γ × Dir × Q`（先写什么、后状态），这里做了换位。 -/
def ofTM {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ) : NondetTM Q Γ where
  start := M.start
  accept := M.accept
  reject := M.reject
  blank := M.blank
  inp := M.inp
  δ := fun q a =>
    if q = M.accept ∨ q = M.reject then ∅
    else {((M.δ q a).2.1, (M.δ q a).2.2, (M.δ q a).1)}

/-- 初始格局一致。 -/
theorem init_ofTM {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ) (x : List Bool) :
    (ofTM M).init x = M.init x := rfl

/-- 停机判据一致。 -/
theorem halted_ofTM {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ) (c : Cfg Q Γ) :
    (ofTM M).halted c ↔ M.halted c := Iff.rfl

/-- `moveN` 与 `move` 是同一个函数（只是命名空间不同）。 -/
theorem moveN_ofTM {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ)
    (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (ofTM M).moveN s l a r d = M.move s l a r d := by
  cases d <;> cases l <;> cases r <;> rfl

/-- 未停机时，`fire` 唯一那一条出边与 `step` 一致。 -/
theorem fire_ofTM {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ) {c : Cfg Q Γ}
    (h : ¬ M.halted c) :
    (ofTM M).fire c
        ((M.δ c.state c.head).2.1, (M.δ c.state c.head).2.2, (M.δ c.state c.head).1)
      = M.step c := by
  obtain ⟨q, w, d, hδeq⟩ : ∃ (q : Q) (w : Γ) (d : Dir), M.δ c.state c.head = (q, w, d) :=
    ⟨_, _, _, rfl⟩
  have hstep : M.step c = M.move q c.left w c.right d := by
    simp only [TM.step, h, ite_false, hδeq]
  rw [hstep]
  simp only [NondetTM.fire, moveN_ofTM, hδeq]

/-- 未停机时一步恰有一个后继。 -/
theorem stepN_ofTM_nothalted {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ)
    {c : Cfg Q Γ} (h : ¬ M.halted c) :
    (ofTM M).stepN c = {M.step c} := by
  have hδ : ¬ (c.state = M.accept ∨ c.state = M.reject) := fun hh => h hh
  have hdelta : (ofTM M).δ c.state c.head =
      {((M.δ c.state c.head).2.1, (M.δ c.state c.head).2.2, (M.δ c.state c.head).1)} := by
    simp only [ofTM, hδ, ite_false]
  rw [NondetTM.stepN, hdelta, Finset.image_singleton, fire_ofTM M h]

/-- 停机时没有后继。 -/
theorem stepN_ofTM_halted {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ)
    {c : Cfg Q Γ} (h : M.halted c) :
    (ofTM M).stepN c = ∅ := by
  have hδ : c.state = M.accept ∨ c.state = M.reject := h
  have hdelta : (ofTM M).δ c.state c.head = ∅ := by
    simp only [ofTM, hδ, ite_true]
  rw [NondetTM.stepN, hdelta, Finset.image_empty]

/-! ## §2 `ofTM` 的 `reach` 是单点 -/

/-- `run` 与 `step` 可交换（在未停机的区间内）。 -/
theorem run_step_comm {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (n : ℕ) (c : Cfg Q Γ), (∀ i < n, ¬ M.halted (M.run i c)) →
      M.run n (M.step c) = M.step (M.run n c) := by
  intro n
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    intro c hpre
    exact ih (M.step c) (by
      intro i hi
      show ¬ M.halted (M.run (i + 1) c)
      exact hpre (i + 1) (by omega))

/-- **路径是单点**：只要 `n` 步前的每一步都未停机，
    `ofTM M` 从 `c` 出发恰好 `n` 步只能到 `M.run n c`。 -/
theorem reach_ofTM_singleton {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ) :
    ∀ (n : ℕ) (c : Cfg Q Γ), (∀ i < n, ¬ M.halted (M.run i c)) →
      (ofTM M).reach n c = {M.run n c} := by
  intro n
  induction n with
  | zero => intro c _; simp [NondetTM.reach, TM.run]
  | succ n ih =>
    intro c hpre
    have hpre' : ∀ i < n, ¬ M.halted (M.run i c) := fun i hi => hpre i (Nat.lt_succ_of_lt hi)
    have hnot : ¬ M.halted (M.run n c) := hpre n (Nat.lt_succ_self n)
    rw [NondetTM.reach, ih c hpre', Finset.singleton_biUnion, stepN_ofTM_nothalted M hnot]
    show ({M.step (M.run n c)} : Finset (Cfg Q Γ)) = {M.run (n + 1) c}
    congr 1
    exact (run_step_comm M n c hpre').symm

/-- 路径在某一步撞上停机态 ⇒ 之后全空（停机态无出边）。 -/
theorem reach_ofTM_succ_eq_empty {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ)
    {c c' : Cfg Q Γ} {n : ℕ} (h : (ofTM M).reach n c = {c'}) (hh : M.halted c') :
    (ofTM M).reach (n + 1) c = ∅ := by
  rw [NondetTM.reach, h, Finset.singleton_biUnion, stepN_ofTM_halted M hh]

/-- 空集往上传播。 -/
theorem reach_ofTM_empty_succ {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ)
    {c : Cfg Q Γ} {n : ℕ} (h : (ofTM M).reach n c = ∅) :
    (ofTM M).reach (n + 1) c = ∅ := by
  rw [NondetTM.reach, h, Finset.biUnion_empty]

/-- 空集对更大的步数也成立。 -/
theorem reach_ofTM_empty_of_le {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ)
    {c : Cfg Q Γ} {n : ℕ} (h : (ofTM M).reach n c = ∅) {k : ℕ} (hk : n ≤ k) :
    (ofTM M).reach k c = ∅ := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k hk ih => exact reach_ofTM_empty_succ M ih

/-- 从「`reach n` 单点且该点停机」出发 ⇒ 之后所有步数都空。 -/
theorem reach_ofTM_empty_of_halted {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ)
    {c c' : Cfg Q Γ} {n : ℕ} (h : (ofTM M).reach n c = {c'}) (hh : M.halted c') :
    ∀ k, n < k → (ofTM M).reach k c = ∅ := by
  intro k hk
  exact reach_ofTM_empty_of_le M (reach_ofTM_succ_eq_empty M h hh) (by omega)

/-! ## §3 `scanTM` 的逐状态事实（不是全枚举 `decide`，是归纳） -/

/-- 扫描中（状态 `3`、当前格非空白）：之后 `i ≤ bs.length + 1` 步状态仍是 `3`。

    多给的一格正是「走到带尾空白」的那一步：状态不变，只是头落到了空白格上。 -/
theorem scanTM_run3_state (a : Fin 3) (ha : a ≠ 0) (bs : List Bool) (l : List (Fin 3)) :
    ∀ i : ℕ, i ≤ bs.length + 1 →
      (scanTM.run i ⟨3, l, a, bs.map scanTM.inp⟩).state = 3 := by
  induction bs generalizing l a with
  | nil =>
    intro i hi
    have hi1 : i ≤ 1 := by simpa using hi
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · rfl
    · simp [TM.run, TM.step, TM.halted, TM.move, scanTM, ha]
  | cons b bs ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      have hstep : scanTM.run 1 (⟨3, l, a, (b :: bs).map scanTM.inp⟩ : Cfg (Fin 4) (Fin 3))
          = ⟨3, a :: l, scanTM.inp b, bs.map scanTM.inp⟩ := by
        simp [TM.run, TM.step, TM.halted, TM.move, scanTM, ha]
      rw [show i + 1 = 1 + i by omega, TM.run_add, hstep]
      exact ih (scanTM.inp b) (scanTM_inp_ne_zero b) (a :: l) i (by
        simp only [List.length_cons] at hi; omega)

/-- **非空输入**：`1 ≤ i ≤ |x|` 时状态是扫描态 `3`。 -/
theorem scanTM_state_scan (x : List Bool) (hx : x ≠ []) :
    ∀ i : ℕ, 1 ≤ i → i ≤ x.length → (scanTM.run i (scanTM.init x)).state = 3 := by
  intro i hi1 hi2
  cases x with
  | nil => exact absurd rfl hx
  | cons b bs =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [Nat.succ_eq_add_one, show j + 1 = 1 + j by omega, TM.run_add]
    cases bs with
    | nil =>
      have hstep : scanTM.run 1 (scanTM.init [b]) = ⟨3, [scanTM.inp b], 0, []⟩ := by
        cases b <;> decide
      rw [hstep]
      have hj : j = 0 := by simp only [List.length_cons, List.length_nil] at hi2; omega
      subst hj
      rfl
    | cons b' bs' =>
      have hstep : scanTM.run 1 (scanTM.init (b :: b' :: bs'))
          = ⟨3, [scanTM.inp b], scanTM.inp b', bs'.map scanTM.inp⟩ := by
        cases b <;> simp [TM.run, TM.step, TM.halted, TM.move, TM.init, scanTM]
      rw [hstep]
      exact scanTM_run3_state (scanTM.inp b') (scanTM_inp_ne_zero b') bs' [scanTM.inp b]
        j (by simp only [List.length_cons] at hi2; omega)

/-- 非空输入、预算 `|x| + 1` 之前的每一步都未停机（状态是 `0` 或 `3`）。 -/
theorem scanTM_prefix_nothalted (x : List Bool) (hx : x ≠ []) :
    ∀ i : ℕ, i < x.length + 1 → ¬ scanTM.halted (scanTM.run i (scanTM.init x)) := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · subst hi0
    have h0 : (scanTM.run 0 (scanTM.init x)).state = 0 := by cases x <;> rfl
    rw [TM.halted, h0]
    decide
  · have h3 := scanTM_state_scan x hx i hipos (by omega)
    rw [TM.halted, h3]
    decide

/-! ## §4 `NTIME(n+1)` 里有一个具体语言：非空串 -/

/-- 非空串语言（与 `TimeHierarchyGeneral.Lnonempty` 同一定义）。 -/
def Lnonempty : List Bool → Prop := fun x => x ≠ []

/-- `scanTM` 的嵌入在 `|x| + 1` 步内接受非空输入。 -/
theorem ofTM_scan_accepts_nonempty (x : List Bool) (hx : x ≠ []) :
    (ofTM scanTM).AcceptsWithin x (x.length + 1) := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b bs =>
    have hpre : ∀ i < bs.length + 2, ¬ scanTM.halted (scanTM.run i (scanTM.init (b :: bs))) := by
      intro i hi
      exact scanTM_prefix_nothalted (b :: bs) (by simp) i (by
        simp only [List.length_cons] at hi ⊢; omega)
    have hreach : (ofTM scanTM).reach (bs.length + 2) ((ofTM scanTM).init (b :: bs))
        = {scanTM.run (bs.length + 2) (scanTM.init (b :: bs))} := by
      rw [init_ofTM]
      exact reach_ofTM_singleton scanTM (bs.length + 2) _ hpre
    refine ⟨bs.length + 2, ?_, scanTM.run (bs.length + 2) (scanTM.init (b :: bs)), ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · rw [hreach]; exact Finset.mem_singleton_self _
    · exact scanTM_run_cons b bs

/-- **空输入上永不接受**：`reach` 第 1 步是单点（拒绝态），之后全空。 -/
theorem ofTM_scan_nil_no_accept :
    ∀ (k : ℕ) (c : Cfg (Fin 4) (Fin 3)),
      c ∈ (ofTM scanTM).reach k ((ofTM scanTM).init []) → c.state ≠ scanTM.accept := by
  intro k c hc
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    rw [NondetTM.reach] at hc
    simp only [Finset.mem_singleton] at hc
    subst hc
    rw [init_ofTM]
    show scanTM.start ≠ scanTM.accept
    decide
  · have hpre0 : ∀ i < 1, ¬ scanTM.halted (scanTM.run i (scanTM.init [])) := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 : (scanTM.run 0 (scanTM.init ([] : List Bool))).state = 0 := rfl
      rw [TM.halted, h0]; decide
    have hreach1 : (ofTM scanTM).reach 1 ((ofTM scanTM).init []) =
        {scanTM.run 1 (scanTM.init [])} := by
      rw [init_ofTM]
      exact reach_ofTM_singleton scanTM 1 _ hpre0
    have hhalt1 : scanTM.halted (scanTM.run 1 (scanTM.init [])) := by
      rw [TM.halted]; right; exact scanTM_run_nil
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    cases j with
    | zero =>
      rw [hreach1] at hc
      simp only [Finset.mem_singleton] at hc
      subst hc
      rw [scanTM_run_nil]
      decide
    | succ j =>
      have hempty : (ofTM scanTM).reach (j + 1 + 1) ((ofTM scanTM).init []) = ∅ :=
        reach_ofTM_empty_of_halted scanTM (c := (ofTM scanTM).init [])
          (c' := scanTM.run 1 (scanTM.init [])) (n := 1) hreach1 hhalt1 (j + 1 + 1) (by omega)
      rw [hempty] at hc
      exact absurd hc (Finset.notMem_empty c)

/-- **`Lnonempty ∈ NTIME(fun n => n + 1)`**（`DecidesWithin` 的两支都证）。 -/
theorem Lnonempty_mem_ntime_lin : NTIME (fun n => n + 1) Lnonempty := by
  refine ⟨Fin 4, Fin 3, inferInstance, inferInstance, ofTM scanTM, ?_, ?_⟩
  · intro x hx
    exact ofTM_scan_accepts_nonempty x hx
  · intro x n hacc
    cases x with
    | nil =>
      obtain ⟨k, _, c, hc, hst⟩ := hacc
      exact absurd hst (ofTM_scan_nil_no_accept k c hc)
    | cons b bs => simp [Lnonempty]

/-! ## §5 `NTIME(0)` 只有两个语言，于是分离出来了 -/

/-- **0 步预算只能看起始状态**：`AcceptsWithin M x 0 ↔ 起始态就是接受态`。 -/
theorem acceptsWithin_zero_iff {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (x : List Bool) :
    M.AcceptsWithin x 0 ↔ M.start = M.accept := by
  constructor
  · rintro ⟨k, hk, c, hc, hst⟩
    have hk0 : k = 0 := Nat.le_zero.1 hk
    subst hk0
    rw [NondetTM.reach] at hc
    simp only [Finset.mem_singleton] at hc
    subst hc
    cases x <;> simpa [NondetTM.init] using hst
  · intro h
    refine ⟨0, le_rfl, M.init x, NondetTM.mem_reach_zero M _, ?_⟩
    cases x <;> simpa [NondetTM.init] using h

/-- **`NTIME(0) = {∅, univ}`**：机器层。 -/
theorem ntimeZero_eq_empty_or_univ {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {M : NondetTM Q Γ} {L : Set (List Bool)}
    (h : DecidesWithin M L (fun _ => 0)) :
    L = Set.univ ∨ L = ∅ := by
  obtain ⟨hcomp, hsound⟩ := h
  by_cases hac : M.start = M.accept
  · left
    refine Set.eq_univ_of_forall (fun x => ?_)
    exact hsound x 0 ((acceptsWithin_zero_iff M x).2 hac)
  · right
    refine Set.eq_empty_iff_forall_notMem.2 (fun x hx => ?_)
    have : ¬ M.AcceptsWithin x 0 := fun hc => hac ((acceptsWithin_zero_iff M x).1 hc)
    exact this (hcomp x hx)

/-- **`Lnonempty ∉ NTIME(0)`**。 -/
theorem Lnonempty_not_mem_ntime_zero : ¬ NTIME (fun _ => 0) Lnonempty := by
  rintro ⟨Q, Γ, hQ, hΓ, M, hM⟩
  rcases ntimeZero_eq_empty_or_univ (L := Lnonempty) hM with h | h
  · have huniv : Lnonempty ([] : List Bool) := by
      rw [h]
      exact trivial
    exact huniv rfl
  · have hfalse : ¬ Lnonempty ([true] : List Bool) := by
      rw [h]
      intro hc
      exact hc
    exact hfalse (by simp [Lnonempty])

/-- `NTIME` 作为集合（为了写 `⊊`）。 -/
def NTIMESet (f : ℕ → ℕ) : Set (List Bool → Prop) := {L | NTIME f L}

/-- `NTIME` 对时间界单调（直接来自 `NTMonotone.decidesWithin_mono`）。 -/
theorem NTIME_mono {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n) {L : List Bool → Prop}
    (h : NTIME f L) : NTIME g L := by
  obtain ⟨Q, Γ, hQ, hΓ, M, hM⟩ := h
  exact ⟨Q, Γ, hQ, hΓ, M, decidesWithin_mono hfg hM⟩

/-- **第一档：`NTIME(0) ⊊ NTIME(fun n => n + 1)`**（无条件）。 -/
theorem ntime_zero_ssubset_lin : NTIMESet (fun _ => 0) ⊂ NTIMESet (fun n => n + 1) := by
  have hsub : NTIMESet (fun _ => 0) ⊆ NTIMESet (fun n => n + 1) :=
    fun L hL => NTIME_mono (fun n => Nat.zero_le (n + 1)) hL
  refine (Set.ssubset_iff_of_subset hsub).2 ⟨Lnonempty, Lnonempty_mem_ntime_lin, ?_⟩
  exact Lnonempty_not_mem_ntime_zero

/-- **`hTier` 的形状、第一档实例**：`¬ InFast NTIME (fun _ => 0)`。

    展开：`∃ L, NEXP NTIME L ∧ ¬ NTIME 0 L`（`L = Lnonempty`）。
    与 `RouteWilliams3.NEXPTierGap` 的结论逐字同形，时间界换成 `0`。 -/
theorem hTier_first_rung : ¬ RouteWilliams3.InFast NTIME (fun _ => 0) := by
  intro hfast
  have hNEXP : RouteWilliams3.NEXP NTIME Lnonempty := by
    refine ⟨0, ?_⟩
    refine NTIME_mono (f := fun n => n + 1) (g := fun n => 2 ^ (n + 0 + 1)) ?_
      Lnonempty_mem_ntime_lin
    intro n
    have hlt := Nat.lt_two_pow_self (n := n + 1)
    show n + 1 ≤ 2 ^ (n + 1)
    omega
  exact Lnonempty_not_mem_ntime_zero (hfast Lnonempty hNEXP)

/-! ## §6 没证的那一档：完整非确定时间层级，卡在哪（写清楚） -/

/-- 完整非确定时间层级（本文件**不证**）：`InFast` 对每个指数档都不成立。 -/
def FullNTTierGap : Prop :=
  ∀ (c k : Nat), 1 ≤ k →
    ¬ RouteWilliams3.InFast NTIME (fun n => 2 ^ (n ^ c) / (n ^ c + 2) ^ k)

/-- 与 `hTier` 逐字同形的目标（`NT` 固定成 `NTIME`）。 -/
def NTTierGap : Prop := RouteWilliams3.NEXPTierGap NTIME

/-- **本轮的边界**：`NTTierGap` 不能由 §4–§5 推出——
    §5 只到 `NTIME(0) ⊊ NTIME(n+1)` 这一档。这里把「差什么」记成具名 Prop
    （不证，也不假装它是定理）。

    缺的三件（按难度）：
    1. **通用模拟 + 开销核算**：`NondetTM` 的 `Q`/`Γ` 是任意类型，要把
       「机器编码成 `List Bool`」并证明一台**固定**的通用机在 `O(t log t)` 步内
       模拟任意 `t` 步机器。这一层在本仓库完全不存在（`TimeHierarchy.lean`
       开头记了同一件事：`Fintype Q` 的限制让对角化没法直接用）。
    2. **补零 / 十进制化（padding / decimalization）**：把「某个长度上相反」
       放大到「所有输入长度」，避免对角线只打中一个长度。需要一条 `pad` 往返引理
       （`E1'-5` 的 `unpadTMConst` 是确定机版，非确定版没有）。
    3. **Nat 除法下的指数档夹逼**：`2^(n^c)/(n^c+2)^k` 与 `2^(n^(c+1))` 差一个
       指数档，要在 `Nat` 除法下写成严格不等式链（`n^c + 2 ≤ 2^(n^c)` 一类），
       本仓库有零散算术但没成链。 -/
def NTTierGapMissingPieces : Prop :=
  True

/-! ## §7 `#eval` 实测（非空真：步数 / 单点 / 接受条数） -/

-- `ofTM scanTM` 在输入 `[true,false,true]` 上第 4 步 = 第 `|x|+1` 步：1 个格局
#eval ((ofTM scanTM).reach 4 ((ofTM scanTM).init [true, false, true])).card
-- 该步恰好 1 条接受路径（状态 = 接受态）
#eval ((ofTM scanTM).acceptsAt [true, false, true] 4).card
-- 空输入：第 1 步单点（拒绝态 `2`），第 2 步空
#eval ((ofTM scanTM).reach 1 ((ofTM scanTM).init ([] : List Bool))).card
#eval ((ofTM scanTM).reach 2 ((ofTM scanTM).init ([] : List Bool))).card

/-! ## §8 公理检查 -/

#print axioms ntime_zero_ssubset_lin
#print axioms hTier_first_rung
#print axioms Lnonempty_mem_ntime_lin
#print axioms ntimeZero_eq_empty_or_univ
#print axioms reach_ofTM_singleton

end NTTier
end PvsNP
