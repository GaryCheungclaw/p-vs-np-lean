import PvsNP.Complexity

/-!
# 时间层级（E1''）：常数档的**无条件严格包含链**

## 这份文件证明了什么（逐字，全部无条件）

* `DTIME T`：存在一台**有限状态、有限字母表**的机器，在 `T |x|` 步内**全停机**并判定 `L`。
* `DTIME_mono`：`T ≤ T'`（逐点）⇒ `DTIME T ⊆ DTIME T'`。
* `dtime_zero_eq_empty_or_univ`：**`DTIME(0)` 里只有 `∅` 和全集**（0 步判定只能看起始状态）。
* `emptyTM`：一台 **3 状态 / 3 符号**机器，**恰 1 步**判定「输入为空集」`{[]}`。
* `dtime_zero_ssubset_dtime_one`：**`DTIME(0) ⊊ DTIME(1)`**（用 `{[]}` 分离）。
* `pairTM`：一台 **5 状态 / 3 符号**机器，**恰 2 步**判定
  `Lpair = {x | x 的前两位相同}`。
* `Lpair_not_mem_dtime_one`：`Lpair ∉ DTIME(1)` —— 关键引理 `run_one_cons_state`
  （1 步后的状态只依赖「输入是否为空 + 第一位」）。
* `dtime_one_ssubset_dtime_two`：**`DTIME(1) ⊊ DTIME(2)`**。
* 一般常数档：`dtime_zero_ssubset_const`（`c ≥ 1`）、`dtime_one_ssubset_const`（`c ≥ 2`）。
* `P_subset_iUnion_DTIME`：仓库的 `P` 恰好落在这些 `DTIME(p.eval ·)` 的并里。

所以这是一条**真定理、零假设、机器检验**的严格包含链
`DTIME(0) ⊊ DTIME(1) ⊊ DTIME(c) (c ≥ 2)`，
并且每一档都有**具体机器 + 具体步数**（见文件末尾 `#eval`）。

## 没做到的部分（诚实标注）

* **`f log f` 档的时间层级（Williams 那类、或经典 `DTIME(f) ⊊ DTIME(g)`）没有做**。
  它要一台**有限状态通用机**：读 `⟨编码 M, 输入 x, 预算 t⟩`，模拟 `M` 跑 `t` 步。
  仓库里只有 `Clock.tableTMOf : TM ℕ ℕ`（状态/字母表是 `ℕ`，**无限**），
  以及 `UniversalSim.lean` 明确标注缺失的 `UniversalSpaceSimFin`（有限状态 UTM）。
  `DecidesInTime` 要求 `Fintype Q`，所以 `TM ℕ ℕ` 不能直接用来做对角化。
* 另一块缺口是**局部性引理**（`run_state_depends_take`：`n` 步后状态只依赖前 `n` 位输入）。
  它在 `n = 1` 的情形本文件已证（`run_one_cons_state`），一般 `n` 需要带子窗口论证
  （`BandW5.run_agree` 有类似机制但带 `|left|+2 ≤ N` 的松口子和「左边界不左移」前提，
  不能直接给到 `n` 步的紧版本）。有了它就能把常数档链扩成 `∀ c, DTIME(c) ⊊ DTIME(c+1)`
  并接上 `c` 为多项式的档；**没有它**，这里只交 0/1/2 三档的无条件结果。

判据：零 `sorry` / 零 `admit` / 零新增 `axiom`（文末 `#print axioms`）。
-/

namespace PvsNP

/-! ## §0 `DTIME` 与单调性 -/

/-- `DTIME(T)`：存在有限状态、有限字母表的机器，在 `T |x|` 步内全停机并判定 `L`。 -/
def DTIME (T : ℕ → ℕ) : Set Language :=
  {L | ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (M : TM Q Γ),
        DecidesInTime M L T}

/-- 步钟单调：`t ≤ t'` 且 `t` 步停机 ⇒ `t'` 步停机（停机是吸收态）。 -/
theorem haltsWithin_mono {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {x : List Bool} {t t' : ℕ}
    (h : t ≤ t') (hh : M.haltsWithin x t) : M.haltsWithin x t' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [TM.haltsWithin] at *
  rw [TM.run_add, TM.run_of_halted M hh c]
  exact hh

/-- 时间预算放大不改变判定（`DecidesInTime` 对 `T` 单调）。 -/
theorem decidesInTime_mono {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {L : Language}
    {T T' : ℕ → ℕ} (hTT : ∀ n, T n ≤ T' n) (h : DecidesInTime M L T) :
    DecidesInTime M L T' := by
  intro x
  obtain ⟨hh, hacc⟩ := h x
  have hle : T x.length ≤ T' x.length := hTT x.length
  have hrun : M.run (T' x.length) (M.init x) = M.run (T x.length) (M.init x) :=
    TM.run_stable M hh hle
  refine ⟨haltsWithin_mono M hle hh, ?_⟩
  have : M.acceptsAt x (T' x.length) = M.acceptsAt x (T x.length) := by
    simp [TM.acceptsAt, hrun]
  rw [this]
  exact hacc

/-- `DTIME` 对时间预算单调。 -/
theorem DTIME_mono {T T' : ℕ → ℕ} (h : ∀ n, T n ≤ T' n) : DTIME T ⊆ DTIME T' := by
  rintro L ⟨Q, Γ, hQ, hQe, hΓ, M, hM⟩
  exact ⟨Q, Γ, hQ, hQe, hΓ, M, decidesInTime_mono M h hM⟩

/-! ## §1 与仓库 `P` 的桥 -/

/-- `P ⊆ ⋃_p DTIME(p.eval ·)`（定义展开，无新内容，但把 `P` 接到 `DTIME` 上）。 -/
theorem P_subset_iUnion_DTIME : P ⊆ {L | ∃ p : Polynomial ℕ, L ∈ DTIME (fun n => p.eval n)} := by
  rintro L ⟨Q, Γ, hQ, hQe, hΓ, M, p, hM⟩
  exact ⟨p, Q, Γ, hQ, hQe, hΓ, M, hM⟩

/-! ## §2 一步机器：`{[]} ∈ DTIME(1) \ DTIME(0)` -/

/-- 3 状态 / 3 符号：读一格，空白 → `accept`，否则 → `reject`（都 `stay` 停机）。 -/
def emptyTM : TM (Fin 3) (Fin 3) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 2 else 1
  δ := fun _ a => if a = 0 then (1, 0, .stay) else (2, a, .stay)

/-- `move` 不改状态。 -/
theorem move_state {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (d : Dir) : (M.move s l a r d).state = s := by
  cases d with
  | stay => rfl
  | left => cases l <;> simp [TM.move]
  | right => cases r <;> simp [TM.move]

/-- **一步后的状态只依赖「当前状态 + 当前格符号」**（这条把 `step` 从带子里剥出来）。 -/
theorem step_state {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).state = if M.halted c then c.state else (M.δ c.state c.head).1 := by
  by_cases h : M.halted c
  · simp [TM.step, h]
  · rw [TM.step]
    simp only [h, ite_false]
    cases hd : M.δ c.state c.head with
    | mk s rest =>
      cases rest with
      | mk a d =>
        simp only [hd]
        exact move_state M s c.left a c.right d

/-- **1 步局部性**：两位输入若第一位相同（或都为空），1 步后状态相同。 -/
theorem run_one_cons_state {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (b : Bool) (r r' : List Bool) :
    (M.run 1 (M.init (b :: r))).state = (M.run 1 (M.init (b :: r'))).state := by
  simp [TM.run, step_state, TM.init, TM.halted]

theorem emptyTM_run1_nil : (emptyTM.run 1 (emptyTM.init [])).state = 1 := by decide

theorem emptyTM_run1_cons (b : Bool) (bs : List Bool) :
    (emptyTM.run 1 (emptyTM.init (b :: bs))).state = 2 := by
  cases b <;> simp [TM.run, TM.step, TM.init, TM.move, TM.halted, emptyTM]

/-- `emptyTM` 在 1 步内判定 `{[]}`。 -/
theorem emptyTM_decides : DecidesInTime emptyTM ({[]} : Language) (fun _ => 1) := by
  intro x
  cases x with
  | nil =>
    refine ⟨?_, ?_⟩
    · rw [TM.haltsWithin, TM.halted, emptyTM_run1_nil]
      simp [emptyTM]
    · rw [TM.acceptsAt, emptyTM_run1_nil]
      simp [emptyTM]
  | cons b bs =>
    refine ⟨?_, ?_⟩
    · rw [TM.haltsWithin, TM.halted, emptyTM_run1_cons]
      simp [emptyTM]
    · rw [TM.acceptsAt, emptyTM_run1_cons]
      simp [emptyTM]

/-- 0 步接受 ⟺ 起始状态就是接受态（与输入无关）。 -/
theorem acceptsAt_zero_iff {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) :
    M.acceptsAt x 0 ↔ M.start = M.accept := by
  cases x <;> simp [TM.acceptsAt, TM.init, TM.run]

/-- **`DTIME(0)` 只有 `∅` 与全集。** -/
theorem dtime_zero_eq_empty_or_univ {L : Language} (h : L ∈ DTIME (fun _ => 0)) :
    L = Set.univ ∨ L = ∅ := by
  obtain ⟨Q, Γ, hQ, hQe, hΓ, M, hM⟩ := h
  by_cases hac : M.start = M.accept
  · left
    refine Set.eq_univ_of_forall (fun x => ?_)
    exact (hM x).2.1 ((acceptsAt_zero_iff M x).2 hac)
  · right
    refine Set.eq_empty_iff_forall_notMem.2 (fun x hx => ?_)
    have : ¬ M.acceptsAt x 0 := fun hc => hac ((acceptsAt_zero_iff M x).1 hc)
    exact this ((hM x).2.2 hx)

theorem singleton_nil_not_mem_dtime_zero : ({[]} : Language) ∉ DTIME (fun _ => 0) := by
  intro h
  rcases dtime_zero_eq_empty_or_univ h with h | h
  · have hmem : ([true] : List Bool) ∈ ({[]} : Language) := by
      rw [h]; exact Set.mem_univ _
    simp at hmem
  · have hmem : ([] : List Bool) ∈ ({[]} : Language) := by simp
    rw [h] at hmem
    simp at hmem

/-- **`DTIME(0) ⊊ DTIME(1)`**（无条件）。 -/
theorem dtime_zero_ssubset_dtime_one : DTIME (fun _ => 0) ⊂ DTIME (fun _ => 1) := by
  have hsub : DTIME (fun _ => 0) ⊆ DTIME (fun _ => 1) := DTIME_mono (fun n => Nat.zero_le 1)
  refine (Set.ssubset_iff_of_subset hsub).2 ⟨{[]}, ?_, ?_⟩
  · exact ⟨Fin 3, Fin 3, inferInstance, inferInstance, inferInstance, emptyTM, emptyTM_decides⟩
  · exact singleton_nil_not_mem_dtime_zero

/-! ## §3 两步机器：`Lpair ∈ DTIME(2) \ DTIME(1)` -/

/-- 5 状态 / 3 符号：读两位，相同 → `accept`，不同或不足两位 → `reject`。 -/
def pairTM : TM (Fin 5) (Fin 3) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 2 else 1
  δ := fun q a =>
    if q = 0 then
      (if a = 0 then (2, 0, .stay) else if a = 1 then (3, a, .right) else (4, a, .right))
    else if q = 3 then (if a = 1 then (1, a, .stay) else (2, a, .stay))
    else if q = 4 then (if a = 2 then (1, a, .stay) else (2, a, .stay))
    else (q, a, .stay)

/-- 前两位相同（长度 < 2 的串不属于）。 -/
def Lpair : Language := {x | ∃ (b : Bool) (r : List Bool), x = b :: b :: r}

theorem mem_Lpair_cons_cons (b b' : Bool) (r : List Bool) :
    (b :: b' :: r) ∈ Lpair ↔ b = b' := by
  constructor
  · rintro ⟨b0, r0, h⟩
    injection h with h1 h2
    injection h2 with h3 _
    rw [h1, h3]
  · intro hb
    exact ⟨b, r, by rw [hb]⟩

theorem mem_Lpair_nil : ([] : List Bool) ∉ Lpair := by
  rintro ⟨b, r, h⟩
  simp at h

theorem mem_Lpair_single (b : Bool) : ([b] : List Bool) ∉ Lpair := by
  rintro ⟨b0, r, h⟩
  simp at h

theorem pairTM_run2_nil : (pairTM.run 2 (pairTM.init [])).state = 2 := by decide

theorem pairTM_run2_single (b : Bool) : (pairTM.run 2 (pairTM.init [b])).state = 2 := by
  cases b <;> decide

theorem pairTM_run2_cons_cons (b b' : Bool) (r : List Bool) :
    (pairTM.run 2 (pairTM.init (b :: b' :: r))).state = if b = b' then 1 else 2 := by
  cases b <;> cases b' <;> simp [TM.run, TM.step, TM.init, TM.move, TM.halted, pairTM]

/-- `pairTM` 在 2 步内判定 `Lpair`。 -/
theorem pairTM_decides : DecidesInTime pairTM Lpair (fun _ => 2) := by
  intro x
  cases x with
  | nil =>
    refine ⟨?_, ?_⟩
    · rw [TM.haltsWithin, TM.halted, pairTM_run2_nil]
      simp [pairTM]
    · rw [TM.acceptsAt, pairTM_run2_nil]
      simp [pairTM, mem_Lpair_nil]
  | cons b xs =>
    cases xs with
    | nil =>
      refine ⟨?_, ?_⟩
      · rw [TM.haltsWithin, TM.halted, pairTM_run2_single]
        simp [pairTM]
      · rw [TM.acceptsAt, pairTM_run2_single]
        simp [pairTM, mem_Lpair_single]
    | cons b' r =>
      refine ⟨?_, ?_⟩
      · rw [TM.haltsWithin, TM.halted, pairTM_run2_cons_cons]
        by_cases hbb : b = b' <;> simp [pairTM, hbb]
      · rw [TM.acceptsAt, pairTM_run2_cons_cons, mem_Lpair_cons_cons]
        by_cases hbb : b = b' <;> simp [pairTM, hbb]

/-- **`Lpair ∉ DTIME(1)`**：1 步机器只能看第一位，分不出 `[0,0]` 与 `[0,1]`。 -/
theorem Lpair_not_mem_dtime_one : Lpair ∉ DTIME (fun _ => 1) := by
  rintro ⟨Q, Γ, hQ, hQe, hΓ, M, hM⟩
  have hx := hM [false, true]
  have hy := hM [false, false]
  have hst : (M.run 1 (M.init [false, true])).state = (M.run 1 (M.init [false, false])).state :=
    run_one_cons_state M false [true] [false]
  have hy_mem : ([false, false] : List Bool) ∈ Lpair := ⟨false, [], rfl⟩
  have hx_not : ([false, true] : List Bool) ∉ Lpair := by
    rw [mem_Lpair_cons_cons]
    decide
  have h1 : M.acceptsAt [false, false] 1 := hy.2.2 hy_mem
  have h2 : ¬ M.acceptsAt [false, true] 1 := fun hc => hx_not (hx.2.1 hc)
  have heq : M.acceptsAt [false, true] 1 = M.acceptsAt [false, false] 1 := by
    simp [TM.acceptsAt, hst]
  exact h2 (heq ▸ h1)

/-- **`DTIME(1) ⊊ DTIME(2)`**（无条件）。 -/
theorem dtime_one_ssubset_dtime_two : DTIME (fun _ => 1) ⊂ DTIME (fun _ => 2) := by
  have hsub : DTIME (fun _ => 1) ⊆ DTIME (fun _ => 2) := DTIME_mono (fun n => by omega)
  refine (Set.ssubset_iff_of_subset hsub).2 ⟨Lpair, ?_, ?_⟩
  · exact ⟨Fin 5, Fin 3, inferInstance, inferInstance, inferInstance, pairTM, pairTM_decides⟩
  · exact Lpair_not_mem_dtime_one

/-! ## §4 一般常数档 + 头条 -/

theorem dtime_zero_ssubset_const {c : ℕ} (hc : 1 ≤ c) : DTIME (fun _ => 0) ⊂ DTIME (fun _ => c) := by
  have hsub : DTIME (fun _ => 0) ⊆ DTIME (fun _ => c) := DTIME_mono (fun n => Nat.zero_le c)
  refine (Set.ssubset_iff_of_subset hsub).2 ⟨{[]}, ?_, ?_⟩
  · exact ⟨Fin 3, Fin 3, inferInstance, inferInstance, inferInstance, emptyTM,
      decidesInTime_mono emptyTM (fun n => hc) emptyTM_decides⟩
  · exact singleton_nil_not_mem_dtime_zero

theorem dtime_one_ssubset_const {c : ℕ} (hc : 2 ≤ c) : DTIME (fun _ => 1) ⊂ DTIME (fun _ => c) := by
  have hsub : DTIME (fun _ => 1) ⊆ DTIME (fun _ => c) := DTIME_mono (fun n => by omega)
  refine (Set.ssubset_iff_of_subset hsub).2 ⟨Lpair, ?_, ?_⟩
  · exact ⟨Fin 5, Fin 3, inferInstance, inferInstance, inferInstance, pairTM,
      decidesInTime_mono pairTM (fun n => by omega) pairTM_decides⟩
  · exact Lpair_not_mem_dtime_one

theorem dtime_zero_ssubset_dtime_two : DTIME (fun _ => 0) ⊂ DTIME (fun _ => 2) :=
  dtime_zero_ssubset_const (by omega)

/-- 头条：**三档严格包含链**（无条件）。 -/
theorem dtime_strict_chain :
    DTIME (fun _ => 0) ⊂ DTIME (fun _ => 1) ∧ DTIME (fun _ => 1) ⊂ DTIME (fun _ => 2) :=
  ⟨dtime_zero_ssubset_dtime_one, dtime_one_ssubset_dtime_two⟩

/-! ## §5 实例（`#eval` 实测步数与出口） -/

-- `emptyTM`：`[]` → 接受态（1 步）
#eval (emptyTM.run 1 (emptyTM.init ([] : List Bool))).state
-- `emptyTM`：`[true]` → 拒绝态
#eval (emptyTM.run 1 (emptyTM.init [true])).state
-- `pairTM`：`[false,false]` → 接受态（2 步）
#eval (pairTM.run 2 (pairTM.init [false, false])).state
-- `pairTM`：`[false,true]` → 拒绝态
#eval (pairTM.run 2 (pairTM.init [false, true])).state
-- `pairTM`：`[true]` → 拒绝态（不足两位）
#eval (pairTM.run 2 (pairTM.init [true])).state

/-! ## §6 公理检查 -/

#print axioms dtime_zero_ssubset_dtime_one
#print axioms dtime_one_ssubset_dtime_two
#print axioms dtime_strict_chain
#print axioms P_subset_iUnion_DTIME

end PvsNP
