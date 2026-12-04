/-
# E48 — 覆盖扩展卡：真的跑 `Θ(n)` 步的 E45 前提见证

E46 给了 E45 六条前提的具体见证 `W1/W2`，但它自报：两台机只看前两个符号、
`reach` 2–3 步就清空、`htot` 的界是常数 3 —— **不是真正的多项式增长场景**。
本文件补这个覆盖缺口：造一对**必须走完整条输入带**的机器。

* `M1`：`L1 = {x | x 里至少一个 true}`。从 `q0` 一路右移，读到 `true` 进接受态；
  读到空白（说明整条带全是 `false`）进拒绝态。最坏要走 `|x| + 1` 步。
* `M2`：`L2 = {x | 最后一个符号是 true}`。状态里记住「上一个读到的符号」，
  必须走到带尾空白才能决定，任何输入都恰好 `|x| + 1` 步。

两台机都：只右移、不写带（写回读到的符号）、停机态无出边。因此
`HeadSync` / `PairSync` / `SyncOnReach` / `hHalt` 全部可机检，而总性界是
**`x.length + 1`（真线性，强于 `x.length + 2`）**，不是常数：用「势函数
`right.length + (当前格代价)` 每步严格下降」证明 `halted_M1/M2`，再把
`reach` 刻画成单点/空（`reach_char`），得到 `htot_M1/M2` 与 `reach (n+2) = ∅`。

交付：两台 `TM`（经 `ofTM` 嵌入 E45 要求的 `NondetTM`），六条前提逐条机检，
`inter_mem_PolyNTIME_latch` 以 `c = 1, k = 1` 真跑一遍（结论界 `2*(n+1)`），
交集非空 + 两侧严格子集各给具体输入见证。

零 `sorry` / `admit` / 新增 `axiom`；`#print axioms` 见文末。
-/

import PvsNP.E45LatchProduct
import PvsNP.NTTierGap
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP.E48

open PvsNP
open PvsNP.PolyNTIMEAndGeneral
open PvsNP.E45Latch
open PvsNP.NondetTMReal (Lang)
open PvsNP.NTTier

/-! ## §1 带字母表与两台机器 -/

/-- 带符号：`0` = 假、`1` = 真、`2` = 空白。空白与输入符号**不同**，
    这样才能「走到带尾」而不把 `false` 误当空白。 -/
abbrev Γ3 := Fin 3

def z : Γ3 := 0
def o : Γ3 := 1
def bl : Γ3 := 2

/-- 输入嵌入：`true ↦ 1`，`false ↦ 0`。 -/
def inp3 : Bool → Γ3 := fun b => if b then o else z

@[simp] theorem inp3_true : inp3 true = o := rfl
@[simp] theorem inp3_false : inp3 false = z := rfl

theorem inp3_eq_one_iff (b : Bool) : inp3 b = o ↔ b = true := by
  cases b <;> simp [inp3, o, z]

/-! ### `M1`：扫描到第一个 `true`（或带尾） -/

def q0 : Fin 3 := 0
def qA : Fin 3 := 1
def qR : Fin 3 := 2

/-- `M1` 的确定转移表。`q0` 上按读到的符号分支；`qA/qR` 是停机态（`step` 原地）。 -/
def M1 : TM (Fin 3) Γ3 where
  start := q0
  accept := qA
  reject := qR
  blank := bl
  inp := inp3
  δ := fun q a =>
    if q = q0 then
      (if a = o then (qA, a, Dir.right)
       else if a = z then (q0, a, Dir.right)
       else (qR, a, Dir.right))
    else (q, a, Dir.stay)

/-! ### `M2`：记住上一个符号，走到带尾才判断 -/

def t0 : Fin 5 := 0
def tF : Fin 5 := 1
def tT : Fin 5 := 2
def tA : Fin 5 := 3
def tR : Fin 5 := 4

/-- `M2` 的确定转移表：非停机态读到 `0/1` 就更新「上一个符号」并右移；
读到空白时按记住的符号进接受/拒绝。 -/
def M2 : TM (Fin 5) Γ3 where
  start := t0
  accept := tA
  reject := tR
  blank := bl
  inp := inp3
  δ := fun q a =>
    if q = tA ∨ q = tR then (q, a, Dir.stay)
    else if a = z then (tF, a, Dir.right)
    else if a = o then (tT, a, Dir.right)
    else (if q = tT then (tA, a, Dir.right) else (tR, a, Dir.right))

/-! ## §2 `ofTM` 的逐点转移事实（`rfl` / `simp` 级） -/

theorem delta_ofTM_M1_q0_z : (ofTM M1).δ q0 z = {(z, Dir.right, q0)} := by
  simp [ofTM, M1, q0, qA, qR, z, o, bl]

theorem delta_ofTM_M1_q0_o : (ofTM M1).δ q0 o = {(o, Dir.right, qA)} := by
  simp [ofTM, M1, q0, qA, qR, z, o, bl]

theorem delta_ofTM_M1_q0_bl : (ofTM M1).δ q0 bl = {(bl, Dir.right, qR)} := by
  simp [ofTM, M1, q0, qA, qR, z, o, bl]

theorem delta_ofTM_M1_halt (a : Γ3) :
    (ofTM M1).δ qA a = ∅ ∧ (ofTM M1).δ qR a = ∅ := by
  constructor <;> simp [ofTM, M1, q0, qA, qR, z, o, bl]

theorem delta_ofTM_M2_halt (a : Γ3) :
    (ofTM M2).δ tA a = ∅ ∧ (ofTM M2).δ tR a = ∅ := by
  constructor <;> simp [ofTM, M2, t0, tF, tT, tA, tR, z, o, bl]

/-! ## §3 六条前提 -/

theorem headSync_M1 : HeadSync (ofTM M1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q a t ht
    fin_cases q <;> fin_cases a <;>
      simp [ofTM, M1, q0, qA, qR, z, o, bl] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a t ht
    fin_cases q <;> fin_cases a <;>
      simp [ofTM, M1, q0, qA, qR, z, o, bl] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a
    fin_cases q <;> fin_cases a <;> simp [ofTM, M1, q0, qA, qR, z, o, bl]

theorem headSync_M2 : HeadSync (ofTM M2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q a t ht
    fin_cases q <;> fin_cases a <;>
      simp [ofTM, M2, t0, tF, tT, tA, tR, z, o, bl] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a t ht
    fin_cases q <;> fin_cases a <;>
      simp [ofTM, M2, t0, tF, tT, tA, tR, z, o, bl] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a
    fin_cases q <;> fin_cases a <;> simp [ofTM, M2, t0, tF, tT, tA, tR, z, o, bl]

theorem pairSync_M1_M2 : PairSync (ofTM M1) (ofTM M2) := ⟨rfl, rfl⟩

theorem halt_M1 : ∀ a, (ofTM M1).δ (ofTM M1).accept a = ∅ := fun a =>
  (delta_ofTM_M1_halt a).1

theorem halt_M2 : ∀ a, (ofTM M2).δ (ofTM M2).accept a = ∅ := fun a =>
  (delta_ofTM_M2_halt a).1

/-! ## §4 写回 / 右移的逐点事实（供 `SyncOnReach` 与势函数用） -/

/-- `M1` 未停机时：写回读到的符号、右移。 -/
theorem M1_write_dir (q : Fin 3) (a : Γ3) (hq : q ≠ qA) (hq' : q ≠ qR) :
    (M1.δ q a).2.1 = a ∧ (M1.δ q a).2.2 = Dir.right := by
  fin_cases q <;> fin_cases a <;>
    first
      | exact ⟨rfl, rfl⟩
      | exact absurd rfl hq
      | exact absurd rfl hq'

/-- `M2` 未停机时：写回读到的符号、右移。 -/
theorem M2_write_dir (q : Fin 5) (a : Γ3) (hq : q ≠ tA) (hq' : q ≠ tR) :
    (M2.δ q a).2.1 = a ∧ (M2.δ q a).2.2 = Dir.right := by
  fin_cases q <;> fin_cases a <;>
    first
      | exact ⟨rfl, rfl⟩
      | exact absurd rfl hq
      | exact absurd rfl hq'

/-! ## §5 势函数：每步严格下降 -/

/-- `M1` 的势函数：扫描态 `q0` 上 = 「离带尾还有多远」+ 「当前格处理代价」。 -/
def m1 (c : Cfg (Fin 3) Γ3) : Nat :=
  if c.state = q0 then c.right.length + (if c.head = z then 2 else 1) else 0

/-- `M2` 的势函数：同样的形状，停机态为 0。 -/
def m2 (c : Cfg (Fin 5) Γ3) : Nat :=
  if c.state = tA ∨ c.state = tR then 0
  else c.right.length + (if c.head = z ∨ c.head = o then 2 else 1)

theorem m1_step_lt (c : Cfg (Fin 3) Γ3) (h : 0 < m1 c) : m1 (M1.step c) < m1 c := by
  rcases c with ⟨s, l, a, r⟩
  have hs : s = q0 := by
    by_contra hq
    simp [m1, hq] at h
  subst hs
  have hnh : ¬ M1.halted ⟨q0, l, a, r⟩ := by
    simp only [TM.halted]
    intro hh
    exact absurd hh (by decide)
  fin_cases a <;>
    (cases r with
     | nil => simp [m1, M1, TM.step, TM.halted, TM.move, q0, qA, qR, z, o, bl, hnh]
     | cons b r' => fin_cases b <;>
        simp [m1, M1, TM.step, TM.halted, TM.move, q0, qA, qR, z, o, bl, hnh])

theorem m2_step_lt (c : Cfg (Fin 5) Γ3) (h : 0 < m2 c) : m2 (M2.step c) < m2 c := by
  rcases c with ⟨s, l, a, r⟩
  have hs : ¬ (s = tA ∨ s = tR) := by
    intro hh
    simp [m2, hh] at h
  have hnh : ¬ M2.halted ⟨s, l, a, r⟩ := by
    simp only [TM.halted]
    exact hs
  fin_cases a <;> fin_cases s <;>
    (cases r with
     | nil => simp_all [m2, M2, TM.step, TM.halted, TM.move, t0, tF, tT, tA, tR, z, o, bl]
     | cons b r' => fin_cases b <;>
        simp_all [m2, M2, TM.step, TM.halted, TM.move, t0, tF, tT, tA, tR, z, o, bl])

/-- 势函数为 0 ⇒ 停机。 -/
theorem m1_zero_halted (c : Cfg (Fin 3) Γ3) (h : m1 c = 0) : M1.halted c := by
  rcases c with ⟨s, l, a, r⟩
  by_cases hs : s = q0
  · exfalso
    rw [m1, if_pos hs] at h
    fin_cases a <;> simp [z] at h
  · fin_cases s
    · exact absurd rfl hs
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem m2_zero_halted (c : Cfg (Fin 5) Γ3) (h : m2 c = 0) : M2.halted c := by
  rcases c with ⟨s, l, a, r⟩
  by_cases hs : s = tA ∨ s = tR
  · simpa only [TM.halted, M2] using hs
  · exfalso
    rw [m2, if_neg hs] at h
    by_cases ha : a = z ∨ a = o <;> simp [ha] at h

/-- **势函数下降 ⇒ 短跑**：`t ≥ m c` 时机器必已停机。 -/
theorem halted_of_measure_le {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) (m : Cfg Q Γ → Nat)
    (hstep : ∀ c, 0 < m c → m (M.step c) < m c)
    (hm0 : ∀ c, m c = 0 → M.halted c) :
    ∀ n, ∀ c, m c = n → ∀ t, n ≤ t → M.halted (M.run t c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc t ht
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hmc : m c = 0 := by omega
      have hh := hm0 c hmc
      rw [TM.run_of_halted M hh t]
      exact hh
    · have hmc : 0 < m c := by omega
      have hlt : m (M.step c) < m c := hstep c hmc
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      show M.halted (M.run t' (M.step c))
      exact ih (m (M.step c)) (by omega) (M.step c) rfl t' (by omega)

/-! ## §6 `reach` 的精确刻画（单点 / 空） -/

/-- **`ofTM` 的 `reach` 要么空、要么单点 `run t`，且单点时之前无停机**。 -/
theorem reach_char {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ) (x : List Bool) :
    ∀ t, (ofTM M).reach t ((ofTM M).init x) = ∅ ∨
      ((ofTM M).reach t ((ofTM M).init x) = {M.run t (M.init x)} ∧
        ∀ i < t, ¬ M.halted (M.run i (M.init x))) := by
  intro t
  induction t with
  | zero =>
    right
    refine ⟨?_, ?_⟩
    · rw [init_ofTM]; simp [NondetTM.reach, TM.run]
    · intro i hi; omega
  | succ t ih =>
    rcases ih with h | ⟨h, hnh⟩
    · left
      rw [NondetTM.reach, h, Finset.biUnion_empty]
    · by_cases hnt : M.halted (M.run t (M.init x))
      · left
        rw [NondetTM.reach, h, Finset.singleton_biUnion, stepN_ofTM_halted M hnt]
      · right
        have hstep : (ofTM M).stepN (M.run t (M.init x)) = {M.step (M.run t (M.init x))} :=
          stepN_ofTM_nothalted M hnt
        have hcomm : M.step (M.run t (M.init x)) = M.run t (M.step (M.init x)) :=
          (run_step_comm M t (M.init x) hnh).symm
        refine ⟨?_, ?_⟩
        · rw [NondetTM.reach, h, Finset.singleton_biUnion, hstep, hcomm]
          rfl
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · exact hnh i hi'
          · exact hnt

/-- `reach t` 里的每个格局都等于 `run t`。 -/
theorem reach_subset_run {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) (x : List Bool) (t : ℕ) :
    ∀ c ∈ (ofTM M).reach t ((ofTM M).init x), c = M.run t (M.init x) := by
  intro c hc
  rcases reach_char M x t with h | ⟨h, -⟩
  · rw [h] at hc; exact absurd hc (Finset.notMem_empty c)
  · rw [h] at hc; simpa using hc

/-! ## §7 初始势函数与总性（界 `x.length + 1`，真线性） -/

theorem m1_init_le (x : List Bool) : m1 (M1.init x) ≤ x.length + 1 := by
  cases x with
  | nil => simp [m1, M1, TM.init, q0, bl, z]
  | cons b bs =>
    cases b <;> simp [m1, M1, TM.init, q0, bl, z, o, inp3] <;> omega

theorem m2_init_le (x : List Bool) : m2 (M2.init x) ≤ x.length + 1 := by
  cases x with
  | nil => simp [m2, M2, TM.init, t0, tA, tR, bl, z, o]
  | cons b bs =>
    cases b <;> simp [m2, M2, TM.init, t0, tF, tT, tA, tR, bl, z, o, inp3] <;> omega

/-- **`M1` 在 `x.length + 1` 步内全分支停机**（机检，不是假设）。 -/
theorem halted_M1 (x : List Bool) :
    M1.halted (M1.run (x.length + 1) (M1.init x)) :=
  halted_of_measure_le M1 m1 m1_step_lt m1_zero_halted (m1 (M1.init x)) (M1.init x) rfl
    (x.length + 1) (by have := m1_init_le x; omega)

/-- **`M2` 在 `x.length + 1` 步内全分支停机**。 -/
theorem halted_M2 (x : List Bool) :
    M2.halted (M2.run (x.length + 1) (M2.init x)) :=
  halted_of_measure_le M2 m2 m2_step_lt m2_zero_halted (m2 (M2.init x)) (M2.init x) rfl
    (x.length + 1) (by have := m2_init_le x; omega)

/-- `E45` 需要的 `htot`（`M1`）：`reach (|x|+1)` 的分支全部无出边。 -/
theorem htot_M1 (x : List Bool) :
    ∀ c ∈ (ofTM M1).reach (x.length + 1) ((ofTM M1).init x), (ofTM M1).stepN c = ∅ := by
  intro c hc
  have hc' : c = M1.run (x.length + 1) (M1.init x) := reach_subset_run M1 x _ c hc
  subst hc'
  exact stepN_ofTM_halted M1 (halted_M1 x)

/-- `E45` 需要的 `htot`（`M2`）。 -/
theorem htot_M2 (x : List Bool) :
    ∀ c ∈ (ofTM M2).reach (x.length + 1) ((ofTM M2).init x), (ofTM M2).stepN c = ∅ := by
  intro c hc
  have hc' : c = M2.run (x.length + 1) (M2.init x) := reach_subset_run M2 x _ c hc
  subst hc'
  exact stepN_ofTM_halted M2 (halted_M2 x)

/-- 字面版本的「`x.length + 2` 步内全分支停机」：`reach (n+2) = ∅`。 -/
theorem reach_empty_M1 (x : List Bool) :
    (ofTM M1).reach (x.length + 2) ((ofTM M1).init x) = ∅ :=
  PvsNP.E42Totality.reach_eq_empty_of_all_halted (ofTM M1) ((ofTM M1).init x)
    (x.length + 1) (htot_M1 x) 0

theorem reach_empty_M2 (x : List Bool) :
    (ofTM M2).reach (x.length + 2) ((ofTM M2).init x) = ∅ :=
  PvsNP.E42Totality.reach_eq_empty_of_all_halted (ofTM M2) ((ofTM M2).init x)
    (x.length + 1) (htot_M2 x) 0

/-! ## §8 `SyncOnReach`：两台机只右移、不写带 ⇒ 同一时刻的带恒相同 -/

/-- `M1` 的每条出边都右移。 -/
theorem ofTM_M1_delta_dir (q : Fin 3) (a : Γ3) (t : Γ3 × Dir × Fin 3)
    (ht : t ∈ (ofTM M1).δ q a) : t.2.1 = Dir.right := by
  fin_cases q <;> fin_cases a <;>
    simp [ofTM, M1, q0, qA, qR, z, o, bl] at ht ⊢ <;> (try subst ht) <;> simp

/-- `M2` 的每条出边都右移。 -/
theorem ofTM_M2_delta_dir (q : Fin 5) (a : Γ3) (t : Γ3 × Dir × Fin 5)
    (ht : t ∈ (ofTM M2).δ q a) : t.2.1 = Dir.right := by
  fin_cases q <;> fin_cases a <;>
    simp [ofTM, M2, t0, tF, tT, tA, tR, z, o, bl] at ht ⊢ <;> (try subst ht) <;> simp

/-- 两台机初始带相同（`PairSync` 的直接推论）。 -/
theorem tapeRel_init (x : List Bool) :
    TapeRel (M1.init x) (M2.init x) := by
  cases x with
  | nil => simp [TM.init, TapeRel, M1, M2, bl]
  | cons b bs => simp [TM.init, TapeRel, M1, M2, bl, inp3]

/-- 未停机时的单步展开（`M` 保持变量，便于 `simp` 匹配）。 -/
theorem step_of_not_halted {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ}
    (h : ¬ M.halted c) :
    M.step c = M.move (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
      (M.δ c.state c.head).2.2 := by
  simp [TM.step, h]

/-- **一步保持带相同**（两台都写回读到的符号并右移）。 -/
theorem tapeRel_step {c1 : Cfg (Fin 3) Γ3} {c2 : Cfg (Fin 5) Γ3}
    (h : TapeRel c1 c2) (h1 : ¬ M1.halted c1) (h2 : ¬ M2.halted c2) :
    TapeRel (M1.step c1) (M2.step c2) := by
  rcases c1 with ⟨s1, l1, a1, r1⟩
  rcases c2 with ⟨s2, l2, a2, r2⟩
  obtain ⟨hl, ha, hr⟩ := h
  subst hl; subst ha; subst hr
  have h1c : ¬ M1.halted ⟨s1, l1, a1, r1⟩ := h1
  have h2c : ¬ M2.halted ⟨s2, l1, a1, r1⟩ := h2
  have h1' : ¬ (s1 = qA ∨ s1 = qR) := by simpa only [TM.halted, M1] using h1c
  have h2' : ¬ (s2 = tA ∨ s2 = tR) := by simpa only [TM.halted, M2] using h2c
  obtain ⟨w1, d1⟩ := M1_write_dir s1 a1 (fun hh => h1' (Or.inl hh))
    (fun hh => h1' (Or.inr hh))
  obtain ⟨w2, d2⟩ := M2_write_dir s2 a1 (fun hh => h2' (Or.inl hh))
    (fun hh => h2' (Or.inr hh))
  rw [step_of_not_halted M1 h1c, step_of_not_halted M2 h2c, w1, d1, w2, d2]
  cases r1 <;> simp [TM.move, TapeRel, M1, M2, bl]

/-- 一条路径上（到 `t` 为止都没停机）两台机的带相同。 -/
theorem tapeRel_run (x : List Bool) :
    ∀ t, (∀ i < t, ¬ M1.halted (M1.run i (M1.init x))) →
      (∀ i < t, ¬ M2.halted (M2.run i (M2.init x))) →
      TapeRel (M1.run t (M1.init x)) (M2.run t (M2.init x)) := by
  intro t
  induction t with
  | zero =>
    intro _ _
    simpa [TM.run] using tapeRel_init x
  | succ t ih =>
    intro h1 h2
    have h1' : ∀ i < t, ¬ M1.halted (M1.run i (M1.init x)) := fun i hi => h1 i (by omega)
    have h2' : ∀ i < t, ¬ M2.halted (M2.run i (M2.init x)) := fun i hi => h2 i (by omega)
    have e1 : M1.run (t + 1) (M1.init x) = M1.step (M1.run t (M1.init x)) := by
      have := run_step_comm M1 t (M1.init x) h1'
      simpa [TM.run] using this
    have e2 : M2.run (t + 1) (M2.init x) = M2.step (M2.run t (M2.init x)) := by
      have := run_step_comm M2 t (M2.init x) h2'
      simpa [TM.run] using this
    rw [e1, e2]
    exact tapeRel_step (ih h1' h2') (h1 t (by omega)) (h2 t (by omega))

/-- **`SyncOnReach`**：两台机只右移、不写带 ⇒ 同一时刻的带相同、方向一致。 -/
theorem syncOnReach_M1_M2 : SyncOnReach (ofTM M1) (ofTM M2) := by
  intro t x c1 c2 hc1 hc2
  have hc1' : c1 = M1.run t (M1.init x) := reach_subset_run M1 x t c1 hc1
  have hc2' : c2 = M2.run t (M2.init x) := reach_subset_run M2 x t c2 hc2
  subst hc1'; subst hc2'
  have hnh1 : ∀ i < t, ¬ M1.halted (M1.run i (M1.init x)) := by
    rcases reach_char M1 x t with h | ⟨-, hnh⟩
    · rw [h] at hc1
      exact absurd hc1 (Finset.notMem_empty _)
    · exact hnh
  have hnh2 : ∀ i < t, ¬ M2.halted (M2.run i (M2.init x)) := by
    rcases reach_char M2 x t with h | ⟨-, hnh⟩
    · rw [h] at hc2
      exact absurd hc2 (Finset.notMem_empty _)
    · exact hnh
  refine ⟨tapeRel_run x t hnh1 hnh2, ?_⟩
  intro a t1 t2 ht1 ht2
  rw [ofTM_M1_delta_dir _ _ _ ht1, ofTM_M2_delta_dir _ _ _ ht2]

/-! ## §9 语言刻画（逐符号剥带，真 `Θ(n)` 的扫描） -/

/-- 带符号的三分：任何符号都是「假 / 真 / 空白」之一。 -/
theorem eq_z_or_o_or_bl (a : Γ3) : a = z ∨ a = o ∨ a = bl := by
  fin_cases a <;> simp [z, o, bl]

/-- 带尾良形：读到空白当且仅当右边已经空了（其余位置不允许出现空白）。 -/
def WF (a : Γ3) (r : List Γ3) : Prop :=
  (a ≠ bl ∧ bl ∉ r) ∨ (a = bl ∧ r = [])

theorem WF_tail {a : Γ3} {b : Γ3} {r : List Γ3} (h : WF a (b :: r)) (ha : a ≠ bl) :
    WF b r := by
  rcases h with ⟨-, hnot⟩ | ⟨hbl, hnil⟩
  · exact Or.inl ⟨fun hb => hnot (by simp [hb]), fun hb => hnot (by simp [hb])⟩
  · exact absurd hbl ha

/-- 初始带是良形的。 -/
theorem WF_init (x : List Bool) : WF (M1.init x).head (M1.init x).right := by
  cases x with
  | nil => exact Or.inr ⟨rfl, rfl⟩
  | cons b bs =>
    refine Or.inl ⟨?_, ?_⟩
    · cases b <;> simp [M1, TM.init, bl, z, o, inp3]
    · intro hmem
      obtain ⟨c, -, hc⟩ := List.mem_map.mp hmem
      cases c <;> simp [M1, inp3, z, o, bl] at hc

/-- **一般的「一步分解」**（未停机、当前态不是接受态时，`k` 步接受 ↔ 走一步后接受）。 -/
theorem exists_accept_step_bdd {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ}
    {acc : Q} (h : ¬ M.halted c) (hne : c.state ≠ acc) (N : ℕ) :
    (∃ k ≤ N + 1, (M.run k c).state = acc) ↔
      (∃ j ≤ N, (M.run j (M.step c)).state = acc) := by
  constructor
  · rintro ⟨k, hk, hacc⟩
    cases k with
    | zero => exact absurd hacc hne
    | succ j => exact ⟨j, by omega, by simpa [TM.run] using hacc⟩
  · rintro ⟨j, hj, hacc⟩
    exact ⟨j + 1, by omega, by simpa [TM.run] using hacc⟩

/-! ### §9.1 `M1` -/

/-- 从带尾空白出发永不接受。 -/
theorem M1_run_blank_ne (l : List Γ3) :
    ∀ k, (M1.run k ⟨q0, l, bl, []⟩).state ≠ qA := by
  intro k
  cases k with
  | zero => simp [TM.run, q0, qA]
  | succ j =>
    have hs : M1.step ⟨q0, l, bl, []⟩ = ⟨qR, bl :: l, bl, []⟩ := by
      rw [step_of_not_halted M1 (by simp [TM.halted, M1, q0, qA, qR])]
      simp [M1, TM.move, q0, qA, qR, z, o, bl]
    show (M1.run j (M1.step ⟨q0, l, bl, []⟩)).state ≠ qA
    rw [hs, TM.run_of_halted M1 (Or.inr rfl) j]
    simp [qR, qA]

/-- 拒绝态出发永不接受。 -/
theorem M1_run_reject_ne (l : List Γ3) :
    ∀ k, (M1.run k ⟨qR, l, bl, []⟩).state ≠ qA := by
  intro k
  rw [TM.run_of_halted M1 (Or.inr rfl) k]
  simp [qR, qA]

/-- **`M1` 的逐带接受刻画**（带界 `|a :: r| + 1`）。 -/
theorem M1_accepts_from : ∀ (r : List Γ3) (a : Γ3) (l : List Γ3), WF a r →
    ((∃ k ≤ (a :: r).length + 1, (M1.run k ⟨q0, l, a, r⟩).state = qA) ↔
      (a = o ∨ o ∈ r)) := by
  intro r
  induction r with
  | nil =>
    intro a l hwf
    rcases eq_z_or_o_or_bl a with rfl | rfl | rfl
    · -- a = z
      refine ⟨?_, ?_⟩
      · rintro ⟨k, -, hk⟩
        cases k with
        | zero => exact absurd hk (by simp [TM.run, q0, qA])
        | succ j =>
          have hs : M1.step ⟨q0, l, z, []⟩ = ⟨q0, z :: l, bl, []⟩ := by
            rw [step_of_not_halted M1 (by simp [TM.halted, M1, q0, qA, qR])]
            simp [M1, TM.move, q0, qA, qR, z, o, bl]
          exact False.elim (M1_run_blank_ne (z :: l) j (by simpa [TM.run, hs] using hk))
      · intro h; exact absurd h (by simp [z, o])
    · -- a = o：一步接受
      refine ⟨?_, ?_⟩
      · intro _; exact Or.inl rfl
      · intro _
        exact ⟨1, by simp [o],
          by simp [M1, TM.run, TM.step, TM.halted, TM.move, q0, qA, qR, z, o, bl]⟩
    · -- a = bl：一步进拒绝态
      refine ⟨?_, ?_⟩
      · rintro ⟨k, -, hk⟩
        cases k with
        | zero => exact absurd hk (by simp [TM.run, q0, qA])
        | succ j =>
          have hs : M1.step ⟨q0, l, bl, []⟩ = ⟨qR, bl :: l, bl, []⟩ := by
            rw [step_of_not_halted M1 (by simp [TM.halted, M1, q0, qA, qR])]
            simp [M1, TM.move, q0, qA, qR, z, o, bl]
          exact False.elim (M1_run_reject_ne (bl :: l) j (by simpa [TM.run, hs] using hk))
      · intro h; exact absurd h (by simp [bl, o])
  | cons b r' ih =>
    intro a l hwf
    rcases eq_z_or_o_or_bl a with rfl | rfl | rfl
    · -- a = z：读一个假后继续
      have hwf' : WF b r' := WF_tail hwf (by simp [z, bl])
      have hstep : M1.step ⟨q0, l, z, b :: r'⟩ = ⟨q0, z :: l, b, r'⟩ := by
        rw [step_of_not_halted M1 (by simp [TM.halted, M1, q0, qA, qR])]
        simp [M1, TM.move, q0, qA, qR, z, o, bl]
      have hb : ¬ M1.halted ⟨q0, l, z, b :: r'⟩ := by simp [TM.halted, M1, q0, qA, qR]
      have hne : (⟨q0, l, z, b :: r'⟩ : Cfg (Fin 3) Γ3).state ≠ qA := by simp [q0, qA]
      have hN : (z :: (b :: r')).length + 1 = ((b :: r').length + 1) + 1 := by simp
      rw [hN, exists_accept_step_bdd M1 hb hne, hstep]
      exact (ih b (z :: l) hwf').trans (by simp [z, o, eq_comm])
    · -- a = o：一步接受
      refine ⟨?_, ?_⟩
      · intro _; exact Or.inl rfl
      · intro _
        exact ⟨1, by simp [o],
          by simp [M1, TM.run, TM.step, TM.halted, TM.move, q0, qA, qR, z, o, bl]⟩
    · -- a = bl 与良形矛盾
      exact absurd hwf (by simp [WF, bl, List.mem_cons])

/-! ### §9.2 `M2` -/

/-- `M2` 的一步状态转移（在带符号层）。 -/
def nxt2 (q : Fin 5) (a : Γ3) : Fin 5 :=
  if a = z then tF else if a = o then tT else if q = tT then tA else tR

/-- 读完整条带之后的状态。 -/
def feed (q : Fin 5) : List Γ3 → Fin 5
  | [] => q
  | a :: r => feed (nxt2 q a) r

theorem eq_t_cases (q : Fin 5) :
    q = t0 ∨ q = tF ∨ q = tT ∨ q = tA ∨ q = tR := by
  fin_cases q <;> simp [t0, tF, tT, tA, tR]

/-- 非空输入时，`feed` 的起点无关（最后一个符号说了算）。 -/
theorem feed_nonempty : ∀ (x : List Bool), x ≠ [] → ∀ q : Fin 5,
    feed q (x.map inp3) = feed t0 (x.map inp3) := by
  intro x
  induction x with
  | nil => intro hx; exact absurd rfl hx
  | cons b bs ih =>
    intro _ q
    cases bs with
    | nil => cases b <;> simp [feed, nxt2, inp3, z, o, bl]
    | cons b' bs' =>
      show feed (nxt2 q (inp3 b)) (List.map inp3 (b' :: bs')) =
        feed (nxt2 t0 (inp3 b)) (List.map inp3 (b' :: bs'))
      rw [ih (by simp) (nxt2 q (inp3 b)), ih (by simp) (nxt2 t0 (inp3 b))]

/-- 非空输入上的接受刻画。 -/
theorem M2_accepts_nonempty (x : List Bool) (hx : x ≠ []) :
    (nxt2 (feed t0 (x.map inp3)) bl = tA) ↔ (x.getLast? = some true) := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b bs =>
    cases bs with
    | nil =>
      cases b <;> simp [feed, nxt2, inp3, z, o, bl] <;> decide
    | cons b' bs' =>
      show nxt2 (feed (nxt2 t0 (inp3 b)) (List.map inp3 (b' :: bs'))) bl = tA ↔
        (b :: b' :: bs').getLast? = some true
      rw [feed_nonempty (b' :: bs') (by simp) (nxt2 t0 (inp3 b))]
      have ih := M2_accepts_nonempty (b' :: bs') (by simp)
      rw [ih]
      simp

/-- 非空白带头上的逐带接受刻画（带界 `|a :: r| + 1`）。 -/
theorem M2_accepts_nonblank : ∀ (r : List Γ3) (a : Γ3) (l : List Γ3) (q : Fin 5),
    a ≠ bl → bl ∉ r → (q = t0 ∨ q = tF ∨ q = tT) →
    ((∃ k ≤ (a :: r).length + 1, (M2.run k ⟨q, l, a, r⟩).state = tA) ↔
      nxt2 (feed q (a :: r)) bl = tA) := by
  intro r
  induction r with
  | nil =>
    intro a l q ha hnot hq
    rcases eq_z_or_o_or_bl a with rfl | rfl | rfl
    · -- a = z：两步内都是 t0/tF/tR
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk, hacc⟩
        have hk2 : k ≤ 2 := by simpa using hk
        rcases hq with hq0 | hq0 | hq0 <;> subst hq0 <;>
          (interval_cases k <;>
            simp [TM.run, M2, TM.step, TM.halted, TM.move, feed, nxt2,
              t0, tF, tT, tA, tR, z, o, bl] at hacc ⊢)
      · intro h
        simp [feed, nxt2, t0, tF, tT, tA, tR, z, o, bl] at h
    · -- a = o：第二步接受
      refine ⟨?_, ?_⟩
      · intro _
        simp [feed, nxt2, t0, tF, tT, tA, tR, z, o, bl]
      · intro _
        refine ⟨2, ?_, ?_⟩
        · simp [o]
        · rcases hq with hq0 | hq0 | hq0 <;> subst hq0 <;>
            simp [TM.run, M2, TM.step, TM.halted, TM.move, feed, nxt2,
              t0, tF, tT, tA, tR, z, o, bl]
    · exact absurd rfl ha
  | cons b r' ih =>
    intro a l q ha hnot hq
    have hb : b ≠ bl := fun h => hnot (by simp [h])
    have hnot' : bl ∉ r' := fun h => hnot (by simp [h])
    rcases hq with hq0 | hq0 | hq0 <;> subst hq0
    · -- q = t0
      rcases eq_z_or_o_or_bl a with rfl | rfl | rfl
      · have hstep : M2.step ⟨t0, l, z, b :: r'⟩ = ⟨tF, z :: l, b, r'⟩ := by
          rw [step_of_not_halted M2 (by simp [TM.halted, M2, t0, tF, tT, tA, tR])]
          simp [M2, TM.move, t0, tF, tT, tA, tR, z, o, bl]
        have hnh : ¬ M2.halted ⟨t0, l, z, b :: r'⟩ := by
          simp [TM.halted, M2, t0, tF, tT, tA, tR]
        have hne : (⟨t0, l, z, b :: r'⟩ : Cfg (Fin 5) Γ3).state ≠ tA := by simp [t0, tA]
        have hN : (z :: (b :: r')).length + 1 = ((b :: r').length + 1) + 1 := by simp
        rw [hN, exists_accept_step_bdd M2 hnh hne, hstep]
        rw [ih b (z :: l) tF hb hnot' (Or.inr (Or.inl rfl))]
        rfl
      · have hstep : M2.step ⟨t0, l, o, b :: r'⟩ = ⟨tT, o :: l, b, r'⟩ := by
          rw [step_of_not_halted M2 (by simp [TM.halted, M2, t0, tF, tT, tA, tR])]
          simp [M2, TM.move, t0, tF, tT, tA, tR, z, o, bl]
        have hnh : ¬ M2.halted ⟨t0, l, o, b :: r'⟩ := by
          simp [TM.halted, M2, t0, tF, tT, tA, tR]
        have hne : (⟨t0, l, o, b :: r'⟩ : Cfg (Fin 5) Γ3).state ≠ tA := by simp [t0, tA]
        have hN : (o :: (b :: r')).length + 1 = ((b :: r').length + 1) + 1 := by simp
        rw [hN, exists_accept_step_bdd M2 hnh hne, hstep]
        rw [ih b (o :: l) tT hb hnot' (Or.inr (Or.inr rfl))]
        rfl
      · exact absurd rfl ha
    · -- q = tF
      rcases eq_z_or_o_or_bl a with rfl | rfl | rfl
      · have hstep : M2.step ⟨tF, l, z, b :: r'⟩ = ⟨tF, z :: l, b, r'⟩ := by
          rw [step_of_not_halted M2 (by simp [TM.halted, M2, t0, tF, tT, tA, tR])]
          simp [M2, TM.move, t0, tF, tT, tA, tR, z, o, bl]
        have hnh : ¬ M2.halted ⟨tF, l, z, b :: r'⟩ := by
          simp [TM.halted, M2, t0, tF, tT, tA, tR]
        have hne : (⟨tF, l, z, b :: r'⟩ : Cfg (Fin 5) Γ3).state ≠ tA := by simp [tF, tA]
        have hN : (z :: (b :: r')).length + 1 = ((b :: r').length + 1) + 1 := by simp
        rw [hN, exists_accept_step_bdd M2 hnh hne, hstep]
        rw [ih b (z :: l) tF hb hnot' (Or.inr (Or.inl rfl))]
        rfl
      · have hstep : M2.step ⟨tF, l, o, b :: r'⟩ = ⟨tT, o :: l, b, r'⟩ := by
          rw [step_of_not_halted M2 (by simp [TM.halted, M2, t0, tF, tT, tA, tR])]
          simp [M2, TM.move, t0, tF, tT, tA, tR, z, o, bl]
        have hnh : ¬ M2.halted ⟨tF, l, o, b :: r'⟩ := by
          simp [TM.halted, M2, t0, tF, tT, tA, tR]
        have hne : (⟨tF, l, o, b :: r'⟩ : Cfg (Fin 5) Γ3).state ≠ tA := by simp [tF, tA]
        have hN : (o :: (b :: r')).length + 1 = ((b :: r').length + 1) + 1 := by simp
        rw [hN, exists_accept_step_bdd M2 hnh hne, hstep]
        rw [ih b (o :: l) tT hb hnot' (Or.inr (Or.inr rfl))]
        rfl
      · exact absurd rfl ha
    · -- q = tT
      rcases eq_z_or_o_or_bl a with rfl | rfl | rfl
      · have hstep : M2.step ⟨tT, l, z, b :: r'⟩ = ⟨tF, z :: l, b, r'⟩ := by
          rw [step_of_not_halted M2 (by simp [TM.halted, M2, t0, tF, tT, tA, tR])]
          simp [M2, TM.move, t0, tF, tT, tA, tR, z, o, bl]
        have hnh : ¬ M2.halted ⟨tT, l, z, b :: r'⟩ := by
          simp [TM.halted, M2, t0, tF, tT, tA, tR]
        have hne : (⟨tT, l, z, b :: r'⟩ : Cfg (Fin 5) Γ3).state ≠ tA := by simp [tT, tA]
        have hN : (z :: (b :: r')).length + 1 = ((b :: r').length + 1) + 1 := by simp
        rw [hN, exists_accept_step_bdd M2 hnh hne, hstep]
        rw [ih b (z :: l) tF hb hnot' (Or.inr (Or.inl rfl))]
        rfl
      · have hstep : M2.step ⟨tT, l, o, b :: r'⟩ = ⟨tT, o :: l, b, r'⟩ := by
          rw [step_of_not_halted M2 (by simp [TM.halted, M2, t0, tF, tT, tA, tR])]
          simp [M2, TM.move, t0, tF, tT, tA, tR, z, o, bl]
        have hnh : ¬ M2.halted ⟨tT, l, o, b :: r'⟩ := by
          simp [TM.halted, M2, t0, tF, tT, tA, tR]
        have hne : (⟨tT, l, o, b :: r'⟩ : Cfg (Fin 5) Γ3).state ≠ tA := by simp [tT, tA]
        have hN : (o :: (b :: r')).length + 1 = ((b :: r').length + 1) + 1 := by simp
        rw [hN, exists_accept_step_bdd M2 hnh hne, hstep]
        rw [ih b (o :: l) tT hb hnot' (Or.inr (Or.inr rfl))]
        rfl
      · exact absurd rfl ha

/-! ## §10 接受性 ⇄ `run` 的状态（最小接受时刻） -/

/-- `AcceptsWithin` 与「某个 `≤ T` 步的 `run` 停在接受态」等价。 -/
theorem acceptsWithin_iff_run {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) (hne : M.accept ≠ M.reject) (x : List Bool) (T : ℕ) :
    (ofTM M).AcceptsWithin x T ↔ ∃ k ≤ T, (M.run k (M.init x)).state = M.accept := by
  constructor
  · rintro ⟨k, hk, c, hc, hst⟩
    have hc' : c = M.run k (M.init x) := reach_subset_run M x k c hc
    subst hc'
    exact ⟨k, hk, hst⟩
  · rintro ⟨k, hk, hacc⟩
    have hex : ∃ j, j ≤ k ∧ (M.run j (M.init x)).state = M.accept := ⟨k, le_rfl, hacc⟩
    obtain ⟨hj0le, hj0acc⟩ := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, (M.run j (M.init x)).state ≠ M.accept := by
      intro j hj hja
      exact Nat.find_min hex hj ⟨le_trans (le_of_lt hj) hj0le, hja⟩
    have hnh : ∀ i < Nat.find hex, ¬ M.halted (M.run i (M.init x)) := by
      intro i hi hhalt
      rcases hhalt with hA | hR
      · exact hmin i hi hA
      · have hstable := TM.run_stable M (x := x) (t := i) (t' := Nat.find hex)
          (Or.inr hR) (le_of_lt hi)
        rw [hstable] at hj0acc
        exact hne (hR.symm.trans hj0acc).symm
    have hreach : (ofTM M).reach (Nat.find hex) ((ofTM M).init x)
        = {M.run (Nat.find hex) (M.init x)} := by
      rw [init_ofTM]
      exact reach_ofTM_singleton M (Nat.find hex) (M.init x) hnh
    exact ⟨Nat.find hex, le_trans hj0le hk, M.run (Nat.find hex) (M.init x),
      by rw [hreach]; exact Finset.mem_singleton_self _, hj0acc⟩

/-! ## §11 两个语言与逐输入等价 -/

/-- `L1`：至少一个 `true`。 -/
def L1 : Lang := fun x => true ∈ x

/-- `L2`：最后一个符号是 `true`。 -/
def L2 : Lang := fun x => x.getLast? = some true

theorem mem_o_iff (x : List Bool) : o ∈ x.map inp3 ↔ true ∈ x := by
  constructor
  · intro h
    obtain ⟨b, hb, hbo⟩ := List.mem_map.mp h
    have hbt : b = true := (inp3_eq_one_iff b).mp hbo
    subst hbt
    exact hb
  · intro h
    exact List.mem_map.mpr ⟨true, h, by simp [inp3, o]⟩

theorem M1_accepts_iff (x : List Bool) :
    L1 x ↔ (ofTM M1).AcceptsWithin x (x.length + 1) := by
  constructor
  · intro hx
    cases x with
    | nil => simp [L1] at hx
    | cons b bs =>
      have hR : (M1.init (b :: bs)).head = o ∨ o ∈ (M1.init (b :: bs)).right := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl (by simp [M1, TM.init, inp3, o])
        · exact Or.inr (by
            simp only [M1, TM.init]
            rw [mem_o_iff]
            exact hx')
      obtain ⟨k, hk, hacc⟩ :=
        (M1_accepts_from _ _ _ (WF_init (b :: bs))).mpr hR
      refine (acceptsWithin_iff_run M1 (by decide) (b :: bs) ((b :: bs).length + 1)).mpr
        ⟨k, ?_, hacc⟩
      simpa [M1, TM.init] using hk
  · intro hacc
    obtain ⟨k, hk, hkA⟩ := (acceptsWithin_iff_run M1 (by decide) x (x.length + 1)).mp hacc
    cases x with
    | nil =>
      -- 空输入：一步进拒绝态
      have hk1 : k ≤ 1 := by simpa using hk
      interval_cases k <;>
        simp [TM.run, TM.init, M1, TM.step, TM.halted, TM.move, q0, qA, qR, z, o, bl] at hkA
    | cons b bs =>
      have hb : (M1.init (b :: bs)).head = o ∨ o ∈ (M1.init (b :: bs)).right :=
        (M1_accepts_from _ _ _ (WF_init (b :: bs))).mp (by
          refine ⟨k, ?_, hkA⟩
          simpa [M1, TM.init] using hk)
      rcases hb with hb | hb
      · have hbo : inp3 b = o := by simpa [M1, TM.init] using hb
        exact List.mem_cons.mpr (Or.inl ((inp3_eq_one_iff b).mp hbo).symm)
      · refine List.mem_cons.mpr (Or.inr ?_)
        exact (mem_o_iff bs).mp (by simpa [M1, TM.init] using hb)

theorem M2_accepts_iff (x : List Bool) :
    L2 x ↔ (ofTM M2).AcceptsWithin x (x.length + 1) := by
  constructor
  · intro hx
    cases x with
    | nil => simp [L2] at hx
    | cons b bs =>
      have ha : inp3 b ≠ bl := by cases b <;> simp [inp3, z, o, bl]
      have hnot : bl ∉ bs.map inp3 := by
        intro hmem
        obtain ⟨c, -, hc⟩ := List.mem_map.mp hmem
        cases c <;> simp [inp3, z, o, bl] at hc
      have hq : t0 = t0 ∨ t0 = tF ∨ t0 = tT := Or.inl rfl
      have htape : nxt2 (feed t0 ((b :: bs).map inp3)) bl = tA :=
        (M2_accepts_nonempty (b :: bs) (by simp)).mpr hx
      obtain ⟨k, hk, hacc⟩ :=
        (M2_accepts_nonblank (bs.map inp3) (inp3 b) [] t0 ha hnot hq).mpr htape
      refine (acceptsWithin_iff_run M2 (by decide) (b :: bs) ((b :: bs).length + 1)).mpr
        ⟨k, ?_, hacc⟩
      simpa [M2, TM.init] using hk
  · intro hacc
    obtain ⟨k, hk, hkA⟩ := (acceptsWithin_iff_run M2 (by decide) x (x.length + 1)).mp hacc
    cases x with
    | nil =>
      have hk1 : k ≤ 1 := by simpa using hk
      interval_cases k <;>
        simp [TM.run, TM.init, M2, TM.step, TM.halted, TM.move, t0, tF, tT, tA, tR, z, o, bl]
          at hkA
    | cons b bs =>
      have ha : inp3 b ≠ bl := by cases b <;> simp [inp3, z, o, bl]
      have hnot : bl ∉ bs.map inp3 := by
        intro hmem
        obtain ⟨c, -, hc⟩ := List.mem_map.mp hmem
        cases c <;> simp [inp3, z, o, bl] at hc
      have hq : t0 = t0 ∨ t0 = tF ∨ t0 = tT := Or.inl rfl
      have htape : nxt2 (feed t0 ((b :: bs).map inp3)) bl = tA :=
        (M2_accepts_nonblank (bs.map inp3) (inp3 b) [] t0 ha hnot hq).mp (by
          refine ⟨k, ?_, hkA⟩
          simpa [M2, TM.init] using hk)
      exact (M2_accepts_nonempty (b :: bs) (by simp)).mp htape

/-! ## §12 真跑 `inter_mem_PolyNTIME_latch`（界 `2 * (n+1)`） -/

/-- **交集落进 E25 的 `PolyNTIME`**：`c₁ = k₁ = c₂ = k₂ = 1`，结论界 `2*(n+1)`。 -/
theorem polyNTIME_inter :
    PvsNP.PolyNTIMEClosure.PolyNTIME (fun x => L1 x ∧ L2 x) :=
  PvsNP.E45Latch.inter_mem_PolyNTIME_latch headSync_M1 headSync_M2 pairSync_M1_M2
    syncOnReach_M1_M2 halt_M1 halt_M2 1 1 1 1
    (fun x => by simpa using M1_accepts_iff x)
    (fun x => by simpa using M2_accepts_iff x)
    (fun x => by simpa using htot_M1 x)
    (fun x => by simpa using htot_M2 x)

/-! ## §13 交集非空 / 两侧严格子集（具体输入） -/

theorem inter_nonempty : ∃ x, L1 x ∧ L2 x :=
  ⟨[true, true], by simp [L1], by simp [L2]⟩

theorem inter_strict_L1 : ∃ x, L1 x ∧ ¬ L2 x :=
  ⟨[true, false], by simp [L1], by simp [L2]⟩

/-- 但 `L2 ⊆ L1` 是数学事实（最后一个符号是 `true` ⇒ 至少一个 `true`）：
所以这一对语言里交集**等于** `L2`，不可能在 `L2` 那一侧严格更小。
本卡如实机检这一点，而不是伪造一个「严格」。 -/
theorem L2_subset_L1 : ∀ x, L2 x → L1 x := by
  intro x h
  exact List.mem_of_getLast? h

theorem inter_eq_L2 : ∀ x, (L1 x ∧ L2 x) ↔ L2 x := by
  intro x
  exact ⟨fun h => h.2, fun h => ⟨L2_subset_L1 x h, h⟩⟩

/-- 六条前提 + 语言 + 总性 + 见证一次打包。 -/
theorem premises_full :
    HeadSync (ofTM M1) ∧ HeadSync (ofTM M2) ∧ PairSync (ofTM M1) (ofTM M2) ∧
      SyncOnReach (ofTM M1) (ofTM M2) ∧
      (∀ a, (ofTM M1).δ (ofTM M1).accept a = ∅) ∧
      (∀ a, (ofTM M2).δ (ofTM M2).accept a = ∅) ∧
      (∀ x, L1 x ↔ (ofTM M1).AcceptsWithin x (x.length + 1)) ∧
      (∀ x, L2 x ↔ (ofTM M2).AcceptsWithin x (x.length + 1)) ∧
      (∀ x, ∀ c ∈ (ofTM M1).reach (x.length + 1) ((ofTM M1).init x),
        (ofTM M1).stepN c = ∅) ∧
      (∀ x, ∀ c ∈ (ofTM M2).reach (x.length + 1) ((ofTM M2).init x),
        (ofTM M2).stepN c = ∅) ∧
      (∃ x, L1 x ∧ L2 x) ∧ (∃ x, L1 x ∧ ¬ L2 x) ∧ (∀ x, L2 x → L1 x) :=
  ⟨headSync_M1, headSync_M2, pairSync_M1_M2, syncOnReach_M1_M2, halt_M1, halt_M2,
    M1_accepts_iff, M2_accepts_iff, htot_M1, htot_M2,
    inter_nonempty, inter_strict_L1, L2_subset_L1⟩

end PvsNP.E48

/-! ## §14 数值实测（`Θ(n)` 步，不是常数） -/

-- `M1` 在全 `false` 输入上跑满 `n` 步仍在扫描态 `q0`（第 `n+1` 步才进拒绝态）。
#eval ((PvsNP.E48.M1.run 5 (PvsNP.E48.M1.init (List.replicate 5 false))).state == 0,
       (PvsNP.E48.M1.run 6 (PvsNP.E48.M1.init (List.replicate 5 false))).state == 2)
-- `M2` 在最后一个符号为 `true` 的输入上恰好第 `n+1` 步接受。
#eval ((PvsNP.E48.M2.run 6 (PvsNP.E48.M2.init [false, false, false, false, true])).state == 3,
       (PvsNP.E48.M2.run 5 (PvsNP.E48.M2.init [false, false, false, false, true])).state == 3)
-- 两台机的可达集在 `n+1` 步后清空（`reach (n+2) = ∅`，界不是常数）。
#eval ((PvsNP.NTTier.ofTM PvsNP.E48.M1).reach 7 ((PvsNP.NTTier.ofTM PvsNP.E48.M1).init (List.replicate 5 false))).card = 0
#eval ((PvsNP.NTTier.ofTM PvsNP.E48.M2).reach 7 ((PvsNP.NTTier.ofTM PvsNP.E48.M2).init (List.replicate 5 false))).card = 0

/-! ## §15 axiom 检查 -/

#print axioms PvsNP.E48.headSync_M1
#print axioms PvsNP.E48.headSync_M2
#print axioms PvsNP.E48.pairSync_M1_M2
#print axioms PvsNP.E48.syncOnReach_M1_M2
#print axioms PvsNP.E48.halt_M1
#print axioms PvsNP.E48.halt_M2
#print axioms PvsNP.E48.halted_M1
#print axioms PvsNP.E48.halted_M2
#print axioms PvsNP.E48.htot_M1
#print axioms PvsNP.E48.htot_M2
#print axioms PvsNP.E48.reach_empty_M1
#print axioms PvsNP.E48.reach_empty_M2
#print axioms PvsNP.E48.M1_accepts_iff
#print axioms PvsNP.E48.M2_accepts_iff
#print axioms PvsNP.E48.polyNTIME_inter
#print axioms PvsNP.E48.inter_nonempty
#print axioms PvsNP.E48.inter_strict_L1
#print axioms PvsNP.E48.L2_subset_L1
#print axioms PvsNP.E48.inter_eq_L2
#print axioms PvsNP.E48.premises_full
