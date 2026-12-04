/-
# E46 — 可满足性见证卡：E45 前提的具体机器见证

E45 自己承认「没有机检具体实例来 witness 前提可满足（仅纸面论证）」。
本文件造**两台具体的机器** `W1 / W2 : NondetTM (Fin 3) Bool`，逐条机检 E45
的六条前提，并把它们喂给 `inter_mem_PolyNTIME_latch` 真跑一遍。

* `W1`：在 `s0` 上读到头符号为 `true` → 一步进 `sA`（接受）；否则无出边。
  语言 = `{x | x.head = some true}`。
* `W2`：`s0 → s1` 无条件右移；在 `s1` 上读到 `true` → 一步进 `sA`；否则无出边。
  语言 = `{x | (x.drop 1).head = some true}`。

两台机的接受速度**不同**（`W1` 一步、`W2` 两步）——这正是 E45 的锁存乘积机
要处理的「不同步接受」。交集 `{x | x₀ = true ∧ x₁ = true}` 非空
（`[true,true]` 机检接受）且严格小于两者。

零 `sorry` / `admit` / 新增 `axiom`；`#print axioms` 见文末。
-/

import PvsNP.E45LatchProduct
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP.E46Witness

open PvsNP
open PvsNP.PolyNTIMEAndGeneral
open PvsNP.E45Latch
open PvsNP.NondetTMReal (Lang)

/-! ## §1 两台具体机器 -/

def s0 : Fin 3 := ⟨0, by omega⟩
def s1 : Fin 3 := ⟨1, by omega⟩
def sA : Fin 3 := ⟨2, by omega⟩

/-- `W1`：一步判定头符号是否为 `true`。 -/
def W1 : NondetTM (Fin 3) Bool where
  start := s0
  accept := sA
  reject := sA
  blank := false
  inp := id
  δ := fun q a =>
    match (q : Nat) with
    | 0 => if a then {(a, Dir.right, sA)} else ∅
    | _ => ∅

/-- `W2`：两步判定第二个符号是否为 `true`。 -/
def W2 : NondetTM (Fin 3) Bool where
  start := s0
  accept := sA
  reject := sA
  blank := false
  inp := id
  δ := fun q a =>
    match (q : Nat) with
    | 0 => {(a, Dir.right, s1)}
    | 1 => if a then {(a, Dir.right, sA)} else ∅
    | _ => ∅

/-! ## §2 转移表的逐点刻画（`rfl` 级） -/

/-- `W1` 在 `s0` 上的转移：要么没有，要么唯一，方向 right、目标 `sA`；
有转移时读到的符号必须是 `true`。 -/
theorem delta_W1_s0_any (a : Bool) (t : Bool × Dir × Fin 3) (h : t ∈ W1.δ s0 a) :
    a = true ∧ t = (a, Dir.right, sA) := by
  cases a
  · have h' : t ∈ (∅ : Finset (Bool × Dir × Fin 3)) := h
    simp at h'
  · have h' : t ∈ ({(true, Dir.right, sA)} : Finset (Bool × Dir × Fin 3)) := h
    simp only [Finset.mem_singleton] at h'
    exact ⟨rfl, h'⟩

theorem delta_W1_sA (a : Bool) : W1.δ sA a = ∅ := rfl

/-- `W2` 在 `s0` 上：无条件一条，右移，进 `s1`。 -/
theorem delta_W2_s0_any (a : Bool) (t : Bool × Dir × Fin 3) (h : t ∈ W2.δ s0 a) :
    t = (a, Dir.right, s1) := by
  have h' : t ∈ ({(a, Dir.right, s1)} : Finset (Bool × Dir × Fin 3)) := h
  simpa using h'

/-- `W2` 在 `s1` 上：读到 `true` 才有一条，右移进 `sA`。 -/
theorem delta_W2_s1_any (a : Bool) (t : Bool × Dir × Fin 3) (h : t ∈ W2.δ s1 a) :
    a = true ∧ t = (a, Dir.right, sA) := by
  cases a
  · have h' : t ∈ (∅ : Finset (Bool × Dir × Fin 3)) := h
    simp at h'
  · have h' : t ∈ ({(true, Dir.right, sA)} : Finset (Bool × Dir × Fin 3)) := h
    simp only [Finset.mem_singleton] at h'
    exact ⟨rfl, h'⟩

theorem delta_W2_sA (a : Bool) : W2.δ sA a = ∅ := rfl

@[simp] theorem fire_state {Q Γ : Type} [DecidableEq Q] (M : NondetTM Q Γ)
    (c : Cfg Q Γ) (t : Γ × Dir × Q) : (M.fire c t).state = t.2.2 := by
  obtain ⟨a, d, q⟩ := t
  obtain ⟨s, l, hd, r⟩ := c
  cases d <;> cases l <;> cases r <;> rfl

@[simp] theorem init_state_W1 (x : List Bool) : (W1.init x).state = s0 := by
  cases x <;> rfl

@[simp] theorem init_state_W2 (x : List Bool) : (W2.init x).state = s0 := by
  cases x <;> rfl

/-! ## §3 六条前提（逐条机检） -/

theorem headSync_W1 : HeadSync W1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro q a t ht; fin_cases q <;> cases a <;> simp [W1] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a t ht; fin_cases q <;> cases a <;> simp [W1] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a; fin_cases q <;> cases a <;> simp [W1]

theorem headSync_W2 : HeadSync W2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro q a t ht; fin_cases q <;> cases a <;> simp [W2] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a t ht; fin_cases q <;> cases a <;> simp [W2] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a; fin_cases q <;> cases a <;> simp [W2]

theorem pairSync_W1_W2 : PairSync W1 W2 := ⟨rfl, rfl⟩

theorem halt_W1 : ∀ a, W1.δ W1.accept a = ∅ := fun a => delta_W1_sA a

theorem halt_W2 : ∀ a, W2.δ W2.accept a = ∅ := fun a => delta_W2_sA a

/-! ## §4 可达结构：`W1` 两步清空、`W2` 三步清空 -/

theorem stepN_W1_accept (c : Cfg (Fin 3) Bool) (h : c.state = sA) :
    W1.stepN c = ∅ := by
  simp [NondetTM.stepN, h, delta_W1_sA]

theorem reach_one_W1_state (x : List Bool) :
    ∀ c ∈ W1.reach 1 (W1.init x), c.state = sA := by
  intro c hc
  simp only [NondetTM.reach, NondetTM.stepN, Finset.mem_biUnion, Finset.mem_singleton,
    Finset.mem_image] at hc
  obtain ⟨tr, htr, t2, ht2, hfire⟩ := hc
  subst htr
  rw [init_state_W1] at ht2
  rw [← hfire, fire_state, (delta_W1_s0_any (W1.init x).head t2 ht2).2]

/-- `W1` 在第 2 步（及以后）可达集为空。 -/
theorem reach_empty_W1 (x : List Bool) : ∀ t, 2 ≤ t → W1.reach t (W1.init x) = ∅ := by
  intro t ht
  obtain ⟨j, rfl⟩ : ∃ j, t = 1 + j + 1 := ⟨t - 2, by omega⟩
  exact PvsNP.E42Totality.reach_eq_empty_of_all_halted W1 (W1.init x) 1
    (fun c hc => stepN_W1_accept c (reach_one_W1_state x c hc)) j

theorem reach_one_W2_state (x : List Bool) :
    ∀ c ∈ W2.reach 1 (W2.init x), c.state = s1 := by
  intro c hc
  simp only [NondetTM.reach, NondetTM.stepN, Finset.mem_biUnion, Finset.mem_singleton,
    Finset.mem_image] at hc
  obtain ⟨tr, htr, t2, ht2, hfire⟩ := hc
  subst htr
  rw [init_state_W2] at ht2
  rw [← hfire, fire_state, delta_W2_s0_any (W2.init x).head t2 ht2]

theorem stepN_W2_accept (c : Cfg (Fin 3) Bool) (h : c.state = sA) :
    W2.stepN c = ∅ := by
  simp [NondetTM.stepN, h, delta_W2_sA]

theorem reach_two_W2_state (x : List Bool) :
    ∀ c ∈ W2.reach 2 (W2.init x), c.state = sA := by
  intro c hc
  simp only [NondetTM.reach, NondetTM.stepN, Finset.mem_biUnion, Finset.mem_image] at hc
  obtain ⟨c₁, hc₁, t2, ht2, hfire⟩ := hc
  have h1 : c₁.state = s1 := by
    simp only [NondetTM.reach, NondetTM.stepN, Finset.mem_biUnion, Finset.mem_singleton,
      Finset.mem_image] at hc₁
    obtain ⟨tr, htr, t3, ht3, hf⟩ := hc₁
    subst htr
    rw [init_state_W2] at ht3
    rw [← hf, fire_state, delta_W2_s0_any (W2.init x).head t3 ht3]
  rw [h1] at ht2
  rw [← hfire, fire_state, (delta_W2_s1_any c₁.head t2 ht2).2]

/-- `W2` 在第 3 步（及以后）可达集为空。 -/
theorem reach_empty_W2 (x : List Bool) : ∀ t, 3 ≤ t → W2.reach t (W2.init x) = ∅ := by
  intro t ht
  obtain ⟨j, rfl⟩ : ∃ j, t = 2 + j + 1 := ⟨t - 3, by omega⟩
  exact PvsNP.E42Totality.reach_eq_empty_of_all_halted W2 (W2.init x) 2
    (fun c hc => stepN_W2_accept c (reach_two_W2_state x c hc)) j

/-! ## §5 `SyncOnReach`：两台机同一时刻的带相同、方向一致 -/

/-- 第 1 步后两台的带相同（初始带相同，都右移一格、写回读到的符号）。 -/
theorem tapeRel_fire_one (x : List Bool) (q q' : Fin 3) :
    TapeRel (W1.fire (W1.init x) ((W1.init x).head, Dir.right, q))
      (W2.fire (W2.init x) ((W2.init x).head, Dir.right, q')) := by
  cases x with
  | nil => simp [W1, W2, NondetTM.init, NondetTM.fire, NondetTM.moveN, TapeRel]
  | cons b bs =>
    cases bs <;> simp [W1, W2, NondetTM.init, NondetTM.fire, NondetTM.moveN, TapeRel]

theorem syncOnReach_W1_W2 : SyncOnReach W1 W2 := by
  intro t x c1 c2 hc1 hc2
  rcases t with _ | _ | t
  · -- t = 0：两边都是初始格局
    simp only [NondetTM.reach, Finset.mem_singleton] at hc1 hc2
    subst hc1
    subst hc2
    refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
    intro a t1 t2 h1 h2
    rw [init_state_W1] at h1
    rw [init_state_W2] at h2
    rw [(delta_W1_s0_any a t1 h1).2, delta_W2_s0_any a t2 h2]
  · -- t = 1：两边各走一步，带相同
    obtain ⟨tr1, htr1, u1, hu1, hc1'⟩ : ∃ tr1, tr1 = W1.init x ∧
        ∃ u1 ∈ W1.δ tr1.state tr1.head, W1.fire tr1 u1 = c1 := by
      simpa [NondetTM.reach, NondetTM.stepN, Finset.mem_image, Finset.mem_singleton] using hc1
    obtain ⟨tr2, htr2, u2, hu2, hc2'⟩ : ∃ tr2, tr2 = W2.init x ∧
        ∃ u2 ∈ W2.δ tr2.state tr2.head, W2.fire tr2 u2 = c2 := by
      simpa [NondetTM.reach, NondetTM.stepN, Finset.mem_image, Finset.mem_singleton] using hc2
    subst htr1
    subst htr2
    rw [init_state_W1] at hu1
    rw [init_state_W2] at hu2
    have e1 : u1 = ((W1.init x).head, Dir.right, sA) := (delta_W1_s0_any _ u1 hu1).2
    have e2 : u2 = ((W2.init x).head, Dir.right, s1) := delta_W2_s0_any _ u2 hu2
    subst e1
    subst e2
    rw [← hc1', ← hc2']
    refine ⟨tapeRel_fire_one x sA s1, ?_⟩
    intro a t1 t2 h1 h2
    have hst : (W1.fire (W1.init x) ((W1.init x).head, Dir.right, sA)).state = sA := by
      rw [fire_state]
    rw [hst, delta_W1_sA] at h1
    simp at h1
  · -- t ≥ 2：`W1` 一侧可达集已空
    have hz : W1.reach (t + 2) (W1.init x) = ∅ := reach_empty_W1 x (t + 2) (by omega)
    rw [hz] at hc1
    simp at hc1

/-! ## §6 六条前提的总体可满足性 -/

theorem latch_premises_satisfiable :
    ∃ (M1 M2 : NondetTM (Fin 3) Bool),
      HeadSync M1 ∧ HeadSync M2 ∧ PairSync M1 M2 ∧ SyncOnReach M1 M2 ∧
      (∀ a, M1.δ M1.accept a = ∅) ∧ (∀ a, M2.δ M2.accept a = ∅) :=
  ⟨W1, W2, headSync_W1, headSync_W2, pairSync_W1_W2, syncOnReach_W1_W2, halt_W1, halt_W2⟩

/-! ## §7 两个语言与逐输入接受刻画 -/

/-- `W1` 的语言：首符号为 `true`。 -/
def L1 : Lang := fun x => x.head? = some true

/-- `W2` 的语言：第二个符号为 `true`。 -/
def L2 : Lang := fun x => (x.drop 1).head? = some true

theorem W1_accepts_iff (x : List Bool) : L1 x ↔ W1.AcceptsWithin x 3 := by
  constructor
  · intro hx
    obtain ⟨b, bs, rfl⟩ : ∃ b bs, x = b :: bs := by
      cases x with
      | nil => simp [L1] at hx
      | cons b bs => exact ⟨b, bs, rfl⟩
    simp only [L1, List.head?_cons] at hx
    have hb : b = true := by simpa using hx
    subst hb
    refine ⟨1, by omega, W1.fire (W1.init (true :: bs)) (true, Dir.right, sA), ?_, ?_⟩
    · refine NondetTM.mem_reach_succ W1 (NondetTM.mem_reach_zero W1 _) ?_
      exact NondetTM.mem_stepN W1 (true, Dir.right, sA) (by simp [W1, NondetTM.init, s0]) rfl
    · simp [W1]
  · intro hacc
    obtain ⟨k, hk, c, hc, hst⟩ := hacc
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk3 with rfl | rfl | rfl | rfl
    · simp only [NondetTM.reach, Finset.mem_singleton] at hc
      subst hc
      rw [init_state_W1] at hst
      exact absurd hst (by decide)
    · simp only [NondetTM.reach, NondetTM.stepN, Finset.mem_biUnion, Finset.mem_singleton,
        Finset.mem_image] at hc
      obtain ⟨tr, htr, t2, ht2, hfire⟩ := hc
      subst htr
      rw [init_state_W1] at ht2
      have hhead : (W1.init x).head = true :=
        (delta_W1_s0_any (W1.init x).head t2 ht2).1
      cases x with
      | nil => simp [NondetTM.init, W1, L1] at hhead ⊢
      | cons b bs => simpa [L1, NondetTM.init, W1] using hhead
    · rw [reach_empty_W1 x 2 (by omega)] at hc
      simp at hc
    · rw [reach_empty_W1 x 3 (by omega)] at hc
      simp at hc

theorem W2_accepts_iff (x : List Bool) : L2 x ↔ W2.AcceptsWithin x 3 := by
  constructor
  · intro hx
    obtain ⟨b, b', bs, rfl⟩ : ∃ b b' bs, x = b :: b' :: bs := by
      cases x with
      | nil => simp [L2] at hx
      | cons b bs =>
        cases bs with
        | nil => simp [L2] at hx
        | cons b' bs => exact ⟨b, b', bs, rfl⟩
    simp only [L2, List.head?_cons] at hx
    have hb' : b' = true := by simpa using hx
    subst hb'
    refine ⟨2, by omega,
      W2.fire (W2.fire (W2.init (b :: true :: bs)) (b, Dir.right, s1))
        (true, Dir.right, sA), ?_, ?_⟩
    · exact NondetTM.mem_reach_succ W2
        (c' := W2.fire (W2.init (b :: true :: bs)) (b, Dir.right, s1))
        (NondetTM.mem_reach_succ W2 (NondetTM.mem_reach_zero W2 _)
          (NondetTM.mem_stepN W2 (b, Dir.right, s1) (by simp [W2, NondetTM.init, s0]) rfl))
        (NondetTM.mem_stepN W2 (true, Dir.right, sA)
          (by simp [W2, NondetTM.init, NondetTM.fire, NondetTM.moveN, s1, s0]) rfl)
    · simp [W2]
  · intro hacc
    obtain ⟨k, hk, c, hc, hst⟩ := hacc
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk3 with rfl | rfl | rfl | rfl
    · simp only [NondetTM.reach, Finset.mem_singleton] at hc
      subst hc
      rw [init_state_W2] at hst
      exact absurd hst (by decide)
    · have h1 := reach_one_W2_state x c hc
      rw [h1] at hst
      exact absurd hst (by decide)
    · simp only [NondetTM.reach, NondetTM.stepN, Finset.mem_biUnion, Finset.mem_image] at hc
      obtain ⟨c₁, hc₁, t2, ht2, hfire⟩ := hc
      have h1 : c₁.state = s1 := by
        simp only [NondetTM.reach, NondetTM.stepN, Finset.mem_biUnion, Finset.mem_singleton,
          Finset.mem_image] at hc₁
        obtain ⟨tr, htr, t3, ht3, hf⟩ := hc₁
        subst htr
        rw [init_state_W2] at ht3
        rw [← hf, fire_state, delta_W2_s0_any (W2.init x).head t3 ht3]
      have hhead : c₁.head = true := by
        rw [h1] at ht2
        exact (delta_W2_s1_any c₁.head t2 ht2).1
      -- `c₁` 是第 1 步（无条件右移）的结果
      simp only [NondetTM.reach, NondetTM.stepN, Finset.mem_biUnion, Finset.mem_singleton,
        Finset.mem_image] at hc₁
      obtain ⟨tr0, htr0, t3, ht3, hc₁'⟩ := hc₁
      subst htr0
      rw [init_state_W2] at ht3
      have e0 : t3 = ((W2.init x).head, Dir.right, s1) := delta_W2_s0_any _ t3 ht3
      rw [← hc₁', e0] at hhead
      cases x with
      | nil => simp [L2, NondetTM.init, W2, NondetTM.fire, NondetTM.moveN] at hhead ⊢
      | cons b bs =>
        cases bs with
        | nil => simp [L2, NondetTM.init, W2, NondetTM.fire, NondetTM.moveN] at hhead ⊢
        | cons b' bs =>
          simpa [L2, NondetTM.init, W2, NondetTM.fire, NondetTM.moveN] using hhead
    · rw [reach_empty_W2 x 3 (by omega)] at hc
      simp at hc

/-- 交集非空。 -/
theorem inter_nonempty : ∃ x, L1 x ∧ L2 x := ⟨[true, true], rfl, rfl⟩

/-- 交集严格小于 `L1`（`[true]` 在 `L1` 不在 `L2`）。 -/
theorem inter_strict_L1 : ∃ x, L1 x ∧ ¬ L2 x := ⟨[true], rfl, by simp [L2]⟩

/-- 交集严格小于 `L2`（`[false,true]` 在 `L2` 不在 `L1`）。 -/
theorem inter_strict_L2 : ∃ x, L2 x ∧ ¬ L1 x := ⟨[false, true], by simp [L2], by simp [L1]⟩

/-! ### §7.1 反空真：两台机确实在**不同步**接受 -/

/-- `W1` 在第 1 步就接受 `[true,true]`。 -/
theorem W1_acceptsAt_one : (W1.acceptsAt [true, true] 1).card = 1 := by decide

/-- `W2` 在第 1 步**不**接受，第 2 步才接受。 -/
theorem W2_acceptsAt_one_two :
    (W2.acceptsAt [true, true] 1).card = 0 ∧ (W2.acceptsAt [true, true] 2).card = 1 := by
  decide

/-- 锁存乘积机：第 1 步还没双接受，第 2 步才接受（等待相位真的跑了）。 -/
theorem latch_acceptsAt_one_two :
    (andCombineLatch W1 W2).acceptsAt [true, true] 1 = ∅ ∧
      ((andCombineLatch W1 W2).acceptsAt [true, true] 2).card = 1 := by
  decide

/-! ## §8 应用：真跑一遍 `inter_mem_PolyNTIME_latch` -/

theorem htot_W1 : ∀ x : List Bool,
    ∀ c ∈ W1.reach (3 * (x.length + 1) ^ 0) (W1.init x), W1.stepN c = ∅ := by
  intro x c hc
  have hc' : c ∈ W1.reach 3 (W1.init x) := hc
  rw [reach_empty_W1 x 3 (by omega)] at hc'
  simp at hc'

theorem htot_W2 : ∀ x : List Bool,
    ∀ c ∈ W2.reach (3 * (x.length + 1) ^ 0) (W2.init x), W2.stepN c = ∅ := by
  intro x c hc
  have hc' : c ∈ W2.reach 3 (W2.init x) := hc
  rw [reach_empty_W2 x 3 (by omega)] at hc'
  simp at hc'

/-- **定理不是空真**：`L1 ∩ L2` 落进 E25 的 `PolyNTIME`。 -/
theorem polyNTIME_inter_W1_W2 :
    PvsNP.PolyNTIMEClosure.PolyNTIME (fun x => L1 x ∧ L2 x) :=
  PvsNP.E45Latch.inter_mem_PolyNTIME_latch headSync_W1 headSync_W2 pairSync_W1_W2
    syncOnReach_W1_W2 halt_W1 halt_W2 3 0 3 0
    (fun x => by simpa using W1_accepts_iff x)
    (fun x => by simpa using W2_accepts_iff x)
    htot_W1 htot_W2

/-- 锁存乘积机在 `[true,true]` 上接受：`W1` 第 1 步接受，`W2` 第 2 步接受
（等待相位机检生效）。 -/
theorem latch_accepts_true_true :
    (andCombineLatch W1 W2).AcceptsWithin [true, true] 3 :=
  (accepts_latch_iff headSync_W1 headSync_W2 pairSync_W1_W2 syncOnReach_W1_W2
    halt_W1 halt_W2 [true, true] 3).mpr
    ⟨(W1_accepts_iff _).mp rfl, (W2_accepts_iff _).mp rfl⟩

/-- `W1` 拒绝首符号为 `false` 的输入（语言非平凡）。 -/
theorem W1_rejects_false_head : ¬ W1.AcceptsWithin [false, true] 3 := by
  intro h
  have hL1 : ¬ L1 [false, true] := by simp [L1]
  exact hL1 ((W1_accepts_iff _).mpr h)

/-- 锁存乘积机拒绝 `[true,false]`（`W2` 在第二步读到 `false` 无出边）。 -/
theorem latch_rejects_true_false :
    ¬ (andCombineLatch W1 W2).AcceptsWithin [true, false] 3 := by
  intro h
  have h2 : W2.AcceptsWithin [true, false] 3 :=
    (accepts_latch_mp headSync_W1 headSync_W2 pairSync_W1_W2 syncOnReach_W1_W2
      [true, false] 3 h).2
  have hL2 : ¬ L2 [true, false] := by simp [L2]
  exact hL2 ((W2_accepts_iff _).mpr h2)

/-! ## §9 总账：所有前提一次打包 -/

theorem latch_premises_full :
    ∃ (M1 M2 : NondetTM (Fin 3) Bool) (L1' L2' : Lang),
      HeadSync M1 ∧ HeadSync M2 ∧ PairSync M1 M2 ∧ SyncOnReach M1 M2 ∧
      (∀ a, M1.δ M1.accept a = ∅) ∧ (∀ a, M2.δ M2.accept a = ∅) ∧
      (∀ x, L1' x ↔ M1.AcceptsWithin x 3) ∧ (∀ x, L2' x ↔ M2.AcceptsWithin x 3) ∧
      (∀ x, ∀ c ∈ M1.reach 3 (M1.init x), M1.stepN c = ∅) ∧
      (∀ x, ∀ c ∈ M2.reach 3 (M2.init x), M2.stepN c = ∅) ∧
      (∃ x, L1' x ∧ L2' x) ∧ (∃ x, L1' x ∧ ¬ L2' x) ∧ (∃ x, L2' x ∧ ¬ L1' x) :=
  ⟨W1, W2, L1, L2, headSync_W1, headSync_W2, pairSync_W1_W2, syncOnReach_W1_W2,
    halt_W1, halt_W2, W1_accepts_iff, W2_accepts_iff,
    (fun x c hc => htot_W1 x c (by simpa using hc)),
    (fun x c hc => htot_W2 x c (by simpa using hc)),
    inter_nonempty, inter_strict_L1, inter_strict_L2⟩

end PvsNP.E46Witness

#print axioms PvsNP.E46Witness.headSync_W1
#print axioms PvsNP.E46Witness.headSync_W2
#print axioms PvsNP.E46Witness.pairSync_W1_W2
#print axioms PvsNP.E46Witness.halt_W1
#print axioms PvsNP.E46Witness.halt_W2
#print axioms PvsNP.E46Witness.syncOnReach_W1_W2
#print axioms PvsNP.E46Witness.W1_accepts_iff
#print axioms PvsNP.E46Witness.W2_accepts_iff
#print axioms PvsNP.E46Witness.polyNTIME_inter_W1_W2
#print axioms PvsNP.E46Witness.W1_acceptsAt_one
#print axioms PvsNP.E46Witness.W2_acceptsAt_one_two
#print axioms PvsNP.E46Witness.latch_acceptsAt_one_two
#print axioms PvsNP.E46Witness.latch_accepts_true_true
#print axioms PvsNP.E46Witness.W1_rejects_false_head
#print axioms PvsNP.E46Witness.latch_rejects_true_false
#print axioms PvsNP.E46Witness.latch_premises_satisfiable
#print axioms PvsNP.E46Witness.latch_premises_full
