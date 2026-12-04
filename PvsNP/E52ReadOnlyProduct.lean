/-
# E52 — 只读机器的「带头位置进状态」乘积机（`SyncOnReach` 从这里删掉）

E40（`PolyNTIMEAndGeneral`）的乘积机要 `PairSync` + `SyncOnReach`：
两台机共享**一条**带、**一个**头，所以必须论证同一时刻两带相同、方向一致。
E51 证明了「会写带的机器不可能共享单带」。

本文件处理剩下的那一半：**不写带**（`ReadOnly`）的机器。

## 数学事实

带子全程等于输入 ⇒ 每台机的**带头位置**就是一个 `ℕ`，
而 `NondetTM` 的格局 `Cfg` 里 `left.length` 就是带头位置。
于是乘积机的状态可以取 `q1 × q2 × i × j`，`i/j` 各自演化，
**不需要** `SyncOnReach`，也不需要两个头「同步」。

## 交付

1. `ReadOnly M`：写回读到的符号 + 只 `right`/`stay`。
2. `ReadOnly_of_HeadSync`：E40 的 `HeadSync` ⇒ `ReadOnly`（前提严格更弱）。
3. `stepPos` / `reachPos`：**位置索引读带**的抽象机（`tape.getD i blank`）。
4. `PSt` / `productStep` / `productReach`：`(q1,q2,i,j)` 乘积机，
   **不写带**、两个位置各自独立推进。
5. `mem_productReach`：**模拟引理**——`t` 步后的 `(i,j)` 恰等于两台机各自的
   位置（严格等式，不是 ≤）。
6. `acceptsProductAt_iff`：同一 `t` 上，乘积接受 ⟺ 两侧都接受。
   **前提里没有 `SyncOnReach` / `PairSync` / `DirAgree`。**
7. `delta_blind` / `position_not_in_delta`：**降级定理**。
   `NondetTM.δ : Q → Γ → Finset (Γ × Dir × Q)` 只拿得到**当前格**符号，
   拿不到 `left.length`。所以 3 的 `stepPos` **不是**任何 `NondetTM` 的 `δ`；
   要把它变成 `NondetTM`，必须把带子换成「带位置索引的有限映射」——新表示，
   属新构造（降级清单第 1 条）。

零 `sorry` / `admit` / 新增 `axiom`。
-/

import PvsNP.E48LongRunWitness
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP.E52

open PvsNP
open PvsNP.PolyNTIMEAndGeneral
open PvsNP.NTTier

/-! ## §1 只读谓词 -/

/-- **只读**：每条转移写回读到的符号，且头只 `right` / `stay`（不左移）。
这正是 E40 `HeadSync` 的前两支（去掉确定性）。 -/
def ReadOnly {Q Γ : Type} (M : NondetTM Q Γ) : Prop :=
  (∀ (q : Q) (a : Γ) (t : Γ × Dir × Q), t ∈ M.δ q a → t.1 = a) ∧
  (∀ (q : Q) (a : Γ) (t : Γ × Dir × Q), t ∈ M.δ q a →
    t.2.1 = Dir.right ∨ t.2.1 = Dir.stay)

/-- E40 的前提 ⇒ 本文件的前提：`HeadSync` 严格强于 `ReadOnly`
（`HeadSync` 还多要确定性 `card ≤ 1`，这里不用）。 -/
theorem ReadOnly_of_HeadSync {Q Γ : Type} (M : NondetTM Q Γ) (h : HeadSync M) :
    ReadOnly M := ⟨h.1, h.2.1⟩

/-! ## §2 位置索引读带：抽象单机 -/

/-- 头移动对位置的更新：`right` 加一，`stay` 不动，`left` 减一（`ReadOnly` 下不出现）。 -/
def bump (i : ℕ) : Dir → ℕ
  | .left => i - 1
  | .stay => i
  | .right => i + 1

/-- 一步：读 `tape` 的**第 `s.2` 格**（不是「当前格」），产出 `(新状态, 新位置)`。
这就是「带头位置进状态」的核心：位置是显式参数，读带按位置索引。 -/
def stepPos {Q Γ : Type} [DecidableEq Q] (M : NondetTM Q Γ) (tape : List Γ)
    (s : Q × ℕ) : Finset (Q × ℕ) :=
  (M.δ s.1 (tape.getD s.2 M.blank)).image (fun t => (t.2.2, bump s.2 t.2.1))

/-- 位置索引机走 `n` 步。 -/
def reachPos {Q Γ : Type} [DecidableEq Q] (M : NondetTM Q Γ) (tape : List Γ) :
    ℕ → Q × ℕ → Finset (Q × ℕ)
  | 0, s => {s}
  | n + 1, s => (reachPos M tape n s).biUnion (fun s' => stepPos M tape s')

theorem mem_reachPos_zero {Q Γ : Type} [DecidableEq Q] (M : NondetTM Q Γ) (tape : List Γ)
    (s : Q × ℕ) :
    s ∈ reachPos M tape 0 s := by
  simp [reachPos]

theorem mem_reachPos_succ {Q Γ : Type} [DecidableEq Q] (M : NondetTM Q Γ) (tape : List Γ)
    {n : ℕ} {s s' s'' : Q × ℕ}
    (h1 : s' ∈ reachPos M tape n s) (h2 : s'' ∈ stepPos M tape s') :
    s'' ∈ reachPos M tape (n + 1) s := by
  simp only [reachPos, Finset.mem_biUnion]
  exact ⟨s', h1, h2⟩

/-- 位置索引机在**恰好** `k` 步后接受。 -/
def AcceptsPosAt {Q Γ : Type} [DecidableEq Q] (M : NondetTM Q Γ) (tape : List Γ)
    (k : ℕ) : Prop :=
  ∃ s ∈ reachPos M tape k (M.start, 0), s.1 = M.accept

/-! ## §3 乘积机：`(q1, q2, i, j)` -/

/-- 乘积机的状态：两台机的状态 + **两个带头位置**。没有共享的头。 -/
structure PSt (Q1 Q2 : Type) where
  q1 : Q1
  q2 : Q2
  i : ℕ
  j : ℕ
  deriving DecidableEq

variable {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]

/-- 乘积机一步：**分别**读 `tape` 的第 `i` 格与第 `j` 格，两台机各走各的。
没有 `PairSync`、没有 `SyncOnReach`、没有 `DirAgree`。 -/
def productStep (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (tape : List Γ)
    (s : PSt Q1 Q2) : Finset (PSt Q1 Q2) :=
  ((M1.δ s.q1 (tape.getD s.i M1.blank)).product
      (M2.δ s.q2 (tape.getD s.j M2.blank))).image
    (fun p : (Γ × Dir × Q1) × (Γ × Dir × Q2) =>
      { q1 := p.1.2.2, q2 := p.2.2.2,
        i := bump s.i p.1.2.1, j := bump s.j p.2.2.1 })

/-- 乘积机走 `n` 步。 -/
def productReach (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (tape : List Γ) :
    ℕ → PSt Q1 Q2 → Finset (PSt Q1 Q2)
  | 0, s => {s}
  | n + 1, s => (productReach M1 M2 tape n s).biUnion (fun s' => productStep M1 M2 tape s')

theorem mem_productStep {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ} {tape : List Γ}
    {s s' : PSt Q1 Q2} :
    s' ∈ productStep M1 M2 tape s ↔
      ∃ t1 ∈ M1.δ s.q1 (tape.getD s.i M1.blank),
      ∃ t2 ∈ M2.δ s.q2 (tape.getD s.j M2.blank),
        s' = { q1 := t1.2.2, q2 := t2.2.2,
               i := bump s.i t1.2.1, j := bump s.j t2.2.1 } := by
  simp only [productStep, Finset.mem_image]
  constructor
  · rintro ⟨⟨t1, t2⟩, hmem, hEq⟩
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    exact ⟨t1, h1, t2, h2, hEq.symm⟩
  · rintro ⟨t1, h1, t2, h2, rfl⟩
    exact ⟨(t1, t2), Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩

/-! ### §3.1 模拟引理（严格等式） -/

/-- **模拟引理**：乘积机 `t` 步后的格局集，**恰好**是「两台机各自的位置索引机
`t` 步后的状态/位置」的所有组合。`(i, j)` 就是两台机各自的带头位置 ——
是等式而不是不等式，因为位置是状态的一部分、且各自独立演化。 -/
theorem mem_productReach {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ} {tape : List Γ}
    (n : ℕ) (s s' : PSt Q1 Q2) :
    s' ∈ productReach M1 M2 tape n s ↔
      ∃ s1 ∈ reachPos M1 tape n (s.q1, s.i),
      ∃ s2 ∈ reachPos M2 tape n (s.q2, s.j),
        s'.q1 = s1.1 ∧ s'.i = s1.2 ∧ s'.q2 = s2.1 ∧ s'.j = s2.2 := by
  induction n generalizing s s' with
  | zero =>
    simp only [productReach, reachPos, Finset.mem_singleton]
    constructor
    · intro h
      refine ⟨(s.q1, s.i), rfl, (s.q2, s.j), rfl, ?_, ?_, ?_, ?_⟩ <;> rw [h]
    · rintro ⟨s1, h1, s2, h2, e1, e2, e3, e4⟩
      subst h1
      subst h2
      obtain ⟨a, b, c, d⟩ := s'
      obtain ⟨a', b', c', d'⟩ := s
      simp_all
  | succ n ih =>
    simp only [productReach, Finset.mem_biUnion]
    constructor
    · rintro ⟨mid, hm, hs'⟩
      obtain ⟨mq1, mq2, mi, mj⟩ := mid
      rw [mem_productStep] at hs'
      obtain ⟨t1, ht1, t2, ht2, rfl⟩ := hs'
      rw [ih s ⟨mq1, mq2, mi, mj⟩] at hm
      obtain ⟨s1, hs1, s2, hs2, e1, e2, e3, e4⟩ := hm
      rw [e1, e2] at ht1
      rw [e3, e4] at ht2
      rw [e2, e4]
      refine ⟨(t1.2.2, bump s1.2 t1.2.1),
        mem_reachPos_succ M1 tape hs1 ?_,
        (t2.2.2, bump s2.2 t2.2.1),
        mem_reachPos_succ M2 tape hs2 ?_, rfl, rfl, rfl, rfl⟩
      · simp only [stepPos, Finset.mem_image]; exact ⟨t1, ht1, rfl⟩
      · simp only [stepPos, Finset.mem_image]; exact ⟨t2, ht2, rfl⟩
    · rintro ⟨s1, hs1, s2, hs2, e1, e2, e3, e4⟩
      obtain ⟨a, b, c, d⟩ := s'
      subst e1
      subst e2
      subst e3
      subst e4
      simp only [reachPos, Finset.mem_biUnion] at hs1 hs2
      obtain ⟨m1, hm1, hstep1⟩ := hs1
      obtain ⟨m2, hm2, hstep2⟩ := hs2
      refine ⟨⟨m1.1, m2.1, m1.2, m2.2⟩, ?_, ?_⟩
      · exact (ih s ⟨m1.1, m2.1, m1.2, m2.2⟩).mpr
          ⟨m1, hm1, m2, hm2, rfl, rfl, rfl, rfl⟩
      · rw [mem_productStep]
        simp only [stepPos, Finset.mem_image] at hstep1 hstep2
        obtain ⟨t1, ht1, h1eq⟩ := hstep1
        obtain ⟨t2, ht2, h2eq⟩ := hstep2
        refine ⟨t1, ht1, t2, ht2, ?_⟩
        subst h1eq
        subst h2eq
        rfl

/-! ### §3.2 接受性：同一 `t` 上乘积接受 ⟺ 两侧都接受 -/

/-- 乘积机在 `tape` 上**恰好** `k` 步后接受。 -/
def AcceptsProductAt (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (tape : List Γ)
    (k : ℕ) : Prop :=
  ∃ s ∈ productReach M1 M2 tape k ⟨M1.start, M2.start, 0, 0⟩,
    s.q1 = M1.accept ∧ s.q2 = M2.accept

/-- **接受性等价**（同一 `k`）：乘积接受 ⟺ 两台机各自在同一 `k` 步接受。
直接由 `mem_productReach` 得到，**不需要** `SyncOnReach` / `PairSync`。 -/
theorem acceptsProductAt_iff {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ} {tape : List Γ}
    (k : ℕ) :
    AcceptsProductAt M1 M2 tape k ↔
      AcceptsPosAt M1 tape k ∧ AcceptsPosAt M2 tape k := by
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    rw [mem_productReach] at hs
    obtain ⟨s1, hs1, s2, hs2, e1, e2, e3, e4⟩ := hs
    exact ⟨⟨s1, hs1, by rw [← e1, h1]⟩, ⟨s2, hs2, by rw [← e3, h2]⟩⟩
  · rintro ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩
    exact ⟨⟨s1.1, s2.1, s1.2, s2.2⟩,
      (mem_productReach k ⟨M1.start, M2.start, 0, 0⟩ _).mpr
        ⟨s1, hs1, s2, hs2, rfl, rfl, rfl, rfl⟩,
      h1, h2⟩

/-- **步数放宽版**：乘积机 `≤ n` 步内接受 ⟺ 存在**同一个** `k ≤ n`，
两台机各自在 `k` 步接受。注意这里不能把 `∃k₁` 和 `∃k₂` 分开 ——
时间对齐仍然需要 `AcceptsPersist`（E40 用了它），那是**另一个**问题，
与 `SyncOnReach` 无关。 -/
def AcceptsProduct (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (tape : List Γ)
    (n : ℕ) : Prop :=
  ∃ k, k ≤ n ∧ AcceptsProductAt M1 M2 tape k

theorem acceptsProduct_iff {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ} {tape : List Γ}
    (n : ℕ) :
    AcceptsProduct M1 M2 tape n ↔
      ∃ k, k ≤ n ∧ AcceptsPosAt M1 tape k ∧ AcceptsPosAt M2 tape k := by
  simp only [AcceptsProduct]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (acceptsProductAt_iff k).mp h⟩
  · rintro ⟨k, hk, h1, h2⟩
    exact ⟨k, hk, (acceptsProductAt_iff k).mpr ⟨h1, h2⟩⟩

/-! ## §4 降级定理：`NondetTM` 的 `δ` 看不见带头位置 -/

/-- `δ` 只看**(状态, 当前格符号)**，两个格局只要这两样相同，转移集就相同 ——
即使它们的带长（即带头位置 `left.length`）不同。 -/
theorem delta_blind {Q Γ : Type} (M : NondetTM Q Γ) (c1 c2 : Cfg Q Γ)
    (hs : c1.state = c2.state) (hh : c1.head = c2.head) :
    M.δ c1.state c1.head = M.δ c2.state c2.head := by
  rw [hs, hh]

/-- **位置不可见**：存在两个格局，状态相同、当前格符号相同，但带头位置不同。
它们的 `δ`（因此 `NondetTM.stepN` 的转移**集合**）逐字相同。
所以任何 `NondetTM` 都不可能在一步内「按位置 `i` 读带」——
`stepPos` 那种转移**不是** `NondetTM` 的转移表。 -/
theorem position_not_in_delta {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) [Nonempty Q] [Nonempty Γ] :
    ∃ c1 c2 : Cfg Q Γ, c1.state = c2.state ∧ c1.head = c2.head ∧
      c1.left.length ≠ c2.left.length ∧
      M.δ c1.state c1.head = M.δ c2.state c2.head := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨a⟩ := ‹Nonempty Γ›
  refine ⟨⟨q, [], a, []⟩, ⟨q, [a], a, []⟩, rfl, rfl, by simp, rfl⟩

/-! ## §5 E48 的两台机自动满足本文件前提 -/

/-- E48 的 `M1` 是只读的（由 `headSync_M1` 直接得到）。 -/
theorem readOnly_M1 : ReadOnly (ofTM PvsNP.E48.M1) :=
  ReadOnly_of_HeadSync _ PvsNP.E48.headSync_M1

/-- E48 的 `M2` 是只读的。 -/
theorem readOnly_M2 : ReadOnly (ofTM PvsNP.E48.M2) :=
  ReadOnly_of_HeadSync _ PvsNP.E48.headSync_M2

/-- E48 的 `M1`/`M2` 上，`acceptsProductAt_iff` 可以直接用：
E40 的 `SyncOnReach` / `PairSync` 前提在这一族机器里**根本不出现**。
两台机的 `inp` 都是 `inp3`，所以带子逐字相同。 -/
theorem e48_acceptsProductAt (k : ℕ) (x : List Bool) :
    AcceptsProductAt (ofTM PvsNP.E48.M1) (ofTM PvsNP.E48.M2)
        (x.map (ofTM PvsNP.E48.M1).inp) k ↔
      AcceptsPosAt (ofTM PvsNP.E48.M1) (x.map (ofTM PvsNP.E48.M1).inp) k ∧
      AcceptsPosAt (ofTM PvsNP.E48.M2) (x.map (ofTM PvsNP.E48.M2).inp) k :=
  acceptsProductAt_iff k

end PvsNP.E52

/-! ## §6 公理检查 -/

#print axioms PvsNP.E52.mem_productReach
#print axioms PvsNP.E52.acceptsProductAt_iff
#print axioms PvsNP.E52.position_not_in_delta
#print axioms PvsNP.E52.readOnly_M1
