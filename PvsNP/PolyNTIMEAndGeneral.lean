/-
# E40：任意两台「头同步」确定性机器的 AND 合并（乘积构造，参数化）

E38（`PvsNP/PolyNTIMEAndInstance.lean`）只对**两台具体机器**做了乘积构造，
逐输入 `decide`。本文件把它参数化到**任意两台**机器，并给出严格等式。

## 「头同步」到底要求什么

单带模型里两台机只有**一条**带、**一个**头，所以乘积精确成立必须同时有：

1. **不写带**（`HeadSync` 第一支）：每条转移写回的符号 = 读到的符号。
   否则两台机的写会打架，共享带是**假命题**（E38 的两台机正好都写回原符号）。
2. **只右移/原地**（`HeadSync` 第二支）：题面要求。
3. **确定性**（`HeadSync` 第三支）：每个 `(q,a)` 至多一条转移。
4. **方向一致**（`DirAgree`）：在**可达的同步格局对**上两台机选的方向相同
   （一个头不能同时右移和原地）。只能对可达对量化：对**所有**状态对量化是假的。
5. **空白/输入一致**（`PairSync`）。

主定理前提 = `HeadSync M₁`、`HeadSync M₂`、`PairSync M₁ M₂`、
`SyncOnReach M₁ M₂`（4 的精确形式）、`AcceptsPersist M₁/M₂`（接受格局在更晚时刻
仍在可达集里 —— 吸收式接受态满足；**无出边**的接受态不满足，见报告）。

零 `sorry` / `admit` / 新增 `axiom`。
-/

import PvsNP.NondetTMFresh
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.PolyNTIMEAndGeneral

open PvsNP

/-! ## §1 谓词：头同步 -/

/-- **头同步**（单机部分）：不写带（写回读到的符号）、只右移或原地、且确定
（每个 `(q,a)` 至多一条转移）。 -/
def HeadSync {Q Γ : Type} (M : NondetTM Q Γ) : Prop :=
  (∀ (q : Q) (a : Γ) (t : Γ × Dir × Q), t ∈ M.δ q a → t.1 = a) ∧
  (∀ (q : Q) (a : Γ) (t : Γ × Dir × Q), t ∈ M.δ q a →
    t.2.1 = Dir.right ∨ t.2.1 = Dir.stay) ∧
  (∀ (q : Q) (a : Γ), (M.δ q a).card ≤ 1)

/-- 两台机的带字母表约定一致（空白符与输入嵌入）。 -/
def PairSync {Q1 Q2 Γ : Type} (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) : Prop :=
  M2.blank = M1.blank ∧ M2.inp = M1.inp

/-- 两个格局的带（左带、头下符号、右带）逐字相同。 -/
def TapeRel {Q1 Q2 Γ : Type} (c1 : Cfg Q1 Γ) (c2 : Cfg Q2 Γ) : Prop :=
  c1.left = c2.left ∧ c1.head = c2.head ∧ c1.right = c2.right

/-- 在这一对格局上，两台机（若都有转移）选的方向相同。 -/
def DirAgree {Q1 Q2 Γ : Type} (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ)
    (c1 : Cfg Q1 Γ) (c2 : Cfg Q2 Γ) : Prop :=
  ∀ (a : Γ) (t1 : Γ × Dir × Q1) (t2 : Γ × Dir × Q2),
    t1 ∈ M1.δ c1.state a → t2 ∈ M2.δ c2.state a → t1.2.1 = t2.2.1

/-- **可达对上的同步**：从同一输入出发、同样走 `t` 步的两台机，其带相同、方向一致。 -/
def SyncOnReach {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) : Prop :=
  ∀ (t : ℕ) (x : List Bool) (c1 : Cfg Q1 Γ) (c2 : Cfg Q2 Γ),
    c1 ∈ M1.reach t (M1.init x) → c2 ∈ M2.reach t (M2.init x) →
    TapeRel c1 c2 ∧ DirAgree M1 M2 c1 c2

/-- **接受格局的持久性**：在第 `t` 步可达的接受格局，之后每一步都仍可达
（吸收式接受态满足这一条）。乘积机要「等两台都接受」，就必须有这条。 -/
def AcceptsPersist {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) : Prop :=
  ∀ (x : List Bool) (t : ℕ) (c : Cfg Q Γ), c ∈ M.reach t (M.init x) →
    c.state = M.accept → ∀ t' : ℕ, t ≤ t' → c ∈ M.reach t' (M.init x)

/-! ## §2 乘积机 -/

/-- 一个格局对打包成一个联合格局（取第一台的带；`TapeRel` 下两带相同）。 -/
def pairCfg {Q1 Q2 Γ : Type} (c1 : Cfg Q1 Γ) (c2 : Cfg Q2 Γ) : Cfg (Q1 × Q2) Γ :=
  ⟨(c1.state, c2.state), c1.left, c1.head, c1.right⟩

/-- 合并转移集：两台机的转移**同时**发生（写符号取读到的符号 `a`，方向取第一台的）。
方向一致性由前提 `DirAgree` 保证；在前提之外这个集合不代表任何真机器。 -/
def pairDelta {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ)
    (q1 : Q1) (q2 : Q2) (a : Γ) : Finset (Γ × Dir × (Q1 × Q2)) :=
  ((M1.δ q1 a).product (M2.δ q2 a)).image
    (fun p : (Γ × Dir × Q1) × (Γ × Dir × Q2) =>
      (a, p.1.2.1, (p.1.2.2, p.2.2.2)))

/-- **AND 合并机**：状态对编码、共享一条带、接受 = 双接受、拒绝 = 双拒绝。 -/
def andCombine {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) : NondetTM (Q1 × Q2) Γ where
  start := (M1.start, M2.start)
  accept := (M1.accept, M2.accept)
  reject := (M1.reject, M2.reject)
  blank := M1.blank
  inp := M1.inp
  δ := fun q a => pairDelta M1 M2 q.1 q.2 a

@[simp] theorem andCombine_start {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) :
    (andCombine M1 M2).start = (M1.start, M2.start) := rfl

@[simp] theorem andCombine_accept {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) :
    (andCombine M1 M2).accept = (M1.accept, M2.accept) := rfl

@[simp] theorem andCombine_reject {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) :
    (andCombine M1 M2).reject = (M1.reject, M2.reject) := rfl

@[simp] theorem andCombine_blank {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) :
    (andCombine M1 M2).blank = M1.blank := rfl

@[simp] theorem andCombine_inp {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) :
    (andCombine M1 M2).inp = M1.inp := rfl

/-! ## §3 局部引理 -/

/-- 合并转移集的成员刻画（逐分量，避免投影歧义）。 -/
theorem mem_pairDelta {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    {q1 : Q1} {q2 : Q2} {a : Γ} {t : Γ × Dir × (Q1 × Q2)} :
    t ∈ pairDelta M1 M2 q1 q2 a ↔
      ∃ (w1 : Γ) (d : Dir) (q1' : Q1) (w2 : Γ) (d2 : Dir) (q2' : Q2),
        (w1, d, q1') ∈ M1.δ q1 a ∧ (w2, d2, q2') ∈ M2.δ q2 a ∧
          t = (a, d, (q1', q2')) := by
  constructor
  · intro h
    simp only [pairDelta, Finset.mem_image, Finset.mem_product] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨⟨w1, d, q1'⟩, ⟨w2, d2, q2'⟩⟩ := p
    have hp' : (w1, d, q1') ∈ M1.δ q1 a ∧ (w2, d2, q2') ∈ M2.δ q2 a := by
      simpa [Finset.mem_product] using hp
    exact ⟨w1, d, q1', w2, d2, q2', hp'.1, hp'.2, rfl⟩
  · rintro ⟨w1, d, q1', w2, d2, q2', h1, h2, rfl⟩
    refine Finset.mem_image.mpr ⟨((w1, d, q1'), (w2, d2, q2')), ?_, rfl⟩
    simpa [Finset.mem_product] using ⟨h1, h2⟩

/-- 初始格局打包：两台机的初始带相同。 -/
theorem pairCfg_init {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (hb : M2.blank = M1.blank) (hi : M2.inp = M1.inp) (x : List Bool) :
    pairCfg (M1.init x) (M2.init x) = (andCombine M1 M2).init x := by
  cases x with
  | nil => simp [pairCfg, NondetTM.init, hb]
  | cons b bs => simp [pairCfg, NondetTM.init, hb, hi]

/-- `fire` 与打包交换（两边写同一个符号 `a`、走同一个方向）。 -/
theorem fire_pairCfg {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    {c1 : Cfg Q1 Γ} {c2 : Cfg Q2 Γ} (hb : M2.blank = M1.blank) (ht : TapeRel c1 c2)
    (a : Γ) (d : Dir) (q1 : Q1) (q2 : Q2) :
    (andCombine M1 M2).fire (pairCfg c1 c2) (a, d, (q1, q2)) =
      pairCfg (M1.fire c1 (a, d, q1)) (M2.fire c2 (a, d, q2)) := by
  obtain ⟨s1, l1, h1, r1⟩ := c1
  obtain ⟨s2, l2, h2, r2⟩ := c2
  simp only [TapeRel] at ht
  obtain ⟨rfl, rfl, rfl⟩ := ht
  cases d <;> cases l1 <;> cases r1 <;>
    simp [NondetTM.fire, NondetTM.moveN, pairCfg, hb]

@[simp] theorem pairCfg_state {Q1 Q2 Γ : Type} (c1 : Cfg Q1 Γ) (c2 : Cfg Q2 Γ) :
    (pairCfg c1 c2).state = (c1.state, c2.state) := rfl

@[simp] theorem pairCfg_left {Q1 Q2 Γ : Type} (c1 : Cfg Q1 Γ) (c2 : Cfg Q2 Γ) :
    (pairCfg c1 c2).left = c1.left := rfl

@[simp] theorem pairCfg_head {Q1 Q2 Γ : Type} (c1 : Cfg Q1 Γ) (c2 : Cfg Q2 Γ) :
    (pairCfg c1 c2).head = c1.head := rfl

@[simp] theorem pairCfg_right {Q1 Q2 Γ : Type} (c1 : Cfg Q1 Γ) (c2 : Cfg Q2 Γ) :
    (pairCfg c1 c2).right = c1.right := rfl

/-! ## §4 一步严格等式（核心模拟） -/

/-- **一步模拟引理**：合并机从打包格局走一步 = 两台机各走一步再打包。 -/
theorem stepN_andCombine {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hb : M2.blank = M1.blank)
    {c1 : Cfg Q1 Γ} {c2 : Cfg Q2 Γ}
    (ht : TapeRel c1 c2) (hd : DirAgree M1 M2 c1 c2) :
    (andCombine M1 M2).stepN (pairCfg c1 c2) =
      ((M1.stepN c1) ×ˢ (M2.stepN c2)).image (fun p => pairCfg p.1 p.2) := by
  obtain ⟨hw1, _, _⟩ := h1
  obtain ⟨hw2, _, _⟩ := h2
  obtain ⟨hl, hh, hr⟩ := ht
  have hstep2 : M2.stepN c2 = (M2.δ c2.state c1.head).image (fun t => M2.fire c2 t) := by
    simp [NondetTM.stepN, ← hh]
  ext c
  constructor
  · intro hc
    simp only [NondetTM.stepN, Finset.mem_image, andCombine] at hc
    obtain ⟨tr, htr, rfl⟩ := hc
    obtain ⟨w1, d, q1', w2, d2, q2', hm1, hm2, rfl⟩ := mem_pairDelta.mp htr
    have e1 : w1 = c1.head := hw1 c1.state c1.head (w1, d, q1') hm1
    have e2 : w2 = c1.head := by
      simpa [pairCfg] using hw2 c2.state c1.head (w2, d2, q2') hm2
    have hd2 : d2 = d := (hd c1.head (w1, d, q1') (w2, d2, q2') hm1 hm2).symm
    subst e1
    subst e2
    rw [hd2] at hm2
    refine Finset.mem_image.mpr ⟨(M1.fire c1 (c1.head, d, q1'), M2.fire c2 (c1.head, d, q2')),
      Finset.mem_product.mpr ⟨NondetTM.mem_stepN M1 _ hm1 rfl, ?_⟩, ?_⟩
    · rw [hstep2]
      exact Finset.mem_image.mpr ⟨(c1.head, d, q2'), hm2, rfl⟩
    · simpa [andCombine] using (fire_pairCfg hb ⟨hl, hh, hr⟩ c1.head d q1' q2').symm
  · intro hc
    simp only [Finset.mem_image, Finset.mem_product] at hc
    obtain ⟨⟨c1', c2'⟩, ⟨hc1', hc2'⟩, rfl⟩ := hc
    rw [hstep2] at hc2'
    simp only [NondetTM.stepN, Finset.mem_image] at hc1' hc2'
    obtain ⟨t1, ht1, rfl⟩ := hc1'
    obtain ⟨t2, ht2, rfl⟩ := hc2'
    obtain ⟨w1, d1, q1'⟩ := t1
    obtain ⟨w2, d2, q2'⟩ := t2
    have e1 : w1 = c1.head := hw1 c1.state c1.head (w1, d1, q1') ht1
    have e2 : w2 = c1.head := hw2 c2.state c1.head (w2, d2, q2') ht2
    have hdEq : d1 = d2 := hd c1.head (w1, d1, q1') (w2, d2, q2') ht1 ht2
    subst e1
    subst e2
    rw [← hdEq] at ht2 ⊢
    refine NondetTM.mem_stepN (M := andCombine M1 M2) (c1.head, d1, (q1', q2')) ?_ ?_
    · exact mem_pairDelta.mpr ⟨c1.head, d1, q1', c1.head, d1, q2', ht1, ht2, rfl⟩
    · simpa [andCombine] using (fire_pairCfg hb ⟨hl, hh, hr⟩ c1.head d1 q1' q2')

/-! ## §5 `t` 步严格等式（可达集的乘积刻画） -/

/-- 逐点版本的 `t` 步模拟。 -/
theorem mem_reach_andCombine {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hb : M2.blank = M1.blank) (hi : M2.inp = M1.inp)
    (hs : SyncOnReach M1 M2) (t : ℕ) (x : List Bool) (c : Cfg (Q1 × Q2) Γ) :
    c ∈ (andCombine M1 M2).reach t ((andCombine M1 M2).init x) ↔
      ∃ c1 ∈ M1.reach t (M1.init x), ∃ c2 ∈ M2.reach t (M2.init x), c = pairCfg c1 c2 := by
  induction t generalizing c with
  | zero =>
    constructor
    · intro hc
      simp only [NondetTM.reach, Finset.mem_singleton] at hc
      subst hc
      exact ⟨M1.init x, NondetTM.mem_reach_zero M1 (M1.init x),
              M2.init x, NondetTM.mem_reach_zero M2 (M2.init x),
              (pairCfg_init hb hi x).symm⟩
    · rintro ⟨c1, hc1, c2, hc2, rfl⟩
      obtain rfl : c1 = M1.init x := by simpa [NondetTM.reach] using hc1
      obtain rfl : c2 = M2.init x := by simpa [NondetTM.reach] using hc2
      simpa [NondetTM.reach] using pairCfg_init hb hi x
  | succ t ih =>
    constructor
    · intro hc
      simp only [NondetTM.reach, Finset.mem_biUnion] at hc
      obtain ⟨c0, hc0, hstep⟩ := hc
      obtain ⟨c1, hc1, c2, hc2, rfl⟩ := (ih c0).mp hc0
      obtain ⟨htr, hd⟩ := hs t x c1 c2 hc1 hc2
      rw [stepN_andCombine h1 h2 hb htr hd] at hstep
      obtain ⟨⟨c1', c2'⟩, hp, rfl⟩ := Finset.mem_image.mp hstep
      obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hp
      exact ⟨c1', by simp only [NondetTM.reach, Finset.mem_biUnion]; exact ⟨c1, hc1, hs1⟩,
             c2', by simp only [NondetTM.reach, Finset.mem_biUnion]; exact ⟨c2, hc2, hs2⟩, rfl⟩
    · rintro ⟨c1', hc1', c2', hc2', rfl⟩
      simp only [NondetTM.reach, Finset.mem_biUnion] at hc1' hc2' ⊢
      obtain ⟨c1, hc1, hs1⟩ := hc1'
      obtain ⟨c2, hc2, hs2⟩ := hc2'
      obtain ⟨htr, hd⟩ := hs t x c1 c2 hc1 hc2
      refine ⟨pairCfg c1 c2, ?_, ?_⟩
      · exact (ih (pairCfg c1 c2)).mpr ⟨c1, hc1, c2, hc2, rfl⟩
      · rw [stepN_andCombine h1 h2 hb htr hd]
        exact Finset.mem_image.mpr ⟨(c1', c2'), Finset.mem_product.mpr ⟨hs1, hs2⟩, rfl⟩

/-- **`t` 步严格等式**：合并机的可达集 = 两台机可达集的乘积（逐点打包）。 -/
theorem reach_andCombine {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2)
    (hs : SyncOnReach M1 M2) (t : ℕ) (x : List Bool) :
    (andCombine M1 M2).reach t ((andCombine M1 M2).init x) =
      ((M1.reach t (M1.init x)) ×ˢ (M2.reach t (M2.init x))).image
        (fun p => pairCfg p.1 p.2) := by
  obtain ⟨hb, hi⟩ := hp
  ext c
  constructor
  · intro hc
    obtain ⟨c1, hc1, c2, hc2, rfl⟩ := (mem_reach_andCombine h1 h2 hb hi hs t x c).mp hc
    exact Finset.mem_image.mpr ⟨(c1, c2), Finset.mem_product.mpr ⟨hc1, hc2⟩, rfl⟩
  · intro hc
    obtain ⟨⟨c1, c2⟩, hp, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_product.mp hp
    exact (mem_reach_andCombine h1 h2 hb hi hs t x (pairCfg c1 c2)).mpr ⟨c1, hc1, c2, hc2, rfl⟩

/-! ## §6 接受性 -/

/-- 由「接受格局持久」得到 `AcceptsWithin` 对步数的单调。 -/
theorem acceptsWithin_mono_of_persist {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    {M : NondetTM Q Γ} (hpers : AcceptsPersist M) {x : List Bool} {t t' : ℕ} (h : t ≤ t')
    (ha : M.AcceptsWithin x t) : M.AcceptsWithin x t' := by
  obtain ⟨k, hk, c, hc, hacc⟩ := ha
  exact ⟨k, le_trans hk h, c, hc, hacc⟩

/-- **接受性引理**：合并机在 `t` 内接受 ↔ 两台机各自在 `t` 内接受。
前提：头同步 + 可达同步 + 两台机的接受格局持久。 -/
theorem accepts_iff {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2)
    (hs : SyncOnReach M1 M2) (hp1 : AcceptsPersist M1) (hp2 : AcceptsPersist M2)
    (x : List Bool) (t : ℕ) :
    (andCombine M1 M2).AcceptsWithin x t ↔
      M1.AcceptsWithin x t ∧ M2.AcceptsWithin x t := by
  constructor
  · rintro ⟨k, hk, c, hc, hacc⟩
    rw [reach_andCombine h1 h2 hp hs k x] at hc
    obtain ⟨⟨c1, c2⟩, hp, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp
    exact ⟨⟨k, hk, c1, hpA, Prod.mk.inj hacc |>.1⟩,
           ⟨k, hk, c2, hpB, Prod.mk.inj hacc |>.2⟩⟩
  · rintro ⟨⟨k1, hk1, c1, hc1, ha1⟩, ⟨k2, hk2, c2, hc2, ha2⟩⟩
    have hk : max k1 k2 ≤ t := max_le hk1 hk2
    have e1 : c1 ∈ M1.reach (max k1 k2) (M1.init x) :=
      hp1 x k1 c1 hc1 ha1 (max k1 k2) (le_max_left _ _)
    have e2 : c2 ∈ M2.reach (max k1 k2) (M2.init x) :=
      hp2 x k2 c2 hc2 ha2 (max k1 k2) (le_max_right _ _)
    refine ⟨max k1 k2, hk, pairCfg c1 c2, ?_, ?_⟩
    · rw [reach_andCombine h1 h2 hp hs (max k1 k2) x]
      exact Finset.mem_image.mpr ⟨((c1, c2) : Cfg Q1 Γ × Cfg Q2 Γ),
        Finset.mem_product.mpr ⟨e1, e2⟩, rfl⟩
    · simp [pairCfg, ha1, ha2]

/-! ## §7 多项式时间收口 -/

/-- 「本 API 的」多项式时间类：存在多项式界，使接受恰好刻画语言。
（与 E25 `PvsNP.PolyNTIMESingle.PolyNTIME` 的**接受侧**同型；E25 用的是
`NondetTMReal.NondetTM` 那套旧 API，结构类型不同，不能直接套用，见报告。） -/
def PolyNTIMEDet {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : NondetTM Q Γ) (L : List Bool → Prop) : Prop :=
  ∃ c k : ℕ,
    (∀ x : List Bool, L x → M.AcceptsWithin x (c * (x.length + 1) ^ k)) ∧
    (∀ (x : List Bool) (t : ℕ), M.AcceptsWithin x t → L x)

/-- 多项式的加法放大：两个界都被 `(c1+c2)(n+1)^(k1+k2)` 控制。 -/
theorem poly_bound_le (c1 c2 k1 k2 n : ℕ) :
    c1 * (n + 1) ^ k1 ≤ (c1 + c2) * (n + 1) ^ (k1 + k2) := by
  have h1 : (n + 1) ^ k1 ≤ (n + 1) ^ (k1 + k2) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_right k1 k2)
  exact Nat.mul_le_mul (Nat.le_add_right c1 c2) h1

theorem poly_bound_le' (c1 c2 k1 k2 n : ℕ) :
    c2 * (n + 1) ^ k2 ≤ (c1 + c2) * (n + 1) ^ (k1 + k2) := by
  have h1 : (n + 1) ^ k2 ≤ (n + 1) ^ (k1 + k2) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_left k2 k1)
  exact Nat.mul_le_mul (Nat.le_add_left c2 c1) h1

/-- **收口**：两台确定（头同步）机的语言之交，仍在本 API 的多项式时间类里，
由 `andCombine M₁ M₂` 判定，界取两个多项式之积的放大。 -/
theorem inter_mem_PolyNTIME_det {Q1 Q2 Γ : Type}
    [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2)
    (hs : SyncOnReach M1 M2) (hp1 : AcceptsPersist M1) (hp2 : AcceptsPersist M2)
    {L1 L2 : List Bool → Prop} (hL1 : PolyNTIMEDet M1 L1) (hL2 : PolyNTIMEDet M2 L2) :
    PolyNTIMEDet (andCombine M1 M2) (fun x => L1 x ∧ L2 x) := by
  obtain ⟨c1, k1, hcomp1, hsnd1⟩ := hL1
  obtain ⟨c2, k2, hcomp2, hsnd2⟩ := hL2
  refine ⟨c1 + c2, k1 + k2, ?_, ?_⟩
  · rintro x ⟨hA, hB⟩
    exact (accepts_iff h1 h2 hp hs hp1 hp2 x _).mpr
      ⟨acceptsWithin_mono_of_persist hp1 (poly_bound_le c1 c2 k1 k2 x.length) (hcomp1 x hA),
       acceptsWithin_mono_of_persist hp2 (poly_bound_le' c1 c2 k1 k2 x.length) (hcomp2 x hB)⟩
  · intro x t ht
    obtain ⟨hA, hB⟩ := (accepts_iff h1 h2 hp hs hp1 hp2 x t).mp ht
    exact ⟨hsnd1 x t hA, hsnd2 x t hB⟩

/-! ## §8 反退化：一台与 E38 不重复的具体机器对

E38 的两台机是「Fin 4 状态 + 首符号判定 + 先 right 后 stay」，交集
`{x | x₀ = true ∧ x₁ = true}`。这里给一组**不同的**机器：都用 `Fin 3` 状态、
**全程 right**、都在第 2 步判定，交集 = `{x | x₁ = true}`（`[false,true]` 在交集里，
但它不在 E38 的交集里 —— 两组机器确实不同）。

* `C1`：第 2 步读符号是 `true` 才接受；
* `C2`：第 2 步无条件接受。

两台机都恰好在第 2 步同时接受（这是乘积机能工作所必需的同步）。
-/

def b0 : Bool := false
def c0 : Fin 3 := ⟨0, by omega⟩
def c1 : Fin 3 := ⟨1, by omega⟩
def c2 : Fin 3 := ⟨2, by omega⟩

/-- `C1`：走两步，第二步符号为 `true` 才接受。 -/
def C1 : NondetTM (Fin 3) Bool where
  start := c0
  accept := c2
  reject := c2
  blank := b0
  inp := id
  δ := fun q a =>
    if (q : Nat) = 0 then {(a, Dir.right, c1)}
    else if (q : Nat) = 1 then (if a then {(a, Dir.right, c2)} else ∅)
    else ∅

/-- `C2`：走两步，无条件接受。 -/
def C2 : NondetTM (Fin 3) Bool where
  start := c0
  accept := c2
  reject := c2
  blank := b0
  inp := id
  δ := fun q a =>
    if (q : Nat) = 0 then {(a, Dir.right, c1)}
    else if (q : Nat) = 1 then {(a, Dir.right, c2)}
    else ∅

theorem headSync_C1 : HeadSync C1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro q a t ht; fin_cases q <;> cases a <;> simp [C1] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a t ht; fin_cases q <;> cases a <;> simp [C1] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a; fin_cases q <;> cases a <;> simp [C1]

theorem headSync_C2 : HeadSync C2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro q a t ht; fin_cases q <;> cases a <;> simp [C2] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a t ht; fin_cases q <;> cases a <;> simp [C2] at ht ⊢ <;> (try subst ht) <;> simp
  · intro q a; fin_cases q <;> cases a <;> simp [C2]

theorem pairSync_C1_C2 : PairSync C1 C2 := ⟨rfl, rfl⟩

/-- 合并机在 `[false,true]` 上走一步的**精确**结果（机检，非 `#eval`）。 -/
theorem step_C1_C2 :
    (andCombine C1 C2).stepN ((andCombine C1 C2).init [false, true]) =
      {⟨(c1, c1), [false], true, []⟩} := by decide

/-- 合并机 2 步内接受 `[false,true]`（两台机都在第 2 步接受）。 -/
theorem accepts_C1_C2 :
    (andCombine C1 C2).AcceptsWithin [false, true] 2 :=
  ⟨2, le_rfl, ⟨(c2, c2), [true, false], false, []⟩, by decide, rfl⟩

/-- 合并机拒绝 `[true,false]`（`C1` 第 2 步读到 `false`，无出边）。 -/
theorem rejects_C1_C2 :
    ¬ (andCombine C1 C2).AcceptsWithin [true, false] 2 := by
  rintro ⟨k, hk, c, hc, hacc⟩
  interval_cases k
  · simp only [NondetTM.reach, Finset.mem_singleton] at hc
    subst hc
    exact absurd hacc (by decide)
  · have h1 : (andCombine C1 C2).reach 1 ((andCombine C1 C2).init [true, false])
        = {⟨(c1, c1), [true], false, []⟩} := by decide
    rw [h1] at hc
    simp only [Finset.mem_singleton] at hc
    subst hc
    exact absurd hacc (by decide)
  · have h2 : (andCombine C1 C2).reach 2 ((andCombine C1 C2).init [true, false]) = ∅ := by decide
    rw [h2] at hc
    simp at hc

end PvsNP.PolyNTIMEAndGeneral

#print axioms PvsNP.PolyNTIMEAndGeneral.stepN_andCombine
#print axioms PvsNP.PolyNTIMEAndGeneral.reach_andCombine
#print axioms PvsNP.PolyNTIMEAndGeneral.accepts_iff
#print axioms PvsNP.PolyNTIMEAndGeneral.inter_mem_PolyNTIME_det
#print axioms PvsNP.PolyNTIMEAndGeneral.accepts_C1_C2
#print axioms PvsNP.PolyNTIMEAndGeneral.rejects_C1_C2
