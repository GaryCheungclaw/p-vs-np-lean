/-
# L80 · `hacc` 下标受限版 + `sliceFamilyCorrect_v2` 的 B / C 两槽**真填**

## 背景（L79 的证否，本文件接手）

L76 的 `chainTM_space_le_dT5'`（B 槽 `hideal`）与 `chainTM_ideal_halted_budget'`
（C 槽 `hih`）的前提块里，`hacc` 写成了**全体候选都干净接受**：

```
hacc : ∀ bs, |bs| = m → (∃ t ≤ b, run t = homeAt accept bs ∧ 干净)
```

而同一套前提里又有「第 `k₀` 个候选 `s₀` 干净落 `reject`」。确定性机停机后冻结，
「停 `accept`」与「停 `reject`」互斥 ⇒ 该前提块**不可满足**（`SliceFamilyBC.l76_primed_premises_false`），
两条定理只能空真，两槽其实**没填**。

## 本文件

§1 把 `hacc` 换成**按下标受限**的版本（`AccBefore`：只有 `k < k₀` 的候选要接受），
并把「`K` 之前不停机」也照样受限地证出来（`loop_rounds_le` / `loop_found_restricted`）。
受限前提块**可满足**：`AccBefore` 只谈下标 `< k₀` 的候选，`body` 只谈第 `k₀` 个——
两组前提落在**不同候选**上，不存在 L79 那种「同一候选既 accept 又 reject」的冲突
（`accBefore_zero` 说明在 `k₀ = 0` 时 `AccBefore` 甚至无约束）。

§2 照 L76 §2/§3 的形状重推两条（这次前提可满足）：

* `chainTM_space_le_handoff_restricted` / `chainTM_space_le_dT5_restricted` —— B 槽；
* `chainTM_ideal_halted_budget_restricted` —— C 槽。

§3 把 B / C 写成 `sliceFamilyCorrect_v2` 里那两个槽**逐字形状**（`hideal_slot` / `hih_slot`）。

## 结论（诚实版）

* **B 槽**：机器内容**填了**（`hideal_slot`，零 sorry）。还差两条外部输入：
  (a) 每个 `m ≥ 1` 一台 `Witness`（哪一轮被拒 + 之前各轮都接受）——**语言半**给；
  (b) 数值 `2·(|encInput m tab 0^m|+1) ≤ n^dT5 + dT5`（`n = |x|`）——`q.eval |x|` 的增长界。
* **C 槽**：同上，(b) 换成「步数预算 `s` ≥ 显式多项式」——同样只剩 `Witness` 一族。
* **L78 的 `sliceFamilyCorrect_v2` 不用改**：两槽的**形状**没变，变的只是填法
  （从不可满足的 `'` 版换成受限版）。这正是「v2 可直接用」的准确含义。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

import PvsNP.EnumChainTMHloop

namespace PvsNP
namespace SliceFamilyBC2

open PvsNP.EnumLoop
open PvsNP.Count
open PvsNP.EnumChain

variable {Qb : Type} [DecidableEq Qb]

/-! ## 0. 受限前提：`AccBefore` 与 `Witness` -/

/-- **受限「干净接受」（L80 的核心替换）**：只有**下标 `< k₀`** 的候选
（即 `incN k 0^m`）要求在 `≤ b` 步内**干净地**停 `accept`。

与 L76 的 `hacc` 的差别：`hacc` 对**全体**长度 `m` 的候选都要求停 `accept`，
和「第 `k₀` 个候选落 `reject`」直接冲突；这里只约束 `k < k₀` 那批，
第 `k₀` 个由 `Witness.body` 单独说「落 `reject`」，两者**落在不同候选上**。 -/
def AccBefore (B : TM Qb (Option Bool)) (m b k₀ : ℕ) : Prop :=
  ∀ k < k₀, ∀ s : List Bool, incN k (List.replicate m false) = some s →
    ∃ t, t ≤ b ∧ B.run t (homeAt B.start s) = homeAt B.accept s ∧
      (∀ i < t, (B.run i (homeAt B.start s)).state ≠ B.accept ∧
        (B.run i (homeAt B.start s)).state ≠ B.reject)

/-- `k₀ = 0` 时 `AccBefore` **无约束**（受限性正是「之前各轮」）。 -/
theorem accBefore_zero (B : TM Qb (Option Bool)) (m b : ℕ) : AccBefore B m b 0 := by
  intro k hk
  omega

/-- **一台 `B` 在长度 `m` 上的枚举见证**：前 `k₀` 个候选都干净接受（`before`），
第 `k₀` 个候选干净落 `reject`（`body` / `safe`）。这就是 L79 建议的受限前提块，
整体可满足（见文件头）。 -/
structure Witness (B : TM Qb (Option Bool)) (b m : ℕ) : Type where
  /-- 被拒候选的下标 -/
  k₀ : ℕ
  /-- 被拒候选本体 -/
  s₀ : List Bool
  /-- 内层机在它上面的停机步数 -/
  t₀ : ℕ
  hk₀ : k₀ < 2 ^ m
  hinc : incN k₀ (List.replicate m false) = some s₀
  ht₀ : t₀ ≤ b
  /-- `k₀` 之前的候选都干净接受 -/
  before : AccBefore B m b k₀
  /-- 第 `k₀` 个候选干净落 `reject` -/
  body : B.run t₀ (homeAt B.start s₀) = homeAt B.reject s₀
  safe : ∀ i < t₀, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
    (B.run i (homeAt B.start s₀)).state ≠ B.reject

/-! ## 1. 受限版枚举账

`loop_rounds`（`EnumLoop.lean:545`）对每个 `mid = incN k 0^m` 调一次 `hacc mid hlen`；
把 `hacc` 限制到 `k < k₀` 之后，同一归纳只跑到 `k = k₀` 为止即可。 -/

/-- **走 `k ≤ k₀` 轮（受限版）**：`k` 轮候选都试过、每轮内层机接受，则回到内层机起点
（计数器那几格是 `incN k 0^m`）；`K ≤ k·(b+2m+7)`，且终点之前不停机。

与 `EnumLoop.loop_rounds` 的唯一差别：`hacc` 换成 `AccBefore B m b k₀`，
结论加 `k ≤ k₀`。 -/
theorem loop_rounds_le (B : TM Qb (Option Bool)) (hblank : B.blank = none) (b m k₀ : ℕ)
    (haccR : AccBefore B m b k₀) :
    ∀ k ≤ k₀, ∀ s : List Bool, incN k (List.replicate m false) = some s →
      ∃ K, K ≤ k * (b + 2 * m + 7) ∧
        (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
          = homeAt (Sum.inl B.start) s ∧
        ∀ i < K, ¬(loopTM B).halted
          ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false))) := by
  intro k
  induction k with
  | zero =>
    intro _ s h
    simp only [incN, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, rfl, by intro i hi; omega⟩
  | succ k ih =>
    intro hk s h
    simp only [incN] at h
    cases h' : incN k (List.replicate m false) with
    | none => simp [h'] at h
    | some mid =>
      simp only [h', Option.bind_some] at h
      obtain ⟨K1, hK1, hrun1, hsafe1⟩ := ih (by omega) mid h'
      have hlen : mid.length = m := by
        have := incN_length k (List.replicate m false) mid h'
        simpa using this
      obtain ⟨t, ht, hbody, hsafe⟩ := haccR k (by omega) mid h'
      obtain ⟨k₁, hk₁, hround⟩ := loop_round B mid s h
      refine ⟨K1 + (t + 1 + k₁), ?_, ?_, ?_⟩
      · rw [hlen] at hk₁
        have h2 : k * (b + 2 * m + 7) + (b + 2 * m + 7)
            = (k + 1) * (b + 2 * m + 7) := by ring
        omega
      · rw [TM.run_add, hrun1]
        exact loop_round_full B hblank mid s t k₁ hbody hsafe hround
      · refine not_halted_run_add (loopTM B) hsafe1 ?_
        intro i hi
        rw [hrun1]
        exact loop_round_nonhalt B hblank mid s t k₁ hbody hsafe hround i hi

/-- **找到见证 → 本机接受（受限版）**：第 `k₀` 个候选被内层机拒绝，则本机在该轮接受，
接受态留着那个候选；`K ≤ k₀·(b+2m+7)+b+1`，且 `K` 之前不停机。

与 `EnumLoop.loop_found` 逐句同形，只把 `hacc` 换成 `AccBefore`。 -/
theorem loop_found_restricted (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (b m k₀ : ℕ) (haccR : AccBefore B m b k₀)
    {s₀ : List Bool} (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))
        = homeAt (Sum.inr 4) s₀ ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false))) := by
  obtain ⟨K1, hK1, hrun1, hsafe1⟩ := loop_rounds_le B hblank b m k₀ haccR k₀ le_rfl s₀ hs₀
  refine ⟨K1 + (t + 1), by omega, ?_, ?_⟩
  · rw [TM.run_add, hrun1]
    exact loop_round_full_reject B hblank hne s₀ t hbody hsafe
  · refine not_halted_run_add (loopTM B) hsafe1 ?_
    intro i hi
    rw [hrun1]
    exact loop_head_nonhalt_reject B hblank s₀ t hbody hsafe i hi

/-- 同一条搬到 `homeBlanks … 1` 入口（L79 口径桥的第一条：`homeAt` → `homeBlanks … 1`
只差一格远端空白，`padded_halted_iff` 逐位搬停机）。 -/
theorem loop_found_restricted_blanks (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (b m k₀ : ℕ) (haccR : AccBefore B m b k₀)
    {s₀ : List Bool} (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (loopTM B).halted
        ((loopTM B).run K (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)) ∧
      ∀ i < K, ¬(loopTM B).halted
        ((loopTM B).run i (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)) := by
  obtain ⟨K, hK, hrun, hnh⟩ :=
    loop_found_restricted B hblank hne b m k₀ haccR hs₀ ht hbody hsafe
  have hpad : Padded (homeAt (Sum.inl B.start) (List.replicate m false) :
      Cfg (Qb ⊕ Fin 6) (Option Bool))
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) :=
    homeAt_padded_homeBlanks_rep (Sum.inl B.start) m
  have hhaltAt : (loopTM B).halted
      ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))) := by
    rw [hrun]
    exact Or.inl (homeAt_state_self _ _)
  refine ⟨K, hK, (padded_halted_iff (loopTM B) (loopTM_blank B) hpad K).2 hhaltAt,
    fun i hi => ?_⟩
  exact fun hh => hnh i hi ((padded_halted_iff (loopTM B) (loopTM_blank B) hpad i).1 hh)

/-- **枚举段三合一（受限版）**：`K ≤ 2^m·(C·m^D)`、`K` 上停机、`0..K` 全程 `≤ m+3`、
`K` 之前不停机。这是 L76 `loop_homeBlanks_found_full` 的受限替换。 -/
theorem loop_homeBlanks_found_full_restricted (B : TM Qb (Option Bool))
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (b m C D k₀ : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D) (hk₀ : k₀ < 2 ^ m)
    (haccR : AccBefore B m b k₀)
    {s₀ : List Bool} (hs₀ : incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      (loopTM B).halted ((loopTM B).run K
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)) ∧
      (∀ i ≤ K, ((loopTM B).run i
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 3) ∧
      (∀ i < K, ¬(loopTM B).halted ((loopTM B).run i
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1))) := by
  obtain ⟨K, hK, hrun, hnh⟩ :=
    loop_found_restricted B hblank hne b m k₀ haccR hs₀ ht hbody hsafe
  -- 多项式界
  have hKp : K ≤ 2 ^ m * (C * m ^ D) := by
    have h1 : k₀ * (b + 2 * m + 7) + (b + 2 * m + 7) = (k₀ + 1) * (b + 2 * m + 7) := by ring
    have h2 : k₀ + 1 ≤ 2 ^ m := by omega
    have h3 : (k₀ + 1) * (b + 2 * m + 7) ≤ 2 ^ m * (b + 2 * m + 7) :=
      Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ m * (b + 2 * m + 7) ≤ 2 ^ m * (C * m ^ D) :=
      Nat.mul_le_mul_left _ hb
    omega
  have hlen : s₀.length = m := by
    have := incN_length k₀ (List.replicate m false) s₀ hs₀
    simpa using this
  have hhaltAt : (loopTM B).halted
      ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))) := by
    rw [hrun]
    exact Or.inl (homeAt_state_self _ _)
  have hfinAt : ((loopTM B).run K
      (homeAt (Sum.inl B.start) (List.replicate m false))).space ≤ m + 2 := by
    rw [hrun]
    have h2 := homeAt_space_le (Sum.inr 4 : Qb ⊕ Fin 6) s₀
    omega
  have hspAt : ∀ i ≤ K, ((loopTM B).run i
      (homeAt (Sum.inl B.start) (List.replicate m false))).space ≤ m + 2 :=
    PvsNP.run_space_le_of_final (loopTM B) _ hfinAt
  have hpad := homeAt_padded_homeBlanks_rep (Q := Qb ⊕ Fin 6) (Sum.inl B.start) m
  refine ⟨K, hKp, (padded_halted_iff (loopTM B) (loopTM_blank B) hpad K).2 hhaltAt, ?_, ?_⟩
  · intro i hi
    have hslack := padded_space_run (loopTM B) (loopTM_blank B) hpad i
    have hsl := homeBlanks_rep_slack (Q := Qb ⊕ Fin 6) (Sum.inl B.start) m
    have h1 := hspAt i hi
    omega
  · intro i hi
    exact fun h => hnh i hi ((padded_halted_iff (loopTM B) (loopTM_blank B) hpad i).1 h)

/-- `Witness` 直接给出三合一（把受限前提包成一条）。 -/
theorem Witness.loop_full (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) {b m C D : ℕ}
    (hb : b + 2 * m + 7 ≤ C * m ^ D) (W : Witness B b m) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      (loopTM B).halted ((loopTM B).run K
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)) ∧
      (∀ i ≤ K, ((loopTM B).run i
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 3) ∧
      (∀ i < K, ¬(loopTM B).halted ((loopTM B).run i
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1))) :=
  loop_homeBlanks_found_full_restricted B hblank hne b m C D W.k₀ hb W.hk₀ W.before
    W.hinc W.ht₀ W.body W.safe

/-! ## 2. 整链两槽（B / C），前提是 `Witness`（可满足）

与 L76 §2/§3 的**唯一**差别：`hacc` → `Witness.before`（`AccBefore`）。
三条桥（`hloop` / `hnr` / `hch`）现在来自 `Witness.loop_full`，都是**真前提推出来的**。 -/

/-- **B 槽（泛形）**：整链从理想入口 `0..s` 全程装得进 `Bsp0`（`s` **任意** ——
停机后冻结）。这就是 `sliceFamilyCorrect_v2` 的 `hideal` 的机器内容。 -/
theorem chainTM_space_le_handoff_restricted (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) {b C D : ℕ}
    (hb : b + 2 * m + 7 ≤ C * m ^ D) (W : Witness B b m)
    {s Bsp0 : ℕ}
    (hB : 2 * ((encInput m (l.flatMap CodeBits.unary)
        (List.replicate m false)).length + 1) ^ 1 ≤ Bsp0) :
    ∀ i ≤ s, ((chainTM B l.length).run i
        ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
      ≤ Bsp0 := by
  obtain ⟨K, hK, hhalt, hsp, hnh⟩ := Witness.loop_full B hblank hne hb W
  have hnr := loop_noHalt_state_ne_reject B hnh
  have hKN : (2 * m + 2) + 1 + K ≤ (2 * m + 2) + 1 + (2 ^ m * (C * m ^ D)) := by omega
  exact chainTM_space_le_handoff B m hm l hl a as htab
    (K := K) (N := (2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))) (s := s) (Bsp0 := Bsp0)
    hsp hnr hhalt hKN hB

/-- **B 槽（`n^dT5 + dT5` 形）**：`n = |encInput|`（L76 `chainTM_space_le_dT5'` 的受限替换）。 -/
theorem chainTM_space_le_dT5_restricted (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) {b C D : ℕ}
    (hb : b + 2 * m + 7 ≤ C * m ^ D) (W : Witness B b m) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))),
      ((chainTM B l.length).run i
          ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
            ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 := by
  refine chainTM_space_le_handoff_restricted B m hm l hl a as htab hblank hne hb W
    (s := (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))))
    (Bsp0 := (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
      ^ PvsNP.T5.dT5 + PvsNP.T5.dT5) ?_
  rw [pow_one]
  exact two_mul_succ_le_dT5 _

/-- **C 槽**：整链在显式多项式预算内已停机（L76 `chainTM_ideal_halted_budget'` 的受限替换）。 -/
theorem chainTM_ideal_halted_budget_restricted (B : TM Qb (Option Bool)) (m : ℕ)
    (hm : 1 ≤ m) (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) {b C D : ℕ}
    (hb : b + 2 * m + 7 ≤ C * m ^ D) (W : Witness B b m) {s : ℕ}
    (hs : (m + 1) + (l.sum + l.length) + 1
        + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))) ≤ s) :
    (chainTM B l.length).halted
      ((chainTM B l.length).run s
        ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))) := by
  obtain ⟨K, hK, hhalt, -, hnh⟩ := Witness.loop_full B hblank hne hb W
  have hnr := loop_noHalt_state_ne_reject B hnh
  have hKN : (2 * m + 2) + 1 + K ≤ (2 * m + 2) + 1 + (2 ^ m * (C * m ^ D)) := by omega
  exact chainTM_ideal_halted_budget B m hm l hl a as htab
    (K := K) (N := (2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))) (s := s)
    hnr hhalt hKN hs

/-! ## 3. 两槽的「v2 逐字形状」

`sliceFamilyCorrect_v2` 里 `hideal` / `hih` 对每个 `q, x` 要一句。下面把 §2 的结果
写成**不再依赖 `q` 的多项式类型**的形态：`m := q.eval |x|`、`n := |x|`，
数值关系作为**显式**假设（这是诚实剩余，见文件头结论 (b)）。 -/

/-- **`hideal` 槽（v2 形状）**：`B` 在 `m = q.eval |x|` 上有 `Witness`，且
`2·(|encInput m tab 0^m|+1) ≤ n^dT5 + dT5`（`n = |x|`）⇒ 理想入口整链 `0..s` 全程
`≤ n^dT5 + dT5`（`s` 任意）。 -/
theorem hideal_slot (B : TM Qb (Option Bool)) (m n : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) {b C D : ℕ}
    (hb : b + 2 * m + 7 ≤ C * m ^ D) (W : Witness B b m)
    (hdom : 2 * ((encInput m (l.flatMap CodeBits.unary)
        (List.replicate m false)).length + 1) ^ 1 ≤ n ^ PvsNP.T5.dT5 + PvsNP.T5.dT5)
    (s : ℕ) :
    ∀ j ≤ s, ((chainTM B l.length).run j
        ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
      ≤ n ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 :=
  chainTM_space_le_handoff_restricted B m hm l hl a as htab hblank hne hb W
    (s := s) (Bsp0 := n ^ PvsNP.T5.dT5 + PvsNP.T5.dT5) hdom

/-- **`hih` 槽（v2 形状）**：同上，另加 `s` ≥ 显式多项式预算 ⇒ 理想入口整链已停机。 -/
theorem hih_slot (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) {b C D : ℕ}
    (hb : b + 2 * m + 7 ≤ C * m ^ D) (W : Witness B b m) {s : ℕ}
    (hs : (m + 1) + (l.sum + l.length) + 1
        + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))) ≤ s) :
    (chainTM B l.length).halted
      ((chainTM B l.length).run s
        ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))) :=
  chainTM_ideal_halted_budget_restricted B m hm l hl a as htab hblank hne hb W hs

/-! ## 4. 与 L76 的差异（防止再踩）

* L76 `chainTM_space_le_dT5'` 的 `hacc`（`∀ bs`）**蕴含**这里 `k₀` 停 `reject` 的那条
  与「`s₀` 也停 `accept`」同真 ⇒ 不可满足（`SliceFamilyBC.l76_primed_premises_false`）。
  `AccBefore` **不**蕴含「`s₀` 停 `accept`」：它只谈 `k < k₀` 的**下标**，
  而 `s₀ = incN k₀ 0^m` 的下标就是 `k₀`，不在约束范围内。这就是可满足性的来源。 -/

#print axioms PvsNP.SliceFamilyBC2.loop_rounds_le
#print axioms PvsNP.SliceFamilyBC2.loop_found_restricted
#print axioms PvsNP.SliceFamilyBC2.loop_found_restricted_blanks
#print axioms PvsNP.SliceFamilyBC2.loop_homeBlanks_found_full_restricted
#print axioms PvsNP.SliceFamilyBC2.Witness.loop_full
#print axioms PvsNP.SliceFamilyBC2.chainTM_space_le_handoff_restricted
#print axioms PvsNP.SliceFamilyBC2.chainTM_space_le_dT5_restricted
#print axioms PvsNP.SliceFamilyBC2.chainTM_ideal_halted_budget_restricted
#print axioms PvsNP.SliceFamilyBC2.hideal_slot
#print axioms PvsNP.SliceFamilyBC2.hih_slot

end SliceFamilyBC2
end PvsNP
