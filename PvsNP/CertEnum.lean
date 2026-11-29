import PvsNP.CertSearch
import PvsNP.CountAll
import PvsNP.EnumLoop
import PvsNP.SpaceBoundTM

/-!
# L8 · 证书枚举机（`CertEnum`）—— 段 1/3 的机器层拼装

目标接口在 `PvsNP/CertSearch.lean:154`：`CertSearchable A j q`
（确定性 OTM，空间 `|x|^d+d`、时间 `configCount`，接受 ⟺ 存在长度 `q.eval |x|` 的证书）。

本文件**复用**既有零件，不重造：

* 段 1（计数器）：`Count.countTM`（`Fin 5` / `Option Bool`）已由 `CountAll.count_all` /
  `CountAll.count_at` 证成「走遍 `2^m` 个值、步数 `≤ 2^m(2m+6)`」；本文件补上
  **空间账** `bitCounter_space`（`≤ m+2`，由 `SpaceBoundTM` 的单调性 + 终格局算出）。
* 段 3（枚举循环）：`EnumLoop.loopTM` 已证「找到 → 接受 / 试完 → 拒绝」，
  本文件把它按段 3 的出口名重述，并给出**接受 ⟺ 存在被拒候选**的双向定理。

## 本文件**没有**交付的东西（明写，不假装）

段 4 的无条件 `sliceGapStrictForO_full` **未证**。卡点不是算术，是三处工程/接口缺口，
逐条证据见 `NOTES_L8_CERTENUM.md`：

1. **内层验证器不是 `Option Bool` 机器**：`enumDecider j : OTM (Fin k) (Fin m)`，
   字母表任意；`loopTM` 固定吃 `TM _ (Option Bool)`。仓库无字母表编码桥。
2. **`loop_found` 的 `hacc` 对见证候选本身也要求「接受」**，与 `hbody`（同候选拒绝）
   矛盾 —— 该定理对**可满足实例**不可用（**旧库缺陷**，不是我的假设）。本文件 §3
   给出修好的前缀版 `certEnum_run_found`（只要求见证之前的候选接受）。
3. **输入打印机缺失**：`chainTM` 的入口是 `encInput (q.eval |x|) tab (0^m)`，
   把真实 `x` 变成这个入口的机器（算 `q.eval |x|` 并写一元块）不存在
   （`LenPrinter.lenPrinter` 只打印 `|x|`；`EnumChainFull.lean:19` 同样点名这条）。

零 sorry / 零 admit。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## 段 1：`m` 位二进制计数器 -/

/-- 段 1 的机器：`m` 位二进制计数器（低位在头下、向右进位，溢出落 `Fin 5` 的 4 号态）。 -/
abbrev bitCounterTM : TM (Fin 5) (Option Bool) := Count.countTM

/-- 计数器初格局：「在家」—— 左边一格空白、头在最低位、`m` 个 0。 -/
abbrev bitCounterInit (m : ℕ) : Cfg (Fin 5) (Option Bool) :=
  Count.st1 (Count.pack (List.replicate m false))

/-- 溢出停机格局：`m` 格全 0，高位多出一格空白（空间恰 `m+2`）。 -/
abbrev bitCounterOverflowCfg (m : ℕ) : Cfg (Fin 5) (Option Bool) :=
  ⟨4, List.replicate m (some false) ++ [none], none, []⟩

/-- **段 1 出口（步数 + 溢出）**：从全 0 出发，`≤ 2^m·(2m+6)` 步后计数器溢出停机
（这是「走完 `2^m` 个值」的机器层形态）。 -/
theorem bitCounter_run (m : ℕ) :
    ∃ K, K ≤ 2 ^ m * (2 * m + 6) ∧
      bitCounterTM.run K (bitCounterInit m) = bitCounterOverflowCfg m :=
  Count.count_all m

/-- **段 1 出口（第 `k` 个值）**：`k < 2^m` 时第 `k` 个候选可达，步数 `≤ k(2m+6)`。 -/
theorem bitCounter_at (m k : ℕ) (hk : k < 2 ^ m) :
    ∃ (s : List Bool) (K : ℕ), Count.b2n s = k ∧ s.length = m ∧ K ≤ k * (2 * m + 6) ∧
      bitCounterTM.run K (bitCounterInit m) = Count.st1 (Count.pack s) :=
  Count.count_at m k hk

/-- **段 1 出口（枚举完备）**：每个长度 `m` 的位串都会被计数器走到。 -/
theorem bitCounter_enum_complete (m : ℕ) (s : List Bool) (hs : s.length = m) :
    ∃ K, K ≤ Count.b2n s * (2 * m + 6) ∧
      bitCounterTM.run K (bitCounterInit m) = Count.st1 (Count.pack s) := by
  have hk : Count.b2n s < 2 ^ m := by
    have h := Count.b2n_lt s
    rw [hs] at h
    exact h
  obtain ⟨s', K, hval, hlen, hK, hrun⟩ := Count.count_at m (Count.b2n s) hk
  have hss : s' = s := Count.b2n_inj s' s (by rw [hlen, hs]) hval
  rw [hss] at hrun
  exact ⟨K, hK, hrun⟩

/-- **段 1 出口（空间）**：全程空间 `≤ m+2`。

证明只用「空间沿时间单调」：溢出终格局的带长恰 `m+2`（`m+1` 个写过的格 + 1 格空白），
故它之前每一步都装得下。这是整台枚举机空间账的地基（「加一不涨空间」）。 -/
theorem bitCounter_space (m K : ℕ)
    (hK : bitCounterTM.run K (bitCounterInit m) = bitCounterOverflowCfg m)
    {t : ℕ} (ht : t ≤ K) : (bitCounterTM.run t (bitCounterInit m)).space ≤ m + 2 := by
  have hfin : (bitCounterTM.run K (bitCounterInit m)).space ≤ m + 2 := by
    rw [hK]
    simp [Cfg.space]
  exact run_space_le_of_final bitCounterTM (bitCounterInit m) hfin t ht

/-! ## 段 3：枚举循环（`loopTM`）—— 前缀版「找到 ⇒ 接受」修复

旧库 `EnumLoop.loop_found` / `SpaceBoundTM.loopTM_found_halt_space` 的 `hacc` 对**见证候选
本身**也要求「接受」，与 `hbody`（同候选拒绝）矛盾（`hne` + 停机态吸收），故对可满足实例
不可用。下面把 `hacc` 缩到前缀 `k < K₀`：证明只对前 `k₀` 轮用假设，见证那一轮用 `hbody`。 -/

variable {Qb : Type} [DecidableEq Qb]

/-- 段 3 的机器名：外层枚举循环。 -/
abbrev certEnumTM (B : TM Qb (Option Bool)) : TM (Qb ⊕ Fin 6) (Option Bool) :=
  EnumLoop.loopTM B

/-- 段 3 的初格局：内层机起点 + `m` 位全 0 候选。 -/
abbrev certEnumInit (B : TM Qb (Option Bool)) (m : ℕ) : Cfg (Qb ⊕ Fin 6) (Option Bool) :=
  EnumLoop.homeAt (Sum.inl B.start) (List.replicate m false)

/-- **内层机预算接口（前缀形）**：第 `k` 个候选（`k < K₀`）上，内层机 `≤ b` 步**干净接受**。
「干净」= 出口带子逐字回入口、只换状态；之前不碰停机态。 -/
def InnerAcceptPrefix (B : TM Qb (Option Bool)) (b m K₀ : ℕ) : Prop :=
  ∀ (k : ℕ), k < K₀ → ∀ s : List Bool, s.length = m →
    Count.incN k (List.replicate m false) = some s →
      ∃ t, t ≤ b ∧ B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.accept s ∧
        ∀ i < t, (B.run i (EnumLoop.homeAt B.start s)).state ≠ B.accept ∧
          (B.run i (EnumLoop.homeAt B.start s)).state ≠ B.reject

/-- **前缀可达性**：只假设前 `K₀` 个候选都干净接受，就能把第 `k ≤ K₀` 个候选走到，
步数 `≤ k(b+2m+7)`，沿途不停机。 -/
theorem certEnum_run_prefix (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (b m K₀ : ℕ) (hacc : InnerAcceptPrefix B b m K₀) :
    ∀ k ≤ K₀, ∀ s : List Bool, Count.incN k (List.replicate m false) = some s →
      ∃ K, K ≤ k * (b + 2 * m + 7) ∧
        (EnumLoop.loopTM B).run K (certEnumInit B m) = EnumLoop.homeAt (Sum.inl B.start) s ∧
        ∀ i < K, ¬(EnumLoop.loopTM B).halted ((EnumLoop.loopTM B).run i (certEnumInit B m)) := by
  intro k
  induction k with
  | zero =>
    intro _ s hs
    have hs' : s = List.replicate m false := by
      simpa [Count.incN] using hs.symm
    subst hs'
    exact ⟨0, by simp, rfl, by intro i hi; omega⟩
  | succ k ih =>
    intro hk s hs
    simp only [Count.incN, Option.bind_eq_bind] at hs
    cases h' : Count.incN k (List.replicate m false) with
    | none => simp [h'] at hs
    | some mid =>
      simp only [h', Option.bind_some] at hs
      obtain ⟨K1, hK1, hrun1, hsafe1⟩ := ih (by omega) mid h'
      have hlen : mid.length = m := by
        have h := Count.incN_length k (List.replicate m false) mid h'
        simpa using h
      obtain ⟨t, ht, hbody, hsafe⟩ := hacc k (by omega) mid hlen h'
      obtain ⟨k₁, hk₁, hround⟩ := EnumLoop.loop_round B mid s hs
      rw [hlen] at hk₁
      have hbound : t + 1 + k₁ ≤ b + 2 * m + 7 := by omega
      refine ⟨K1 + (t + 1 + k₁), ?_, ?_, ?_⟩
      · calc K1 + (t + 1 + k₁) ≤ k * (b + 2 * m + 7) + (b + 2 * m + 7) := by omega
          _ = (k + 1) * (b + 2 * m + 7) := by ring
      · rw [TM.run_add, hrun1]
        exact EnumLoop.loop_round_full B hblank mid s t k₁ hbody hsafe hround
      · refine EnumLoop.not_halted_run_add (EnumLoop.loopTM B) hsafe1 ?_
        intro i hi
        rw [hrun1]
        exact EnumLoop.loop_round_nonhalt B hblank mid s t k₁ hbody hsafe hround i hi

/-- **找到见证 ⇒ 本机接受（前缀版，前提可满足）**：第 `k₀ < K₀` 个候选上内层机拒绝，
则 `certEnumTM` 在该轮接受，步数 `≤ k₀(b+2m+7) + b + 1`，之前不停机。 -/
theorem certEnum_run_found (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (b m K₀ : ℕ) (hacc : InnerAcceptPrefix B b m K₀)
    {k₀ : ℕ} (hk₀ : k₀ < K₀) {s₀ : List Bool}
    (hs₀ : Count.incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (EnumLoop.homeAt B.start s₀) = EnumLoop.homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (EnumLoop.homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (EnumLoop.homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ k₀ * (b + 2 * m + 7) + b + 1 ∧
      (EnumLoop.loopTM B).run K (certEnumInit B m) = EnumLoop.homeAt (Sum.inr 4) s₀ ∧
      ∀ i < K, ¬(EnumLoop.loopTM B).halted ((EnumLoop.loopTM B).run i (certEnumInit B m)) := by
  obtain ⟨K1, hK1, hrun1, hsafe1⟩ := certEnum_run_prefix B hblank b m K₀ hacc k₀ (le_of_lt hk₀) s₀ hs₀
  refine ⟨K1 + (t + 1), by omega, ?_, ?_⟩
  · rw [TM.run_add, hrun1]
    exact EnumLoop.loop_round_full_reject B hblank hne s₀ t hbody hsafe
  · refine EnumLoop.not_halted_run_add (EnumLoop.loopTM B) hsafe1 ?_
    intro i hi
    rw [hrun1]
    exact EnumLoop.loop_head_nonhalt_reject B hblank s₀ t hbody hsafe i hi

/-- **全部试完 ⇒ 本机拒绝（穷尽出口）**：`2^m` 个候选上内层机全接受则计数器溢出、本机拒绝。 -/
theorem certEnum_run_exhausted (B : TM Qb (Option Bool)) (hblank : B.blank = none) (b m : ℕ)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (EnumLoop.homeAt B.start bs) = EnumLoop.homeAt B.accept bs ∧
        ∀ i < t, (B.run i (EnumLoop.homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (EnumLoop.homeAt B.start bs)).state ≠ B.reject) :
    ∃ K, K ≤ (2 ^ m - 1) * (b + 2 * m + 7) + b + 1 + (m + 1) ∧
      (EnumLoop.loopTM B).run K (certEnumInit B m) =
        ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none, []⟩ ∧
      ∀ i < K, ¬(EnumLoop.loopTM B).halted ((EnumLoop.loopTM B).run i (certEnumInit B m)) :=
  EnumLoop.loop_none B hblank b m hacc

/-- **反向：本机停在接受态 ⇒ 某个候选上内层机拒绝**（见证不是编的）。 -/
theorem certEnum_accepts_only_on_witness (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (m : ℕ) (hc : EnumLoop.CleanHalts B m) {K : ℕ} {s : List Bool}
    (hK : (EnumLoop.loopTM B).run K (certEnumInit B m) = EnumLoop.homeAt (Sum.inr 4) s) :
    ∃ (k t : ℕ), k < 2 ^ m ∧ Count.incN k (List.replicate m false) = some s ∧
      B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s :=
  EnumLoop.loop_accepts_only_on_reject B hblank hne hsA hsR m hc hK

/-! ## 段 4 的语义核心：本机接受 ⟺ 存在被拒候选

段 4 的机器层（OTM + 输入打印机 + 字母表桥）没有交付（缺口 A/D），
但**语义这一步**可以证：给定内层机的「干净 + 有预算」接口，
`certEnumTM` 接受 ⟺ 存在长度 `m` 的候选被内层机拒绝。
这正是 `CertSearchable` 要的「接受 ⟺ 存在证书」在 TM 层的原样。 -/

/-- 第 `k` 个候选（`k < 2^m`）；越界返回 `[]`（本文件只在界内使用）。 -/
noncomputable def cand (m k : ℕ) : List Bool :=
  if h : k < 2 ^ m then Classical.choose (Count.enum_candidates m k h) else []

theorem cand_inc {m k : ℕ} (hk : k < 2 ^ m) :
    Count.incN k (List.replicate m false) = some (cand m k) := by
  unfold cand
  rw [dif_pos hk]
  exact (Classical.choose_spec (Count.enum_candidates m k hk)).1

theorem cand_len {m k : ℕ} (hk : k < 2 ^ m) : (cand m k).length = m := by
  unfold cand
  rw [dif_pos hk]
  exact (Classical.choose_spec (Count.enum_candidates m k hk)).2.2

theorem cand_surj {m : ℕ} {bs : List Bool} (hlen : bs.length = m) :
    ∃ k, k < 2 ^ m ∧ cand m k = bs := by
  have hlt : Count.b2n bs < 2 ^ m := by
    have h := Count.b2n_lt bs
    rwa [hlen] at h
  refine ⟨Count.b2n bs, hlt, ?_⟩
  obtain ⟨s, hs, hval, hsl⟩ := Count.enum_candidates m (Count.b2n bs) hlt
  have hinj : some s = some (cand m (Count.b2n bs)) := hs.symm.trans (cand_inc hlt)
  have hsc : s = cand m (Count.b2n bs) := Option.some.inj hinj
  have h1 : Count.b2n (cand m (Count.b2n bs)) = Count.b2n bs := by rw [← hsc]; exact hval
  refine Count.b2n_inj (cand m (Count.b2n bs)) bs ?_ h1
  rw [cand_len hlt, hlen]

/-- 「内层机在候选 `bs` 上拒绝」：存在某时刻停在拒绝态。 -/
def Rejects (B : TM Qb (Option Bool)) (bs : List Bool) : Prop :=
  ∃ t, B.run t (EnumLoop.homeAt B.start bs) = EnumLoop.homeAt B.reject bs

/-- **内层机的干净停机 + 预算**：每个 `m` 位候选在 `≤ b` 步**首次**停机，
停在接受或拒绝、带子逐字回原位。 -/
def InnerCleanBudget (B : TM Qb (Option Bool)) (b m : ℕ) : Prop :=
  ∀ bs : List Bool, bs.length = m →
    ∃ t, t ≤ b ∧
      (B.run t (EnumLoop.homeAt B.start bs) = EnumLoop.homeAt B.accept bs ∨
       B.run t (EnumLoop.homeAt B.start bs) = EnumLoop.homeAt B.reject bs) ∧
      ∀ i < t, (B.run i (EnumLoop.homeAt B.start bs)).state ≠ B.accept ∧
        (B.run i (EnumLoop.homeAt B.start bs)).state ≠ B.reject

/-- `InnerCleanBudget` ⇒ 旧接口 `CleanHalts`。 -/
theorem cleanHalts_of_innerCleanBudget {B : TM Qb (Option Bool)} {b m : ℕ}
    (h : InnerCleanBudget B b m) : EnumLoop.CleanHalts B m := by
  intro bs hlen
  obtain ⟨t, -, hstop, hsafe⟩ := h bs hlen
  exact ⟨t, hstop, hsafe⟩

/-- **首次停机就是终局**：若某时刻拒绝、且 `t` 之前无停机，则 `t` 时刻也拒绝。 -/
theorem first_halt_reject {B : TM Qb (Option Bool)} {bs : List Bool} {t : ℕ}
    (hsafe : ∀ i < t, (B.run i (EnumLoop.homeAt B.start bs)).state ≠ B.accept ∧
      (B.run i (EnumLoop.homeAt B.start bs)).state ≠ B.reject)
    (hstop : B.run t (EnumLoop.homeAt B.start bs) = EnumLoop.homeAt B.accept bs ∨
      B.run t (EnumLoop.homeAt B.start bs) = EnumLoop.homeAt B.reject bs)
    {t' : ℕ} (hrej : B.run t' (EnumLoop.homeAt B.start bs) = EnumLoop.homeAt B.reject bs) :
    B.run t (EnumLoop.homeAt B.start bs) = EnumLoop.homeAt B.reject bs := by
  rcases Nat.lt_or_ge t' t with hlt | hge
  · exfalso
    have h1 := (hsafe t' hlt).2
    rw [hrej] at h1
    exact h1 (EnumLoop.homeAt_state_self B.reject bs)
  · have hhalt : B.halted (B.run t (EnumLoop.homeAt B.start bs)) := by
      rcases hstop with h | h
      · exact Or.inl (by rw [h]; exact EnumLoop.homeAt_state_self B.accept bs)
      · exact Or.inr (by rw [h]; exact EnumLoop.homeAt_state_self B.reject bs)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [TM.run_add, TM.run_of_halted B hhalt d] at hrej
    exact hrej

/-- **语义出口（TM 层）**：`certEnumTM` 接受 ⟺ 存在长度 `m` 的被拒候选。

证明两个方向：
* ⇒：`certEnum_accepts_only_on_witness` 直接给出见证（其长度由 `incN_length`）；
* ⇐：取**最小**被拒候选 `k₀`，其之前的候选都只能干净接受（否则更早就被拒），
  于是 `certEnum_run_found` 的前缀假设成立。 -/
theorem certEnum_accepts_iff_exists_reject (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (b m : ℕ) (hclean : InnerCleanBudget B b m) :
    (∃ (K : ℕ) (s : List Bool),
        (EnumLoop.loopTM B).run K (certEnumInit B m) = EnumLoop.homeAt (Sum.inr 4) s)
      ↔ ∃ bs : List Bool, bs.length = m ∧ Rejects B bs := by
  constructor
  · rintro ⟨K, s, hK⟩
    obtain ⟨k, t, hk, hinc, hbody⟩ :=
      certEnum_accepts_only_on_witness B hblank hne hsA hsR m
        (cleanHalts_of_innerCleanBudget hclean) hK
    have hlen : s.length = m := by
      have := Count.incN_length k (List.replicate m false) s hinc
      simpa using this
    exact ⟨s, hlen, t, hbody⟩
  · rintro ⟨bs, hlen, t', hrej⟩
    classical
    -- 被拒候选的编号
    have hex : ∃ k, k < 2 ^ m ∧ Rejects B (cand m k) := by
      obtain ⟨k, hk, hc⟩ := cand_surj hlen
      exact ⟨k, hk, by rw [hc]; exact ⟨t', hrej⟩⟩
    set k₀ := Nat.find hex with hk₀def
    have hspec : k₀ < 2 ^ m ∧ Rejects B (cand m k₀) := Nat.find_spec hex
    have hmin : ∀ j < k₀, ¬(j < 2 ^ m ∧ Rejects B (cand m j)) :=
      fun j hj => Nat.find_min hex hj
    -- 前缀：k < k₀ 的候选都干净接受
    have hpre : InnerAcceptPrefix B b m k₀ := by
      intro k hk s hslen hinc
      have hk2 : k < 2 ^ m := lt_trans hk hspec.1
      have hsc : cand m k = s := by
        have : some (cand m k) = some s := (cand_inc hk2).symm.trans hinc
        exact Option.some.inj this
      obtain ⟨t, ht, hstop, hsafe⟩ := hclean s hslen
      rcases hstop with hacc | hrej'
      · exact ⟨t, ht, hacc, hsafe⟩
      · exfalso
        exact hmin k hk ⟨hk2, by rw [hsc]; exact ⟨t, hrej'⟩⟩
    -- 见证那一轮：hclean 的首次停机必是拒绝
    obtain ⟨t, ht, hstop, hsafe⟩ := hclean (cand m k₀) (cand_len hspec.1)
    obtain ⟨t'', hrej''⟩ := hspec.2
    have hbody : B.run t (EnumLoop.homeAt B.start (cand m k₀))
        = EnumLoop.homeAt B.reject (cand m k₀) :=
      first_halt_reject hsafe hstop hrej''
    obtain ⟨K1, -, hrun1, -⟩ :=
      certEnum_run_prefix B hblank b m k₀ hpre k₀ (le_refl k₀) (cand m k₀) (cand_inc hspec.1)
    exact ⟨K1 + (t + 1), cand m k₀,
      by rw [TM.run_add, hrun1]
         exact EnumLoop.loop_round_full_reject B hblank hne (cand m k₀) t hbody hsafe⟩

/-- **段 3 的完整机器账**：内层机干净 + 有预算 ⇒ 枚举机必在
`2^m(b+2m+7)+b+m+2` 步内停机，且全程空间 `≤ m+2`（两出口都算）。

这条把 `CertSearchable` 要的三件事（停机 / 空间 / 语义）里的前两件在 TM 层交齐：
语义由 `certEnum_accepts_iff_exists_reject` 给。 -/
theorem certEnum_halts_space (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (b m : ℕ) (hclean : InnerCleanBudget B b m) :
    ∃ K, K ≤ 2 ^ m * (b + 2 * m + 7) + b + m + 2 ∧
      (EnumLoop.loopTM B).halted ((EnumLoop.loopTM B).run K (certEnumInit B m)) ∧
      ∀ i ≤ K, ((EnumLoop.loopTM B).run i (certEnumInit B m)).space ≤ m + 2 := by
  classical
  by_cases hex : ∃ bs : List Bool, bs.length = m ∧ Rejects B bs
  · -- 找到分支：最小被拒候选
    obtain ⟨bs, hlen, t', hrej⟩ := hex
    have hexk : ∃ k, k < 2 ^ m ∧ Rejects B (cand m k) := by
      obtain ⟨k, hk, hc⟩ := cand_surj hlen
      exact ⟨k, hk, by rw [hc]; exact ⟨t', hrej⟩⟩
    set k₀ := Nat.find hexk with hk₀def
    have hspec : k₀ < 2 ^ m ∧ Rejects B (cand m k₀) := Nat.find_spec hexk
    have hmin : ∀ j < k₀, ¬(j < 2 ^ m ∧ Rejects B (cand m j)) :=
      fun j hj => Nat.find_min hexk hj
    have hpre : InnerAcceptPrefix B b m k₀ := by
      intro k hk s hslen hinc
      have hk2 : k < 2 ^ m := lt_trans hk hspec.1
      have hsc : cand m k = s := by
        have : some (cand m k) = some s := (cand_inc hk2).symm.trans hinc
        exact Option.some.inj this
      obtain ⟨t, ht, hstop, hsafe⟩ := hclean s hslen
      rcases hstop with hacc | hrej'
      · exact ⟨t, ht, hacc, hsafe⟩
      · exact absurd ⟨hk2, by rw [hsc]; exact ⟨t, hrej'⟩⟩ (hmin k hk)
    obtain ⟨t, ht, hstop, hsafe⟩ := hclean (cand m k₀) (cand_len hspec.1)
    obtain ⟨t'', hrej''⟩ := hspec.2
    have hbody : B.run t (EnumLoop.homeAt B.start (cand m k₀))
        = EnumLoop.homeAt B.reject (cand m k₀) :=
      first_halt_reject hsafe hstop hrej''
    obtain ⟨K1, hK1, hrun1, hsafe1⟩ :=
      certEnum_run_prefix B hblank b m k₀ hpre k₀ (le_refl k₀) (cand m k₀) (cand_inc hspec.1)
    have hpos : 0 < 2 ^ m := pow_pos (by decide) m
    refine ⟨K1 + (t + 1), by nlinarith, ?_, ?_⟩
    · rw [TM.run_add, hrun1,
        EnumLoop.loop_round_full_reject B hblank hne (cand m k₀) t hbody hsafe]
      exact Or.inl (EnumLoop.homeAt_state_self (Sum.inr 4) (cand m k₀))
    · have hfin : ((EnumLoop.loopTM B).run (K1 + (t + 1)) (certEnumInit B m)).space ≤ m + 2 := by
        rw [TM.run_add, hrun1]
        have h1 : ((EnumLoop.loopTM B).run (t + 1)
            (EnumLoop.homeAt (Sum.inl B.start) (cand m k₀))).space
            ≤ (cand m k₀).length + 2 := by
          rw [EnumLoop.loop_round_full_reject B hblank hne (cand m k₀) t hbody hsafe]
          exact homeAt_space_le (Sum.inr 4) (cand m k₀)
        rw [cand_len hspec.1] at h1
        exact h1
      exact run_space_le_of_final (EnumLoop.loopTM B) _ hfin
  · -- 穷尽分支：所有候选干净接受
    push_neg at hex
    have hacc : ∀ (bs : List Bool), bs.length = m →
        ∃ t, t ≤ b ∧ B.run t (EnumLoop.homeAt B.start bs) = EnumLoop.homeAt B.accept bs ∧
          ∀ i < t, (B.run i (EnumLoop.homeAt B.start bs)).state ≠ B.accept ∧
            (B.run i (EnumLoop.homeAt B.start bs)).state ≠ B.reject := by
      intro bs hlen
      obtain ⟨t, ht, hstop, hsafe⟩ := hclean bs hlen
      rcases hstop with hacc | hrej'
      · exact ⟨t, ht, hacc, hsafe⟩
      · exact absurd ⟨t, hrej'⟩ (hex bs hlen)
    obtain ⟨K, hK, hrun, -⟩ := certEnum_run_exhausted B hblank b m hacc
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    refine ⟨K, by nlinarith [Nat.sub_le (2 ^ m) 1], ?_, ?_⟩
    · rw [hrun]
      exact Or.inr rfl
    · have hfin : ((EnumLoop.loopTM B).run K (certEnumInit B m)).space ≤ m + 2 := by
        rw [hrun]
        simp [Cfg.space]
      exact run_space_le_of_final (EnumLoop.loopTM B) _ hfin

end PvsNP

#print axioms PvsNP.bitCounter_run
#print axioms PvsNP.bitCounter_at
#print axioms PvsNP.bitCounter_enum_complete
#print axioms PvsNP.bitCounter_space
#print axioms PvsNP.certEnum_run_prefix
#print axioms PvsNP.certEnum_run_found
#print axioms PvsNP.certEnum_run_exhausted
#print axioms PvsNP.certEnum_accepts_only_on_witness
#print axioms PvsNP.cand_inc
#print axioms PvsNP.certEnum_accepts_iff_exists_reject
#print axioms PvsNP.certEnum_halts_space
