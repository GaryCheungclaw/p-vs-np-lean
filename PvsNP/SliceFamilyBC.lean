/-
# L79 · `sliceFamilyCorrect_v2` 的 B / C 两槽（`hideal` / `hih`）——**证否**

## 任务与结论（先看结论）

L78 的 `NOTES_L78_V2.md` 与 `SliceFamilyV2.lean` 抬头写：

> 2. `hideal`：理想入口整链 ≤ `|x|^dT5 + dT5` —— **可直接由 L76 `chainTM_space_le_dT5'` 填**
> 3. `hih`：理想入口整链在 `s` 步内停机 —— **可直接由 L76
>    `chainTM_ideal_halted_budget'` 填**（同一套语义见证）

本文件证明：**这条「可填」是错的**。两槽取 L76 那两条定理的见证集**不可满足**：

* `hacc`（每个长度 `m` 的候选都在 `≤ b` 步内干净地停在 **`accept`**）
* `k₀` + `s₀` + `hbody`（**同一个**长度 `m` 的候选 `s₀` 在 `≤ b` 步内停在 **`reject`**）

`B` 是确定性单带机、停机后格局冻结（`TM.step_of_halted` / `TM.run_of_halted`），
所以「在 `accept` 停住」与「在 `reject` 停住」不能同时成立（`hne : B.reject ≠ B.accept`
就够）⇒ `hacc` 与 `hbody` 直接冲突（§2 `hacc_hbody_contradiction`）。

⚠️ 这不是我搬不动见证，是 **L76 的 `hacc` 本身写强了**：真实语义下
`B` 在长度 `m` 的候选上**有接受也有拒绝**（`RejB B y ↔ y ∈ W`，见 `SliceFamilyLang.RejB`），
「全体候选都停 `accept`」对任何非平凡的 `B` 都假。§3 把「见证集不可满足」打包成一条
与 L76 前提块**逐字同形**的定理（`l76_primed_premises_false`），两槽（B、C）共用它。

## 另外交的（真东西，不是空话）

§1 是**口径桥**：`hclean : CleanHaltsPTB B m (b m) 1` 的入口是 `homeBlanks … 1`
（多一格远端空白），L76 的 `hacc`/`hbody` 用 `homeAt`（`= homeBlanks … 0`）。
`Padded`（`only 远端空白不同`）+ `padded_run_state` 把入口搬到 `homeAt`，
**但只能搬「状态」**，搬不动「整条带子逐字相等」。这条桥的结论是

* 状态级：`∃ t ≤ b, state = accept ∨ state = reject`（§1.2）；
* 想收到单独的 `accept`，必须另加「本机上没有任何长度 `m` 的候选落 `reject`」（§1.3）
  —— 而那一条**与 `hbody` 直接互斥**。

所以 `hclean` 能给你的最强结论，恰好差一步；差的这一步不是「再证 20–40 行」能补的，
是 L76 前提形状的问题。

## 修法（写在这里，供下一条线用，不在本文件实施）

把 `hacc` 从

```
∀ bs, |bs| = m → halts-accept bs
```

改成**按下标受限**的两条：

```
hbefore : ∀ k < k₀, ∀ s, incN k 0^m = some s → halts-accept s       -- k₀ 之前的候选：接受
hk₀rej  : halts-reject s₀                                           -- 第 k₀ 个：拒绝
```

机器事实不变（`EnumLoopBlanks.loop_walkPT` / `loop_some_reject_acceptsPT` 本来就是
**tail 泛型 + `CleanHaltsPTB` 入口**，不需要 `hacc`），只是 L76 把「走 `k₀` 轮」的中间
候选一律写成「全体接受」——这是把 `∀ k < k₀` 抬成了 `∀ bs`。
-/

import PvsNP.EnumChainTMHloop

namespace PvsNP
namespace SliceFamilyBC

open PvsNP.EnumLoop

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. 口径桥：`CleanHaltsPTB … 1` ⇒ `homeAt` 上的**状态**账

L76 的见证全用 `homeAt B.start bs`（`= homeBlanks B.start bs 0`），
而 `hclean : CleanHaltsPTB B m (b m) 1` 的入口是 `homeBlanks B.start bs 1`。
两者只差一格远端空白，用 `Padded` 搬。 -/

/-- 「`homeAt`」与「`homeBlanks … 1`」对**任意**候选串都只差远端空白（`EnumChainTM`
只对 `replicate m false` 证过，这里补泛型版）。 -/
theorem homeAt_padded_homeBlanks_any {Q : Type} (q : Q) (bs : List Bool) :
    Padded (homeAt q bs) (homeBlanks q bs 1) := by
  cases bs with
  | nil => exact ⟨rfl, rfl, 0, 1, by simp [homeAt_nil, homeBlanks], by simp [homeAt_nil, homeBlanks]⟩
  | cons b rest => exact PvsNP.EnumChain.homeAt_padded_homeBlanks q b rest

/-- **口径桥（状态级）**：`CleanHaltsPTB` 的「`t` 步内干净停」搬到 `homeAt` 入口。

只能给**状态**账（`accept ∨ reject`）——整条带子未必逐字等于 `homeAt … bs`，
因为 `homeBlanks … 1` 那边多一格远端空白。 -/
theorem cleanHaltsPTB_state_homeAt (B : TM Qb (Option Bool)) (hblank : B.blank = none)
    {m b : ℕ} (h : CleanHaltsPTB B m b 1) {bs : List Bool} (hlen : bs.length = m) :
    ∃ t, t ≤ b ∧
      ((B.run t (homeAt B.start bs)).state = B.accept ∨
        (B.run t (homeAt B.start bs)).state = B.reject) ∧
      (∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
        (B.run i (homeAt B.start bs)).state ≠ B.reject) := by
  obtain ⟨t, ht, hdisj, hsafe⟩ := h bs hlen
  have hpad : Padded (homeAt B.start bs) (homeBlanks B.start bs 1) :=
    homeAt_padded_homeBlanks_any B.start bs
  have hst : ∀ i, (B.run i (homeBlanks B.start bs 1)).state
      = (B.run i (homeAt B.start bs)).state := fun i =>
    padded_run_state B hblank hpad i
  refine ⟨t, ht, ?_, fun i hi => ?_⟩
  · rcases hdisj with hrun | hrun
    · exact Or.inl (by rw [← hst t, hrun, homeBlanks_state_self])
    · exact Or.inr (by rw [← hst t, hrun, homeBlanks_state_self])
  · obtain ⟨h1, h2⟩ := hsafe i hi
    exact ⟨fun hc => h1 ((hst i).trans hc), fun hc => h2 ((hst i).trans hc)⟩

/-- **口径桥（收到 `accept` 的条件版）**：若本机在长度 `m` 的候选上**从不落 `reject`**，
`CleanHaltsPTB` 就给出单独的 `accept`。这正是 `hacc` 需要的那一半 —— 而这一假设与
`hbody`（第 `k₀` 个候选落 `reject`）**直接互斥**。 -/
theorem cleanHaltsPTB_state_accept_of_noRej (B : TM Qb (Option Bool))
    (hblank : B.blank = none) {m b : ℕ} (h : CleanHaltsPTB B m b 1)
    (hnoRej : ∀ (bs : List Bool), bs.length = m →
      ¬ ∃ t, (B.run t (homeBlanks B.start bs 1)).state = B.reject)
    {bs : List Bool} (hlen : bs.length = m) :
    ∃ t, t ≤ b ∧ (B.run t (homeAt B.start bs)).state = B.accept ∧
      (∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
        (B.run i (homeAt B.start bs)).state ≠ B.reject) := by
  obtain ⟨t, ht, hdisj, hsafe⟩ := cleanHaltsPTB_state_homeAt B hblank h hlen
  have hst : ∀ i, (B.run i (homeBlanks B.start bs 1)).state
      = (B.run i (homeAt B.start bs)).state := fun i =>
    padded_run_state B hblank (homeAt_padded_homeBlanks_any B.start bs) i
  rcases hdisj with hacc | hrej
  · exact ⟨t, ht, hacc, hsafe⟩
  · exact absurd ⟨t, (hst t).trans hrej⟩ (hnoRej bs hlen)

/-! ## 2. 硬冲突：`hacc`（全体停 `accept`）与 `hbody`（一个落 `reject`）不能共存

确定性机止于一处：`t ≤ b` 两边都一样，先到的那次停机把之后的格局冻死
（`TM.step_of_halted` / `TM.run_of_halted`），于是两个不同的停机态互斥。 -/

/-- **`hacc` + `hbody` 矛盾**（不需要 `hb`、不需要 `hk₀`，只要 `reject ≠ accept`）。 -/
theorem hacc_hbody_contradiction (B : TM Qb (Option Bool)) (hne : B.reject ≠ B.accept)
    {m b : ℕ}
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        (∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject))
    {s₀ : List Bool} (hs₀len : s₀.length = m) {t : ℕ}
    (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀) : False := by
  obtain ⟨t₁, -, hrun₁, -⟩ := hacc s₀ hs₀len
  have hstate₁ : (B.run t₁ (homeAt B.start s₀)).state = B.accept := by
    rw [hrun₁]; exact homeAt_state_self B.accept s₀
  have hhalt₁ : B.halted (B.run t₁ (homeAt B.start s₀)) := Or.inl hstate₁
  have hstateR : (B.run t (homeAt B.start s₀)).state = B.reject := by
    rw [hbody]; exact homeAt_state_self B.reject s₀
  rcases Nat.le_total t₁ t with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [TM.run_add, TM.run_of_halted B hhalt₁ d] at hstateR
    exact hne (hstateR.symm.trans hstate₁)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [TM.run_add, TM.run_of_halted B (Or.inr hstateR) d] at hstate₁
    exact hne (hstateR.symm.trans hstate₁)

/-! ## 3. 打包：L76 两槽的见证集**不可满足** ⇒ B / C 两槽不可填（证否）

`chainTM_space_le_dT5'` 与 `chainTM_ideal_halted_budget'` 的**前提块逐字相同**
（只有末尾多一条数值 `hs`），所以一条定理同时打掉两槽。 -/

/-- 见证集不可满足：**没有**`(k₀, s₀)` 能让 `hacc` 与 `hbody` 同时站住。 -/
theorem l76_witness_unsat (B : TM Qb (Option Bool)) (hne : B.reject ≠ B.accept)
    (b m : ℕ)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        (∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)) :
    ¬ ∃ (k₀ : ℕ) (s₀ : List Bool) (t : ℕ), k₀ < 2 ^ m ∧
      Count.incN k₀ (List.replicate m false) = some s₀ ∧
      B.run t (homeAt B.start s₀) = homeAt B.reject s₀ := by
  rintro ⟨k₀, s₀, t, -, hinc, hbody⟩
  have hlen : s₀.length = m := by
    have := Count.incN_length k₀ (List.replicate m false) s₀ hinc
    simpa using this
  exact hacc_hbody_contradiction B hne hacc hlen hbody

/-- **L76 的 `'` 版前提块不可满足**：与 `chainTM_space_le_dT5'`（B 槽）和
`chainTM_ideal_halted_budget'`（C 槽）的前提**逐字同形**。

⇒ 那两条定理**只能空真地**使用：任何具体 `B`（`reject ≠ accept`）都给不出这套见证，
所以「`hideal` / `hih` 可直接由 L76 填」是错的，两槽**仍未填**。 -/
theorem l76_primed_premises_false (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (b C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        (∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject))
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : Count.incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) : False :=
  l76_witness_unsat B hne b m hacc ⟨k₀, s₀, t, hk₀, hs₀, hbody⟩

#print axioms PvsNP.SliceFamilyBC.homeAt_padded_homeBlanks_any
#print axioms PvsNP.SliceFamilyBC.cleanHaltsPTB_state_homeAt
#print axioms PvsNP.SliceFamilyBC.cleanHaltsPTB_state_accept_of_noRej
#print axioms PvsNP.SliceFamilyBC.hacc_hbody_contradiction
#print axioms PvsNP.SliceFamilyBC.l76_witness_unsat
#print axioms PvsNP.SliceFamilyBC.l76_primed_premises_false

end SliceFamilyBC
end PvsNP
