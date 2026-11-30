import PvsNP.EnumChainTMClose

/-!
# L76：把 `hloop` / `hnr` / `hch` 从「接口前提」变成「定理」

`NOTES_L75_CLOSETM.md` §3 的 `chainTM_space_le_handoff` / `chainTM_ideal_halted_budget`
对**泛型 `B`** 收三条前提：

* `hloop : ∀ i ≤ K, space ≤ m + 3`（枚举段全程格数）；
* `hnr   : ∀ i < K, state ≠ reject`（枚举段在 `K` 之前不落拒绝）；
* `hch   : halted (run K)`（枚举段第 `K` 步停）。

本文件证明这三条**不是新机器事实**，而是 `EnumLoop.loop_found_poly` 的直接推论：

* `loop_found_poly` 的结论里已经有「`∀ i < K, ¬ halted (run i)`」——**没有任何拒绝/接受
  早停**。由 `TM.halted` 的定义 `state = accept ∨ state = reject`，「不停机」立刻给出
  `state ≠ reject`（即 `hnr`）。
* 同一条的 `run K = homeAt (Sum.inr 4) s₀` 给出停机（`hch`）。
* 终点格数 `homeAt_space_le (Sum.inr 4) s₀` 给 `≤ m + 2`，再用
  `run_space_le_of_final`（单调性）抬成「`0..K` 全程」；经 `padded_space_run` +
  `homeBlanks_rep_slack` 从 `homeAt` 搬到 `homeBlanks … 1`，就是 `≤ m + 3`（即 `hloop`）。

所以对**任意** `B`（只要它满足 `hacc` 那套「每候选 `≤ b` 步、干净停机」接口），三条
前提**可满足**，并且 `K` 还有一个多项式上界 `2^m · (C · m^D)`——于是整链的步数预算
`N := (2m+2)+1+(2^m·(C·m^D))` 也是**显式**的，不用再对 `K` 存在量化。

## 三条各来自哪

| 前提 | 来源 | 逐字出处 |
|---|---|---|
| `hnr` | `loop_found_poly` 的 `∀ i < K, ¬ halted` | `EnumLoop.lean:1159` |
| `hch` | `loop_found_poly` 的 `run K = homeAt (Sum.inr 4) s₀` | 同上 |
| `hloop` | `homeAt_space_le` + `run_space_le_of_final` + `padded_space_run` | `SpaceBoundTM.lean:218`、`:162`、`EnumChainTM.lean:170` |

`1 ≤ m` 一次都没用：`homeAt_padded_homeBlanks_rep` 对 `m = 0` 也成立（见其 `zero` 分支），
`homeAt_space_le` / `padded_space_run` 也不假设非空。**本文件的三条前提对 `m = 0` 同样成立**；
`hm : 1 ≤ m` 只在搬进 `chainTM_*` 时才需要（那是 `stripTM` / `replicate_false_cons` 的账，
属 L75 的范围）。

## 还欠什么

* `hl`（`l ≠ []`）、`htab`（编码形状）、`hPsp`（`hacc` 的上游「多项式可判定」）、
  `hclean`（`B` 干净停机=`InnerOK`）都是**别的线**的输入，本文件不动。
* `m = 0` 那支的整链账在 `NOTES_L72_FRONT0.md`（零预算前端），不在本文件。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace EnumChain

open PvsNP.EnumLoop
open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. 枚举段的「完整三合一」：停机 + 全程空间 + 之前不停

这一条就是 `loop_homeBlanks_found_space` 的**加强版**：多加一条「`i < K` 都不停机」。
证明只比原版多一步：把 `loop_found_poly` 的 `¬ halted` 经 `padded_halted_iff` 搬到
`homeBlanks … 1` 入口。 -/

/-- **枚举段找到见证的完整账（`homeBlanks … 1` 入口）**：
存在 `K ≤ 2^m·(C·m^D)`，使得

1. `loopTM B` 第 `K` 步停在 `homeBlanks … 1` 入口上（`hch`）；
2. `0..K` 全程格数 `≤ m + 3`（`hloop`）；
3. `i < K` 都不停机 —— 由 `TM.halted = (state = accept ∨ state = reject)` 直接给
   `state ≠ reject`（`hnr`）。 -/
theorem loop_homeBlanks_found_full (B : TM Qb (Option Bool))
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (b m C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : Count.incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∃ K, K ≤ 2 ^ m * (C * m ^ D) ∧
      (loopTM B).halted ((loopTM B).run K
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)) ∧
      (∀ i ≤ K, ((loopTM B).run i
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 3) ∧
      (∀ i < K, ¬ (loopTM B).halted ((loopTM B).run i
        (homeBlanks (Sum.inl B.start) (List.replicate m false) 1))) := by
  obtain ⟨K, hK, hrun, hnh⟩ :=
    loop_found_poly B hblank hne b m C D hb hacc hk₀ hs₀ ht hbody hsafe
  -- `homeAt` 入口的三笔账
  have hhaltAt : (loopTM B).halted
      ((loopTM B).run K (homeAt (Sum.inl B.start) (List.replicate m false))) := by
    rw [hrun]; exact Or.inl (homeAt_state_self _ _)
  have hlen : s₀.length = m := by
    have := Count.incN_length k₀ (List.replicate m false) s₀ hs₀
    simpa using this
  have hfinAt : ((loopTM B).run K
      (homeAt (Sum.inl B.start) (List.replicate m false))).space ≤ m + 2 := by
    rw [hrun]
    have h2 := homeAt_space_le (Sum.inr 4 : Qb ⊕ Fin 6) s₀
    omega
  have hspAt : ∀ i ≤ K, ((loopTM B).run i
      (homeAt (Sum.inl B.start) (List.replicate m false))).space ≤ m + 2 :=
    PvsNP.run_space_le_of_final (loopTM B) _ hfinAt
  -- 搬到 `homeBlanks … 1`
  have hpad := homeAt_padded_homeBlanks_rep (Q := Qb ⊕ Fin 6) (Sum.inl B.start) m
  refine ⟨K, hK,
    (padded_halted_iff (loopTM B) (loopTM_blank B) hpad K).2 hhaltAt, ?_, ?_⟩
  · intro i hi
    have hslack := padded_space_run (loopTM B) (loopTM_blank B) hpad i
    have hsl := homeBlanks_rep_slack (Q := Qb ⊕ Fin 6) (Sum.inl B.start) m
    have h1 := hspAt i hi
    omega
  · intro i hi
    exact fun h => hnh i hi ((padded_halted_iff (loopTM B) (loopTM_blank B) hpad i).1 h)

/-- **「之前不停机」⇒「之前不落拒绝」**：`TM.halted` 是 `state = accept ∨ state = reject`，
所以不停机直接给出 `state ≠ reject`（这正是不用再假设 `hnr` 的原因）。 -/
theorem loop_noHalt_state_ne_reject (B : TM Qb (Option Bool)) {m K : ℕ}
    (hnh : ∀ i < K, ¬ (loopTM B).halted ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1))) :
    ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state
        ≠ (loopTM B).reject := by
  intro i hi h
  exact hnh i hi (Or.inr h)

/-- 同一条的 `homeAt` 入口版（下游有时只在 `homeAt` 上有 `¬ halted`）。 -/
theorem loop_noHalt_state_ne_reject_homeAt (B : TM Qb (Option Bool)) {m K : ℕ}
    (hnh : ∀ i < K, ¬ (loopTM B).halted
      ((loopTM B).run i (homeAt (Sum.inl B.start) (List.replicate m false)))) :
    ∀ i < K, ((loopTM B).run i
      (homeAt (Sum.inl B.start) (List.replicate m false))).state
        ≠ (loopTM B).reject := by
  intro i hi h
  exact hnh i hi (Or.inr h)

/-! ## 2. `hideal` 槽：无 `hloop` / `hnr` / `hch` 的整链空间账

`L75` 的 `chainTM_space_le_handoff` 收 `hloop`/`hnr`/`hch` + 一个自由步数 `N`。
这里全换成**语义输入**（`hacc`、见证 `k₀`、`hbody`、`hsafe`）：`K` 由 §1 现造，
步数 `N` 由 `K` 的多项式上界**显式**给出。 -/

/-- **`hideal` 的零前提版**：只假设内层机 `B` 的「每候选 `≤ b` 步、干净停机」接口
与「第 `k₀` 个候选被拒」，则整链从理想入口出发 `0..s` 全程装得进 `Bsp0`
（`s` 任意；`Bsp0` 只要装得下 `2·(|x|+1)`）。 -/
theorem chainTM_space_le_handoff' (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (b C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : Count.incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject)
    {s Bsp0 : ℕ}
    (hB : 2 * ((encInput m (l.flatMap CodeBits.unary)
        (List.replicate m false)).length + 1) ^ 1 ≤ Bsp0) :
    ∀ i ≤ s, ((chainTM B l.length).run i
        ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
      ≤ Bsp0 := by
  obtain ⟨K, hK, hhalt, hsp, hnh⟩ :=
    loop_homeBlanks_found_full B hblank hne b m C D hb hacc hk₀ hs₀ ht hbody hsafe
  have hnr := loop_noHalt_state_ne_reject B hnh
  -- 步数预算：`N := (2m+2)+1+(2^m·(C·m^D))`，`K` 装得下
  have hKN : (2 * m + 2) + 1 + K ≤ (2 * m + 2) + 1 + (2 ^ m * (C * m ^ D)) := by
    omega
  exact chainTM_space_le_handoff B m hm l hl a as htab
    (K := K) (N := (2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))) (s := s) (Bsp0 := Bsp0)
    hsp hnr hhalt hKN hB

/-! ## 3. `hhalt` 槽：无 `hloop` / `hnr` / `hch` 的停机账 -/

/-- **`hhalt` 的零前提版**：同 §2 的语义输入，整链在
`s ≥ (m+1)+(l.sum+l.length)+1+((2m+2)+1+(2^m·(C·m^D)))` 步内已经停下。 -/
theorem chainTM_ideal_halted_budget' (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (b C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : Count.incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject)
    {s : ℕ}
    (hs : (m + 1) + (l.sum + l.length) + 1
        + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))) ≤ s) :
    (chainTM B l.length).halted
      ((chainTM B l.length).run s
        ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))) := by
  obtain ⟨K, hK, hhalt, -, hnh⟩ :=
    loop_homeBlanks_found_full B hblank hne b m C D hb hacc hk₀ hs₀ ht hbody hsafe
  have hnr := loop_noHalt_state_ne_reject B hnh
  have hKN : (2 * m + 2) + 1 + K ≤ (2 * m + 2) + 1 + (2 ^ m * (C * m ^ D)) := by
    omega
  have hs' : (m + 1) + (l.sum + l.length) + 1
      + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))) ≤ s := hs
  exact chainTM_ideal_halted_budget B m hm l hl a as htab
    (K := K) (N := (2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))) (s := s)
    hnr hhalt hKN hs'

/-! ## 4. 合体：一条定理吃下 §2 + §3（`acceptsInSpace` 要的那两样一起给） -/

/-- **整链在显式多项式预算内停机 + 全程空间**（零 `hloop`/`hnr`/`hch`）。
`s := (m+1)+(l.sum+l.length)+1+((2m+2)+1+(2^m·(C·m^D)))`
（`s` 直接由 `hacc` 的多项式界定死，无存在量化）。 -/
theorem chainTM_halt_and_space_poly (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (b C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : Count.incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject)
    {Bsp0 : ℕ}
    (hB : 2 * ((encInput m (l.flatMap CodeBits.unary)
        (List.replicate m false)).length + 1) ^ 1 ≤ Bsp0) :
    (chainTM B l.length).halted
        ((chainTM B l.length).run ((m + 1) + (l.sum + l.length) + 1
            + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))))
          ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))))
      ∧ ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))),
          ((chainTM B l.length).run i
            ((chainTM B l.length).init
              (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
          ≤ Bsp0 := by
  refine ⟨chainTM_ideal_halted_budget' B m hm l hl a as htab hblank hne b C D hb hacc
    hk₀ hs₀ ht hbody hsafe (s := (m + 1) + (l.sum + l.length) + 1
      + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D)))) le_rfl, ?_⟩
  exact chainTM_space_le_handoff' B m hm l hl a as htab hblank hne b C D hb hacc
    hk₀ hs₀ ht hbody hsafe (s := (m + 1) + (l.sum + l.length) + 1
      + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D)))) (Bsp0 := Bsp0) hB

/-! ## 5. `n^dT5 + dT5` 形（和 L75 的 `chainTM_space_le_dT5` 对齐，但零前提） -/

/-- **整链空间账（零前提，`n^dT5 + dT5` 形）**：`n = |x| = encInput 长度`。
`Bsp0` 直接取 `n^dT5 + dT5`，靠 `two_mul_succ_le_dT5`（`2(n+1) ≤ n^dT5+dT5`）。 -/
theorem chainTM_space_le_dT5' (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (b C D : ℕ)
    (hb : b + 2 * m + 7 ≤ C * m ^ D)
    (hacc : ∀ (bs : List Bool), bs.length = m →
      ∃ t, t ≤ b ∧ B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
        ∀ i < t, (B.run i (homeAt B.start bs)).state ≠ B.accept ∧
          (B.run i (homeAt B.start bs)).state ≠ B.reject)
    {k₀ : ℕ} (hk₀ : k₀ < 2 ^ m) {s₀ : List Bool}
    (hs₀ : Count.incN k₀ (List.replicate m false) = some s₀)
    {t : ℕ} (ht : t ≤ b) (hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀)
    (hsafe : ∀ i < t, (B.run i (homeAt B.start s₀)).state ≠ B.accept ∧
      (B.run i (homeAt B.start s₀)).state ≠ B.reject) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D))),
      ((chainTM B l.length).run i
          ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
            ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 := by
  refine chainTM_space_le_handoff' B m hm l hl a as htab hblank hne b C D hb hacc
    hk₀ hs₀ ht hbody hsafe (s := (m + 1) + (l.sum + l.length) + 1
      + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ D)))) (Bsp0 :=
      (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
        ^ PvsNP.T5.dT5 + PvsNP.T5.dT5) ?_
  rw [pow_one]
  exact two_mul_succ_le_dT5 _

end EnumChain
end PvsNP
