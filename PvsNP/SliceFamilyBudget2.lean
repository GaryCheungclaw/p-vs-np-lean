/-
# L44 · 把 `hloopB` 填进预算半：枚举段缓冲账**无条件**

（对应 `NOTES_L44_BUDGET2.md`；上游 `NOTES_L41_SLICEBUDGET.md` / `NOTES_L43_LOOPBUF.md`）

## 要证什么

L41 的 `sliceMachineOracle_bufBudget_of_segments` 把切片机的预算前提压到三件：
`hpre`（前缀逐时刻空间）、`hloopS`（枚举段空间）、`hloopB`（枚举段缓冲）。
L43 的 `hloopB_proof` 已给出 `hloopB` 的**无条件**证明，但只在**理想入口**
`⟨homeAt (inl B.start) (replicate m false), []⟩` 上成立；而 L41 的组装要的是
**任意入口** `loopEntry B PL PH PR`（`PL/PH/PR` 由前缀机决定，无法逐字指定）。

本文件补上这一步搬运：

1. `loopEntry_buf_eq_home`：链入口 `⟨⟨inl B.start, PL, PH, PR⟩, []⟩` 与理想入口只差**远端空白**
   （`chainOTMRaw_orun_prefix` 直接给 `Padded`），而 `PaddedO`/`paddedO_orun` 说明
   「只差远端空白」的两趟 run **缓冲逐字相同**。故任意 `t` 步后缓冲长度相等。
2. `hloopB_chain_buf`：由 1 + `hloopB_proof` 得**该 `PL/PH/PR` 上的** `buf ≤ b`。
3. `chainOTMRaw_space_add_buf_le_clean`：L41 条目 6 的**去 `hloopB` 版**——
   只吃 `hpre` / `hloopS`，枚举段缓冲由 2 供给 `b`。
4. `sliceMachineOracle_bufBudget'`：`BufBudgetRun (sliceMachineOracle …).M A D`，
   **前提只剩 `hpre` / `hloopS`**（外加 `B` 的内层机良构 + `CleanHaltsB_O`，都是机器参数）。

零 sorry / 零假定理；不改任何已存在 `.lean`。
-/
import PvsNP.SliceFamilyBudget
import PvsNP.EnumLoopBufInv

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP

open SliceFamilyOracle
open EnumLoopOracle
open PvsNP.EnumLoop (homeAt Padded)

/-! ## §1 「只差远端空白」⇒ 枚举段缓冲相同 -/

/-- **链入口的缓冲 = 理想入口的缓冲**（任意步数）。

`hpad` 就是 `chainOTMRaw_orun_prefix` 交出的 `Padded`：
链入口 `⟨⟨inl B.start, PL, PH, PR⟩, []⟩` 与理想入口 `⟨homeAt (inl B.start) (replicate m false), []⟩`
只差远端空白。`paddedO_orun` ⟹ 两趟 `loopOTM` 跑的缓冲逐字相同。 -/
theorem loopEntry_buf_eq_home {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (PL : List (Option Bool)) (PH : Option Bool) (PR : List (Option Bool)) (m : ℕ)
    (hpad : Padded (homeAt (Sum.inl B.start) (List.replicate m false))
      (⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)))
    (A : List Bool → Bool) (t : ℕ) :
    ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).buf.length
      = ((EnumLoopOracle.loopOTM B).orun A t
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))).buf.length := by
  have h := (paddedO_orun (EnumLoopOracle.loopOTM B)
    (show (EnumLoopOracle.loopOTM B).blank = none from rfl) A t
    (c := (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
      OCfg (Qb ⊕ Fin 6) (Option Bool)))
    (c' := (⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
      Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool)))
    hpad rfl).2
  rw [show loopEntry B PL PH PR
      = (⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
          Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool)) from rfl]
  rw [h]

/-! ## §2 该入口上的 `hloopB`（`Bb = b`，无条件） -/

/-- **`hloopB`（链入口版）**：在 `chainOTMRaw` 实际用到的入口 `loopEntry B PL PH PR`
（`Padded` 到理想入口）上，枚举段跑任意 `t` 步缓冲 `≤ b`。

`b` 即 `CleanHaltsB_O B A m b` 的每候选步数常数（`Bb = b`，不加项）。 -/
theorem hloopB_chain_buf {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept)
    (hsR : B.start ≠ B.reject) (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b)
    (PL : List (Option Bool)) (PH : Option Bool) (PR : List (Option Bool))
    (hpad : Padded (homeAt (Sum.inl B.start) (List.replicate m false))
      (⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)))
    (t : ℕ) :
    ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).buf.length ≤ b := by
  rw [loopEntry_buf_eq_home B PL PH PR m hpad A t]
  exact EnumLoopBuf.hloopB_proof B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc t

/-! ## §3 组装：去 `hloopB` 的「前缀空间 + 枚举空间 + 枚举缓冲」 -/

/-- **条目 3（去 `hloopB` 版）**：只吃前缀逐时刻空间 `≤ Spre` 与枚举段逐时刻空间 `≤ S`，
枚举段缓冲由 §2 供 `b`，则整链全程 `space + buf ≤ max (Spre + prefixTime) (max Spre S + b)`。

与 L41 的 `chainOTMRaw_space_add_buf_le` 同构，唯一改动是
「枚举段缓冲 `≤ Bb`」这条假设由 `chainOTMRaw_orun_prefix` 的 `Padded` + `hloopB_proof` 推出。 -/
theorem chainOTMRaw_space_add_buf_le_clean {Qb : Type} [DecidableEq Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m b : ℕ) (hm : 1 ≤ m) (hl : l ≠ [])
    (A : List Bool → Bool) (Spre S : ℕ)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept)
    (hsR : B.start ≠ B.reject) (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (hc : CleanHaltsB_O B A m b) (x : List Bool)
    (hpre : ∀ T : ℕ, T ≤ prefixTime l m x →
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre)
    (hloopS : ∀ (PL : List (Option Bool)) (PH : Option Bool) (PR : List (Option Bool)) (t : ℕ),
      ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).cfg.space ≤ S) :
    ∀ T : ℕ,
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space
        + ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).buf.length
        ≤ max (Spre + prefixTime l m x) (max Spre S + b) := by
  intro T
  obtain ⟨PL, PH, PR, hprefix, hpad⟩ := chainOTMRaw_orun_prefix B l m hm hl A x
  have hdec : ∀ t : ℕ, (chainOTMRaw B l m).orun A (prefixTime l m x + t)
      ((chainOTMRaw B l m).oinit x)
      = OSeq.embR (OSeq.embR (OSeq.embR ((EnumLoopOracle.loopOTM B).orun A t
          (loopEntry B PL PH PR)))) := by
    intro t
    have hp : (chainOTMRaw B l m).orun A (prefixTime l m x) ((chainOTMRaw B l m).oinit x)
        = OSeq.embR (OSeq.embR (OSeq.embR
            (⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
              Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩ :
              OCfg (Qb ⊕ Fin 6) (Option Bool)))) := hprefix
    rw [orun_add, hp, chainOTMRaw_run_emb3]
  rcases Nat.lt_or_ge T (prefixTime l m x) with hlt | hge
  · -- 前缀段：空间 ≤ Spre，缓冲 ≤ T ≤ prefixTime
    have hsp : ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre :=
      hpre T (Nat.le_of_lt hlt)
    have hlen := orun_buf_len_le (chainOTMRaw B l m) A T ((chainOTMRaw B l m).oinit x)
    have h0 : ((chainOTMRaw B l m).oinit x).buf.length = 0 := rfl
    rw [h0] at hlen
    refine le_trans (by omega) (le_max_left _ _)
  · -- 枚举段：三层 `embR` 后就是 `loopOTM` 的空间 + 缓冲
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge
    have hEq : ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x))
        = OSeq.embR (OSeq.embR (OSeq.embR
            ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)))) := by
      rw [ht]; exact hdec t
    rw [hEq, emb3_space, emb3_buf]
    have hsp := hloopS PL PH PR t
    have hb := hloopB_chain_buf B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc
      PL PH PR hpad t
    have hS : S ≤ max Spre S := le_max_right _ _
    refine le_trans (by omega) (le_max_right _ _)

/-! ## §4 终稿第 3 条前提：`BufBudgetRun`（`hloopB` 已填） -/

/-- **条目 4（`hloopB` 已填）**：`BufBudgetRun (sliceMachineOracle B l m D).M A D`。

前提只剩 `hpre`（前缀逐时刻空间 ≤ `Spre`）与 `hloopS`（枚举段逐时刻空间 ≤ `S`），
外加 `B` 的内层机良构（`hblank/hne/hsA/hsR/haskA/haskR/hwrA/hwrR`）与 `CleanHaltsB_O B A m b`。

`d` 的显式下界写在 `hD` 里：`max (Spre + prefixTime l m x) (max Spre S + b) ≤ |x|^D + D`。 -/
theorem sliceMachineOracle_bufBudget' {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m D b : ℕ) (hm : 1 ≤ m) (hl : l ≠ [])
    (A : List Bool → Bool) (Spre S : ℕ)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept)
    (hsR : B.start ≠ B.reject) (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (hc : CleanHaltsB_O B A m b)
    (hpre : ∀ (x : List Bool) T, T ≤ prefixTime l m x →
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre)
    (hloopS : ∀ (x : List Bool) (PL : List (Option Bool)) (PH : Option Bool)
      (PR : List (Option Bool)) (t : ℕ),
      ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).cfg.space ≤ S)
    (hD : ∀ x : List Bool,
      max (Spre + prefixTime l m x) (max Spre S + b) ≤ x.length ^ D + D) :
    BufBudgetRun (sliceMachineOracle B l m D).M A D :=
  sliceMachineOracle_bufBudget B l m D A (fun x T =>
    le_trans (chainOTMRaw_space_add_buf_le_clean B l m b hm hl A Spre S hblank hne hsA hsR
      haskA haskR hwrA hwrR hc x (hpre x) (hloopS x) T) (hD x))

/-! ## §5 空间搬运（把 `hloopS` 从「∀ 任意带子」改成「链的入口」）

L41 的 `hloopS : ∀ PL PH PR t, space ≤ S` 作为**前提**是**不可满足**的：
`Cfg.space = left.length + 1 + right.length`，取 `PL = List.replicate N none` 就让入口空间 `≥ N`。
所以它只能是「关于这条链的实际入口」的断言。本节的路线：

* `Padded` 的**垫子和** `PaddedN` 单步**非增**（`paddedN_step`）；
* 于是 `space(padded 跑 t) ≤ space(理想跑 t) + (p+q)`（`ospace_orun_padded_le`）；
* 理想跑的空间由 `loopOTM_halts_space` 兜到 `m+2`（停机后用 `orun_eq_of_halted_le` 冻结）。

结论 `hloopS_of_halts`：`S = m + 2 + 入口空间` 就够。 -/

/-- 带**显式垫子尺寸**的 `Padded`（左垫 `p`、右垫 `q` 格空白）。 -/
def PaddedN {Q : Type} (c c' : Cfg Q (Option Bool)) (p q : ℕ) : Prop :=
  c'.state = c.state ∧ c'.head = c.head ∧
    c'.left = c.left ++ List.replicate p none ∧
    c'.right = c.right ++ List.replicate q none

/-- `Padded` 就是「存在垫子尺寸的 `PaddedN`」。 -/
theorem padded_to_paddedN {Q : Type} {c c' : Cfg Q (Option Bool)} (h : Padded c c') :
    ∃ p q, PaddedN c c' p q := by
  obtain ⟨h1, h2, p, q, h3, h4⟩ := h
  exact ⟨p, q, h1, h2, h3, h4⟩

/-- 垫子尺寸的加法账：`space` 差正好是 `p + q`。 -/
theorem space_paddedN {Q : Type} {c c' : Cfg Q (Option Bool)} {p q : ℕ}
    (h : PaddedN c c' p q) : c'.space = c.space + p + q := by
  obtain ⟨-, -, hl, hr⟩ := h
  simp only [Cfg.space, hl, hr, List.length_append, List.length_replicate]
  omega

/-- **单步：垫子和非增**（与 `EnumLoop.padded_step` 同构，多带一条尺寸不等式）。 -/
theorem paddedN_step {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) {c c' : Cfg Q (Option Bool)} {p qq : ℕ} (h : PaddedN c c' p qq) :
    ∃ p' q', PaddedN (M.step c) (M.step c') p' q' ∧ p' + q' ≤ p + qq := by
  obtain ⟨qc, l, a, r⟩ := c
  obtain ⟨qc', l', a', r'⟩ := c'
  have hst : qc' = qc := h.1
  have hhd : a' = a := h.2.1
  have hl : l' = l ++ List.replicate p none := h.2.2.1
  have hr : r' = r ++ List.replicate qq none := h.2.2.2
  rw [hst, hhd, hl, hr]
  by_cases hh : M.halted (⟨qc, l, a, r⟩ : Cfg Q (Option Bool))
  · have hh' : M.halted (⟨qc, l ++ List.replicate p none, a,
        r ++ List.replicate qq none⟩ : Cfg Q (Option Bool)) := hh
    rw [TM.step_of_halted M hh, TM.step_of_halted M hh']
    exact ⟨p, qq, ⟨rfl, rfl, rfl, rfl⟩, le_rfl⟩
  · have hh' : ¬M.halted (⟨qc, l ++ List.replicate p none, a,
        r ++ List.replicate qq none⟩ : Cfg Q (Option Bool)) := hh
    rw [EnumLoop.step_of_not_halted M hh, EnumLoop.step_of_not_halted M hh']
    rcases hδ : M.δ qc a with ⟨s, g, d⟩
    show ∃ p' q', PaddedN (M.move s l g r d) (M.move s (l ++ List.replicate p none) g
      (r ++ List.replicate qq none) d) p' q' ∧ p' + q' ≤ p + qq
    cases d with
    | stay =>
      exact ⟨p, qq, ⟨rfl, rfl,
        by simp [TM.move, List.replicate_succ, List.nil_append],
        by simp [TM.move, List.replicate_succ, List.nil_append]⟩, le_rfl⟩
    | right =>
      cases r with
      | nil =>
        cases qq with
        | zero =>
          exact ⟨p, 0, ⟨rfl, rfl,
            by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append],
            by simp [TM.move, List.replicate_succ, List.nil_append]⟩, by omega⟩
        | succ qq' =>
          refine ⟨p, qq', ⟨rfl, by simp [TM.move, hbl, List.replicate_succ, List.nil_append],
            by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append],
            by simp [TM.move, List.replicate_succ, List.nil_append]⟩, by omega⟩
      | cons b r' =>
        exact ⟨p, qq, ⟨rfl, rfl,
          by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append],
          by simp [TM.move, List.replicate_succ, List.nil_append]⟩, le_rfl⟩
    | left =>
      cases l with
      | nil =>
        cases p with
        | zero =>
          exact ⟨0, qq, ⟨rfl, rfl,
            by simp [TM.move, List.replicate_succ, List.nil_append],
            by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩, le_rfl⟩
        | succ p' =>
          refine ⟨p', qq, ⟨rfl, by simp [TM.move, hbl, List.replicate_succ, List.nil_append],
            by simp [TM.move, List.replicate_succ, List.nil_append],
            by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩, by omega⟩
      | cons b l' =>
        exact ⟨p, qq, ⟨rfl, rfl,
          by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append],
          by simp [TM.move, List.append_assoc, List.replicate_succ, List.nil_append]⟩, le_rfl⟩

/-- 跑 `k` 步：垫子和仍非增。 -/
theorem paddedN_run {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) {c c' : Cfg Q (Option Bool)} {p q : ℕ} (h : PaddedN c c' p q) :
    ∀ k : ℕ, ∃ p' q', PaddedN (M.run k c) (M.run k c') p' q' ∧ p' + q' ≤ p + q
  | 0 => ⟨p, q, h, le_rfl⟩
  | k + 1 => by
      obtain ⟨p₁, q₁, h1, hs1⟩ := paddedN_run M hbl h k
      obtain ⟨p₂, q₂, h2, hs2⟩ := paddedN_step M hbl h1
      exact ⟨p₂, q₂, by rw [TM.run_succ, TM.run_succ]; exact h2, le_trans hs2 hs1⟩

/-- 带缓冲的垫子：`PaddedN` + 缓冲逐字相同。 -/
def PaddedON {Q : Type} (c c' : OCfg Q (Option Bool)) (p q : ℕ) : Prop :=
  PaddedN c.cfg c'.cfg p q ∧ c'.buf = c.buf

/-- **`OTM` 单步：垫子和非增**（`paddedO_ostep` 的带尺寸版）。 -/
theorem paddedON_ostep {Q : Type} [DecidableEq Q] (M : OTM Q (Option Bool))
    (hbl : M.blank = none) (O : List Bool → Bool)
    {c c' : OCfg Q (Option Bool)} {p q : ℕ} (h : PaddedON c c' p q) :
    ∃ p' q', PaddedON (M.ostep O c) (M.ostep O c') p' q' ∧ p' + q' ≤ p + q := by
  obtain ⟨⟨hst, hhd, hl, hr⟩, hb⟩ := h
  by_cases hh : M.toTM.halted c.cfg
  · have hh' : M.toTM.halted c'.cfg := by
      rcases hh with h | h
      · exact Or.inl (hst.trans h)
      · exact Or.inr (hst.trans h)
    rw [OTM.ostep, if_pos hh, OTM.ostep, if_pos hh']
    exact ⟨p, q, ⟨⟨hst, hhd, hl, hr⟩, hb⟩, le_rfl⟩
  · have hh' : ¬ M.toTM.halted c'.cfg := by
      rintro (h | h)
      · exact hh (Or.inl (hst.symm.trans h))
      · exact hh (Or.inr (hst.symm.trans h))
    by_cases ha : c.cfg.state = M.ask
    · have ha' : c'.cfg.state = M.ask := hst.trans ha
      rw [OTM.ostep, if_neg hh, if_pos ha, OTM.ostep, if_neg hh', if_pos ha']
      refine ⟨p, q, ⟨?_, rfl⟩, le_rfl⟩
      simp only [OTM.answer, PaddedN]
      exact ⟨by rw [hb], hhd, hl, hr⟩
    · have ha' : c'.cfg.state ≠ M.ask := fun h => ha (hst.symm.trans h)
      rw [OTM.ostep, if_neg hh, if_neg ha, OTM.ostep, if_neg hh', if_neg ha']
      obtain ⟨p', q', hN, hs⟩ := paddedN_step M.toTM hbl ⟨hst, hhd, hl, hr⟩
      refine ⟨p', q', ⟨?_, ?_⟩, hs⟩
      · simpa only [OTM.plain] using hN
      · simp [OTM.plain, hb, hst, hhd]

/-- 跑 `k` 步：垫子和仍非增（`OTM` 版）。 -/
theorem paddedON_orun {Q : Type} [DecidableEq Q] (M : OTM Q (Option Bool))
    (hbl : M.blank = none) (O : List Bool → Bool)
    {c c' : OCfg Q (Option Bool)} {p q : ℕ} (h : PaddedON c c' p q) :
    ∀ k : ℕ, ∃ p' q', PaddedON (M.orun O k c) (M.orun O k c') p' q' ∧ p' + q' ≤ p + q
  | 0 => ⟨p, q, h, le_rfl⟩
  | k + 1 => by
      obtain ⟨p₁, q₁, h1, hs1⟩ := paddedON_ostep M hbl O h
      obtain ⟨p₂, q₂, h2, hs2⟩ := paddedON_orun M hbl O h1 k
      exact ⟨p₂, q₂, by
        rw [show (M.orun O (k + 1) c) = (M.orun O k (M.ostep O c)) from rfl,
            show (M.orun O (k + 1) c') = (M.orun O k (M.ostep O c')) from rfl]
        exact h2, le_trans hs2 hs1⟩

/-- **`space` 搬运**：垫子跑 `k` 步的空间 ≤ 理想跑的空间 + 垫子和。 -/
theorem ospace_orun_padded_le {Q : Type} [DecidableEq Q] (M : OTM Q (Option Bool))
    (hbl : M.blank = none) (O : List Bool → Bool)
    {c c' : OCfg Q (Option Bool)} {p q : ℕ} (h : PaddedON c c' p q) (k : ℕ) :
    (M.orun O k c').cfg.space ≤ (M.orun O k c).cfg.space + (p + q) := by
  obtain ⟨p', q', ⟨hN, -⟩, hs⟩ := paddedON_orun M hbl O h k
  rw [space_paddedN hN]
  omega

/-! ## §6 `hloopS`（非真空版）：由「枚举跑完」的见证给出 -/

/-- 枚举段出口形状（`loopOTM_halts_space` 的同一条）：接受出口带长度 `m` 的候选，或穷尽出口。 -/
def LoopExitShape {Qb : Type} (m : ℕ) (e : Cfg (Qb ⊕ Fin 6) (Option Bool)) : Prop :=
  (∃ s : List Bool, e = homeAt (Sum.inr 4) s ∧ s.length = m) ∨
    e = ⟨Sum.inr 2, List.replicate m (some false) ++ [none], none, []⟩

/-- **枚举段空间 ≤ `m + 2 + 入口空间`**：证据是「理想入口跑 `K` 步落在出口 `e`」。

* 理想跑：`loopOTM_halts_space` 给 `t ≤ K` 的 `m+2`；`t > K` 用 `orun_eq_of_halted_le` 冻结。
* 链入口：`Padded` 只差远端空白，垫子和非增 ⇒ 空间只多 `p+q ≤ 入口空间`。 -/
theorem hloopS_of_halts {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m K : ℕ)
    (PL : List (Option Bool)) (PH : Option Bool) (PR : List (Option Bool))
    (hpad : Padded (homeAt (Sum.inl B.start) (List.replicate m false))
      (⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)))
    {e : Cfg (Qb ⊕ Fin 6) (Option Bool)}
    (hK : (EnumLoopOracle.loopOTM B).orun A K
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨e, []⟩)
    (hexit : LoopExitShape (Qb := Qb) m e) :
    ∀ t : ℕ,
      ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).cfg.space
        ≤ m + 2 + ((EnumLoopOracle.loopOTM B).orun A 0 (loopEntry B PL PH PR)).cfg.space := by
  intro t
  obtain ⟨p, q, hN⟩ := padded_to_paddedN hpad
  have hON : PaddedON
      (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
        OCfg (Qb ⊕ Fin 6) (Option Bool))
      (⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
        Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool)) p q :=
    ⟨hN, rfl⟩
  have hstep : ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).cfg.space
      ≤ ((EnumLoopOracle.loopOTM B).orun A t
          (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool))).cfg.space + (p + q) := by
    rw [show loopEntry B PL PH PR
        = (⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
            Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool)) from rfl]
    exact ospace_orun_padded_le (EnumLoopOracle.loopOTM B)
      (show (EnumLoopOracle.loopOTM B).blank = none from rfl) A hON t
  have hideal : ((EnumLoopOracle.loopOTM B).orun A t
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))).cfg.space ≤ m + 2 := by
    have hhalt : (EnumLoopOracle.loopOTM B).toTM.halted
        ((EnumLoopOracle.loopOTM B).orun A K
          (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool))).cfg := by
      rw [hK]
      exact (loopOTM_halts_space B A m K hK hexit).1
    rcases Nat.le_total t K with hle | hge
    · exact (loopOTM_halts_space B A m K hK hexit).2 t hle
    · rw [OTM.orun_eq_of_halted_le (M := EnumLoopOracle.loopOTM B) A hhalt t hge]
      exact (loopOTM_halts_space B A m K hK hexit).2 K le_rfl
  have hgap : p + q ≤ ((EnumLoopOracle.loopOTM B).orun A 0 (loopEntry B PL PH PR)).cfg.space := by
    have hsp := space_paddedN hN
    have h0 : ((EnumLoopOracle.loopOTM B).orun A 0 (loopEntry B PL PH PR)).cfg.space
        = ((⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
            Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))).cfg.space :=
      rfl
    rw [h0, hsp]
    omega
  omega

/-! ## §7 组装（非真空版）与终稿第 3 条前提的最终形态 -/

/-- **条目 3（非真空版）**：`hpre` + 「枚举跑完的见证」`hK`/`hexit`
⇒ 整链 `space + buf ≤ max (Spre + prefixTime) (max Spre (m + 2 + Spre) + b)`。

与 `chainOTMRaw_space_add_buf_le_clean` 同体；区别是**枚举段空间不用假设**，
而由 `hloopS_of_halts`（垫子账 + 停机冻结）推出，且只在该链的实际入口上成立。 -/
theorem chainOTMRaw_space_add_buf_le_halts {Qb : Type} [DecidableEq Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m b K : ℕ) (hm : 1 ≤ m) (hl : l ≠ [])
    (A : List Bool → Bool) (Spre : ℕ)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept)
    (hsR : B.start ≠ B.reject) (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (hc : CleanHaltsB_O B A m b) (x : List Bool)
    (hpre : ∀ T : ℕ, T ≤ prefixTime l m x →
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre)
    {e : Cfg (Qb ⊕ Fin 6) (Option Bool)}
    (hK : (EnumLoopOracle.loopOTM B).orun A K
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨e, []⟩)
    (hexit : LoopExitShape (Qb := Qb) m e) :
    ∀ T : ℕ,
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space
        + ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).buf.length
        ≤ max (Spre + prefixTime l m x) (max Spre (m + 2 + Spre) + b) := by
  intro T
  obtain ⟨PL, PH, PR, hprefix, hpad⟩ := chainOTMRaw_orun_prefix B l m hm hl A x
  have hdec : ∀ t : ℕ, (chainOTMRaw B l m).orun A (prefixTime l m x + t)
      ((chainOTMRaw B l m).oinit x)
      = OSeq.embR (OSeq.embR (OSeq.embR ((EnumLoopOracle.loopOTM B).orun A t
          (loopEntry B PL PH PR)))) := by
    intro t
    have hp : (chainOTMRaw B l m).orun A (prefixTime l m x) ((chainOTMRaw B l m).oinit x)
        = OSeq.embR (OSeq.embR (OSeq.embR
            (⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
              Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩ :
              OCfg (Qb ⊕ Fin 6) (Option Bool)))) := hprefix
    rw [orun_add, hp, chainOTMRaw_run_emb3]
  have hsp0 : ((EnumLoopOracle.loopOTM B).orun A 0 (loopEntry B PL PH PR)).cfg.space ≤ Spre := by
    have hsp := hpre (prefixTime l m x) le_rfl
    have hEq3 : (chainOTMRaw B l m).orun A (prefixTime l m x) ((chainOTMRaw B l m).oinit x)
        = OSeq.embR (OSeq.embR (OSeq.embR
            (⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
              Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩ :
              OCfg (Qb ⊕ Fin 6) (Option Bool)))) := hprefix
    rw [hEq3, emb3_space] at hsp
    rwa [show (EnumLoopOracle.loopOTM B).orun A 0 (loopEntry B PL PH PR)
        = (⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
            Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool)) from rfl]
  rcases Nat.lt_or_ge T (prefixTime l m x) with hlt | hge
  · have hsp : ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre :=
      hpre T (Nat.le_of_lt hlt)
    have hlen := orun_buf_len_le (chainOTMRaw B l m) A T ((chainOTMRaw B l m).oinit x)
    have h0 : ((chainOTMRaw B l m).oinit x).buf.length = 0 := rfl
    rw [h0] at hlen
    refine le_trans (by omega) (le_max_left _ _)
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge
    have hEq : ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x))
        = OSeq.embR (OSeq.embR (OSeq.embR
            ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)))) := by
      rw [ht]; exact hdec t
    rw [hEq, emb3_space, emb3_buf]
    have hsp : ((EnumLoopOracle.loopOTM B).orun A t (loopEntry B PL PH PR)).cfg.space
        ≤ m + 2 + Spre :=
      le_trans (hloopS_of_halts B A m K PL PH PR hpad hK hexit t) (by omega)
    have hb := hloopB_chain_buf B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc
      PL PH PR hpad t
    have hS : m + 2 + Spre ≤ max Spre (m + 2 + Spre) := le_max_right _ _
    refine le_trans (by omega) (le_max_right _ _)

/-- **终稿第 3 条前提（最终形态，非真空）**：`BufBudgetRun (sliceMachineOracle B l m D).M A D`。

前提只剩两件**真正的机器事实**：

1. `hpre`：前缀逐时刻空间 ≤ `Spre`（L37 §5 缺口 ①）。
2. `hhalts`：枚举段对每个输入**跑完**（`K` 步落在出口，形状 `LoopExitShape`）——
   即终稿里“L 可判定”的那一面；不是逻辑恒真，但是决定子该具备的属性。

`hloopB`（缓冲）与 `hloopS`（枚举段空间）**均已推出**；`S = m + 2 + Spre` 是统一常数。
`D` 的下界：`max (Spre + prefixTime) (max Spre (m+2+Spre) + b) ≤ |x|^D + D`。 -/
theorem sliceMachineOracle_bufBudget'' {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m D b : ℕ) (hm : 1 ≤ m) (hl : l ≠ [])
    (A : List Bool → Bool) (Spre : ℕ)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept)
    (hsR : B.start ≠ B.reject) (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (hc : CleanHaltsB_O B A m b)
    (hpre : ∀ (x : List Bool) T, T ≤ prefixTime l m x →
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre)
    (hhalts : ∀ x : List Bool, ∃ (K : ℕ) (e : Cfg (Qb ⊕ Fin 6) (Option Bool)),
      (EnumLoopOracle.loopOTM B).orun A K
          (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨e, []⟩ ∧ LoopExitShape (Qb := Qb) m e)
    (hD : ∀ x : List Bool,
      max (Spre + prefixTime l m x) (max Spre (m + 2 + Spre) + b) ≤ x.length ^ D + D) :
    BufBudgetRun (sliceMachineOracle B l m D).M A D :=
  sliceMachineOracle_bufBudget B l m D A (fun x T => by
    obtain ⟨K, e, hK, hexit⟩ := hhalts x
    exact le_trans (chainOTMRaw_space_add_buf_le_halts B l m b K hm hl A Spre hblank hne hsA hsR
      haskA haskR hwrA hwrR hc x (hpre x) hK hexit T) (hD x))

end PvsNP

#print axioms PvsNP.loopEntry_buf_eq_home
#print axioms PvsNP.hloopB_chain_buf
#print axioms PvsNP.chainOTMRaw_space_add_buf_le_clean
#print axioms PvsNP.sliceMachineOracle_bufBudget'
#print axioms PvsNP.paddedN_step
#print axioms PvsNP.paddedON_orun
#print axioms PvsNP.hloopS_of_halts
#print axioms PvsNP.chainOTMRaw_space_add_buf_le_halts
#print axioms PvsNP.sliceMachineOracle_bufBudget''
