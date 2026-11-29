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

end PvsNP

#print axioms PvsNP.loopEntry_buf_eq_home
#print axioms PvsNP.hloopB_chain_buf
#print axioms PvsNP.chainOTMRaw_space_add_buf_le_clean
#print axioms PvsNP.sliceMachineOracle_bufBudget'
