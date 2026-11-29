/-
# L54 · 切片机的空间半实例化（`sliceMachineForAll` 的 `S = |x|^d + d` 侧）

## 缺口（`NOTES_L52_COEFFS.md` §5 的 D 行）

`SliceFamilySpace`（`SliceFamilyAssembly.lean:70`）要求整链（前端 `frontTM` ▸ 枚举链
`chainTM`）在**每一时刻** `t ≤ T` 都满足 `space ≤ S`。已有件只证了

* 链自己（`EnumChain.chainTM_space_le_accept`，从**理想**入口 `encInput` 起）；
* 前端各段（`SliceFamilyFront` 的 `Station.comp`，只管状态/带形，**没有空间账**）。

缺的正是「复合机整段的空间拼接」：前端某一刻装进 `B`、链某一刻装进 `B`
⇒ 整条 `seq` 复合机全程装进 `B`（`seq` 不新开带、只交接）。

## 本文件交付（零 sorry）

1. **`seq_run_inr_cfg` / `seq_run_inr_space_le`**（§2）：`seq` 右半段的配置/空间
   —— `N` 若提前停机，复合机冻结在 `N` 的停机带上；故
   `space((M ▸ N) 第 j 步) ≤ space(N 第 j 步)`（**无条件**，不要非停机前提）。
2. **`seq_space_le_of_end`**（§3）：**终点装得下 ⇒ 全程装得下**（`seq` 版）：
   `M` 在 `P` 步接受、`N` 从交接带跑 `S` 步装进 `B` ⇒ 复合机 `P+1+S` 步内全程 `≤ B`。
3. **`frontChain_space_le`**（§4）：套到 `ChainFront` 接口上（前端 `P` 步数 `p`），
   给出整链（前端 ▸ `chainTM`）全程 `≤ B` 的**逐字形状**。
4. **`frontChain_space_le_arith`**（§5）：`B := |x|^d + d` 形式：
   三块各装进 `|x|^d` ⇒ 全程装进 `|x|^(d+2) + (d+2)`（`3·n^d ≤ n^(d+2)+(d+2)`，倍加算术）。
5. **`sliceMachineForAll_space`**（§6）：接到 `sliceMachineForAll`（`coeffsOf`）上。
6. **`sliceFamilyCorrect_all`**（§7）：`SliceFamilyCorrect` 的装配 —— **能填的填，
   缺的两条（C 的接受步数上界、D 的前端空间实例）逐字写成前提**，不冒充已填。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyCoeffs

namespace PvsNP
namespace SliceFamilySpace

open Polynomial
open PvsNP.EnumChainFull (ChainFront entryTape tap)
open PvsNP.SliceFamilyFront (frontTM frontSteps FrontState frontCard)
open PvsNP.SliceFamilyCoeffs (coeffsOf polyEval_coeffsOf sliceMachineForAll
  sliceMachineForAll_accepts_iff sliceMachineForAll_OAccepts_iff mem_sliceOf_of_OAccepts)
open PvsNP (SliceFamilyLang SliceFamilySpace SliceFamilyCorrect)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 1. 记号：`Cfg.space` 与单调 -/

/-- 空间单调（`SpaceBoundTM.run_space_le_run` 的本地重述，省一个 `open`）。 -/
theorem space_mono {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) {i t : ℕ}
    (h : i ≤ t) : (M.run i c).space ≤ (M.run t c).space :=
  PvsNP.run_space_le_run M c h

/-! ## 2. `seq` 右半段：配置与空间（停机冻结版）

`N` 可能提前停机。此时复合机也停了（它的 accept/reject 就是 `Sum.inr N.accept/reject`），
停在 `N` 的停机带上。所以要记一个**冻结指标** `k ≤ j`：`N` 在 `k` 步停下，
复合机第 `j` 步的带子 = `N` 第 `k` 步的带子。 -/

section SeqRight

variable {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
  (M : TM Q₁ Γ) (N : TM Q₂ Γ)

/-- 进入右半段的格局（`N` 的起点 + 一条带子）。 -/
abbrev inrEntrance (l : List Γ) (a : Γ) (r : List Γ) : Cfg (Q₁ ⊕ Q₂) Γ :=
  ⟨Sum.inr N.start, l, a, r⟩

/-- 左半段停机后，复合机单步就是「换到右半段」（`seq_step_accept` 的复合方向）。 -/
theorem seq_comp_halted_iff {l : List Γ} {a : Γ} {r : List Γ} {q₂ : Q₂} :
    ((M.seq N).halted (⟨Sum.inr q₂, l, a, r⟩ : Cfg (Q₁ ⊕ Q₂) Γ)) ↔
      N.halted (⟨q₂, l, a, r⟩ : Cfg Q₂ Γ) := by
  constructor
  · rintro (h | h)
    · exact Or.inl (Sum.inr.inj h)
    · exact Or.inr (Sum.inr.inj h)
  · rintro (h | h)
    · exact Or.inl (congrArg Sum.inr h)
    · exact Or.inr (congrArg Sum.inr h)

/-- **冻结指标版配置账**：复合机第 `j` 步 = `N` 在某个 `k ≤ j` 的（停下来的）格局，
且 `N` 从 `k` 到 `j` 不动。 -/
theorem seq_run_inr_cfg (hbl : M.blank = N.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    ∀ j, ∃ k ≤ j,
      (M.seq N).run j (⟨Sum.inr N.start, l, a, r⟩ : Cfg (Q₁ ⊕ Q₂) Γ)
        = ⟨Sum.inr (N.run k (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ)).state,
            (N.run k (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ)).left,
            (N.run k (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ)).head,
            (N.run k (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ)).right⟩
      ∧ N.run j (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ)
          = N.run k (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ) := by
  intro j
  induction j with
  | zero => exact ⟨0, le_rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨k, hk, hcfg, hfrz⟩ := ih
    by_cases hhalt : N.halted (N.run k (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ))
    · -- `N` 已停：复合机也停，冻结在 `k`
      have hstepN : N.step (N.run k (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ))
          = N.run k (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ) := TM.step_of_halted N hhalt
      have hNh : N.run (j + 1) (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ)
          = N.run k (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ) := by
        rw [TM.run_succ, hfrz, hstepN]
      have hcompHalted : (M.seq N).halted
          ((M.seq N).run j (⟨Sum.inr N.start, l, a, r⟩ : Cfg (Q₁ ⊕ Q₂) Γ)) := by
        rw [hcfg]
        exact (seq_comp_halted_iff M N).mpr hhalt
      have hcompStep := TM.step_of_halted (M.seq N) hcompHalted
      refine ⟨k, by omega, ?_, hNh⟩
      rw [TM.run_succ, hcompStep, hcfg]
    · -- `N` 未停：复合机按 `N` 走一步
      have hne : (N.run k (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ)).state ≠ N.accept ∧
          (N.run k (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ)).state ≠ N.reject := by
        rw [TM.halted] at hhalt
        exact not_or.mp hhalt
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [TM.run_succ, hcfg, TM.seq_step_inr M N hne.1 hne.2 hbl, TM.run_succ]
      · rw [TM.run_succ, hfrz, TM.run_succ]

/-- **`seq` 右半段的空间账（无条件）**：复合机的空间 ≤ `N` 同一时刻的空间。 -/
theorem seq_run_inr_space_le (hbl : M.blank = N.blank) (l : List Γ) (a : Γ) (r : List Γ)
    (j : ℕ) :
    ((M.seq N).run j (⟨Sum.inr N.start, l, a, r⟩ : Cfg (Q₁ ⊕ Q₂) Γ)).space
      ≤ (N.run j (⟨N.start, l, a, r⟩ : Cfg Q₂ Γ)).space := by
  obtain ⟨k, hk, hcfg, hfrz⟩ := seq_run_inr_cfg M N hbl l a r j
  rw [hcfg]
  simp only [Cfg.space]
  rw [hfrz]


end SeqRight

/-! ## 3. 复合：终点装得下 ⇒ 全程装得下 -/

section Comp

variable {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
  (M : TM Q₁ Γ) (N : TM Q₂ Γ)

/-- **`seq` 的空间拼接（核心）**：左半 `P` 步停在接受态、空间 ≤ `B`；
右半从交接带跑 `S` 步、空间 ≤ `B`。则复合机 `P+1+S` 步内**全程** `≤ B`。 -/
theorem seq_space_le_of_end (hbl : M.blank = N.blank) (x : List Bool) {P S B : ℕ}
    (hMsafe : ∀ i < P, (M.run i (M.init x)).state ≠ M.accept ∧
      (M.run i (M.init x)).state ≠ M.reject)
    (hMacc : (M.run P (M.init x)).state = M.accept)
    (hMsp : (M.run P (M.init x)).space ≤ B)
    (hNsp : (N.run S (⟨N.start, (M.run P (M.init x)).left, (M.run P (M.init x)).head,
      (M.run P (M.init x)).right⟩ : Cfg Q₂ Γ)).space ≤ B) :
    ∀ i ≤ P + 1 + S, ((M.seq N).run i ((M.seq N).init x)).space ≤ B := by
  intro i hi
  rcases Nat.lt_or_ge P i with hgt | hle
  · -- 右半段：`i = P + 1 + j`
    obtain ⟨j, hj⟩ : ∃ j, i = P + 1 + j := ⟨i - P - 1, by omega⟩
    subst hj
    have h1 : (M.seq N).run (P + 1) ((M.seq N).init x)
        = (⟨Sum.inr N.start, (M.run P (M.init x)).left, (M.run P (M.init x)).head,
            (M.run P (M.init x)).right⟩ : Cfg (Q₁ ⊕ Q₂) Γ) := by
      rw [TM.run_succ, TM.seq_run_inl M N x P (fun k hk => hMsafe k hk), hMacc,
        TM.seq_step_accept]
    rw [show P + 1 + j = (P + 1) + j by omega, TM.run_add, h1]
    refine le_trans (seq_run_inr_space_le M N hbl _ _ _ j) ?_
    refine le_trans (space_mono N (⟨N.start, (M.run P (M.init x)).left,
      (M.run P (M.init x)).head, (M.run P (M.init x)).right⟩ : Cfg Q₂ Γ) (by omega)) hNsp
  · -- 左半段：与 `M` 同步
    rw [TM.seq_space_run_inl M N x i (fun j hj => hMsafe j (by omega))]
    exact le_trans (space_mono M _ hle) hMsp

end Comp

/-! ## 4. 套到 `ChainFront`：整链（前端 ▸ `chainTM`）全程空间 -/

section FrontChain

variable {Qb QP : Type} [DecidableEq Qb] [DecidableEq QP]

/-- **`ChainFront` 接口上的整链空间账**：前端 `p x` 步接受、末端装进 `B`，
链从交接带跑 `s` 步装进 `B` ⇒ 整链 `p x + 1 + s` 步内全程 `≤ B`。 -/
theorem frontChain_space_le {B : TM Qb (Option Bool)} {l : List ℕ} {mOf : List Bool → ℕ}
    {P : TM QP (Option Bool)} {p : List Bool → ℕ} {dom : List Bool → Prop}
    (hfront : ChainFront B l mOf dom P p) {x : List Bool} (hx : dom x)
    {s Bsp : ℕ}
    (hPsp : (P.run (p x) (P.init x)).space ≤ Bsp)
    (hCsp : ∀ j ≤ s, ((EnumChain.chainTM B l.length).run j
      (⟨(EnumChain.chainTM B l.length).start,
        (P.run (p x) (P.init x)).left, (P.run (p x) (P.init x)).head,
        (P.run (p x) (P.init x)).right⟩ : Cfg _ (Option Bool))).space ≤ Bsp) :
    ∀ t ≤ p x + 1 + s, (((P.seq (EnumChain.chainTM B l.length)).run t
      ((P.seq (EnumChain.chainTM B l.length)).init x)).space ≤ Bsp) := by
  obtain ⟨hPb, hexp⟩ := hfront
  obtain ⟨L, a, R, hrunP, hpad, hsafeP⟩ := hexp x hx
  have hCb : (EnumChain.chainTM B l.length).blank = none := EnumChain.chainTM_blank B l.length
  have hbl : P.blank = (EnumChain.chainTM B l.length).blank := by rw [hPb, hCb]
  have hMsafe : ∀ i < p x, (P.run i (P.init x)).state ≠ P.accept ∧
      (P.run i (P.init x)).state ≠ P.reject := fun i hi => hsafeP i hi
  have hMacc : (P.run (p x) (P.init x)).state = P.accept := by rw [hrunP]
  have hMsp : (P.run (p x) (P.init x)).space ≤ Bsp := hPsp
  have hrunP' : P.run (p x) (P.init x) = ⟨P.accept, L, a, R⟩ := hrunP
  have hNsp : ((EnumChain.chainTM B l.length).run s
      (⟨(EnumChain.chainTM B l.length).start, (P.run (p x) (P.init x)).left,
        (P.run (p x) (P.init x)).head, (P.run (p x) (P.init x)).right⟩ :
          Cfg _ (Option Bool))).space ≤ Bsp := hCsp s le_rfl
  exact seq_space_le_of_end P (EnumChain.chainTM B l.length) hbl x hMsafe hMacc hMsp hNsp

end FrontChain

/-! ## 5. 算术：三块各 `≤ n^d` ⇒ 全程 `≤ n^(d+2) + (d+2)` -/

/-- **倍加算术**：`3 · n^d ≤ n^(d+2) + (d+2)`（`d ≥ 1`）。 -/
theorem three_mul_pow_le (d n : ℕ) (hd : 1 ≤ d) :
    3 * n ^ d ≤ n ^ (d + 2) + (d + 2) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [Nat.zero_pow (by omega), Nat.zero_pow (by omega)]
      omega
    · rw [Nat.one_pow, Nat.one_pow]; omega
  · have h2 : n ^ (d + 2) = n ^ d * (n * n) := by
      rw [show d + 2 = d + 2 by rfl, Nat.pow_add, pow_two]
    rw [h2]
    have h3 : 3 ≤ n * n := by nlinarith
    calc 3 * n ^ d = n ^ d * 3 := Nat.mul_comm 3 _
      _ ≤ n ^ d * (n * n) := Nat.mul_le_mul_left _ h3
      _ ≤ n ^ d * (n * n) + (d + 2) := Nat.le_add_right _ _

/-! ## 6. `sliceMachineForAll` 的空间半 -/

section SliceMachine

variable {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
  [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]

/-- **`sliceMachineForAll` 的空间半（成形版）**：
`q` 的整链（前端 `Hof (coeffsOf q)` ▸ `CT` ▸ 枚举链）在 `frontSteps + 1 + s` 步内，
只要「前端末端装进 `B`」与「链装进 `B`」，全程 `space ≤ B`。

这里的机器**逐字**就是 `sliceMachineForAll` 的 `M` 之下的裸 `TM`（`reindex`/`otmOfTM`
只换名字，不改 `space`）。 -/
theorem sliceMachineForAll_frontChain_space
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) (x : List Bool) {s Bsp : ℕ}
    {hsteps ctsteps : ℕ → ℕ}
    (hH : SliceFamilyFront.Station (Hof (coeffsOf q)) (fun n => SliceFamilyFront.oneEntry n)
      (fun n => SliceFamilyFront.oneEntry (EvalPolyTM.polyEval (coeffsOf q) n)) hsteps)
    (hCT : SliceFamilyFront.Station CT (fun m => SliceFamilyFront.oneEntry m)
      (fun m => entryTape B l m) ctsteps)
    (hPsp : ((frontTM (Hof (coeffsOf q)) CT).run
      (frontSteps (coeffsOf q) hsteps ctsteps x)
      ((frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ Bsp)
    (hCsp : ∀ j ≤ s, ((EnumChain.chainTM B l.length).run j
      (⟨(EnumChain.chainTM B l.length).start,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).left,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).head,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).right⟩ : Cfg _ (Option Bool))).space ≤ Bsp) :
    ∀ t ≤ frontSteps (coeffsOf q) hsteps ctsteps x + 1 + s,
      ((((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).run t
        (((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).init x)).space
          ≤ Bsp) := by
  have hcf : ChainFront B l (fun x => EvalPolyTM.polyEval (coeffsOf q) x.length)
      (fun _ => True) (frontTM (Hof (coeffsOf q)) CT)
      (frontSteps (coeffsOf q) hsteps ctsteps) :=
    SliceFamilyFront.sliceChainFront B l (coeffsOf q) _ _ hH hCT
  exact frontChain_space_le hcf trivial hPsp hCsp

end SliceMachine

/-! ## 7. 越过停机点：空间冻结 ⇒ 任意 `T` 步都装得下

`SliceFamilySpace` 要求 `∀ t ≤ T`，而 `T = configCount k 3 S` 远大于实际停机步数。
链条一旦停了，带子不动，空间也就不动 —— 所以 §6 的 `P+1+s` 步内界可以白拿到任意 `T`。 -/

section Freeze

variable {Q Γ : Type} [DecidableEq Q]

/-- **停机后空间冻结**：`P` 步内全程 `≤ B`、第 `P` 步已停机 ⇒ 任意 `T` 步内都 `≤ B`。 -/
theorem space_all_steps_of_halted (M : TM Q Γ) (x : List Bool) {P B : ℕ}
    (hbound : ∀ i ≤ P, (M.run i (M.init x)).space ≤ B)
    (hhalt : M.halted (M.run P (M.init x))) (T : ℕ) :
    ∀ t ≤ T, (M.run t (M.init x)).space ≤ B := by
  intro t ht
  rcases Nat.lt_or_ge P t with hlt | hle
  · obtain ⟨e, he⟩ : ∃ e, t = P + e := ⟨t - P, by omega⟩
    subst he
    rw [TM.run_add, TM.run_of_halted M hhalt e]
    exact hbound P le_rfl
  · exact hbound t hle

end Freeze

/-! ## 8. 算术（指数形状）：`e + 2 ≤ D ⇒ 3·n^e ≤ n^D + D` -/

/-- 幂的单调（`n = 0` 时两边正指数都是 0）。 -/
theorem pow_le_pow_of_le {n a b : ℕ} (h : a ≤ b) (ha : 1 ≤ a) : n ^ a ≤ n ^ b := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [Nat.zero_pow (by omega), Nat.zero_pow (by omega)]
  · exact Nat.pow_le_pow_right hn h

/-- **倍加算术（指数形状）**：`1 ≤ e`、`e + 2 ≤ D` ⇒ `3 · n^e ≤ n^D + D`。 -/
theorem three_mul_pow_le_of_le {e D n : ℕ} (he : 1 ≤ e) (hD : e + 2 ≤ D) :
    3 * n ^ e ≤ n ^ D + D := by
  have h1 : 3 * n ^ e ≤ n ^ (e + 2) + (e + 2) := three_mul_pow_le e n he
  have h2 : n ^ (e + 2) ≤ n ^ D := pow_le_pow_of_le hD (by omega)
  omega

/-! ## 9. 主定理：`sliceMachineForAll` 的整链在 `|x|^D + D` 内跑完（空间半） -/

section SliceMachineSpace

variable {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
  [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]

/-- **D：`sliceMachineForAll` 的空间半（成形版）**。

`q` 的整链（前端 `Hof (coeffsOf q)` ▸ `CT` ▸ 枚举链）在 `frontSteps + 1 + s` 步内
**全程** `space ≤ |x|^D + D`，前提只有两条**终点**空间账：

1. `hPsp`：前端跑完 `frontSteps` 步时带子装进 `|x|^e`；
2. `hCsp`：枚举链从交接带跑 `s` 步时带子装进 `|x|^e`。

**为什么只有终点**：空间沿 run 单调（`SpaceBoundTM.run_space_le_run`），
所以「每一步 ≤ B」⟺「最后一步 ≤ B」（§3 已把 `seq` 的两段也拼好）。
`e` 与 `D` 的关系只是算术：`e + 2 ≤ D`（`3·n^e ≤ n^D + D`，§8）。 -/
theorem sliceMachineForAll_space
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) (x : List Bool) {s e D : ℕ}
    {hsteps ctsteps : ℕ → ℕ}
    (hH : SliceFamilyFront.Station (Hof (coeffsOf q)) (fun n => SliceFamilyFront.oneEntry n)
      (fun n => SliceFamilyFront.oneEntry (EvalPolyTM.polyEval (coeffsOf q) n)) hsteps)
    (hCT : SliceFamilyFront.Station CT (fun m => SliceFamilyFront.oneEntry m)
      (fun m => entryTape B l m) ctsteps)
    (hPsp : ((frontTM (Hof (coeffsOf q)) CT).run
      (frontSteps (coeffsOf q) hsteps ctsteps x)
      ((frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ e)
    (hCsp : ∀ j ≤ s, ((EnumChain.chainTM B l.length).run j
      (⟨(EnumChain.chainTM B l.length).start,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).left,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).head,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).right⟩ : Cfg _ (Option Bool))).space
              ≤ x.length ^ e)
    (he : 1 ≤ e) (hD : e + 2 ≤ D) :
    ∀ t ≤ frontSteps (coeffsOf q) hsteps ctsteps x + 1 + s,
      ((((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).run t
        (((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).init x)).space)
          ≤ x.length ^ D + D := by
  have harith : x.length ^ e ≤ x.length ^ D + D := by
    have h3 := three_mul_pow_le_of_le (e := e) (D := D) (n := x.length) he hD
    have hle : x.length ^ e ≤ 3 * x.length ^ e :=
      Nat.le_mul_of_pos_left _ (show 0 < 3 by norm_num)
    exact le_trans hle h3
  have h0 := sliceMachineForAll_frontChain_space B l Hof CT q x (s := s)
    (Bsp := x.length ^ D + D) hH hCT
    (le_trans hPsp harith) (fun j hj => le_trans (hCsp j hj) harith)
  intro t ht
  exact h0 t ht

/-- **D（停机版）**：再加上「`frontSteps + 1 + s` 步时整链已停机」，
则空间界对**任意** `T`（尤其 `T = configCount k 3 S`）都成立。

这是 `SliceFamilySpace` 要的逐字形状：`∀ t ≤ T`，而不是 `∀ t ≤ 实际步数`。 -/
theorem sliceMachineForAll_space_all
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) (x : List Bool) {s e D : ℕ}
    {hsteps ctsteps : ℕ → ℕ}
    (hH : SliceFamilyFront.Station (Hof (coeffsOf q)) (fun n => SliceFamilyFront.oneEntry n)
      (fun n => SliceFamilyFront.oneEntry (EvalPolyTM.polyEval (coeffsOf q) n)) hsteps)
    (hCT : SliceFamilyFront.Station CT (fun m => SliceFamilyFront.oneEntry m)
      (fun m => entryTape B l m) ctsteps)
    (hPsp : ((frontTM (Hof (coeffsOf q)) CT).run
      (frontSteps (coeffsOf q) hsteps ctsteps x)
      ((frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ e)
    (hCsp : ∀ j ≤ s, ((EnumChain.chainTM B l.length).run j
      (⟨(EnumChain.chainTM B l.length).start,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).left,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).head,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).right⟩ : Cfg _ (Option Bool))).space
              ≤ x.length ^ e)
    (he : 1 ≤ e) (hD : e + 2 ≤ D)
    (hhalt : (((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).halted
      ((((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).run
        (frontSteps (coeffsOf q) hsteps ctsteps x + 1 + s)
        (((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).init x)))))
    (T : ℕ) :
    ∀ t ≤ T,
      ((((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).run t
        (((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).init x)).space)
          ≤ x.length ^ D + D :=
  space_all_steps_of_halted _ x
    (sliceMachineForAll_space B l Hof CT q x hH hCT hPsp hCsp he hD)
    hhalt T

end SliceMachineSpace

end SliceFamilySpace
end PvsNP
