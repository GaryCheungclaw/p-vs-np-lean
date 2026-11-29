/-
# L37 · 切片链带 oracle（`SliceFamilyOracle.lean`）

## 要解决的问题（L36 NOTES §5 缺口 2：G-O）

`SliceFamilyFin.sliceChainTMF` 的内层机 `B` 是**纯** `TM Qb (Option Bool)`。
可 `W ∈ OracleP A` 的内层验证器判 `y ∈ W` 时要**问 `A`**（`OTM`）。L28 已经做好
`EnumLoopOracle.loopOTM : OTM Qb (Option Bool) → OTM (Qb ⊕ Fin 6) (Option Bool)`
（`loopOTM_accepts_iff` / `loopOTM_halts_space` 全绿）。

本文件把**整条切片链**换成 `OTM`：内层循环是 `loopOTM B`，`B` 自己可以是 `OTM`
（要问 `A` 就在内层问）；前面三相加包装（`TM.toOTM`，`ask := accept`）用
`OTM.oseq` 串起来——`M ▸ N` 在 `M.ask` 处交接，带子与缓冲原样交给 `N`。

## 交付

| # | 名字 | 内容 |
|---|---|---|
| 1 | `chainOTMRaw` / `chainOTM` | `encInputTMF ▸ (剥段 ▸ (补白 ▸ loopOTM B))`，状态集 `⊕` 形 / `Fin K` 形 |
| 2 | `chainOTM_accepts_iff` | 接受 ⟺ `x ∈ rejectedCandLangO B A m`（存在长度 `m` 的被拒候选，**oracle 语义**）|
| 3 | `chainOTM_run` / `chainOTM_space` | `orun` 分解到「前缀 `T₁` 步 + 枚举 `t` 步」；空间 `≤ max(打印机, 枚举) + 常数` |
| 4 | `sliceMachineOracle` | `SliceMachine` 实例（`k = K + 1`、`m = 3`、`M` 显式）|
| 5 | `NOTES_L37_SLICEORACLE.md` | `k` 显式、`d` 怎么定、离 `hBufBdd`（`BufBudgetRun`）还差什么 |

## 关键手法

* **`Padded` 搬到 `OCfg`**：`PaddedO`（带子只差远端空白 + 缓冲逐字相同）沿 `ostep` 保持，
  于是 `orun` 的**状态轨迹**与从「理想入口」出发的完全一致（`paddedO_orun_state`）。
  这是把「打印机/剥段/补白」留在理想带子上做的唯一跳板。
* **三段 `run_oseq`**：`chainOTM_orun_prefix` 在前缀每一步都用 `OSeqProof.run_oseq`
  交接一次（打印机 →剥段 →补白 →循环），最后落在 `loopOTM` 的入口（只差远端空白）。
* **`loopOTM_accepts_state`**：`loopOTM_accepts_iff` 是「精确格局相等」形；本文件补一条
  **只看状态**的版本（接受态 `= inr 4`），这样链那侧只需要「状态 = accept」。

判据：零 sorry / 零 admit；`#print axioms` 见文件末尾。
-/

import PvsNP.SliceFamilyFin
import PvsNP.EnumLoopOracle
import PvsNP.OCat
import PvsNP.EnumClose
import PvsNP.EnumChainFull
import PvsNP.SelfRefSem
import PvsNP.AlphaBridge

namespace PvsNP
namespace SliceFamilyOracle

open PvsNP.UnaryPrinter (hdOf encWord)
open PvsNP.UnaryPrinterFin2 (padQ firstTime encInputTMF)
open PvsNP.EnumLoop (homeAt Padded)
open PvsNP.SliceFamilyFin (stateCard stateEquiv gammaEquiv)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 0. 右端的语言：oracle 语义的「存在长度 `m` 的被拒候选」 -/

/-- oracle 版「被拒候选语言」：存在长度 `m` 的 `s`，内层验证器 `B` 从「在家 + 空缓冲」
出发跑（**问 `A`**）到「拒绝态 + 在家 + 空缓冲」。这是 `rejectedCandLang` 的 OTM 对应物。 -/
def rejectedCandLangO {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool)) (A : List Bool → Bool)
    (m : ℕ) : Language :=
  {_x | ∃ (t : ℕ) (s : List Bool), s.length = m ∧
      B.orun A t (EnumLoopOracle.ohomeAt B.start s [])
        = EnumLoopOracle.ohomeAt B.reject s []}

/-! ## 1. OTM 的「只差远端空白」：`Padded` 搬到 `OCfg` -/

/-- 带缓冲的 `Padded`：带子只差远端空白，**缓冲逐字相同**。 -/
def PaddedO {Q : Type} (c c' : OCfg Q (Option Bool)) : Prop :=
  Padded c.cfg c'.cfg ∧ c'.buf = c.buf

/-- `Padded` 可复合（两段远端空白接起来）。 -/
theorem Padded_trans {Q : Type} {c c' c'' : Cfg Q (Option Bool)}
    (h1 : Padded c c') (h2 : Padded c' c'') : Padded c c'' := by
  obtain ⟨h1s, h1h, p1, q1, hl1, hr1⟩ := h1
  obtain ⟨h2s, h2h, p2, q2, hl2, hr2⟩ := h2
  refine ⟨h2s.trans h1s, h2h.trans h1h, p1 + p2, q1 + q2, ?_, ?_⟩
  · rw [hl2, hl1, List.append_assoc, ← List.replicate_add]
  · rw [hr2, hr1, List.append_assoc, ← List.replicate_add]

/-- `Padded` 在单步（`ostep`）下保持；缓冲不变（同状态同读头 ⇒ 同一个 `wr`）。 -/
theorem paddedO_ostep {Q : Type} [DecidableEq Q] (M : OTM Q (Option Bool))
    (hbl : M.blank = none) (O : List Bool → Bool)
    {c c' : OCfg Q (Option Bool)} (h : Padded c.cfg c'.cfg) (hb : c'.buf = c.buf) :
    Padded (M.ostep O c).cfg (M.ostep O c').cfg ∧ (M.ostep O c').buf = (M.ostep O c).buf := by
  obtain ⟨hst, hhd, p, qq, hl, hr⟩ := h
  by_cases hh : M.toTM.halted c.cfg
  · have hh' : M.toTM.halted c'.cfg := by
      rcases hh with h | h
      · exact Or.inl (hst.trans h)
      · exact Or.inr (hst.trans h)
    rw [OTM.ostep, if_pos hh, OTM.ostep, if_pos hh']
    exact ⟨⟨hst, hhd, p, qq, hl, hr⟩, hb⟩
  · have hh' : ¬M.toTM.halted c'.cfg := by
      rintro (h | h)
      · exact hh (Or.inl (hst.symm.trans h))
      · exact hh (Or.inr (hst.symm.trans h))
    by_cases ha : c.cfg.state = M.ask
    · have ha' : c'.cfg.state = M.ask := hst.trans ha
      rw [OTM.ostep, if_neg hh, if_pos ha, OTM.ostep, if_neg hh', if_pos ha', hb]
      refine ⟨⟨?_, hhd, p, qq, hl, hr⟩, rfl⟩
      simp only [OTM.answer]
    · have ha' : c'.cfg.state ≠ M.ask := fun h => ha (hst.symm.trans h)
      rw [OTM.ostep, if_neg hh, if_neg ha, OTM.ostep, if_neg hh', if_neg ha']
      simp only [OTM.plain]
      refine ⟨EnumLoop.padded_step M.toTM hbl ⟨hst, hhd, p, qq, hl, hr⟩, ?_⟩
      rw [hb, hst, hhd]

/-- `Padded` 沿 `orun` 保持；缓冲相同。 -/
theorem paddedO_orun {Q : Type} [DecidableEq Q] (M : OTM Q (Option Bool))
    (hbl : M.blank = none) (O : List Bool → Bool) :
    ∀ (t : ℕ) {c c' : OCfg Q (Option Bool)}, Padded c.cfg c'.cfg → c'.buf = c.buf →
      Padded (M.orun O t c).cfg (M.orun O t c').cfg ∧ (M.orun O t c').buf = (M.orun O t c).buf
  | 0, c, c', h, hb => ⟨h, hb⟩
  | t + 1, c, c', h, hb => by
    obtain ⟨h1, h2⟩ := paddedO_ostep M hbl O h hb
    exact paddedO_orun M hbl O t h1 h2

/-- 「只差远端空白」的两趟 run 状态轨迹逐字相同。 -/
theorem paddedO_orun_state {Q : Type} [DecidableEq Q] (M : OTM Q (Option Bool))
    (hbl : M.blank = none) (O : List Bool → Bool) (t : ℕ)
    {c c' : OCfg Q (Option Bool)} (h : Padded c.cfg c'.cfg) (hb : c'.buf = c.buf) :
    (M.orun O t c').cfg.state = (M.orun O t c).cfg.state :=
  (paddedO_orun M hbl O t h hb).1.1

/-! ## 2. 整链换成 `OTM`：`encInputTMF ▸ (剥段 ▸ (补白 ▸ loopOTM B))` -/

/-- 补白相 + 枚举相（`loopOTM B` 允许内层问 `A`）。 -/
noncomputable abbrev closeOTM {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool)) :
    OTM (Fin 4 ⊕ (Qb ⊕ Fin 6)) (Option Bool) :=
  (EnumLoop.padBlankTM).toOTM.oseq (EnumLoopOracle.loopOTM B)

/-- 剥段相 + 补白/枚举相。 -/
noncomputable abbrev chainOTMRest {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) :
    OTM (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool) :=
  (EnumLoop.stripTM l.length).toOTM.oseq (closeOTM B)

/-- **整链（`⊕` 形）**：打印机 ▸（剥段 ▸（补白 ▸ `loopOTM B`））。
状态类型与 `SliceFamilyFin.sliceChainTMRaw` **逐字相同**，只是第二段的内层机换成了 `OTM`。 -/
noncomputable abbrev chainOTMRaw {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    OTM (Fin (2 * (encWord m (l.flatMap CodeBits.unary)).length + 6) ⊕
        (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool) :=
  (encInputTMF m (l.flatMap CodeBits.unary)).toOTM.oseq (chainOTMRest B l)

/-- **整链（`Fin K` 形）**：状态集 `Fin (stateCard Qb m tab l.length)`。 -/
noncomputable abbrev chainOTM {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m : ℕ) :
    OTM (Fin (stateCard (Qb := Qb) m (l.flatMap CodeBits.unary) l.length)) (Option Bool) :=
  OTM.reindex (stateEquiv (Qb := Qb) m (l.flatMap CodeBits.unary) l.length) (chainOTMRaw B l m)

@[simp] theorem chainOTMRaw_blank {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) : (chainOTMRaw B l m).blank = none := rfl

@[simp] theorem chainOTMRaw_accept {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    (chainOTMRaw B l m).accept
      = (Sum.inr (Sum.inr (Sum.inr (Sum.inr (4 : Fin 6)))) :
          Fin (2 * (encWord m (l.flatMap CodeBits.unary)).length + 6) ⊕
            (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) := rfl

@[simp] theorem chainOTMRaw_start {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    (chainOTMRaw B l m).start
      = (Sum.inl (encInputTMF m (l.flatMap CodeBits.unary)).start :
          Fin (2 * (encWord m (l.flatMap CodeBits.unary)).length + 6) ⊕
            (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) := rfl

/-- `(M.oseq N).oinit x = embL ⟨M.init x, []⟩`（交接前的初始格局）。 -/
theorem oseq_oinit_embL {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : OTM Q₁ (Option Bool)) (N : OTM Q₂ (Option Bool)) (x : List Bool) :
    (M.oseq N).oinit x = OSeq.embL ⟨M.init x, []⟩ := by
  cases x <;> rfl

/-! ## 3. 前缀三段：打印机 → 剥段 → 补白（全是 `run_oseq` 交接） -/

/-- **第一段交接**：打印机跑 `firstTime` 步到 `ask`（`= accept`），交出 `encInputTMF_run`
的带子。 -/
theorem chainOTMRaw_step1 {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (A : List Bool → Bool) (x : List Bool) (j : ℕ) :
    (chainOTMRaw B l m).orun A
        (firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1 + j)
        ((chainOTMRaw B l m).oinit x)
      = OSeq.embR ((chainOTMRest B l).orun A j
          ⟨⟨(chainOTMRest B l).start, [none],
              hdOf (encWord m (l.flatMap CodeBits.unary)),
              (encWord m (l.flatMap CodeBits.unary)).tail.map some ++
                List.replicate (padQ (encWord m (l.flatMap CodeBits.unary)) x) none⟩, []⟩) := by
  have hnoHalt : ∀ i < firstTime (encWord m (l.flatMap CodeBits.unary)) x,
      ¬ ((encInputTMF m (l.flatMap CodeBits.unary)).halted
          ((encInputTMF m (l.flatMap CodeBits.unary)).run i
            ((encInputTMF m (l.flatMap CodeBits.unary)).init x))) := by
    intro i hi
    obtain ⟨h1, h2⟩ := UnaryPrinterFin2.encInputTMF_noHalt m (l.flatMap CodeBits.unary) x i hi
    rintro (h | h)
    · exact h1 h
    · exact h2 h
  have hpre : ∀ i < firstTime (encWord m (l.flatMap CodeBits.unary)) x,
      ¬ ((encInputTMF m (l.flatMap CodeBits.unary)).toOTM).toTM.halted
          (((encInputTMF m (l.flatMap CodeBits.unary)).toOTM).orun A i
            ⟨(encInputTMF m (l.flatMap CodeBits.unary)).init x, []⟩).cfg ∧
        (((encInputTMF m (l.flatMap CodeBits.unary)).toOTM).orun A i
            ⟨(encInputTMF m (l.flatMap CodeBits.unary)).init x, []⟩).cfg.state
          ≠ ((encInputTMF m (l.flatMap CodeBits.unary)).toOTM).ask := by
    intro i hi
    have hrun := TM.toOTM_run (encInputTMF m (l.flatMap CodeBits.unary)) A
      ⟨(encInputTMF m (l.flatMap CodeBits.unary)).init x, []⟩ i
      (fun k hk => hnoHalt k (lt_trans hk hi))
    rw [hrun]
    refine ⟨hnoHalt i hi, ?_⟩
    exact (UnaryPrinterFin2.encInputTMF_noHalt m (l.flatMap CodeBits.unary) x i hi).1
  have hc : (((encInputTMF m (l.flatMap CodeBits.unary)).toOTM).orun A
      (firstTime (encWord m (l.flatMap CodeBits.unary)) x)
      ⟨(encInputTMF m (l.flatMap CodeBits.unary)).init x, []⟩).cfg.state
      = ((encInputTMF m (l.flatMap CodeBits.unary)).toOTM).ask := by
    have hrun := TM.toOTM_run (encInputTMF m (l.flatMap CodeBits.unary)) A
      ⟨(encInputTMF m (l.flatMap CodeBits.unary)).init x, []⟩
      (firstTime (encWord m (l.flatMap CodeBits.unary)) x) hnoHalt
    rw [hrun]
    exact congrArg Cfg.state (UnaryPrinterFin2.encInputTMF_run m (l.flatMap CodeBits.unary) x)
  have hbl : (encInputTMF m (l.flatMap CodeBits.unary)).toOTM.blank
      = (chainOTMRest B l).blank := rfl
  have hres := OSeqProof.run_oseq (M := (encInputTMF m (l.flatMap CodeBits.unary)).toOTM)
    (N := chainOTMRest B l) hbl A ⟨(encInputTMF m (l.flatMap CodeBits.unary)).init x, []⟩
    (firstTime (encWord m (l.flatMap CodeBits.unary)) x) hpre hc j
  rw [show (chainOTMRaw B l m).oinit x
      = OSeq.embL ⟨(encInputTMF m (l.flatMap CodeBits.unary)).init x, []⟩ from by
    rw [oseq_oinit_embL]; rfl]
  rw [hres]
  have htape := TM.toOTM_run (encInputTMF m (l.flatMap CodeBits.unary)) A
    ⟨(encInputTMF m (l.flatMap CodeBits.unary)).init x, []⟩
    (firstTime (encWord m (l.flatMap CodeBits.unary)) x) hnoHalt
  rw [htape, UnaryPrinterFin2.encInputTMF_run m (l.flatMap CodeBits.unary) x]


/-- 打印机交出的带子（与 `encInputTMF_run` 右端逐字相同）。 -/
def printerTape (m : ℕ) (tab : List Bool) (x : List Bool) : EnumChainFull.Triple :=
  ⟨[none], hdOf (encWord m tab),
    (encWord m tab).tail.map some ++ List.replicate (padQ (encWord m tab) x) none⟩

/-- 剥段入口（打印机交出带子上的剥段起点）。 -/
def stripEntryCfg (l : List ℕ) (m : ℕ) (x : List Bool) : Cfg (Fin (l.length + 6)) (Option Bool) :=
  ⟨(EnumLoop.stripTM l.length).start,
    (printerTape m (l.flatMap CodeBits.unary) x).left,
    (printerTape m (l.flatMap CodeBits.unary) x).head,
    (printerTape m (l.flatMap CodeBits.unary) x).right⟩

/-- 剥段理想出口（`strip_init_run` 的右端）。 -/
def stripExitCfg (l : List ℕ) (m : ℕ) : Cfg (Fin (l.length + 6)) (Option Bool) :=
  ⟨EnumLoop.fidx l.length 0, List.replicate ((m + 1) + (l.sum + l.length)) none, some false,
    Count.pack (List.replicate (m - 1) false)⟩

/-- `stripTM` 的 `init` 形状（读头是 `hdOf`）。 -/
theorem stripTM_init_shape (k m : ℕ) (tab : List Bool) :
    (EnumLoop.stripTM k).init (encWord m tab)
      = ⟨(EnumLoop.stripTM k).start, [], hdOf (encWord m tab), (encWord m tab).tail.map some⟩ := by
  cases h : encWord m tab with
  | nil => rfl
  | cons b bs => rfl

/-- **第二段交接**：剥段跑 `(m+1)+(l.sum+l.length)` 步到 `ask`（`= accept`），交出
「理想出口 + 远端空白」的带子（`Padded` 到 `strip_init_run` 的理想出口）。 -/
theorem chainOTMRest_step2 {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (hm : 1 ≤ m) (hl : l ≠ [])
    (A : List Bool → Bool) (x : List Bool) (j : ℕ) :
    ∃ (SL : List (Option Bool)) (SH : Option Bool) (SR : List (Option Bool)),
      (chainOTMRest B l).orun A (((m + 1) + (l.sum + l.length)) + 1 + j)
          ⟨⟨Sum.inl (EnumLoop.stripTM l.length).start,
            (printerTape m (l.flatMap CodeBits.unary) x).left,
            (printerTape m (l.flatMap CodeBits.unary) x).head,
            (printerTape m (l.flatMap CodeBits.unary) x).right⟩, []⟩
        = OSeq.embR ((closeOTM B).orun A j
            ⟨⟨Sum.inl (EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩) ∧
      Padded (stripExitCfg l m)
        ⟨(EnumLoop.stripTM l.length).accept, SL, SH, SR⟩ := by
  obtain ⟨a, as, htab⟩ := EnumLoop.unary_exists_cons_flatMap l hl
  have hrep : List.replicate m false = false :: List.replicate (m - 1) false := by
    cases m with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  have hcanon : (EnumLoop.stripTM l.length).run ((m + 1) + (l.sum + l.length))
      ((EnumLoop.stripTM l.length).init (encWord m (l.flatMap CodeBits.unary)))
      = stripExitCfg l m := by
    have h := EnumLoop.strip_init_run m hm l hl a as false
      (List.replicate (m - 1) false) htab
    rw [show false :: List.replicate (m - 1) false = List.replicate m false from hrep.symm] at h
    simpa [encWord, stripExitCfg] using h
  -- 打印机带子与理想剥段入口只差远端空白
  have hpad0 : Padded ((EnumLoop.stripTM l.length).init (encWord m (l.flatMap CodeBits.unary)))
      (stripEntryCfg l m x) := by
    refine ⟨?_, ?_, 1, padQ (encWord m (l.flatMap CodeBits.unary)) x, ?_, ?_⟩
    · rw [stripTM_init_shape]; rfl
    · rw [stripTM_init_shape]; rfl
    · rw [stripTM_init_shape]; rfl
    · rw [stripTM_init_shape]; rfl
  -- 剥段从打印机带子出发的非停机（搬自理想停机事实）
  have hnoHaltCanon : ∀ i < (m + 1) + (l.sum + l.length),
      ¬ (EnumLoop.stripTM l.length).halted
        ((EnumLoop.stripTM l.length).run i
          ((EnumLoop.stripTM l.length).init (encWord m (l.flatMap CodeBits.unary)))) := by
    intro i hi
    obtain ⟨h1, h2⟩ := EnumLoop.strip_nonhalt m hm l hl a as false
      (List.replicate (m - 1) false) htab i hi
    rw [show false :: List.replicate (m - 1) false = List.replicate m false from hrep.symm] at h1 h2
    rintro (h | h)
    · exact h1 (by simpa [encWord] using h)
    · exact h2 (by simpa [encWord] using h)
  have hnoHaltPad : ∀ i < (m + 1) + (l.sum + l.length),
      ¬ (EnumLoop.stripTM l.length).halted ((EnumLoop.stripTM l.length).run i (stripEntryCfg l m x)) := by
    intro i hi
    have hi' := EnumLoop.padded_run (EnumLoop.stripTM l.length)
      (show (EnumLoop.stripTM l.length).blank = none from rfl) hpad0 i
    rintro (h | h)
    · exact hnoHaltCanon i hi (Or.inl (hi'.1.symm.trans h))
    · exact hnoHaltCanon i hi (Or.inr (hi'.1.symm.trans h))
  have hpre : ∀ i < (m + 1) + (l.sum + l.length),
      ¬ (EnumLoop.stripTM l.length).toOTM.toTM.halted
          ((EnumLoop.stripTM l.length).toOTM.orun A i ⟨stripEntryCfg l m x, []⟩).cfg ∧
        ((EnumLoop.stripTM l.length).toOTM.orun A i ⟨stripEntryCfg l m x, []⟩).cfg.state
          ≠ (EnumLoop.stripTM l.length).toOTM.ask := by
    intro i hi
    have hrun := TM.toOTM_run (EnumLoop.stripTM l.length) A ⟨stripEntryCfg l m x, []⟩ i
      (fun k hk => hnoHaltPad k (lt_trans hk hi))
    rw [hrun]
    exact ⟨hnoHaltPad i hi, fun h => hnoHaltPad i hi (Or.inl h)⟩
  have hstEntry : ((EnumLoop.stripTM l.length).run ((m + 1) + (l.sum + l.length))
      (stripEntryCfg l m x)).state = (EnumLoop.stripTM l.length).accept := by
    rw [show ((EnumLoop.stripTM l.length).run ((m + 1) + (l.sum + l.length)) (stripEntryCfg l m x)).state
        = ((EnumLoop.stripTM l.length).run ((m + 1) + (l.sum + l.length))
            ((EnumLoop.stripTM l.length).init (encWord m (l.flatMap CodeBits.unary)))).state
      from (EnumLoop.padded_run (EnumLoop.stripTM l.length)
        (show (EnumLoop.stripTM l.length).blank = none from rfl) hpad0
        ((m + 1) + (l.sum + l.length))).1, hcanon]
    rfl
  have hc : ((EnumLoop.stripTM l.length).toOTM.orun A ((m + 1) + (l.sum + l.length))
      ⟨stripEntryCfg l m x, []⟩).cfg.state = (EnumLoop.stripTM l.length).toOTM.ask := by
    have hrun := TM.toOTM_run (EnumLoop.stripTM l.length) A ⟨stripEntryCfg l m x, []⟩
      ((m + 1) + (l.sum + l.length)) hnoHaltPad
    rw [hrun]
    exact hstEntry
  have hbl : (EnumLoop.stripTM l.length).toOTM.blank = (closeOTM B).blank := rfl
  have hres := OSeqProof.run_oseq (M := (EnumLoop.stripTM l.length).toOTM) (N := closeOTM B)
    hbl A ⟨stripEntryCfg l m x, []⟩ ((m + 1) + (l.sum + l.length)) hpre hc j
  have hrunK : (EnumLoop.stripTM l.length).toOTM.orun A ((m + 1) + (l.sum + l.length))
      ⟨stripEntryCfg l m x, []⟩
      = ⟨(EnumLoop.stripTM l.length).run ((m + 1) + (l.sum + l.length)) (stripEntryCfg l m x), []⟩ :=
    TM.toOTM_run (EnumLoop.stripTM l.length) A ⟨stripEntryCfg l m x, []⟩
      ((m + 1) + (l.sum + l.length)) hnoHaltPad
  refine ⟨((EnumLoop.stripTM l.length).run ((m + 1) + (l.sum + l.length)) (stripEntryCfg l m x)).left,
    ((EnumLoop.stripTM l.length).run ((m + 1) + (l.sum + l.length)) (stripEntryCfg l m x)).head,
    ((EnumLoop.stripTM l.length).run ((m + 1) + (l.sum + l.length)) (stripEntryCfg l m x)).right, ?_, ?_⟩
  · change ((EnumLoop.stripTM l.length).toOTM.oseq (closeOTM B)).orun A
      (((m + 1) + (l.sum + l.length)) + 1 + j) (OSeq.embL ⟨stripEntryCfg l m x, []⟩) = _
    rw [hres, hrunK]
    rfl
  · have h2 := EnumLoop.padded_run (EnumLoop.stripTM l.length)
      (show (EnumLoop.stripTM l.length).blank = none from rfl) hpad0
      ((m + 1) + (l.sum + l.length))
    rw [hcanon] at h2
    obtain ⟨hst, hhd, p, qq, hl, hr⟩ := h2
    exact ⟨rfl, hhd, p, qq, hl, hr⟩


/-- `padBlankTM.init` 的形状。 -/
theorem pad_reset_init_shape (m : ℕ) (hm : 1 ≤ m) :
    (EnumLoop.padBlankTM).init (List.replicate m false)
      = ⟨(EnumLoop.padBlankTM).start, [], some false,
          List.map some (List.replicate (m - 1) false)⟩ := by
  rw [EnumLoop.replicate_false_cons hm]
  rfl

/-- **第三段交接**：补白机跑 `2m+2` 步到 `ask`（`= accept`），把循环入口（只差远端空白）交给
`loopOTM B`。 -/
theorem closeOTM_step3 {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (hm : 1 ≤ m) (A : List Bool → Bool)
    {SL : List (Option Bool)} {SH : Option Bool} {SR : List (Option Bool)}
    (hstr : Padded (stripExitCfg l m) ⟨(EnumLoop.stripTM l.length).accept, SL, SH, SR⟩)
    (j : ℕ) :
    ∃ (PL : List (Option Bool)) (PH : Option Bool) (PR : List (Option Bool)),
      (closeOTM B).orun A ((2 * m + 2) + 1 + j)
          ⟨⟨Sum.inl (EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩
        = OSeq.embR ((EnumLoopOracle.loopOTM B).orun A j ⟨⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩, []⟩) ∧
      Padded (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false)) ⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ := by
  obtain ⟨hst, hhd, p0, q0, hl0, hr0⟩ := hstr
  -- 补白机入口（理想 `init (replicate m false)`）与剥段实出口只差远端空白
  have hpad0 : Padded ((EnumLoop.padBlankTM).init (List.replicate m false))
      ⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩ := by
    refine ⟨?_, ?_, ((m + 1) + (l.sum + l.length)) + p0, q0, ?_, ?_⟩
    · rw [pad_reset_init_shape m hm]
    · rw [pad_reset_init_shape m hm]; exact hhd
    · rw [hl0, pad_reset_init_shape m hm]
      rw [List.nil_append,
        show (stripExitCfg l m).left = List.replicate ((m + 1) + (l.sum + l.length)) none from rfl]
      simp only [List.append_assoc, List.replicate_add]
    · rw [hr0, pad_reset_init_shape m hm]
      show Count.pack (List.replicate (m - 1) false) ++ List.replicate q0 none
          = List.map some (List.replicate (m - 1) false) ++ List.replicate q0 none
      rfl
  have hpadrun := EnumLoop.padded_run (EnumLoop.padBlankTM)
    (show (EnumLoop.padBlankTM).blank = none from rfl) hpad0 (2 * m + 2)
  have hnoHaltCanon : ∀ i < 2 * m + 2,
      ¬ (EnumLoop.padBlankTM).halted
        ((EnumLoop.padBlankTM).run i ((EnumLoop.padBlankTM).init (List.replicate m false))) := by
    intro i hi
    obtain ⟨h1, h2⟩ := EnumLoop.pad_nonhalt m hm i hi
    rintro (h | h)
    · exact h1 h
    · exact h2 h
  have hnoHalt : ∀ i < 2 * m + 2,
      ¬ (EnumLoop.padBlankTM).halted
        ((EnumLoop.padBlankTM).run i ⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩) := by
    intro i hi
    have hi' := EnumLoop.padded_run (EnumLoop.padBlankTM)
      (show (EnumLoop.padBlankTM).blank = none from rfl) hpad0 i
    rintro (h | h)
    · exact hnoHaltCanon i hi (Or.inl (hi'.1.symm.trans h))
    · exact hnoHaltCanon i hi (Or.inr (hi'.1.symm.trans h))
  have hpre : ∀ i < 2 * m + 2,
      ¬ (EnumLoop.padBlankTM).toOTM.toTM.halted
          ((EnumLoop.padBlankTM).toOTM.orun A i
            ⟨⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩).cfg ∧
        ((EnumLoop.padBlankTM).toOTM.orun A i
            ⟨⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩).cfg.state
          ≠ (EnumLoop.padBlankTM).toOTM.ask := by
    intro i hi
    have hrun := TM.toOTM_run (EnumLoop.padBlankTM) A
      ⟨⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩ i
      (fun k hk => hnoHalt k (lt_trans hk hi))
    rw [hrun]
    exact ⟨hnoHalt i hi, fun h => hnoHalt i hi (Or.inl h)⟩
  have hstate2 : ((EnumLoop.padBlankTM).run (2 * m + 2)
      ((EnumLoop.padBlankTM).init (List.replicate m false))).state
      = (EnumLoop.padBlankTM).accept := by
    rw [EnumLoop.pad_run_rep (m := m) hm]
    show (2 : Fin 4) = (EnumLoop.padBlankTM).accept
    decide
  have hstEntry : ((EnumLoop.padBlankTM).run (2 * m + 2)
      ⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩).state = (EnumLoop.padBlankTM).accept :=
    hpadrun.1.trans hstate2
  have hc : ((EnumLoop.padBlankTM).toOTM.orun A (2 * m + 2)
      ⟨⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩).cfg.state
      = (EnumLoop.padBlankTM).toOTM.ask := by
    have hrun := TM.toOTM_run (EnumLoop.padBlankTM) A
      ⟨⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩ (2 * m + 2) hnoHalt
    rw [hrun]
    exact hstEntry
  have hbl : (EnumLoop.padBlankTM).toOTM.blank = (EnumLoopOracle.loopOTM B).blank := rfl
  have hres := OSeqProof.run_oseq (M := (EnumLoop.padBlankTM).toOTM)
    (N := EnumLoopOracle.loopOTM B) hbl A
    ⟨⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩ (2 * m + 2) hpre hc j
  have hrunK : (EnumLoop.padBlankTM).toOTM.orun A (2 * m + 2)
      ⟨⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩
      = ⟨(EnumLoop.padBlankTM).run (2 * m + 2)
          ⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩ :=
    TM.toOTM_run (EnumLoop.padBlankTM) A
      ⟨⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩ (2 * m + 2) hnoHalt
  refine ⟨((EnumLoop.padBlankTM).run (2 * m + 2)
      ⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩).left,
    ((EnumLoop.padBlankTM).run (2 * m + 2)
      ⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩).head,
    ((EnumLoop.padBlankTM).run (2 * m + 2)
      ⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩).right, ?_, ?_⟩
  · change ((EnumLoop.padBlankTM).toOTM.oseq (EnumLoopOracle.loopOTM B)).orun A
      ((2 * m + 2) + 1 + j)
      (OSeq.embL ⟨⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩, []⟩) = _
    rw [hres, hrunK]
    rfl
  · -- Padded：`homeAt` ← 补白机理想出口 ← 补白机实出口
    have hstB := hpadrun.1
    have hhdB := hpadrun.2.1
    obtain ⟨pB, qB, hlB, hrB⟩ := hpadrun.2.2
    have hcanonEq := EnumLoop.pad_run_rep (m := m) hm
    have hlB' : ((EnumLoop.padBlankTM).run (2 * m + 2)
        ⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩).left
        = [none] ++ List.replicate pB none := by
      rw [hlB, hcanonEq]
    have hrB' : ((EnumLoop.padBlankTM).run (2 * m + 2)
        ⟨(EnumLoop.padBlankTM).start, SL, SH, SR⟩).right
        = Count.pack (List.replicate (m - 1) false) ++ List.replicate (1 + qB) none := by
      rw [hrB, hcanonEq, List.append_assoc]
      rw [show ([none] : List (Option Bool)) = List.replicate 1 none from rfl, List.replicate_add]
    refine ⟨?_, ?_, pB, 1 + qB, ?_, ?_⟩
    · rw [EnumLoop.replicate_false_cons hm, EnumLoop.homeAt_cons]
    · rw [EnumLoop.replicate_false_cons hm, EnumLoop.homeAt_cons, hhdB, hcanonEq]
    · rw [EnumLoop.replicate_false_cons hm, EnumLoop.homeAt_cons]; exact hlB'
    · rw [EnumLoop.replicate_false_cons hm, EnumLoop.homeAt_cons]; exact hrB'



/-! ## 4. 整条前缀：`T₁` 步后落在 `loopOTM` 入口（只差远端空白） -/

/-- 前缀总步数：打印机 `+1+`（剥段 `+1+`（补白 `+1`））。 -/
def prefixTime (l : List ℕ) (m : ℕ) (x : List Bool) : ℕ :=
  firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1 +
    (((m + 1) + (l.sum + l.length)) + 1 + ((2 * m + 2) + 1))

/-- **前缀定理**：整链跑 `prefixTime` 步后，状态 = `loopOTM` 入口（`inl B.start` 三级嵌进 `⊕`），
带子 `Padded` 到理想入口 `homeAt (inl B.start) (0^m)`，缓冲空。 -/
theorem chainOTMRaw_orun_prefix {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (hm : 1 ≤ m) (hl : l ≠ [])
    (A : List Bool → Bool) (x : List Bool) :
    ∃ (PL : List (Option Bool)) (PH : Option Bool) (PR : List (Option Bool)),
      (chainOTMRaw B l m).orun A (prefixTime l m x) ((chainOTMRaw B l m).oinit x)
        = ⟨⟨(Sum.inr (Sum.inr (Sum.inr (Sum.inl B.start))) :
              Fin (2 * (encWord m (l.flatMap CodeBits.unary)).length + 6) ⊕
                (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))),
            PL, PH, PR⟩, []⟩ ∧
      Padded (homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false))
        (⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
  obtain ⟨SL, SH, SR, hEq2, hPad2⟩ := chainOTMRest_step2 B l m hm hl A x ((2 * m + 2) + 1)
  obtain ⟨PL, PH, PR, hEq3, hPad3⟩ := closeOTM_step3 B l m hm A hPad2 0
  refine ⟨PL, PH, PR, ?_, hPad3⟩
  rw [prefixTime, chainOTMRaw_step1 B l m A x
    (((m + 1) + (l.sum + l.length)) + 1 + ((2 * m + 2) + 1))]
  have hcfg : (⟨⟨(chainOTMRest B l).start, [none],
        hdOf (encWord m (l.flatMap CodeBits.unary)),
        (encWord m (l.flatMap CodeBits.unary)).tail.map some ++
          List.replicate (padQ (encWord m (l.flatMap CodeBits.unary)) x) none⟩,
        []⟩ : OCfg (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool))
      = ⟨⟨Sum.inl (EnumLoop.stripTM l.length).start,
          (printerTape m (l.flatMap CodeBits.unary) x).left,
          (printerTape m (l.flatMap CodeBits.unary) x).head,
          (printerTape m (l.flatMap CodeBits.unary) x).right⟩, []⟩ := rfl
  rw [hcfg]
  rw [hEq2]
  rw [show (2 * m + 2 + 1) = (2 * m + 2 + 1 + 0) from rfl, hEq3]
  rfl

/-! ## 5. `loopOTM` 的「只看状态」接受判据 -/

/-- `loopOTM_accepts_iff` 的**状态版**：接受（落在 `inr 4`）⟺ 存在长度 `m` 的被拒候选。 -/
theorem loopOTM_accepts_state {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept)
    (hsR : B.start ≠ B.reject) (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g, B.wr B.accept g = none) (hwrR : ∀ g, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : EnumLoopOracle.CleanHaltsB_O B A m b) :
    (∃ K : ℕ, ((EnumLoopOracle.loopOTM B).orun A K
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool))).cfg.state = (EnumLoopOracle.loopOTM B).accept)
      ↔ (∃ (k t : ℕ) (s : List Bool), k < 2 ^ m ∧
          Count.incN k (List.replicate m false) = some s ∧
          B.orun A t (EnumLoopOracle.ohomeAt B.start s [])
            = EnumLoopOracle.ohomeAt B.reject s []) := by
  constructor
  · rintro ⟨K, hst⟩
    have hinv := EnumLoopOracle.oreInv_all B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc K
    rcases hinv with
      ⟨bs, t, i, hlen, hit, hstop, hsafe, heq⟩
      | ⟨bs, j, k₁, hlen, hjk, heq, hshape, hend⟩
      | ⟨bs, t, hlen, heq, hbody⟩
      | hstate
    · exfalso
      have h := congrArg (fun x => x.cfg.state) heq
      rw [hst] at h
      exact Sum.inr_ne_inl h
    · exfalso
      obtain ⟨qc, h4, h2, hstq⟩ := hshape j hjk
      have hcong := congrArg (fun x => x.cfg.state) heq
      rw [hst] at hcong
      rw [hstq] at hcong
      exact h4 (Sum.inr.inj hcong).symm
    · obtain ⟨k, hk, hinc⟩ := SelfRefSem.incN_complete hlen
      exact ⟨k, t, bs, hk, hinc, hbody⟩
    · exfalso
      rw [hstate] at hst
      exact absurd (Sum.inr.inj hst) (by decide)
  · rintro ⟨k, t, s, hk, hinc, hbody⟩
    obtain ⟨K, s', hK⟩ := EnumLoopOracle.loopOTM_some_reject_accepts B hblank hne
      haskA haskR hwrA hwrR A m b hc hinc hbody
    refine ⟨K, ?_⟩
    rw [hK, EnumLoop.homeAt_state_self]
    show (Sum.inr (4 : Fin 6) : Qb ⊕ Fin 6) = Sum.inr (4 : Fin 6)
    rfl



/-! ## 6. 整链的接受判据（`oracle` 语义） -/

/-- `orun` 对步数可加。 -/
theorem orun_add {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool) :
    ∀ (a b : ℕ) (c : OCfg Q Γ), M.orun O (a + b) c = M.orun O b (M.orun O a c)
  | 0, b, c => by simp [OTM.orun]
  | a + 1, b, c => by
    rw [Nat.succ_add, OTM.orun]
    exact orun_add M O a b (M.ostep O c)

/-- 三级 `embR` 的演化：整链在循环域里与 `loopOTM` 同步（无条件，含询问）。 -/
theorem chainOTMRaw_run_emb3 {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (A : List Bool → Bool) (t : ℕ)
    (c : OCfg (Qb ⊕ Fin 6) (Option Bool)) :
    (chainOTMRaw B l m).orun A t (OSeq.embR (OSeq.embR (OSeq.embR c)))
      = OSeq.embR (OSeq.embR (OSeq.embR ((EnumLoopOracle.loopOTM B).orun A t c))) := by
  rw [OSeqProof.run_embR (M := (encInputTMF m (l.flatMap CodeBits.unary)).toOTM)
    (N := chainOTMRest B l) (hbl := rfl) A _ t]
  rw [OSeqProof.run_embR (M := (EnumLoop.stripTM l.length).toOTM)
    (N := closeOTM B) (hbl := rfl) A _ t]
  rw [OSeqProof.run_embR (M := (EnumLoop.padBlankTM).toOTM)
    (N := EnumLoopOracle.loopOTM B) (hbl := rfl) A _ t]

/-- 整链三层 `embR` 之后的状态投影（`rfl`）。 -/
theorem emb3_chain_state {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (c : OCfg (Qb ⊕ Fin 6) (Option Bool)) :
    (OSeq.embR (OSeq.embR (OSeq.embR c))).cfg.state
      = (Sum.inr (Sum.inr (Sum.inr c.cfg.state)) :
          Fin (2 * (encWord m (l.flatMap CodeBits.unary)).length + 6) ⊕
            (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) := rfl

/-- 链的接受态与三层 `embR` 型的任何状态都不等。 -/
theorem emb3_state_ne_chainAccept {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (c : OCfg (Qb ⊕ Fin 6) (Option Bool))
    (hs : ∀ q : Fin 6, c.cfg.state ≠ Sum.inr q) :
    (OSeq.embR (OSeq.embR (OSeq.embR c))).cfg.state ≠ (chainOTMRaw B l m).accept := by
  intro h
  rw [emb3_chain_state (B := B) l m, chainOTMRaw_accept] at h
  have h3 := (Sum.inr.injEq _ _).mp ((Sum.inr.injEq _ _).mp ((Sum.inr.injEq _ _).mp h))
  exact absurd h3 (hs 4)

/-- **整链接受 ⟺ 存在长度 `m` 的被拒候选**（`B` 可以是 `OTM`，内层问 `A`）。 -/
theorem chainOTM_accepts_iff {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m : ℕ) (hm : 1 ≤ m) (hl : l ≠ [])
    (A : List Bool → Bool) (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (haskA : B.ask ≠ B.accept)
    (haskR : B.ask ≠ B.reject) (hwrA : ∀ g, B.wr B.accept g = none)
    (hwrR : ∀ g, B.wr B.reject g = none) (b : ℕ)
    (hc : EnumLoopOracle.CleanHaltsB_O B A m b) (x : List Bool) :
    (∃ T : ℕ, ((chainOTM B l m).orun A T ((chainOTM B l m).oinit x)).cfg.state
        = (chainOTM B l m).accept)
      ↔ x ∈ rejectedCandLangO B A m := by
  -- 换到 `⊕` 形
  have hraw :
      (∃ T : ℕ, ((chainOTM B l m).orun A T ((chainOTM B l m).oinit x)).cfg.state
          = (chainOTM B l m).accept)
      ↔ (∃ T : ℕ, ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.state
          = (chainOTMRaw B l m).accept) := by
    constructor
    · rintro ⟨T, hT⟩
      refine ⟨T, ?_⟩
      rw [OTMProof.reindex_oinit, OTMProof.reindex_orun] at hT
      exact (stateEquiv (Qb := Qb) m (l.flatMap CodeBits.unary) l.length).injective hT
    · rintro ⟨T, hT⟩
      refine ⟨T, ?_⟩
      rw [OTMProof.reindex_oinit, OTMProof.reindex_orun]
      exact congrArg (stateEquiv (Qb := Qb) m (l.flatMap CodeBits.unary) l.length) hT
  rw [hraw]
  -- 前缀分解
  obtain ⟨PL, PH, PR, hprefix, hpad⟩ := chainOTMRaw_orun_prefix B l m hm hl A x
  set EP : OCfg (Qb ⊕ Fin 6) (Option Bool) :=
    ⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩ with hEPdef
  set EC : OCfg (Qb ⊕ Fin 6) (Option Bool) :=
    ⟨homeAt (Sum.inl B.start : Qb ⊕ Fin 6) (List.replicate m false), []⟩ with hECdef
  have hpadEP : Padded EC.cfg EP.cfg := by rw [hEPdef, hECdef]; exact hpad
  have hbufEP : EP.buf = EC.buf := by rw [hEPdef, hECdef]
  have hprefix' : (chainOTMRaw B l m).orun A (prefixTime l m x) ((chainOTMRaw B l m).oinit x)
      = OSeq.embR (OSeq.embR (OSeq.embR EP)) := hprefix
  -- 前缀后的演化
  have hevolve : ∀ t : ℕ, (chainOTMRaw B l m).orun A (prefixTime l m x + t)
      ((chainOTMRaw B l m).oinit x)
      = OSeq.embR (OSeq.embR (OSeq.embR ((EnumLoopOracle.loopOTM B).orun A t EP))) := by
    intro t
    rw [orun_add, hprefix', chainOTMRaw_run_emb3]
  constructor
  · rintro ⟨T, hT⟩
    rcases Nat.lt_or_ge T (prefixTime l m x) with hlt | hge
    · -- 前缀内：接受态冻结 ⇒ 前缀末端也是接受态，与前缀末端形（三层 `inr`）矛盾
      exfalso
      have hstep : (chainOTMRaw B l m).orun A (prefixTime l m x) ((chainOTMRaw B l m).oinit x)
          = (chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x) := by
        have hadd : T + (prefixTime l m x - T) = prefixTime l m x :=
          Nat.add_sub_of_le (Nat.le_of_lt hlt)
        calc (chainOTMRaw B l m).orun A (prefixTime l m x) ((chainOTMRaw B l m).oinit x)
            = (chainOTMRaw B l m).orun A (T + (prefixTime l m x - T))
                ((chainOTMRaw B l m).oinit x) := by rw [hadd]
          _ = (chainOTMRaw B l m).orun A (prefixTime l m x - T)
                ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)) :=
              orun_add (chainOTMRaw B l m) A T (prefixTime l m x - T) _
          _ = (chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x) :=
              OTM.orun_of_halted (M := chainOTMRaw B l m) A (Or.inl hT) _
      have hacc : (OSeq.embR (OSeq.embR (OSeq.embR EP))).cfg.state
          = (chainOTMRaw B l m).accept := by
        rw [← hprefix', hstep]
        exact hT
      refine emb3_state_ne_chainAccept B l m EP ?_ hacc
      rw [hEPdef]
      intro q
      simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [hevolve t] at hT
      have hloop : ((EnumLoopOracle.loopOTM B).orun A t EP).cfg.state
          = (EnumLoopOracle.loopOTM B).accept := by
        rw [emb3_chain_state (B := B) l m, chainOTMRaw_accept] at hT
        exact (Sum.inr.injEq _ _).mp ((Sum.inr.injEq _ _).mp
          ((Sum.inr.injEq _ _).mp hT))
      have hcanon : ((EnumLoopOracle.loopOTM B).orun A t EC).cfg.state
          = (EnumLoopOracle.loopOTM B).accept :=
        (paddedO_orun_state (EnumLoopOracle.loopOTM B)
          (show (EnumLoopOracle.loopOTM B).blank = none from rfl) A t hpadEP hbufEP).symm.trans hloop
      obtain ⟨k, t', s, hk, hinc, hbody⟩ :=
        (loopOTM_accepts_state B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc).mp
          ⟨t, hcanon⟩
      have hP := (SelfRefSem.exists_candidate_iff m
        (fun s => ∃ t : ℕ, B.orun A t (EnumLoopOracle.ohomeAt B.start s [])
          = EnumLoopOracle.ohomeAt B.reject s [])).mp ⟨k, hk, s, hinc, t', hbody⟩
      obtain ⟨s', hlen', t'', hbody'⟩ := hP
      exact ⟨t'', s', hlen', hbody'⟩
  · rintro ⟨t, s, hlen, hbody⟩
    have hcand := (SelfRefSem.exists_candidate_iff m
      (fun s => ∃ t : ℕ, B.orun A t (EnumLoopOracle.ohomeAt B.start s [])
        = EnumLoopOracle.ohomeAt B.reject s [])).mpr ⟨s, hlen, t, hbody⟩
    obtain ⟨k, hk, s', hinc, t', hbody'⟩ := hcand
    obtain ⟨K, hK⟩ := (loopOTM_accepts_state B hblank hne hsA hsR haskA haskR hwrA hwrR
      A m b hc).mpr ⟨k, t', s', hk, hinc, hbody'⟩
    have hEPst : ((EnumLoopOracle.loopOTM B).orun A K EP).cfg.state
        = (EnumLoopOracle.loopOTM B).accept :=
      (paddedO_orun_state (EnumLoopOracle.loopOTM B)
        (show (EnumLoopOracle.loopOTM B).blank = none from rfl) A K hpadEP hbufEP).trans hK
    refine ⟨prefixTime l m x + K, ?_⟩
    rw [hevolve K, emb3_chain_state (B := B) l m, chainOTMRaw_accept, hEPst]
    rw [show (EnumLoopOracle.loopOTM B).accept = Sum.inr (4 : Fin 6) from rfl]

/-! ## 7. 步数与空间 -/

/-- 前缀步数的逐段分解：打印机 `firstTime` + 交接 1 + 剥段 + 交接 1 + 补白 + 交接 1。 -/
theorem prefixTime_eq (l : List ℕ) (m : ℕ) (x : List Bool) :
    prefixTime l m x
      = firstTime (encWord m (l.flatMap CodeBits.unary)) x + 1
        + (((m + 1) + (l.sum + l.length)) + 1) + ((2 * m + 2) + 1) := by
  unfold prefixTime; omega

/-- `embR` 不改空间（左带、读头、右带都没动）。 -/
theorem embR_space {Q₁ Q₂ : Type} (c : OCfg Q₂ (Option Bool)) :
    (OSeq.embR (Q₁ := Q₁) c).cfg.space = c.cfg.space := rfl

/-- **`orun` 分解**：前缀 `prefixTime` 步之后，整链完全按枚举循环（三层 `embR`）走。 -/
theorem chainOTMRaw_orun_decomp {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (hm : 1 ≤ m) (hl : l ≠ []) (A : List Bool → Bool) (x : List Bool) :
    ∃ (PL : List (Option Bool)) (PH : Option Bool) (PR : List (Option Bool)),
      ∀ t : ℕ, (chainOTMRaw B l m).orun A (prefixTime l m x + t)
          ((chainOTMRaw B l m).oinit x)
        = OSeq.embR (OSeq.embR (OSeq.embR ((EnumLoopOracle.loopOTM B).orun A t
            (⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
              Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩)))) := by
  obtain ⟨PL, PH, PR, hprefix, -⟩ := chainOTMRaw_orun_prefix B l m hm hl A x
  refine ⟨PL, PH, PR, fun t => ?_⟩
  have hp : (chainOTMRaw B l m).orun A (prefixTime l m x) ((chainOTMRaw B l m).oinit x)
      = OSeq.embR (OSeq.embR (OSeq.embR
          (⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
            Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool)))) := hprefix
  rw [orun_add, hp, chainOTMRaw_run_emb3]

/-- **整链的空间账**：前缀段由 `Spre` 兜住（逐段实测），之后逐字等于枚举循环的空间，
故整体 `≤ max Spre S`。 -/
theorem chainOTMRaw_space {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) (hm : 1 ≤ m) (hl : l ≠ []) (A : List Bool → Bool) (x : List Bool) :
    ∃ (PL : List (Option Bool)) (PH : Option Bool) (PR : List (Option Bool)),
      ∀ (Spre S : ℕ),
        (∀ T ≤ prefixTime l m x,
          ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre) →
        (∀ t : ℕ, ((EnumLoopOracle.loopOTM B).orun A t
            (⟨(⟨(Sum.inl B.start : Qb ⊕ Fin 6), PL, PH, PR⟩ :
              Cfg (Qb ⊕ Fin 6) (Option Bool)), []⟩)).cfg.space ≤ S) →
        ∀ T : ℕ, ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space
          ≤ max Spre S := by
  obtain ⟨PL, PH, PR, hdec⟩ := chainOTMRaw_orun_decomp B l m hm hl A x
  refine ⟨PL, PH, PR, fun Spre S hpre hloop T => ?_⟩
  rcases Nat.lt_or_ge T (prefixTime l m x) with hlt | hge
  · exact le_trans (hpre T (Nat.le_of_lt hlt)) (le_max_left _ _)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [hdec t, embR_space, embR_space, embR_space]
    exact le_trans (hloop t) (le_max_right _ _)

/-! ## 8. `SliceMachine` 实例（`B` 允许问 `A`） -/

/-- 换字母表不改「接受 + 空间」：`Option Bool` 形的整链与 `Fin 3` 形逐时刻对应。 -/
theorem mapSym_OAccepts_iff {k : ℕ} (e : Option Bool → Fin 3)
    (he : Function.Injective e) (M : OTM (Fin k) (Option Bool)) (A : List Bool → Bool)
    (x : List Bool) (S T : ℕ) :
    OAcceptsInSpace (M.mapSym e) A x S T
      ↔ ((M.orun A T (M.oinit x)).cfg.state = M.accept
        ∧ ∀ t ≤ T, (M.orun A t (M.oinit x)).cfg.space ≤ S) := by
  have hcfg : ∀ t : ℕ, (M.mapSym e).orun A t ((M.mapSym e).oinit x)
      = OCfg.mapSym e (M.orun A t (M.oinit x)) := by
    intro t
    rw [OTMProof.mapSym_oinit, OTMProof.mapSym_orun e M he]
  have hspace : ∀ t : ℕ,
      ((M.mapSym e).orun A t ((M.mapSym e).oinit x)).cfg.space
        = (M.orun A t (M.oinit x)).cfg.space := by
    intro t
    rw [hcfg t]
    simp [OCfg.mapSym, Cfg.mapSym, Cfg.space]
  have hstate : ∀ t : ℕ,
      ((M.mapSym e).orun A t ((M.mapSym e).oinit x)).cfg.state
        = (M.orun A t (M.oinit x)).cfg.state := by
    intro t
    rw [hcfg t]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hstate T] at h1
      rw [h1]
      rfl
    · intro t ht
      rw [← hspace t]
      exact h2 t ht
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hstate T, h1]
      rfl
    · intro t ht
      rw [hspace t]
      exact h2 t ht

/-- **整链的 `Fin 3` 形态**：`k = K = stateCard …`（已含 `|Qb| + 6`），`m = 3`。 -/
noncomputable def sliceChainOracle {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m : ℕ) :
    OTM (Fin (stateCard (Qb := Qb) m (l.flatMap CodeBits.unary) l.length)) (Fin 3) :=
  (chainOTM B l m).mapSym gammaEquiv

/-- **`SliceMachine` 实例（切片链带 `oracle`）**：`M = chainOTM ▸ gammaEquiv`。 -/
noncomputable def sliceMachineOracle {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m d : ℕ) : SliceMachine where
  k := stateCard (Qb := Qb) m (l.flatMap CodeBits.unary) l.length
  m := 3
  M := sliceChainOracle B l m
  d := d

@[simp] theorem sliceMachineOracle_k {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m d : ℕ) :
    (sliceMachineOracle B l m d).k
      = stateCard (Qb := Qb) m (l.flatMap CodeBits.unary) l.length := rfl

@[simp] theorem sliceMachineOracle_m {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m d : ℕ) :
    (sliceMachineOracle B l m d).m = 3 := rfl

/-- 实例的 `M` 与整链的 `OAcceptsInSpace` 逐字一致。 -/
theorem sliceMachineOracle_OAccepts_iff {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m d : ℕ) (A : List Bool → Bool)
    (x : List Bool) (S T : ℕ) :
    OAcceptsInSpace (sliceMachineOracle B l m d).M A x S T
      ↔ ((chainOTM B l m).orun A T ((chainOTM B l m).oinit x)).cfg.state
            = (chainOTM B l m).accept
        ∧ ∀ t ≤ T, ((chainOTM B l m).orun A t ((chainOTM B l m).oinit x)).cfg.space ≤ S :=
  mapSym_OAccepts_iff gammaEquiv gammaEquiv.injective (chainOTM B l m) A x S T


end SliceFamilyOracle
end PvsNP

#print axioms PvsNP.SliceFamilyOracle.chainOTM_accepts_iff
#print axioms PvsNP.SliceFamilyOracle.chainOTMRaw_orun_decomp
#print axioms PvsNP.SliceFamilyOracle.chainOTMRaw_space
#print axioms PvsNP.SliceFamilyOracle.sliceMachineOracle_OAccepts_iff
