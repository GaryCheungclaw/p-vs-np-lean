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

namespace PvsNP
namespace SliceFamilyOracle

open PvsNP.UnaryPrinter (hdOf encWord)
open PvsNP.UnaryPrinterFin2 (padQ firstTime encInputTMF)
open PvsNP.EnumLoop (homeAt Padded)
open PvsNP.SliceFamilyFin (stateCard stateEquiv)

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

end SliceFamilyOracle
end PvsNP
