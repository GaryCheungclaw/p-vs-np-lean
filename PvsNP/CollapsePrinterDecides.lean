/-
# L257 · P2：打印机的 `decides` 定理（接 `deciderLang`）

`CodeOracleStrict` 已把打印机当判定机用到 `DSPACEStrict`（要求**整台机在预算内停机**）。
本文件回答 L255 留下的 P2 问题：**`codePrinterOTM s` 到底判定哪个语言？**

结论（都是真定理，零 sorry）：

* `printer_decides_at_budget`：**无条件** —— 对任意 `x`，存在预算 `S ≥ |x|^s.d + s.d`，
  打印机在多项式步内停机，且「接受 ⟺ `acceptsInSpace s.M x S = true`」。
  这是打印机**真正**算的东西：把链吐出的预算 `blkL.length` 原样问 `codeOracle2`。
* `printerObligation_of_halts`：**只要 `s.M` 在口径预算 `|x|^s.d+s.d` 内停机**
  （即 `InSpaceStrictly` 的第一条），打印机就满足 L255 的 `PrinterObligation`，
  于是判定**恰好** `deciderLang s`。
* `deciderLang_mem_OracleP_of_halting`：⇒ `deciderLang s ∈ P^{codeOracle2}`。
* `pspace_subset_OracleP_of_all_halting`：若**每台** `SpaceDecider` 都在其口径预算内停机，
  则 `PSPACE ⊆ P^{codeOracle2}`。

## ⚠️ 诚实记录：为什么需要「停机」这条

`PSPACE` 在仓库里是「弱」定义：`deciderLang s = {x | acceptsInSpace s.M x (|x|^d+d) = true}`，
**不含停机承诺**。`acceptsInSpace` 在「超预算」和「超时」两种情况下都返回 `false`。
于是存在这样的机器：`x` 在预算 `|x|^d+d` 内没跑完（`acceptsInSpace = false`），
但在更大的预算 `S`（打印机吐出的 `blkL.length`）内**停机接受** ⇒ 打印机接受 `x`，
而 `x ∉ deciderLang s`。所以「打印机判定 `deciderLang s`」在**没有停机假设时是假命题**，
不能硬证；能证的是上面 `printer_decides_at_budget`（预算版），
以及「停机假设下 = `deciderLang s`」（`printerObligation_of_halts`）。

这正是 `DSPACEStrict ⊆ PSPACE` 那条包含关系（`ClockStrict`）之后剩下的缝：
`PSPACE ⊆ P^{codeOracle2}` 的**全部内容** = 「弱空间类 = 强空间类」，
与打印机本身无关（打印机这一半已彻底做完）。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
未改任何既有 `.lean`。
-/

import PvsNP.CodeOracleStrict
import PvsNP.CollapseReductionPlan

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

namespace PvsNP

open Polynomial

/-! ## §1 通用：停机后可以「补步」到更大的时间界 -/

/-- 在 `K` 步停机 ⇒ 跑 `T ≥ K` 步与跑 `K` 步同结果。 -/
theorem codePrinterOTM_orun_pad {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (O : List Bool → Bool) {c : OCfg Q Γ} {K T : ℕ} (hK : K ≤ T)
    (hh : M.toTM.halted (M.orun O K c).cfg) :
    M.orun O T c = M.orun O K c := by
  have hT : T = K + (T - K) := (Nat.add_sub_of_le hK).symm
  rw [hT, OTM.orun_add]
  exact OTM.orun_of_halted (M := M) (O := O) (c := M.orun O K c) (h := hh) (T - K)

/-! ## §2 空输入：守卫一步直接落到 `acceptsInSpace s.M [] (0^d + d)` -/

/-- **空输入版 decides**（无条件，`x = []`）。 -/
theorem printer_decides_nil (s : SpaceDecider) :
    ((codePrinterOTM s).orun codeOracle2 ((codePrinterPoly s).eval ([] : List Bool).length)
        ((codePrinterOTM s).oinit [])).cfg.state = (codePrinterOTM s).accept
      ↔ acceptsInSpace s.M [] ((([] : List Bool).length) ^ s.d + s.d) = true := by
  classical
  have hstep : (codePrinterOTM s).orun codeOracle2 1 ((codePrinterOTM s).oinit []) =
      (⟨⟨Sum.inr (if acceptsInSpace s.M [] (0 ^ s.d + s.d)
            then (codePrinterInner s).accept else (codePrinterInner s).reject),
          [], (0 : Γ₅), []⟩, []⟩ : OCfg (QP s) Γ₅) := by
    rw [OTM.orun_succ, codePrinterOTM_oinit_nil]
    exact codePrinterOTM_guard_empty s codeOracle2 [] []
  have hhalt : (codePrinterOTM s).toTM.halted
      ((codePrinterOTM s).orun codeOracle2 1 ((codePrinterOTM s).oinit [])).cfg := by
    rw [hstep]
    simp only [TM.halted, codePrinterOTM_accept, codePrinterOTM_reject]
    by_cases hacc : acceptsInSpace s.M [] (0 ^ s.d + s.d) = true
    · exact Or.inl (by rw [if_pos hacc])
    · exact Or.inr (by rw [if_neg hacc])
  have hT1 : 1 ≤ (codePrinterPoly s).eval ([] : List Bool).length := by
    simpa using codePrinterPoly_eval_zero s
  have hpad := codePrinterOTM_orun_pad (codePrinterOTM s) codeOracle2 (c := (codePrinterOTM s).oinit [])
    hT1 hhalt
  rw [hpad, hstep, codePrinterOTM_accept]
  by_cases hacc : acceptsInSpace s.M [] (0 ^ s.d + s.d) = true
  · rw [if_pos hacc]
    exact ⟨fun _ => hacc, fun _ => rfl⟩
  · rw [if_neg hacc]
    exact ⟨fun h => absurd (Sum.inr.inj h).symm (codePrinterInner_accept_ne_reject s),
      fun h => absurd h hacc⟩

/-! ## §3 非空输入：预算版 + 停机假设版 -/

/-- **非空输入版 decides（预算版，无条件）**：存在 `S ≥ |x|^d + d`，多项式步内停机，
接受 ⟺ `acceptsInSpace s.M x S`。 -/
theorem printer_decides_cons (s : SpaceDecider) (b : Bool) (bs : List Bool) :
    ∃ S : ℕ, (b :: bs).length ^ s.d + s.d ≤ S ∧
      (codePrinterOTM s).toTM.halted
        ((codePrinterOTM s).orun codeOracle2
          ((codePrinterPoly s).eval (b :: bs).length) ((codePrinterOTM s).oinit (b :: bs))).cfg ∧
      (((codePrinterOTM s).orun codeOracle2
          ((codePrinterPoly s).eval (b :: bs).length) ((codePrinterOTM s).oinit (b :: bs))).cfg.state
        = (codePrinterOTM s).accept ↔ acceptsInSpace s.M (b :: bs) S = true) := by
  classical
  obtain ⟨K, S, hK, hhalt, hiff, hSge⟩ := codePrinterOTM_halts_cons s b bs
  have hn1 : 1 ≤ (b :: bs).length := by simp
  have hKle : K ≤ (codePrinterPoly s).eval (b :: bs).length :=
    le_trans hK (chainQueryBudget_le_codePrinterPoly s _ hn1)
  have hpad := codePrinterOTM_orun_pad (codePrinterOTM s) codeOracle2
    (c := (codePrinterOTM s).oinit (b :: bs)) hKle hhalt
  exact ⟨S, hSge, hpad ▸ hhalt, hpad ▸ hiff⟩

/-- **非空输入版 decides（停机假设版）**：若 `s.M` 在口径预算内停机，
打印机接受 ⟺ 问 `codeQuery s x (|x|^d+d)` 的答案为真。 -/
theorem printer_decides_cons_of_halts (s : SpaceDecider) (b : Bool) (bs : List Bool)
    (hhal : HaltsInSpace s.M (b :: bs) ((b :: bs).length ^ s.d + s.d)) :
    ((codePrinterOTM s).orun codeOracle2
        ((codePrinterPoly s).eval (b :: bs).length) ((codePrinterOTM s).oinit (b :: bs))).cfg.state
      = (codePrinterOTM s).accept
    ↔ codeOracle2 (codeQuery s (b :: bs) ((b :: bs).length ^ s.d + s.d)) = true := by
  classical
  obtain ⟨S, hSge, -, hiff⟩ := printer_decides_cons s b bs
  obtain ⟨c', hrun', hhalt'⟩ := hhal
  have heq : acceptsInSpace s.M (b :: bs) S
      = acceptsInSpace s.M (b :: bs) ((b :: bs).length ^ s.d + s.d) :=
    acceptsInSpace_eq_of_le_of_halts s.M (b :: bs) hSge hrun' hhalt'
  rw [hiff, heq, codeOracle2_codeQuery]

/-! ## §4 L255 的 `PrinterObligation`：停机假设下成立 -/

/-- 打印机换状态名到 `Fin (card (QP s))`（`PrinterObligation` 要求 `Fin k`）。 -/
noncomputable def printerFin (s : SpaceDecider) : OTM (Fin (Fintype.card (QP s))) Γ₅ :=
  OTM.reindex (Fintype.equivFin (QP s)) (codePrinterOTM s)

/-- **P2 主交付**：停机假设 ⇒ `PrinterObligation`（L255 里那句「义务」）。
于是 `deciderLang_mem_OracleP_of_printer` 可以直接接上去。 -/
theorem printerObligation_of_halts (s : SpaceDecider)
    (hhal : ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    PrinterObligation s (printerFin s) (codePrinterPoly s) := by
  intro x
  have hrun := OTMProof.reindex_orun (Fintype.equivFin (QP s)) (codePrinterOTM s) codeOracle2
    ((codePrinterPoly s).eval x.length) ((codePrinterOTM s).oinit x)
  have hinit := OTMProof.reindex_oinit (Fintype.equivFin (QP s)) (codePrinterOTM s) x
  show ((printerFin s).orun codeOracle2 ((codePrinterPoly s).eval x.length)
      ((printerFin s).oinit x)).cfg.state = (printerFin s).accept ↔ _
  rw [printerFin, hinit, hrun]
  cases x with
  | nil =>
    rw [codeOracle2_codeQuery]
    exact ⟨fun hh => (printer_decides_nil s).1
        ((Fintype.equivFin (QP s)).injective hh),
      fun hh => congrArg (Fintype.equivFin (QP s)) ((printer_decides_nil s).2 hh)⟩
  | cons b bs =>
    exact ⟨fun hh => (printer_decides_cons_of_halts s b bs (hhal (b :: bs))).1
        ((Fintype.equivFin (QP s)).injective hh),
      fun hh => congrArg (Fintype.equivFin (QP s))
        ((printer_decides_cons_of_halts s b bs (hhal (b :: bs))).2 hh)⟩

/-- 停机：打印机对**每个**输入都在多项式步内停机（无条件）。 -/
theorem printer_halts (s : SpaceDecider) (x : List Bool) :
    (codePrinterOTM s).toTM.halted
      ((codePrinterOTM s).orun codeOracle2 ((codePrinterPoly s).eval x.length)
        ((codePrinterOTM s).oinit x)).cfg := by
  cases x with
  | nil =>
    have hstep : (codePrinterOTM s).orun codeOracle2 1 ((codePrinterOTM s).oinit []) =
        (⟨⟨Sum.inr (if acceptsInSpace s.M [] (0 ^ s.d + s.d)
              then (codePrinterInner s).accept else (codePrinterInner s).reject),
            [], (0 : Γ₅), []⟩, []⟩ : OCfg (QP s) Γ₅) := by
      rw [OTM.orun_succ, codePrinterOTM_oinit_nil]
      exact codePrinterOTM_guard_empty s codeOracle2 [] []
    have hhalt : (codePrinterOTM s).toTM.halted
        ((codePrinterOTM s).orun codeOracle2 1 ((codePrinterOTM s).oinit [])).cfg := by
      rw [hstep]
      simp only [TM.halted, codePrinterOTM_accept, codePrinterOTM_reject]
      by_cases hacc : acceptsInSpace s.M [] (0 ^ s.d + s.d) = true
      · exact Or.inl (by rw [if_pos hacc])
      · exact Or.inr (by rw [if_neg hacc])
    have hT1 : 1 ≤ (codePrinterPoly s).eval ([] : List Bool).length := by
      simpa using codePrinterPoly_eval_zero s
    rw [codePrinterOTM_orun_pad (codePrinterOTM s) codeOracle2 (c := (codePrinterOTM s).oinit [])
      hT1 hhalt]
    exact hhalt
  | cons b bs =>
    obtain ⟨S, -, hhalt, -⟩ := printer_decides_cons s b bs
    exact hhalt

/-- 打印机在换名后的停机性。 -/
theorem printerFin_halts (s : SpaceDecider) (x : List Bool) :
    (printerFin s).toTM.halted
      ((printerFin s).orun codeOracle2 ((codePrinterPoly s).eval x.length)
        ((printerFin s).oinit x)).cfg := by
  have hrun := OTMProof.reindex_orun (Fintype.equivFin (QP s)) (codePrinterOTM s) codeOracle2
    ((codePrinterPoly s).eval x.length) ((codePrinterOTM s).oinit x)
  have hinit := OTMProof.reindex_oinit (Fintype.equivFin (QP s)) (codePrinterOTM s) x
  rw [printerFin, hinit, hrun]
  exact (OTMProof.reindex_halted_iff (Fintype.equivFin (QP s)) (codePrinterOTM s)
    ((codePrinterOTM s).orun codeOracle2 ((codePrinterPoly s).eval x.length)
      ((codePrinterOTM s).oinit x))).2 (printer_halts s x)

/-! ## §5 `deciderLang s ∈ P^{codeOracle2}`（停机假设）与总装 -/

/-- **单台**：停机假设 ⇒ `deciderLang s ∈ P^{codeOracle2}`（走 L255 的
`deciderLang_mem_OracleP_of_printer`，纯组装）。 -/
theorem deciderLang_mem_OracleP_of_halting (s : SpaceDecider)
    (hhal : ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    deciderLang s ∈ OracleP codeOracle2 :=
  deciderLang_mem_OracleP_of_printer s (printerFin s) (codePrinterPoly s)
    (printerFin_halts s) (printerObligation_of_halts s hhal)

/-- **总装**：每台 decider 都在其口径预算内停机 ⇒ `PSPACE ⊆ P^{codeOracle2}`。
（打印机这一半已完全做完；剩下的只有「弱 PSPACE = 强 PSPACE」这条缝。） -/
theorem pspace_subset_OracleP_of_all_halting
    (h : ∀ s : SpaceDecider, ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_OracleP_of_printers (fun s =>
    ⟨_, _, printerFin s, codePrinterPoly s, printerFin_halts s, printerObligation_of_halts s (h s)⟩)

end PvsNP

#print axioms PvsNP.codePrinterOTM_orun_pad
#print axioms PvsNP.printer_decides_nil
#print axioms PvsNP.printer_decides_cons
#print axioms PvsNP.printer_decides_cons_of_halts
#print axioms PvsNP.printerFin_halts
#print axioms PvsNP.printerObligation_of_halts
#print axioms PvsNP.printer_halts
#print axioms PvsNP.deciderLang_mem_OracleP_of_halting
#print axioms PvsNP.pspace_subset_OracleP_of_all_halting
