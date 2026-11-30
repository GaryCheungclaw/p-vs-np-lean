/-
# L261 · 补（或判定）「弱 PSPACE = 强 PSPACE」这道缝

L257 把打印机做完了，`PSPACE ⊆ P^{codeOracle2}` 只剩一个前提：

    ∀ s : SpaceDecider, ∀ x, HaltsInSpace s.M x (|x|^s.d + s.d)

本文件回答：「这条前提能不能拆掉 / 换成更弱的东西？」结论（全部是真定理，零 sorry）：

1. **`accepts_up`**（别名仓库已有 `acceptsInSpace_mono_space`，无条件、真）：空间预算变大，**接受**保持。
   这是 L257 §4 说的「轨迹单调性」里**唯一成立**的那一半。

2. **反例**（`pad1TM` / `pad1_downward_false`）：`acceptsInSpace` **不是**向下单调的 ——
   存在机器在空间 `1` 下**不接受**、空间 `2` 下**接受**。
   ⇒ L257 §4 那条「只需单侧『不在 deciderLang ⇒ 更大预算也不接受』」**作为无条件命题是假的**，
   单靠轨迹单调性绕不过去。**「弱 = 强」不是白送的。**

3. **`SpaceBudgetRobust`**：把缺口精确拆成**逐输入、只问接受侧**的最小条件
   （`|x|^d+d ≤ S` 且预算 `S` 下接受 ⇒ 口径预算 `|x|^d+d` 下也接受）。
   * `robust_of_halting`：`HaltsInSpace`（整机在口径预算内停机） ⇒ robust。
   * `acceptsInSpace_eq_of_robust`：robust ⇒ 两预算下结果相等。
   * `printerObligation_of_robust` / `deciderLang_mem_OracleP_of_robust` /
     `pspace_subset_OracleP_of_all_robust`：**把 L257 的停机假设换成更弱的 robust**，
     同样收口 `PSPACE ⊆ P^{codeOracle2}`。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有文件。
-/

import PvsNP.CollapsePrinterDecides
import PvsNP.SpaceMono2

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

namespace PvsNP

open Polynomial

/-! ## §1 接受单调（无条件，真）—— 仓库已有：`CodeEmit.acceptsInSpace_mono_space` -/

/-- **接受单调（向上）** 是仓库里已有的 **真** 引理 `acceptsInSpace_mono_space`：
空间预算从 `S` 加到 `S' ≥ S`，若 `S` 下接受则 `S'` 下也接受。
这里只做别名，方便本文件引用；它**只**说「小接受 ⇒ 大接受」（反方向见 §2 反例）。 -/
theorem accepts_up {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {S S' : ℕ} (hSS : S ≤ S') (h : acceptsInSpace M x S = true) :
    acceptsInSpace M x S' = true :=
  acceptsInSpace_mono_space M x hSS h

/-- 反向（向下）单调的陈述，供 §2 反例引用。 -/
def AcceptsDownward (k m : ℕ) (M : TM (Fin k) (Fin m)) : Prop :=
  ∀ (x : List Bool) {S S' : ℕ}, S ≤ S' → acceptsInSpace M x S' = true → acceptsInSpace M x S = true

/-! ## §2 反例：`acceptsInSpace` **不**向下单调 -/

/-- 反例机：任意状态下「向右写空格并接受」一步到位。
空输入初始格数 `1`；走一步后 `left = [0]`，格数 `2`。
⇒ 空间 `1` 内：第一步就把格数顶到 `2`，越界返回 `none`，判 `false`；
   空间 `2` 内：第一步落到 `accept` 并停住，判 `true`。 -/
def pad1TM : TM (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun _ => 1
  δ := fun _ _ => (1, 0, Dir.right)

/-- 反例：空间 `1` 下**不**接受。 -/
theorem pad1_accepts_one : acceptsInSpace pad1TM ([] : List Bool) 1 = false := by
  decide

/-- 反例：空间 `2` 下**接受**。 -/
theorem pad1_accepts_two : acceptsInSpace pad1TM ([] : List Bool) 2 = true := by
  decide

/-- **向下单调是假的**：`deciderLang` 口径「小预算拒绝、大预算接受」确实会发生，
所以「不在 deciderLang ⇒ 更大预算也不接受」不能无条件成立。 -/
theorem pad1_downward_false : ¬ AcceptsDownward 3 2 pad1TM := by
  intro h
  have h1 : acceptsInSpace pad1TM ([] : List Bool) 1 = true :=
    h [] (by decide : (1 : ℕ) ≤ 2) pad1_accepts_two
  rw [pad1_accepts_one] at h1
  exact Bool.false_ne_true h1

/-! ## §3 精确的最小条件：`SpaceBudgetRobust`（只问接受侧） -/

/-- **空间-预算稳健**：对所有 `x`、所有 `S ≥ |x|^d + d`，
在预算 `S` 下**接受** ⇒ 在口径预算 `|x|^d+d` 下也接受。

这正是补缝所需的**恰好的**接受侧条件：
* 由 §1，反方向「口径预算接受 ⇒ 更大预算接受」**免费**；
* 由 §2，这个条件**不能**由单调性免费得到 ⇒ 它是真的额外内容。 -/
def SpaceBudgetRobust (s : SpaceDecider) : Prop :=
  ∀ (x : List Bool) (S : ℕ), x.length ^ s.d + s.d ≤ S →
    acceptsInSpace s.M x S = true → acceptsInSpace s.M x (x.length ^ s.d + s.d) = true

/-- robust ⇒ 两预算下结果**相等**（另一半由 §1 免费给出）。 -/
theorem acceptsInSpace_eq_of_robust (s : SpaceDecider) (hrob : SpaceBudgetRobust s)
    (x : List Bool) {S : ℕ} (hS : x.length ^ s.d + s.d ≤ S) :
    acceptsInSpace s.M x S = acceptsInSpace s.M x (x.length ^ s.d + s.d) := by
  by_cases hsmall : acceptsInSpace s.M x (x.length ^ s.d + s.d) = true
  · -- 小接受 ⇒ 大接受（§1）
    rw [hsmall]
    exact accepts_up s.M x hS hsmall
  · -- 小不接受：大也不能接受（robust 的逆否）
    have hbig : acceptsInSpace s.M x S = false := by
      by_contra hne
      have hb : acceptsInSpace s.M x S = true := by
        cases h : acceptsInSpace s.M x S with
        | false => exact absurd h hne
        | true => rfl
      exact hsmall (hrob x S hS hb)
    rw [hbig]
    cases h : acceptsInSpace s.M x (x.length ^ s.d + s.d) with
    | false => rfl
    | true => exact absurd h hsmall

/-- **`HaltsInSpace` ⇒ robust**（L257 的假设是它的特例）。
整机在口径预算内停机 ⇒ 大预算给出同一结果（`acceptsInSpace_eq_of_le_of_halts`）。 -/
theorem robust_of_halting (s : SpaceDecider)
    (hhal : ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    SpaceBudgetRobust s := by
  intro x S hS hacc
  obtain ⟨c', hrun', hhalt'⟩ := hhal x
  have heq := acceptsInSpace_eq_of_le_of_halts s.M x hS hrun' hhalt'
  rw [← heq]
  exact hacc

/-! ## §4 把 L257 的停机假设换成 robust -/

/-- **非空输入 decides（robust 版）**：非空输入、robust ⇒ 打印机接受 ⟺ 问口径预算的答案为真。 -/
theorem printer_decides_cons_of_robust (s : SpaceDecider) (hrob : SpaceBudgetRobust s)
    (b : Bool) (bs : List Bool) :
    ((codePrinterOTM s).orun codeOracle2
        ((codePrinterPoly s).eval (b :: bs).length) ((codePrinterOTM s).oinit (b :: bs))).cfg.state
      = (codePrinterOTM s).accept
    ↔ codeOracle2 (codeQuery s (b :: bs) ((b :: bs).length ^ s.d + s.d)) = true := by
  classical
  obtain ⟨S, hSge, -, hiff⟩ := printer_decides_cons s b bs
  have heq : acceptsInSpace s.M (b :: bs) S
      = acceptsInSpace s.M (b :: bs) ((b :: bs).length ^ s.d + s.d) :=
    acceptsInSpace_eq_of_robust s hrob (b :: bs) hSge
  rw [hiff, heq, codeOracle2_codeQuery]

/-- **P2 主交付（robust 版）**：robust ⇒ `PrinterObligation`（比 L257 的停机假设更弱）。 -/
theorem printerObligation_of_robust (s : SpaceDecider) (hrob : SpaceBudgetRobust s) :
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
    exact ⟨fun hh => (printer_decides_cons_of_robust s hrob b bs).1
        ((Fintype.equivFin (QP s)).injective hh),
      fun hh => congrArg (Fintype.equivFin (QP s))
        ((printer_decides_cons_of_robust s hrob b bs).2 hh)⟩

/-- **单台**：robust ⇒ `deciderLang s ∈ P^{codeOracle2}`（纯组装）。 -/
theorem deciderLang_mem_OracleP_of_robust (s : SpaceDecider) (hrob : SpaceBudgetRobust s) :
    deciderLang s ∈ OracleP codeOracle2 :=
  deciderLang_mem_OracleP_of_printer s (printerFin s) (codePrinterPoly s)
    (printerFin_halts s) (printerObligation_of_robust s hrob)

/-- **总装（robust 版）**：每台 decider 都空间-预算稳健 ⇒ `PSPACE ⊆ P^{codeOracle2}`。
这条把 L257 `pspace_subset_OracleP_of_all_halting` 的**整机停机**假设换成仅接受侧。 -/
theorem pspace_subset_OracleP_of_all_robust
    (h : ∀ s : SpaceDecider, SpaceBudgetRobust s) :
    PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_OracleP_of_printers (fun s =>
    ⟨_, _, printerFin s, codePrinterPoly s, printerFin_halts s,
      printerObligation_of_robust s (h s)⟩)

end PvsNP

#print axioms PvsNP.accepts_up
#print axioms PvsNP.pad1_accepts_one
#print axioms PvsNP.pad1_accepts_two
#print axioms PvsNP.pad1_downward_false
#print axioms PvsNP.acceptsInSpace_eq_of_robust
#print axioms PvsNP.robust_of_halting
#print axioms PvsNP.printer_decides_cons_of_robust
#print axioms PvsNP.printerObligation_of_robust
#print axioms PvsNP.deciderLang_mem_OracleP_of_robust
#print axioms PvsNP.pspace_subset_OracleP_of_all_robust
