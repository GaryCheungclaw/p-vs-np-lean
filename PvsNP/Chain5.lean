import PvsNP.Chain4
import PvsNP.TagEmit

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-!
# 总装：`satTagOTM d i`（九块砖全串）

`chain_to_query` 跑完停在 padQuery 的询问态、缓冲是查询串 v2 的前三段。
再串上 `tagEmitOTM i` 写最后一段 `1^i 0`，整台机器的**询问态**才是「真要问 oracle」的那一刻。

    satTagOTM d i := emit ▸ stepL ▸ bitsEmit ▸ stepL ▸ rwToStart ▸ prep ▸ pad ▸ padQuery ▸ tagEmit i

终点缓冲 = `q2 x S i`（查询串 v2 的完整形状），带子 = 「左空、读头空白、右边一整块非空白」。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 九段复合机的状态类型。 -/
abbrev QsD (d i : ℕ) : Type := QsC d ⊕ Fin (i + 3)

/-- 前八段（emit … padQuery）。 -/
def queryChainOTM (d : ℕ) : OTM (QsC d) Γ₅ :=
  OTM.oseq (OTM.oseq (OTM.oseq (OTM.oseq (OTM.oseq (OTM.oseq (OTM.oseq emitOTM stepLOTM)
    bitsEmitOTM) stepLOTM) rwToStartOTM) prepTM.toOTM) ((padChainTM d).toOTM)) padQueryOTM

/-- **总装机器**：九块砖串成的 SAT 带标记查询机。 -/
def satTagOTM (d i : ℕ) : OTM (QsD d i) Γ₅ := OTM.oseq (queryChainOTM d) (tagEmitOTM i)

/-- 九段复合机的起点配置（七层 `embL`）。 -/
def start9 (ys : List Γ₅) (pre : List Bool) (d i : ℕ) : OCfg (QsD d i) Γ₅ :=
  OSeq.embL (Q₂ := Fin (i + 3)) (start7 ys pre d)

/-- **总装定理**：位块 `x` → 查询串 v2 的最后一段也写进去，停在询问态。 -/
theorem satTagOTM_run (ys : List Γ₅) (hne : ys ≠ []) (hnz : ∀ g ∈ ys, g ≠ 0)
    (pre : List Bool) (d i : ℕ) (hd1 : 1 ≤ d) :
    ∃ K : ℕ, ∃ blkL : List Γ₅,
      (satTagOTM d i).orun (fun _ => false) K (start9 ys pre d i) =
        OSeq.embR (Q₁ := QsC d) (Q₂ := Fin (i + 3))
          (⟨⟨⟨i + 1, by omega⟩, blkL.reverse ++ [0], 0, []⟩,
            pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf
              ++ List.replicate blkL.length true ++ [false]
              ++ List.replicate i true ++ [false]⟩ : OCfg (Fin (i + 3)) Γ₅) ∧
      (∀ h ∈ blkL, h ≠ 0) ∧ ys.length ^ d ≤ blkL.length := by
  set O : List Bool → Bool := fun _ => false
  set buf2 : List Bool := pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf
  set E8 : OCfg (QsC d) Γ₅ := start7 ys pre d
  set E9 : OCfg (QsD d i) Γ₅ := OSeq.embL (Q₂ := Fin (i + 3)) E8
  -- ===== 前八段（`chain_to_query`）=====
  obtain ⟨K8, blkL, h8, hnb, hge⟩ := chain_to_query ys hne hnz pre d hd1
  have hB8 : (queryChainOTM d).orun O K8 E8 =
      OSeq.embR (Q₁ := QsB d) (Q₂ := Fin 7)
        (⟨⟨⟨4, by decide⟩, blkL.reverse ++ [0], 0, []⟩,
          buf2 ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin 7) Γ₅) := by
    rw [show E8 = start7 ys pre d from rfl]
    exact h8
  have hGood8 : OTM.Good O (queryChainOTM d) E8 K8 := by
    refine OTM.good_of_endpoint_ask (M := queryChainOTM d) (O := O)
      (by
        intro h
        have h4 : (⟨4, by decide⟩ : Fin 7) = ⟨5, by decide⟩ := Sum.inr.inj h
        exact absurd (congrArg Fin.val h4) (by simp))
      (by
        intro h
        have h6 : (⟨4, by decide⟩ : Fin 7) = ⟨6, by decide⟩ := Sum.inr.inj h
        exact absurd (congrArg Fin.val h6) (by simp)) rfl rfl ?_
    rw [hB8]; rfl
  -- ===== 接 tagEmit =====
  have h9 := OSeqProof.run_oseq (M := queryChainOTM d) (N := tagEmitOTM i) (hbl := rfl) O E8 K8
    hGood8 (by rw [hB8]; rfl) (i + 1)
  have htag : (tagEmitOTM i).orun O (i + 1)
      (⟨⟨(tagEmitOTM i).start, blkL.reverse ++ [0], (0 : Γ₅), []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin (i + 3)) Γ₅) =
      (⟨⟨⟨i + 1, by omega⟩, blkL.reverse ++ [0], (0 : Γ₅), []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false]
          ++ List.replicate i true ++ [false]⟩ : OCfg (Fin (i + 3)) Γ₅) := by
    rw [show (tagEmitOTM i).start = (⟨0, by omega⟩ : Fin (i + 3)) from rfl]
    exact TagEmitProof.tagEmit_run i O (blkL.reverse ++ [0]) 0 []
      (buf2 ++ List.replicate blkL.length true ++ [false])
  refine ⟨K8 + 1 + (i + 1), blkL, ?_, hnb, hge⟩
  show (satTagOTM d i).orun O (K8 + 1 + (i + 1)) E9 =
    OSeq.embR (Q₁ := QsC d) (Q₂ := Fin (i + 3))
      (⟨⟨⟨i + 1, by omega⟩, blkL.reverse ++ [0], 0, []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false]
          ++ List.replicate i true ++ [false]⟩ : OCfg (Fin (i + 3)) Γ₅)
  rw [show satTagOTM d i = OTM.oseq (queryChainOTM d) (tagEmitOTM i) from rfl,
    show E9 = OSeq.embL (Q₂ := Fin (i + 3)) E8 from rfl, h9, hB8]
  simp only [OSeq.embR]
  exact congrArg (OSeq.embR (Q₁ := QsC d) (Q₂ := Fin (i + 3))) htag

/-- 总装机的询问态就是最后一段（tagEmit）的询问态。 -/
theorem satTagOTM_ask (d i : ℕ) :
    (satTagOTM d i).ask = Sum.inr (tagEmitOTM i).ask := rfl

/-- oracle 答 `true` → 进接受态、缓冲清空（`OTM.answer` 的定义，平凡）。 -/
theorem satTagOTM_answer_yes (d i : ℕ) (c : OCfg (QsD d i) Γ₅) :
    ((satTagOTM d i).answer c true).cfg.state = (satTagOTM d i).accept ∧
      ((satTagOTM d i).answer c true).buf = [] := ⟨rfl, rfl⟩

end PvsNP

#print axioms PvsNP.satTagOTM_run
#print axioms PvsNP.satTagOTM_ask
#print axioms PvsNP.satTagOTM_answer_yes
