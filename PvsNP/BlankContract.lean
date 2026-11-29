import PvsNP.TailForms
import PvsNP.EvalTail
import PvsNP.ReencodeD23
import PvsNP.StreamEnd

/-!
# E22 · 空白尾巴契约：`T = replicate k hz` 支的 `hIter`（`pad` 松弛版）

E21 判决：`hIter` 的「任意尾巴逐字保留」版是**假命题**（`mulU`/`roundMove`/`tmplReemit`
三条 `decide` 反例），唯一出路是把尾巴改成**空白**。

本文件做三件事：

1. **转空白机** `blankHead`：只把读头格原地改成 `blank`、不动带、不搬格；
   给 `step`/`run`/`noHalt`/`pad` 交换律 + `decide` 小例。
   （安全性：它改的正是 `mulU` 要读的那格，所以**只能在阶段之间**用 —— 见 §4。）
2. **`hIter` 空白尾巴版**（`hIter_blank_pad`）：`T = replicate k hz` 时
   `runFK` 的出口 = 无尾出口 ++ **一串空白**（`∃ j ≤ k`）。`pad` 松弛是本质的：
   `run_pad_rep` 只保证「尾巴多一串空白」，不保证逐字。
3. **`polyEvalFull_run`**：空白尾巴下 `hIter` 前提**全消**，迭代 + 收尾 + accept
   + 步数账全部落地。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`。
未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace BlankContract

open PvsNP.HeadTM3
open PvsNP.TailForms
open PvsNP.StreamEnd (streamEnd)

set_option synthInstance.maxSize 4000

/-! ## 1. 转空白机：`a → blank` 原地、不搬、不走 -/

/-- 两态：`run` 跑，`done` 停。 -/
inductive BH where
  | run
  | done
  deriving DecidableEq, Repr

/-- **转空白机**：读头格写 `blank`，`Dir.stay`（不搬），进 `done`。 -/
def blankHead : TM BH ΓH where
  start := BH.run
  accept := BH.done
  reject := BH.done
  blank := hz
  inp := fun _ => hz
  δ := fun _ _ => (BH.done, hz, Dir.stay)

theorem blankHead_noHalt (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ blankHead.halted (⟨BH.run, l, a, r⟩ : Cfg BH ΓH) := by
  simp [TM.halted, blankHead]

theorem blankHead_halted_done (l : List ΓH) (a : ΓH) (r : List ΓH) :
    blankHead.halted (⟨BH.done, l, a, r⟩ : Cfg BH ΓH) := by
  simp [TM.halted, blankHead]

/-- **单步**：首格 `a → blank`，左带 / 右带一字不动。 -/
theorem blankHead_step (l : List ΓH) (a : ΓH) (r : List ΓH) :
    blankHead.step (⟨BH.run, l, a, r⟩ : Cfg BH ΓH) = ⟨BH.done, l, hz, r⟩ := by
  have h : ¬ blankHead.halted (⟨BH.run, l, a, r⟩ : Cfg BH ΓH) := blankHead_noHalt l a r
  rw [TM.step, if_neg h]
  rfl

/-- **一步到**（`run 1`）。 -/
theorem blankHead_run (l : List ΓH) (a : ΓH) (r : List ΓH) :
    blankHead.run 1 (⟨BH.run, l, a, r⟩ : Cfg BH ΓH) = ⟨BH.done, l, hz, r⟩ :=
  blankHead_step l a r

/-- 多跑也行（`done` 是停机点）：`run (m+1)` 同结果。 -/
theorem blankHead_run_succ (m : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    blankHead.run (m + 1) (⟨BH.run, l, a, r⟩ : Cfg BH ΓH) = ⟨BH.done, l, hz, r⟩ := by
  rw [show m + 1 = 1 + m from by omega, TM.run_add (m := 1), blankHead_run]
  exact TM.run_of_halted (M := blankHead) (c := (⟨BH.done, l, hz, r⟩ : Cfg BH ΓH))
    (blankHead_halted_done l hz r) m

/-- **不碰尾巴**：在 `pad p` 上跑一步 = 先跑一步再 `pad p`。
即转空白机对 `pad` 形状的尾巴是**交换**的（它只看读头格）。 -/
theorem blankHead_step_pad (p : List ΓH) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    blankHead.step (TailForms.pad p (⟨BH.run, l, a, r⟩ : Cfg BH ΓH))
      = TailForms.pad p (blankHead.step (⟨BH.run, l, a, r⟩ : Cfg BH ΓH)) := by
  show blankHead.step (⟨BH.run, l, a, r ++ p⟩ : Cfg BH ΓH) = _
  rw [blankHead_step, blankHead_step]
  rfl

/-- `decide` 小例：`hw` 尾巴格子变 `hz`，左右带不动。 -/
theorem blankHead_decide :
    blankHead.run 1 (⟨BH.run, [hw], hw, [hw, hz]⟩ : Cfg BH ΓH)
      = ⟨BH.done, [hw], hz, [hw, hz]⟩ := by
  decide

/-- `decide` 小例：已经是 `hz` 的格子也照写 `hz`（幂等）。 -/
theorem blankHead_decide_idem :
    blankHead.run 1 (blankHead.run 1 (⟨BH.run, [], hw, [hz]⟩ : Cfg BH ΓH))
      = ⟨BH.done, [], hz, [hz]⟩ := by
  decide

/-! ## 2. `pad` 律：`iterStep` / `runFK` 在空白尾巴下只多一串空白 -/

/-- **一拍**：`iterStep`（四台机串联）在空白尾巴下，出口 = 无尾出口 ++ 一串空白。 -/
theorem iterStep_pad (a n c : ℕ) (X : Cfg ℕ ΓH) (k : ℕ) :
    ∃ j ≤ k, HornerIter.iterStep a n c (TailForms.pad (List.replicate k hz) X)
      = TailForms.pad (List.replicate j hz) (HornerIter.iterStep a n c X) := by
  obtain ⟨j1, hj1, h1⟩ :=
    run_pad_rep PvsNP.MulU.mulU (PvsNP.MulU.mulSteps a n) X k
  replace h1 : PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n)
        (TailForms.pad (List.replicate k hz) X)
      = TailForms.pad (List.replicate j1 hz)
          (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n) X) := h1
  obtain ⟨j2, hj2, h2⟩ :=
    run_pad_rep (PvsNP.RoundMove.roundMove c) (PvsNP.RoundMove.roundMoveSteps (a * n) c)
      (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n) X) j1
  replace h2 : (PvsNP.RoundMove.roundMove c).run (PvsNP.RoundMove.roundMoveSteps (a * n) c)
        (TailForms.pad (List.replicate j1 hz) (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n) X))
      = TailForms.pad (List.replicate j2 hz)
          ((PvsNP.RoundMove.roundMove c).run (PvsNP.RoundMove.roundMoveSteps (a * n) c)
            (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n) X)) := h2
  obtain ⟨j3, hj3, h3⟩ :=
    run_pad_rep PvsNP.AddU.addU (PvsNP.AddU.addSteps (a * n) c)
      ((PvsNP.RoundMove.roundMove c).run (PvsNP.RoundMove.roundMoveSteps (a * n) c)
        (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n) X)) j2
  replace h3 : PvsNP.AddU.addU.run (PvsNP.AddU.addSteps (a * n) c)
        (TailForms.pad (List.replicate j2 hz)
          ((PvsNP.RoundMove.roundMove c).run (PvsNP.RoundMove.roundMoveSteps (a * n) c)
            (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n) X)))
      = TailForms.pad (List.replicate j3 hz)
          (PvsNP.AddU.addU.run (PvsNP.AddU.addSteps (a * n) c)
            ((PvsNP.RoundMove.roundMove c).run (PvsNP.RoundMove.roundMoveSteps (a * n) c)
              (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n) X))) := h3
  obtain ⟨j4, hj4, h4⟩ :=
    run_pad_rep (PvsNP.TmplReemit.tmplReemit n) (PvsNP.RoundMove.roundMoveSteps (a * n + c) n)
      (PvsNP.AddU.addU.run (PvsNP.AddU.addSteps (a * n) c)
        ((PvsNP.RoundMove.roundMove c).run (PvsNP.RoundMove.roundMoveSteps (a * n) c)
          (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n) X))) j3
  replace h4 : (PvsNP.TmplReemit.tmplReemit n).run (PvsNP.RoundMove.roundMoveSteps (a * n + c) n)
        (TailForms.pad (List.replicate j3 hz)
          (PvsNP.AddU.addU.run (PvsNP.AddU.addSteps (a * n) c)
            ((PvsNP.RoundMove.roundMove c).run (PvsNP.RoundMove.roundMoveSteps (a * n) c)
              (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n) X))))
      = TailForms.pad (List.replicate j4 hz)
          ((PvsNP.TmplReemit.tmplReemit n).run (PvsNP.RoundMove.roundMoveSteps (a * n + c) n)
            (PvsNP.AddU.addU.run (PvsNP.AddU.addSteps (a * n) c)
              ((PvsNP.RoundMove.roundMove c).run (PvsNP.RoundMove.roundMoveSteps (a * n) c)
                (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a n) X)))) := h4
  refine ⟨j4, le_trans hj4 (le_trans hj3 (le_trans hj2 hj1)), ?_⟩
  unfold HornerIter.iterStep
  rw [h1, h2, h3, h4]

/-- **`K` 拍**：`runFK` 在空白尾巴下，出口 = 无尾出口 ++ 一串空白（`∃ j ≤ k`）。 -/
theorem runFK_pad (n : ℕ) :
    ∀ (cs : List ℕ) (a : ℕ) (X : Cfg ℕ ΓH) (k : ℕ),
      ∃ j ≤ k, CoeffPerRound.runFK n cs a (TailForms.pad (List.replicate k hz) X)
        = TailForms.pad (List.replicate j hz) (CoeffPerRound.runFK n cs a X)
  | [], _, _, k => ⟨k, le_refl k, rfl⟩
  | c :: cs, a, X, k => by
    obtain ⟨j1, hj1, h1⟩ := iterStep_pad a n c X k
    obtain ⟨j2, hj2, h2⟩ :=
      runFK_pad n cs (a * n + c) (HornerIter.iterStep a n c X) j1
    refine ⟨j2, le_trans hj2 hj1, ?_⟩
    show CoeffPerRound.runFK n cs (a * n + c)
        (HornerIter.iterStep a n c (TailForms.pad (List.replicate k hz) X)) = _
    rw [h1, h2]
    rfl

/-! ## 3. 尾巴入口 = 无尾入口 ++ 空白 -/

theorem roundInT_blank_pad (a n : ℕ) (L' : List ΓH) (k : ℕ) :
    EvalTail.roundInT a n L' (List.replicate k hz)
      = TailForms.pad (List.replicate k hz) (EvalTail.roundInT a n L' []) := by
  have hne : EvalTail.dEntryRightT a n [] ≠ [] := by simp [EvalTail.dEntryRightT]
  show cfH 0 L' (EvalTail.dEntryRightT a n (List.replicate k hz))
      = TailForms.pad (List.replicate k hz) (cfH 0 L' (EvalTail.dEntryRightT a n []))
  rw [show EvalTail.dEntryRightT a n (List.replicate k hz)
      = EvalTail.dEntryRightT a n [] ++ List.replicate k hz from by
    simp [EvalTail.dEntryRightT, List.append_assoc]]
  exact cfH_pad 0 L' _ _ hne

/-! ## 4. `hIter` 空白尾巴版（`pad` 松弛） -/

/-- **`hIter_blank_pad`**：`T = replicate k hz` 时迭代段的尾巴契约成立 ——
出口 = 无尾出口 ++ **一串空白**（`∃ j ≤ k`）。这是 E21 判决后 `hIter` 唯一能存活的形态。 -/
theorem hIter_blank_pad (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) (k : ℕ) :
    ∃ j ≤ k, CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' (List.replicate k hz))
      = TailForms.pad (List.replicate j hz)
          (EvalTail.roundInT (CoeffPerRound.accFK n cs a) n
            (CoeffPerRound.hzPrefixFK n cs a ++ L') []) := by
  obtain ⟨j, hj, h⟩ := runFK_pad n cs a (EvalTail.roundInT a n L' []) k
  refine ⟨j, hj, ?_⟩
  rw [roundInT_blank_pad, h, EvalTail.roundInT_nil, CoeffPerRound.runFK_run,
    ← EvalTail.roundInT_nil]

/-! ## 5. 收尾出口 -/

def evalOut (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) : Cfg ℕ ΓH :=
  cfH 9 (hz :: (List.replicate n hw
    ++ (hx :: (List.replicate (CoeffPerRound.accFK n cs a) hw
        ++ (CoeffPerRound.hzPrefixFK n cs a ++ L'))))) []

theorem evalOut_def (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) :
    evalOut n cs a L'
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate (CoeffPerRound.accFK n cs a) hw
              ++ (CoeffPerRound.hzPrefixFK n cs a ++ L'))))) [] := rfl

/-! ## 6. `hIter` 全消：`polyEvalFull_run`（空白尾巴） -/

/-- **`polyEvalFull_run`**：空白尾巴 `T = replicate k hz` 下，迭代 + 收尾 + accept
一路到底，**零前提**（`hIter` 全消）。出口 = 无尾 accept 形 ++ 一串空白（`∃ j ≤ k`），
步数账与无尾版**同一式**。 -/
theorem polyEvalFull_run (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) (k : ℕ) :
    ∃ j ≤ k,
      streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
          (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' (List.replicate k hz)))
        = TailForms.pad (List.replicate j hz) (evalOut n cs a L')
      ∧ streamEnd.halted
          (streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
            (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' (List.replicate k hz))))
      ∧ ReencodeD23.arbSteps n cs a
          = CoeffPerRound.iterStepsFK n cs a + (CoeffPerRound.accFK n cs a + n + 3) := by
  obtain ⟨j, hj, h₁⟩ := hIter_blank_pad n cs a L' k
  obtain ⟨j₂, hj₂, h₂⟩ :=
    run_pad_rep streamEnd (CoeffPerRound.accFK n cs a + n + 3)
      (EvalTail.roundInT (CoeffPerRound.accFK n cs a) n
        (CoeffPerRound.hzPrefixFK n cs a ++ L') []) j
  replace h₂ :
      streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
        (TailForms.pad (List.replicate j hz)
          (EvalTail.roundInT (CoeffPerRound.accFK n cs a) n
            (CoeffPerRound.hzPrefixFK n cs a ++ L') []))
      = TailForms.pad (List.replicate j₂ hz)
          (streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
            (EvalTail.roundInT (CoeffPerRound.accFK n cs a) n
              (CoeffPerRound.hzPrefixFK n cs a ++ L') [])) := h₂
  have hst :
      streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
        (EvalTail.roundInT (CoeffPerRound.accFK n cs a) n
          (CoeffPerRound.hzPrefixFK n cs a ++ L') [])
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate (CoeffPerRound.accFK n cs a) hw
              ++ (CoeffPerRound.hzPrefixFK n cs a ++ L'))))) [] :=
    EvalTail.streamEndTail_run (CoeffPerRound.accFK n cs a) n
      (CoeffPerRound.hzPrefixFK n cs a ++ L') []
  refine ⟨j₂, le_trans hj₂ hj, ?_, ?_, ReencodeD23.arbSteps_eq n cs a⟩
  · rw [h₁, h₂, hst, evalOut_def]
  · rw [h₁]
    exact run_pad_halted (M := streamEnd) (j := j)
      (n := CoeffPerRound.accFK n cs a + n + 3)
      (c := EvalTail.roundInT (CoeffPerRound.accFK n cs a) n
        (CoeffPerRound.hzPrefixFK n cs a ++ L') []) (by rw [hst]; exact Or.inl rfl)

/-- **accept**：空白尾巴下收尾后状态就是 `9`（`accept`）。 -/
theorem polyEvalFull_accept (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) (k : ℕ) :
    (streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
        (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' (List.replicate k hz)))).state = 9
    ∧ streamEnd.halted
        (streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
          (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' (List.replicate k hz)))) := by
  obtain ⟨j, -, h, hhalt, -⟩ := polyEvalFull_run n cs a L' k
  refine ⟨?_, hhalt⟩
  rw [h, evalOut_def]
  rfl

/-! ## 7. `decide` 小例：整机在空白尾巴上真跑 -/

/-- 尾巴长 1（空白）：`polyEvalFull` 的收尾出口状态 = 9。 -/
theorem blankTail_decide_accept :
    (streamEnd.run (CoeffPerRound.accFK 1 [] 1 + 1 + 3)
        (CoeffPerRound.runFK 1 [] 1 (EvalTail.roundInT 1 1 [] (List.replicate 1 hz)))).state = 9 := by
  decide

#check @polyEvalFull_run
#print axioms blankHead_run
#print axioms blankHead_step_pad
#print axioms iterStep_pad
#print axioms runFK_pad
#print axioms roundInT_blank_pad
#print axioms hIter_blank_pad
#print axioms polyEvalFull_run
#print axioms polyEvalFull_accept
#print axioms blankTail_decide_accept

end BlankContract
end PvsNP
