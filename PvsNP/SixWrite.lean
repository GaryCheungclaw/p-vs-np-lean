/-
# E11 · sixWrite 收尾（`writeBackClean_noHalt` + `sixWrite_run`）+ 重铺机

E10 在 `BridgeWhole.lean` 里把「六段 ▸ writeBackClean」的**接缝**逐字证了
（`sixExit_meets_bwcIn`、`six_seg_left_preserved`），差两件东西才能给整趟 `run`：

1. **`writeBackClean_noHalt`**（本文件 §1）：`writeBackClean` 在自己那
   `writeBackSteps + 1 + (W+2)` 步里不撞两个出口。这是 `TM.seq_run_accept_from` 要的 `hN`。
2. **`sixWrite_run`**（本文件 §2）：`brP1 ▸ writeBackClean` 整趟逐字等式，
   步数 `bridgeSteps + 1 + (writeBackSteps + 1 + (W+2))`。前提多一格 `mb + 3 ≤ W`
   （`writeBack` 的槽是 `W-1` 宽，比格子多要一格）。

判据：零 sorry、零 admit；公理只 `propext` / `Quot.sound` / `Classical.choice`。
-/
import PvsNP.BridgeWhole

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false

namespace PvsNP
namespace SixWrite

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.BridgeWhole (sixWrite sixExit_meets_bwcIn encCellW_tail_eq)
open PvsNP.BridgeFull (brInRight brP1 brP1_run brP1_accept bridgeSteps tSeg backLen Qbr)
open PvsNP.StepBridge (fillW fillW_run fillW_run_state encCellW_tail_length)
open PvsNP.CopyFinish (writeBackClean cleanUp copyClean_noHalt)
open PvsNP.WriteBack (writeBackSteps writeBack writeBack_run)
open PvsNP.CopyNoHalt (writeBack_noHalt writeBackClean_run')

/-! ## 1. `writeBackClean_noHalt` -/

/-- **`writeBackClean_noHalt`**：`navL ▸ copyRun ▸ cleanUp` 在自己那
`writeBackSteps W k + 1 + (W+2)` 步里不撞两个出口（前 `writeBackSteps` 步在左半边，
交接一步，后 `W+2` 步在 `cleanUp` 里 —— 由 `copyClean_noHalt` 兜住）。 -/
theorem writeBackClean_noHalt (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL) :
    ∀ i < writeBackSteps W k + 1 + (W + 2),
      (writeBackClean.run i ⟨writeBackClean.start,
        s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩).state ≠ writeBackClean.accept
      ∧ (writeBackClean.run i ⟨writeBackClean.start,
        s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩).state ≠ writeBackClean.reject := by
  simp only [writeBackClean]
  have hcfg : (⟨(writeBack.seq cleanUp).start,
      s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
      List.replicate k o ++ (z :: R)⟩ : Cfg ((Fin 4 ⊕ Fin 10) ⊕ Fin 4) ΓL)
      = ⟨Sum.inl writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩ := rfl
  rw [hcfg]
  intro i hi
  rcases Nat.lt_or_ge i (writeBackSteps W k + 1) with hlt | hge
  · -- 前段（含交接前一刻）：状态还在左半边 `Sum.inl`
    rw [TM.seq_run_inl_from (M := writeBack) (N := cleanUp)
      (⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩ : Cfg (Fin 4 ⊕ Fin 10) ΓL) i
      (fun j hj => writeBack_noHalt W k hW L R j (by omega))]
    exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  · -- 后段：`i = writeBackSteps + 1 + j`，`j < W+2`，已交接进 `cleanUp`
    obtain ⟨j, rfl⟩ : ∃ j, i = writeBackSteps W k + 1 + j :=
      ⟨i - (writeBackSteps W k + 1), by omega⟩
    have hj : j < W + 2 := by omega
    -- 交接前一刻：`writeBack` 的出口
    have hA : (writeBack.seq cleanUp).run (writeBackSteps W k)
        ⟨Sum.inl writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩
        = ⟨Sum.inl writeBack.accept,
            List.replicate (k + 1) o ++ (s :: (List.replicate ((W - 1) - (k + 1)) w
              ++ (x :: (List.replicate (k + 1) o ++ (s :: L))))), z, R⟩ := by
      rw [TM.seq_run_inl_from (M := writeBack) (N := cleanUp)
        (⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩ : Cfg (Fin 4 ⊕ Fin 10) ΓL) (writeBackSteps W k)
        (fun j hj => writeBack_noHalt W k hW L R j hj), writeBack_run W k hW L R]
    -- 走一步交接
    have hmid : (writeBack.seq cleanUp).run (writeBackSteps W k + 1)
        ⟨Sum.inl writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
          List.replicate k o ++ (z :: R)⟩
        = ⟨Sum.inr cleanUp.start,
            List.replicate (k + 1) o ++ (s :: (List.replicate ((W - 1) - (k + 1)) w
              ++ (x :: (List.replicate (k + 1) o ++ (s :: L))))), z, R⟩ := by
      rw [TM.run_succ (M := writeBack.seq cleanUp) (writeBackSteps W k), hA]
      exact TM.seq_step_accept (M := writeBack) (N := cleanUp) _ z R
    -- 后段按 `cleanUp` 自己跑
    rw [show writeBackSteps W k + 1 + j = (writeBackSteps W k + 1) + j from by omega,
      TM.run_add, hmid]
    have hcl := PvsNP.EnumLoop.seq_run_inr_any (M := writeBack) (N := cleanUp) (by rfl)
      (⟨cleanUp.start, List.replicate (k + 1) o ++ (s :: (List.replicate ((W - 1) - (k + 1)) w
        ++ (x :: (List.replicate (k + 1) o ++ (s :: L))))), z, R⟩ : Cfg (Fin 4) ΓL) j
    rw [hcl]
    have hcn := copyClean_noHalt W k hW (s :: L) R j hj
    simp only [TM.seq]
    rw [show (W - 1) - (k + 1) = W - k - 2 from by omega,
      show cleanUp.start = (0 : Fin 4) from rfl, show cleanUp.accept = (2 : Fin 4) from rfl,
      show cleanUp.reject = (3 : Fin 4) from rfl]
    exact ⟨fun h => hcn.1 (Sum.inr.inj h), fun h => hcn.2 (Sum.inr.inj h)⟩

#print axioms PvsNP.SixWrite.writeBackClean_noHalt

/-! ## 2. `sixWrite_run`：`六段 ▸ writeBackClean` 整趟 -/

/-- **`sixWrite_run`**（整趟，逐字）：入口 = 六段入口（左文里预留写回槽 `x w^(W-1)`），
`bridgeSteps + 1 + (writeBackSteps + 1 + (W+2))` 步后左文 = `o^(mb+1) s :: L₀`，
右文 = 干净定宽格 `w^(W-mb-2) z^(mb+3)` 后接原尾巴。 -/
theorem sixWrite_run (W mb mn kb kn nA a : ℕ) (hW : 1 ≤ W) (hmb : mb + 2 ≤ W)
    (hmb3 : mb + 3 ≤ W) (hmn : mn + 2 ≤ W) (hkb : kb + 2 ≤ W) (hkn : kn + 2 ≤ W)
    (A : List (ℕ × Bool)) (ha : a + 2 ≤ W) (hA : ∀ p ∈ A, p.1 + 2 ≤ W)
    (hAn : A.length = nA) (J : List ΓL) (y : ΓL) (R6s : List ΓL) (L₀ : List ΓL)
    (hJ : J.length + kb = W + kn) :
    (sixWrite W mb mn kb kn nA a).run
        (bridgeSteps W nA kn + 1 + (writeBackSteps W mb + 1 + (W + 2)))
        ⟨Sum.inl (Sum.inl (0 : Fin (W + 1 + 2))), s :: (List.replicate (W - 1) w ++ x :: s :: L₀), o,
          brInRight W mb kb a A J y R6s⟩
      = ⟨Sum.inr (Sum.inr (2 : Fin 4)), List.replicate (mb + 1) o ++ (s :: L₀), z,
          List.replicate (W - mb - 2) w ++ List.replicate (mb + 3) z ++
            (List.replicate (W - mb - 2) w ++ ([s] ++ encCellW W mn ++ (encCellsW W A ++
              encCellW W a ++ encHeadW W kb ++ encCellW W kn ++ tSeg kn ++ (y :: R6s))))⟩ := by
  have hW' : mb + 2 ≤ W - 1 := by omega
  simp only [sixWrite]
  set R6 : List ΓL := (((((encCellW W mb).tail ++ [s]) ++ encCellW W mn) ++
      (encCellsW W A ++ encCellW W a) ++ encHeadW W kb) ++ encCellW W kn ++ tSeg kn) ++
      (y :: R6s) with hR6def
  obtain ⟨hmain, hnh⟩ := brP1_run W mb mn kb kn nA a hW hmb hmn hkb hkn A ha hA hAn J y R6s
    (List.replicate (W - 1) w ++ x :: s :: L₀) hJ
  -- 六段出口逐字（用 `R6` 记）
  have hmain' : (brP1 W mb mn kb kn nA a).run (bridgeSteps W nA kn)
      ⟨Sum.inl (0 : Fin (W + 1 + 2)), s :: (List.replicate (W - 1) w ++ x :: s :: L₀), o,
        brInRight W mb kb a A J y R6s⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            ⟨backLen W nA kn, by omega⟩))))),
          s :: (List.replicate (W - 1) w ++ x :: s :: L₀), o, R6⟩ := by
    rw [hmain, ← hR6def]
  -- 停机态就是 `brP1.accept`
  have hacc : ((brP1 W mb mn kb kn nA a).run (bridgeSteps W nA kn)
      ⟨Sum.inl (0 : Fin (W + 1 + 2)), s :: (List.replicate (W - 1) w ++ x :: s :: L₀), o,
        brInRight W mb kb a A J y R6s⟩).state = (brP1 W mb mn kb kn nA a).accept := by
    rw [hmain', brP1_accept]
    rfl
  -- 前段：六段在复合机里原样跑
  have h1 : ((brP1 W mb mn kb kn nA a).seq writeBackClean).run (bridgeSteps W nA kn)
      ⟨Sum.inl (Sum.inl (0 : Fin (W + 1 + 2))), s :: (List.replicate (W - 1) w ++ x :: s :: L₀), o,
        brInRight W mb kb a A J y R6s⟩
      = ⟨Sum.inl ((brP1 W mb mn kb kn nA a).run (bridgeSteps W nA kn)
            ⟨Sum.inl (0 : Fin (W + 1 + 2)), s :: (List.replicate (W - 1) w ++ x :: s :: L₀), o,
              brInRight W mb kb a A J y R6s⟩).state,
          s :: (List.replicate (W - 1) w ++ x :: s :: L₀), o, R6⟩ := by
    rw [TM.seq_run_inl_from (M := brP1 W mb mn kb kn nA a) (N := writeBackClean)
      (⟨Sum.inl (0 : Fin (W + 1 + 2)), s :: (List.replicate (W - 1) w ++ x :: s :: L₀), o,
        brInRight W mb kb a A J y R6s⟩ : Cfg (Qbr W kn nA) ΓL) (bridgeSteps W nA kn)
      (fun i hi => hnh i hi), hmain']
  -- 交接一步
  have hstep : ((brP1 W mb mn kb kn nA a).seq writeBackClean).run (bridgeSteps W nA kn + 1)
      ⟨Sum.inl (Sum.inl (0 : Fin (W + 1 + 2))), s :: (List.replicate (W - 1) w ++ x :: s :: L₀), o,
        brInRight W mb kb a A J y R6s⟩
      = ⟨Sum.inr writeBackClean.start, s :: (List.replicate (W - 1) w ++ x :: s :: L₀), o,
          R6⟩ := by
    rw [TM.run_succ (M := (brP1 W mb mn kb kn nA a).seq writeBackClean) (bridgeSteps W nA kn), h1]
    rw [hacc]
    exact TM.seq_step_accept (M := brP1 W mb mn kb kn nA a) (N := writeBackClean) _ _ _
  -- 右文整形：`R6 = o^mb ++ z :: (w^(W-mb-2) ++ ...)`
  have hR6 : R6 = List.replicate mb o ++ (z :: (List.replicate (W - mb - 2) w ++
      ([s] ++ encCellW W mn ++ (encCellsW W A ++ encCellW W a ++ encHeadW W kb ++
        encCellW W kn ++ tSeg kn ++ (y :: R6s))))) := by
    rw [hR6def, encCellW_tail_eq, show W - (mb + 2) = W - mb - 2 from by omega]
    simp only [List.append_assoc, List.cons_append]
  -- 后段：`writeBackClean` 整趟
  rw [show bridgeSteps W nA kn + 1 + (writeBackSteps W mb + 1 + (W + 2))
      = (bridgeSteps W nA kn + 1) + (writeBackSteps W mb + 1 + (W + 2)) from by omega,
    TM.run_add, hstep, hR6]
  rw [PvsNP.EnumLoop.seq_run_inr_any (M := brP1 W mb mn kb kn nA a) (N := writeBackClean)
    (by rfl) (⟨writeBackClean.start, s :: (List.replicate (W - 1) w ++ x :: s :: L₀), o,
      List.replicate mb o ++ (z :: (List.replicate (W - mb - 2) w ++ ([s] ++ encCellW W mn ++
        (encCellsW W A ++ encCellW W a ++ encHeadW W kb ++ encCellW W kn ++ tSeg kn ++
          (y :: R6s)))))⟩ : Cfg ((Fin 4 ⊕ Fin 10) ⊕ Fin 4) ΓL) (writeBackSteps W mb + 1 + (W + 2))]
  rw [writeBackClean_run' W mb hW' L₀ (List.replicate (W - mb - 2) w ++ ([s] ++ encCellW W mn ++
    (encCellsW W A ++ encCellW W a ++ encHeadW W kb ++ encCellW W kn ++ tSeg kn ++ (y :: R6s))))]

#print axioms PvsNP.SixWrite.sixWrite_run

/-! ## 3. 重铺机 `reemitTM`：把「槽 tail + `s` + `o` + 槽 tail」写回带子

断点 1 的几何：六段入口右文要 `(encCellW W mb).tail ++ s :: o :: ((encCellW W mb).tail ++ 尾巴)`，
而 `readHdr` 出口右文是 `(encCellW W v).tail ++ encCellsW W t`。中间补这一台：
**原地把 `2W` 格改写成 `tail ++ [s, o] ++ tail`**（长 `(W-1)+2+(W-1) = 2W`）。

它就是 `fillW (2W) c`（状态 = 已写格数，所以**不需要计数器**）：`2W` 步走到接受态。
-/

/-- 重铺机的字面（要写回去的那一段）。 -/
def reemitStr (W mb : ℕ) : List ΓL :=
  (encCellW W mb).tail ++ [s, o] ++ (encCellW W mb).tail

/-- **重铺机**：原地把头上 `2W` 格改写成 `reemitStr W mb`（状态 = 位置）。 -/
def reemitTM (W mb : ℕ) : TM (Fin (2 * W + 2)) ΓL := fillW (2 * W) (reemitStr W mb)

theorem reemitStr_length (W mb : ℕ) (hmb : mb + 2 ≤ W) : (reemitStr W mb).length = 2 * W := by
  have h : (encCellW W mb).tail.length = W - 1 := by
    have := encCellW_tail_length W mb hmb
    omega
  simp only [reemitStr, List.length_append, List.length_cons, List.length_nil, h]
  omega

/-- **`reemit_run`**（逐字）：`2W` 步写到接受态。写过的 `2W` 格读回来是
`reemitStr W mb`（在左文里以 `reemitStr.reverse` 出现），头落在第 `2W+1` 格（符号 `b`）。 -/
theorem reemit_run (W mb : ℕ) (hmb : mb + 2 ≤ W) (tail' : List ΓL)
    (ht : tail'.length + 1 = 2 * W) (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (reemitTM W mb).run (2 * W) ⟨(0 : Fin (2 * W + 2)), L, a, tail' ++ b :: R⟩
      = ⟨⟨2 * W, by omega⟩, (reemitStr W mb).reverse ++ L, b, R⟩ :=
  fillW_run (2 * W) (by omega) (reemitStr W mb) (reemitStr_length W mb hmb) tail' ht L a b R

/-- 停在接受态之后再走一步也不动（`2W+1` 步的口径）。 -/
theorem reemit_run_succ (W mb : ℕ) (hmb : mb + 2 ≤ W) (tail' : List ΓL)
    (ht : tail'.length + 1 = 2 * W) (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (reemitTM W mb).run (2 * W + 1) ⟨(0 : Fin (2 * W + 2)), L, a, tail' ++ b :: R⟩
      = ⟨⟨2 * W, by omega⟩, (reemitStr W mb).reverse ++ L, b, R⟩ := by
  rw [show 2 * W + 1 = 2 * W + 1 from rfl, TM.run_succ (M := reemitTM W mb) (2 * W),
    reemit_run W mb hmb tail' ht L a b R]
  exact TM.step_of_halted (reemitTM W mb) (Or.inl rfl)

/-- **`reemit_noHalt`**：接受前（严格 `< 2W` 步）不撞两个出口。 -/
theorem reemit_noHalt (W mb : ℕ) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ∀ i < 2 * W,
      ((reemitTM W mb).run i ⟨(0 : Fin (2 * W + 2)), L, a, R⟩).state ≠ (reemitTM W mb).accept
      ∧ ((reemitTM W mb).run i ⟨(0 : Fin (2 * W + 2)), L, a, R⟩).state
          ≠ (reemitTM W mb).reject :=
  fun i hi => fillW_run_state (2 * W) (reemitStr W mb) i hi L a R

/-- W = 4, mb = 1 的小例：`reemitStr 4 1 = [o,z,w,s,o,o,z,w]`，8 步写完。 -/
example : (reemitTM 4 1).run 8 ⟨(0 : Fin 10), [], o, [o, z, w, s, o, o, z] ++ w :: []⟩
    = ⟨(8 : Fin 10), [w, z, o, o, s, w, z, o], w, []⟩ := by decide

#print axioms PvsNP.SixWrite.reemit_run
#print axioms PvsNP.SixWrite.reemit_noHalt



end SixWrite
end PvsNP
