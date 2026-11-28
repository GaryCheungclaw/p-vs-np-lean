import PvsNP.LoopWrap
import PvsNP.DecCtr

/-!
# S6b：步钟实例 —— `stepLoopTM R = loopWrap R decCtr`

回合机 `R`（表的单步那一整段）跑完一轮后，`decCtr` 消费一个 `hw`：
还有余额就回到 `R` 起点，余额耗尽就停机。带子布局沿用 `DecCtr` 的口径：

```
计数器 hz^∞ · hw^(q-i) · ctxA^i [hs] hw^n [hs] · 回合机的区域
                        └ 已消费 ┘      └源段┘
```

本文件给出三条主规格：
* `stepLoop_round_continue`：第 `i` 轮（`i+1 < q`）—— `R` 的 `m` 步 + 交接 1 步 +
  步钟 `2i+2n+8` 步 + 回起点 1 步；
* `stepLoop_round_stop`：最后一轮（`i = q-1`）—— 步钟走到 `1`（停机态）；
* `stepLoop_run`：`q` 轮全部跑完，整机停在停机态，给闭式步数。
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PvsNP
namespace StepLoop

open PvsNP HeadTM HoldCfgH LoopWrap DecCtr

variable {Q : Type} [DecidableEq Q]

/-- 步钟循环机：回合机 + `decCtr`。 -/
def stepLoopTM (R : TM Q ΓH) : TM (Q ⊕ Fin 10) ΓH := loopWrap R decCtr

/-- 第 `i` 轮开始时（`R` 起点，头在第二道墙上）的左带。 -/
def CL (n q i : ℕ) : List ΓH :=
  List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (q - i) hw))

@[simp] theorem stepLoop_start (R : TM Q ΓH) : (stepLoopTM R).start = Sum.inl R.start := rfl

theorem dc_accept : decCtr.accept = (0 : Fin 10) := rfl
theorem dc_reject : decCtr.reject = (1 : Fin 10) := rfl
theorem dc_ne : decCtr.accept ≠ decCtr.reject := by rw [dc_accept, dc_reject]; decide

/-- 空白对齐：`decCtr` 的空白是 `hz`。 -/
theorem stepLoop_blank (R : TM Q ΓH) (hbl : R.blank = hz) : (stepLoopTM R).blank = hz := by
  simp [stepLoopTM, loopWrap, hbl]

/-! ## 一轮（继续） -/

/-- **第 `i` 轮（还有余额）**：`R` 从第二道墙跑 `m` 步回 `accept`（左带不动），
交接 1 步，`decCtr` 消费一个 `hw`，再 1 步回到 `R` 起点。 -/
theorem stepLoop_round_continue (R : TM Q ΓH) (hbl : R.blank = hz)
    (n q i : ℕ) (hn : 1 ≤ n) (hi : i + 1 < q)
    (Rgt Rgt' : List ΓH) (m : ℕ)
    (hsafeR : ∀ j < m, ¬ R.halted (R.run j ⟨R.start, CL n q i, hs, Rgt⟩))
    (hR : R.run m ⟨R.start, CL n q i, hs, Rgt⟩ = ⟨R.accept, CL n q i, hs, Rgt'⟩) :
    (stepLoopTM R).run (m + 1 + (2 * i + 2 * n + 8) + 1)
        (upL (CQ := Fin 10) ⟨R.start, CL n q i, hs, Rgt⟩)
      = upL (CQ := Fin 10) ⟨R.start, CL n q (i + 1), hs, Rgt'⟩ := by
  have hsafeC : ∀ j < 2 * i + 2 * n + 8,
      ¬ decCtr.halted (decCtr.run j ⟨(2 : Fin 10), CL n q i, hs, Rgt'⟩) := by
    intro j hj h
    have hs := decCtr_spec_safe n q i hn hi Rgt' j hj
    rcases h with h | h
    · exact hs.1 (by simpa only [CL] using h)
    · exact hs.2 (by simpa only [CL] using h)
  have haccR : (R.run m ⟨R.start, CL n q i, hs, Rgt⟩).state = R.accept := by rw [hR]
  have haccC : (decCtr.run (2 * i + 2 * n + 8)
      ⟨(2 : Fin 10), CL n q i, hs, Rgt'⟩).state = decCtr.accept := by
    simp only [CL]
    rw [decCtr_spec n q i hn hi Rgt', dc_accept]
  have key := run_round_continue (R := R) (C := decCtr) (stepLoop_blank R hbl)
    ⟨R.start, CL n q i, hs, Rgt⟩ m (2 * i + 2 * n + 8)
    ⟨(2 : Fin 10), CL n q i, hs, Rgt'⟩ hsafeR haccR (by rw [hR]; rfl) dc_ne hsafeC haccC
  simp only [stepLoopTM]
  rw [key]
  simp only [CL]
  rw [decCtr_spec n q i hn hi Rgt']
  rfl

/-! ## 最后一轮（余额耗尽） -/

/-- **第 `q-1` 轮（最后）**：步钟消费最后一个 `hw` 并停在 `decCtr.reject`，整机停机。 -/
theorem stepLoop_round_stop (R : TM Q ΓH) (hbl : R.blank = hz)
    (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (Rgt Rgt' : List ΓH) (m : ℕ)
    (hsafeR : ∀ j < m, ¬ R.halted (R.run j ⟨R.start, CL n q (q - 1), hs, Rgt⟩))
    (hR : R.run m ⟨R.start, CL n q (q - 1), hs, Rgt⟩
      = ⟨R.accept, CL n q (q - 1), hs, Rgt'⟩) :
    (stepLoopTM R).run (m + 1 + (2 * (q - 1) + 2 * n + 8))
        (upL (CQ := Fin 10) ⟨R.start, CL n q (q - 1), hs, Rgt⟩)
      = upR (Q := Q) ⟨decCtr.reject,
          List.replicate n hw ++ (hs :: (List.replicate q ctxA ++ [hz])), hs, Rgt'⟩ := by
  have hqs : q - (q - 1) = 1 := by omega
  have hsafeC : ∀ j < 2 * (q - 1) + 2 * n + 8,
      ¬ decCtr.halted
        (decCtr.run j ⟨(2 : Fin 10), CL n q (q - 1), hs, Rgt'⟩) := by
    intro j hj h
    have hs := decCtr_last_safe n q hn hq Rgt' j hj
    rcases h with h | h
    · exact hs.1 (by simpa only [CL, hqs, List.replicate_one] using h)
    · exact hs.2 (by simpa only [CL, hqs, List.replicate_one] using h)
  have haccR : (R.run m ⟨R.start, CL n q (q - 1), hs, Rgt⟩).state = R.accept := by rw [hR]
  have hrejC : (decCtr.run (2 * (q - 1) + 2 * n + 8)
      ⟨(2 : Fin 10), CL n q (q - 1), hs, Rgt'⟩).state = decCtr.reject := by
    simp only [CL, hqs, List.replicate_one]
    rw [decCtr_last n q hn hq Rgt', dc_reject]
  have key := run_round_stop (R := R) (C := decCtr) (stepLoop_blank R hbl)
    ⟨R.start, CL n q (q - 1), hs, Rgt⟩ m (2 * (q - 1) + 2 * n + 8)
    ⟨(2 : Fin 10), CL n q (q - 1), hs, Rgt'⟩ hsafeR haccR (by rw [hR]; rfl) hsafeC hrejC
  simp only [stepLoopTM]
  rw [key]
  simp only [CL, hqs, List.replicate_one]
  rw [decCtr_last n q hn hq Rgt', dc_reject]

/-! ## 全部 `q` 轮 -/

/-- 每轮的步数（继续轮：`m + 1 + 步钟 + 1`）。 -/
def roundCost (n : ℕ) (m : ℕ → ℕ) (i : ℕ) : ℕ := m i + 1 + (2 * i + 2 * n + 8) + 1

/-- **S6 主定理：`q` 轮跑完，整机停机，步数闭式。**

前提只有两条：
1. 回合机 `R` 每一轮都**从第二道墙出发、回到第二道墙**，且不碰左带（`hR`）；
2. `R` 单轮不中途停机（`hsafeR`）。
这两条是「回合机本身的规格」，不是循环机的负担。 -/
theorem stepLoop_run (R : TM Q ΓH) (hbl : R.blank = hz)
    (n q : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ q)
    (Rgt : ℕ → List ΓH) (m : ℕ → ℕ)
    (hsafeR : ∀ i < q, ∀ j < m i,
      ¬ R.halted (R.run j ⟨R.start, CL n q i, hs, Rgt i⟩))
    (hR : ∀ i < q, R.run (m i) ⟨R.start, CL n q i, hs, Rgt i⟩
      = ⟨R.accept, CL n q i, hs, Rgt (i + 1)⟩) :
    (stepLoopTM R).run (stepSum (roundCost n m) (q - 1)
        + (m (q - 1) + 1 + (2 * (q - 1) + 2 * n + 8)))
        (upL (CQ := Fin 10) ⟨R.start, CL n q 0, hs, Rgt 0⟩)
      = upR (Q := Q) ⟨decCtr.reject,
          List.replicate n hw ++ (hs :: (List.replicate q ctxA ++ [hz])), hs, Rgt q⟩ := by
  have hq1 : 1 ≤ q := by omega
  -- 前 `q-1` 轮：继续
  have hiter : (stepLoopTM R).run (stepSum (roundCost n m) (q - 1))
      (upL (CQ := Fin 10) ⟨R.start, CL n q 0, hs, Rgt 0⟩)
      = upL (CQ := Fin 10) ⟨R.start, CL n q (q - 1), hs, Rgt (q - 1)⟩ := by
    refine run_iterate (R := R) (C := decCtr) (q - 1)
      (fun i => ⟨R.start, CL n q i, hs, Rgt i⟩) (roundCost n m) ?_
    intro i hi
    have hi' : i + 1 < q := by omega
    exact stepLoop_round_continue R hbl n q i hn hi' (Rgt i) (Rgt (i + 1)) (m i)
      (hsafeR i (by omega)) (hR i (by omega))
  rw [TM.run_add, hiter]
  exact stepLoop_round_stop R hbl n q hn hq1 (Rgt (q - 1)) (Rgt q) (m (q - 1))
    (hsafeR (q - 1) (by omega))
    (by
      have h := hR (q - 1) (by omega)
      rw [show q - 1 + 1 = q from by omega] at h
      exact h)

/-! ## 端到端实测（真 `decCtr`，`n = 1, q = 2`） -/

/-- 玩具回合机（`Fin 3`）：一步进 accept，原地不动。 -/
def toyR2 : TM (Fin 3) ΓH where
  start := 0
  accept := 1
  reject := 2
  blank := hz
  inp := fun _ => hx
  δ := fun q g => if q = 0 then (1, g, Dir.stay) else (q, g, Dir.stay)

/-- 第 0 轮：1 步回合 + 1 步交接 + 10 步 `decCtr_spec`（`n=1,i=0`）+ 1 步回起点 = 13 步，
回到 `R` 起点、左带多一个 `ctxA`。 -/
example : (stepLoopTM toyR2).run 13
    (⟨Sum.inl 0, [hw] ++ (hs :: [hw, hw]), hs, []⟩ : Cfg (Fin 3 ⊕ Fin 10) ΓH)
    = ⟨Sum.inl 0, [hw] ++ (hs :: [ctxA, hw]), hs, []⟩ := by decide

/-- 第 1 轮（最后）：1 步回合 + 1 步交接 + 12 步 `decCtr_last`（`n=1,q=2`）= 14 步，
整机停在 `Sum.inr 1`（`decCtr.reject`），步钟块全部打平成 `ctxA` 并以 `hz` 收尾。 -/
example : (stepLoopTM toyR2).run 14
    (⟨Sum.inl 0, [hw] ++ (hs :: [ctxA, hw]), hs, []⟩ : Cfg (Fin 3 ⊕ Fin 10) ΓH)
    = ⟨Sum.inr 1, [hw] ++ (hs :: [ctxA, ctxA, hz]), hs, []⟩ := by decide

end StepLoop
end PvsNP

/-! ## 公理审计 -/

#print axioms PvsNP.StepLoop.stepLoop_round_continue
#print axioms PvsNP.StepLoop.stepLoop_round_stop
#print axioms PvsNP.StepLoop.stepLoop_run
