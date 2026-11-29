import PvsNP.TranscodeU
import PvsNP.EvalPolyTM

/-!
# D4-2：Horner 求值的转码骨架 `horner_chain`（站 H，边界转码路线）

`NOTES_D4_TRANSCODE` 定的路线：**边界做一次转码，把工作搬到仓库主字母表 `ΓH` 上，
复用 `ArithTM` / `TabTM` / `DupTM2` 那一整套，再转回来**。

本文件交付**链契约**（不重造算术）：

```
入口  ⟨0, [], some false, 1^n ++ rest⟩        （= ΓH 上 ⟨0, [], hx, ho^n ++ hz::rest⟩）
  │  markTM        1 步：读头从标记格挪到块首（标记格留在左带）
  │  encU          2n+1 步：1^n ↦ hw^n（ΓH 一元块）
  │  ⟨算术机 A⟩    tA 步：hw^n ↦ hw^m（左带原样、读头回块首）—— 这里插 dup/mul
  │  decU          2m+1 步：hw^m ↦ 1^m
出口  hx :: 1^m ++ rest                        （m = polyEval coeffs n）
```

`horner_chain` 就是这个契约：**任意**算术机 `A` 满足「`hw^n ↦ hw^m`、左带原样、读头
回块首」，整条链就跑完、带面回到 `1^m`，步数 `1 + (2n+1) + tA + (2m+1)`（转码段线性，
`tA` 如实用 `A` 自己的账）。

`horner_run` 是 `polyEval [0,1] n = n`（恒等多项式）的完整实例：三段转码全真跑，
出口 `1^{polyEval [0,1] n} ++ rest`。

⚠️ **剩余缺口（不在本文件假装做掉）**：`hw^n ↦ hw^{2n}` 那一步要用
`DupTM2.dupTM2`（`Γ₅`，`1^a ↦ X^a # C^a`，计数 2a）或 `ArithTM.mulTM`
（要输入 `a` 段 `o^b z`，而「把 `hw^n` materialize 成 `n` 段 `o^n z`」的铺段件本仓没有，
见 `NOTES_G3B_PLAN`）。接口已固定成 `A` 的形状，下一棒接上即可。

判据：零 sorry、零 admit；公理只有 `propext` / `Quot.sound`（`Classical.choice` 未用）。
-/

namespace PvsNP
namespace HornerUnary

open PvsNP.HeadTM3
open PvsNP.TranscodeU
open PvsNP.EvalPolyTM (polyEval polyEval_cons polyEval_nil)

set_option maxHeartbeats 800000

/-! ## 1. 标记格跳过机 `markTM`（1 步） -/

/-- 把读头从标记格（`some false` = `hx`）挪到块首：写回原符号、右移一格。 -/
def markTM : TM ℕ ΓH where
  start := 0
  accept := 1
  reject := 2
  blank := hz
  inp := fun b => PvsNP.TranscodeU.c2h (some b)
  δ := fun q g => (q, g, Dir.right)

/-- 单步：`⟨0, [], hx, g :: R⟩ ↦ ⟨0, [hx], g, R⟩`（标记格留在左带）。 -/
theorem markTM_step (g : ΓH) (R : List ΓH) :
    markTM.step (cfH 0 [] (hx :: g :: R)) = cfH 0 [hx] (g :: R) := by
  have hh : ¬ markTM.halted (cfH 0 [] (hx :: g :: R)) := by
    simp only [TM.halted, markTM, cfH]; omega
  rw [TM.step, if_neg hh]
  simp [markTM, TM.move, cfH]

/-! ## 2. 链入口（`Option Bool` 带面，跟 D2 交接卡字面一致） -/

/-- 链入口：`⟨start, [], some false, 1^n ++ none :: rest⟩`（`Option Bool` 带面）。 -/
def hornerInBits (n : ℕ) (rest : List (Option Bool)) : Cfg ℕ (Option Bool) :=
  ⟨0, [], some false, List.replicate n (some true) ++ none :: rest⟩

/-- 同一入口在 `ΓH` 上（`c2h` 逐格搬过去）。 -/
def hornerIn (n : ℕ) (rest : List ΓH) : Cfg ℕ ΓH :=
  cfH 0 [] (hx :: List.replicate n ho ++ hz :: rest)

/-- `Option Bool` 带面 → `ΓH` 带面：`some false :: 1^n ++ none :: rest` ↦ `hx :: ho^n ++ hz :: rest`。 -/
theorem c2h_chain (n : ℕ) (rest : List (Option Bool)) :
    (some false :: (List.replicate n (some true) ++ none :: rest)).map PvsNP.TranscodeU.c2h
      = hx :: (List.replicate n ho ++ hz :: rest.map PvsNP.TranscodeU.c2h) := by
  simp [List.map_replicate]

/-- `markTM` 一步把入口变成「左带 `[hx]`、读头在块首」的 `encU` 入口。 -/
theorem markTM_hornerIn (n : ℕ) (rest : List ΓH) :
    markTM.step (hornerIn n rest) = cfH 0 [hx] (List.replicate n ho ++ hz :: rest) := by
  cases n with
  | zero =>
    show markTM.step (cfH 0 [] (hx :: hz :: rest)) = cfH 0 [hx] (hz :: rest)
    rw [markTM_step]
  | succ j =>
    show markTM.step (cfH 0 [] (hx :: ho :: (List.replicate j ho ++ hz :: rest)))
      = cfH 0 [hx] (ho :: (List.replicate j ho ++ hz :: rest))
    rw [markTM_step]

/-! ## 3. 左带任意 `L` 的两个带面小件（转码机出口/入口之间的搬家） -/

theorem rehead_hw' (q : ℕ) (L : List ΓH) (k : ℕ) (rest : List ΓH) :
    rehead (cfH q L (List.replicate k hw ++ hz :: rest))
      = cfH 0 L (List.replicate k hw ++ hz :: rest) := by
  cases k <;> rfl

theorem rehead_ho' (q : ℕ) (L : List ΓH) (k : ℕ) (rest : List ΓH) :
    rehead (cfH q L (List.replicate k ho ++ hz :: rest))
      = cfH 0 L (List.replicate k ho ++ hz :: rest) := by
  cases k <;> rfl

theorem tapeBits_ho' (L : List ΓH) (k : ℕ) (rest : List ΓH) :
    tapeBits (cfH 4 L (List.replicate k ho ++ hz :: rest))
      = L.reverse ++ List.replicate k ho ++ hz :: rest := by
  cases k with
  | zero => simp [tapeBits, cfH]
  | succ j => rw [List.replicate_succ, List.cons_append]; simp [tapeBits, cfH]

/-! ## 4. 链契约：任意算术机 `A` 接进中间 -/

/-- **整条链**（`markTM → encU → A → decU`）：算术机 `A` 把 `hw^n` 改成 `hw^m`
（左带 `L = [hx]` 原样、读头回块首、任意停机态 `qA`），整条链就从
`some false :: 1^n ++ rest` 跑到 `some false :: 1^m ++ rest`，带面一格不差。 -/
theorem horner_chain (A : TM ℕ ΓH) (n m tA qA : ℕ) (rest : List ΓH)
    (hA : A.run tA (cfH 0 [hx] (List.replicate n hw ++ hz :: rest))
        = cfH qA [hx] (List.replicate m hw ++ hz :: rest)) :
    tapeBits (decU.run (decUSteps m)
        (rehead (A.run tA (rehead (encU.run (encUSteps n) (markTM.step (hornerIn n rest)))))))
      = hx :: List.replicate m ho ++ hz :: rest := by
  rw [markTM_hornerIn, encU_runL [hx] n rest, rehead_hw' 4 [hx] n rest, hA,
    rehead_hw' qA [hx] m rest, decU_runL [hx] m rest, tapeBits_ho' [hx] m rest]
  simp

/-- 整条链的步数账（转码段线性；`tA` 是算术机自己的账）。 -/
def hornerSteps (n m tA : ℕ) : ℕ := 1 + encUSteps n + tA + decUSteps m

theorem hornerSteps_eq (n m tA : ℕ) :
    hornerSteps n m tA = 1 + (2 * n + 1) + tA + (2 * m + 1) := by
  simp [hornerSteps, encUSteps, decUSteps]

/-! ## 5. `polyEval [0,1] n = n`：恒等多项式的完整实例 -/

theorem polyEval_linear (n : ℕ) : polyEval [0, 1] n = n := by
  rw [polyEval_cons, polyEval_cons, polyEval_nil]
  simp

/-- **`horner_run`**（恒等多项式 `polyEval [0,1] n = n`）：从链入口
`⟨start, [], some false, 1^n ++ rest⟩` 跑 `1 + (2n+1) + (2n+1)` 步，
带面回到 `some false :: 1^{polyEval [0,1] n} ++ rest`（标记格删不掉，TM 不删格）。 -/
theorem horner_run (n : ℕ) (rest : List ΓH) :
    tapeBits (decU.run (decUSteps (polyEval [0, 1] n))
        (rehead (encU.run (encUSteps n) (markTM.step (hornerIn n rest)))))
      = hx :: List.replicate (polyEval [0, 1] n) ho ++ hz :: rest := by
  rw [polyEval_linear]
  rw [markTM_hornerIn, encU_runL [hx] n rest, rehead_hw' 4 [hx] n rest, decU_runL [hx] n rest,
    tapeBits_ho' [hx] n rest]
  simp

/-- 同一个实例，`rest` 写成「全空白」的前提（D1/D2 交接卡的约定：`rest` 全 `none`）。 -/
theorem horner_run_blank (n : ℕ) (rest : List ΓH) (_hrest : ∀ g ∈ rest, g = hz) :
    tapeBits (decU.run (decUSteps (polyEval [0, 1] n))
        (rehead (encU.run (encUSteps n) (markTM.step (hornerIn n rest)))))
      = hx :: List.replicate (polyEval [0, 1] n) ho ++ hz :: rest :=
  horner_run n rest

/-! ## 6. `decide` 真跑：`n = 0, 3` 整条链 -/

theorem horner_run_zero :
    tapeBits (decU.run (decUSteps (polyEval [0, 1] 0))
        (rehead (encU.run (encUSteps 0) (markTM.step (hornerIn 0 [])))))
      = hx :: List.replicate (polyEval [0, 1] 0) ho ++ hz :: [] := by decide

theorem horner_run_three :
    tapeBits (decU.run (decUSteps (polyEval [0, 1] 3))
        (rehead (encU.run (encUSteps 3) (markTM.step (hornerIn 3 [])))))
      = hx :: List.replicate (polyEval [0, 1] 3) ho ++ hz :: [] := by decide

end HornerUnary
end PvsNP

#print axioms PvsNP.HornerUnary.markTM_step
#print axioms PvsNP.HornerUnary.c2h_chain
#print axioms PvsNP.HornerUnary.markTM_hornerIn
#print axioms PvsNP.HornerUnary.horner_chain
#print axioms PvsNP.HornerUnary.polyEval_linear
#print axioms PvsNP.HornerUnary.horner_run
#print axioms PvsNP.HornerUnary.horner_run_blank
#print axioms PvsNP.HornerUnary.horner_run_three
