import PvsNP.InitBridge
import PvsNP.HornerIter

/-!
# D14：出口再转码机 `repackTM`（`iterStep` 出口 → 下一拍取数入口）

D13 的 `initTM` 把**入口形** `roundIn a n L` 转成取数机 `coeffTM` 的流形；但 `iterStep`
的**出口**也是 `roundIn` 形（右带被重建、上一拍的流被覆盖），所以「k 拍取数」与
`iterStep` 各自为政。本文件把同一台转码机用到 `iterStep` 的出口上，给出

* `repack_run`：`roundIn a n L` → `cfH 0 L (blocks [a,n] ++ [])`（= 下一拍取数的入口形：
  **工作区 `L` + 未读流 `blocks [a,n]`**），步数 `2*(a+n)+3` 线性；
* `fullStep_run`：`iterStep` ▸ 再转码 = 下一拍入口（前提只在入口形 `roundIn a n L`）；
* `fullStep_take_run`：再接一拍取数，落地为显式工作区 `wsOf [a*n+c, n] …`；
* `fullStepsK_run`：`K` 拍 `iterStep` + 一次再转码（`runK_run` 的直接推论）。

再转码机就是 `initTM` 本体（同一个两种字母表之间的改写），本文件**不新增符号用途**。

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound]`（`Classical.choice` 沿用 `mulU_run`）。
-/

namespace PvsNP
namespace IterRepack

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn)

set_option maxHeartbeats 1000000

/-! ## 1. 再转码机 -/

/-- 出口再转码机：`roundIn` 形 → 取数入口形（工作区 + 未读流）。即 `initTM` 的复用。 -/
def repackTM : TM ℕ ΓH := InitBridge.initTM

/-- 再转码的步数（线性于 `a+n`，与左带 `L` 无关）。 -/
def repackSteps (a n : ℕ) : ℕ := 2 * (a + n) + 3

/-- **`repack_run`**：`iterStep` 的出口形 `roundIn a n L` 转成下一拍取数的入口形
`cfH 0 L (blocks [a,n] ++ [])`——工作区 `L`、未读流是 `a`、`n` 两个系数块。 -/
theorem repack_run (a n : ℕ) (L : List ΓH) :
    repackTM.run (repackSteps a n) (roundIn a n L)
      = cfH 0 L (InitBridge.blocks [a, n] ++ []) := by
  unfold repackTM repackSteps
  rw [InitBridge.initBridge_run]
  simp [InitBridge.blocks]

/-- 同上，步数写开（对外接口口径）。 -/
theorem repack_steps (a n : ℕ) (L : List ΓH) :
    repackTM.run (2 * (a + n) + 3) (roundIn a n L)
      = cfH 0 L (InitBridge.blocks [a, n] ++ []) :=
  repack_run a n L

/-! ## 2. `noHalt`：再转码过程绝不进停机哨 `4` -/

theorem repackTM_halted (c : Cfg ℕ ΓH) : repackTM.halted c ↔ c.state = 4 := by
  simp [TM.halted, repackTM, InitBridge.initTM]

/-- 单步转移的输出状态只可能是 `0`/`1`/`2`（`4` 不可达）。 -/
theorem repack_δ_state (q : ℕ) (g : ΓH) :
    (InitBridge.initδ q g).1 = 0 ∨ (InitBridge.initδ q g).1 = 1
      ∨ (InitBridge.initδ q g).1 = 2 := by
  unfold InitBridge.initδ
  repeat' split
  all_goals simp

theorem repack_step_state (X : Cfg ℕ ΓH)
    (h : X.state = 0 ∨ X.state = 1 ∨ X.state = 2) :
    (repackTM.step X).state = 0 ∨ (repackTM.step X).state = 1
      ∨ (repackTM.step X).state = 2 := by
  obtain ⟨s, l, a, r⟩ := X
  by_cases hh : repackTM.halted ⟨s, l, a, r⟩
  · rw [TM.step_of_halted repackTM hh]
    exact h
  · rw [TM.step, if_neg hh]
    dsimp only [repackTM, InitBridge.initTM]
    cases hd : InitBridge.initδ s a with
    | mk s' ad =>
      obtain ⟨a', d⟩ := ad
      have hs' : s' = 0 ∨ s' = 1 ∨ s' = 2 := by
        have h := repack_δ_state s a
        rw [hd] at h
        simpa using h
      cases d <;> cases l <;> cases r <;> simp [TM.move, hs']

/-- 从状态 `0` 出发，任意步后状态仍在 `{0,1,2}`。 -/
theorem repack_run_state (k : ℕ) (X : Cfg ℕ ΓH)
    (h : X.state = 0 ∨ X.state = 1 ∨ X.state = 2) :
    (repackTM.run k X).state = 0 ∨ (repackTM.run k X).state = 1
      ∨ (repackTM.run k X).state = 2 := by
  revert X
  induction k with
  | zero => intro X h; simpa [TM.run] using h
  | succ k ih =>
    intro X h
    have hstep := repack_step_state X h
    simpa [TM.run] using (ih (repackTM.step X) hstep)

/-- `roundIn` 形的状态是 `0`。 -/
theorem roundIn_state (a n : ℕ) (L : List ΓH) : (roundIn a n L).state = 0 := by
  simp only [roundIn, cfH]
  cases List.replicate a hw <;> rfl

/-- **`repack_noHalt`**：从 `roundIn` 形（状态 `0`）出发，任意步数都不停（状态恒 `≠ 4`）。 -/
theorem repack_noHalt (k a n : ℕ) (L : List ΓH) :
    ¬ repackTM.halted (repackTM.run k (roundIn a n L)) := by
  rw [repackTM_halted]
  intro h4
  have h := repack_run_state k (roundIn a n L) (Or.inl (roundIn_state a n L))
  rw [h4] at h
  rcases h with h | h | h <;> omega

/-! ## 3. 出口形是不动点：转码完成后再多跑不花钱 -/

theorem repack_stay (k : ℕ) (W : List ΓH) (g : ΓH) (R : List ΓH)
    (hg : g ≠ hw) (hgx : g ≠ hx) :
    repackTM.run k (⟨0, W, g, R⟩ : Cfg ℕ ΓH) = ⟨0, W, g, R⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : repackTM.step (⟨0, W, g, R⟩ : Cfg ℕ ΓH) = ⟨0, W, g, R⟩ := by
      have hh : ¬ repackTM.halted (⟨0, W, g, R⟩ : Cfg ℕ ΓH) := by
        rw [repackTM_halted]; simp
      rw [TM.step, if_neg hh]
      simp [repackTM, InitBridge.initTM, InitBridge.initδ, hg, hgx, TM.move]
    show repackTM.run k (repackTM.step (⟨0, W, g, R⟩ : Cfg ℕ ΓH)) = ⟨0, W, g, R⟩
    rw [hstep, ih]

/-! ## 4. 一拍完整循环：`iterStep` ▸ 再转码 = 下一拍入口 -/

/-- 一拍：`iterStep`（入口 `roundIn a n L`）后接再转码。 -/
def fullStep (a n c : ℕ) (X : Cfg ℕ ΓH) : Cfg ℕ ΓH :=
  repackTM.run (repackSteps (a * n + c) n) (HornerIter.iterStep a n c X)

/-- 一拍的步数：`iterStep` 四段 + 再转码 `2*(a*n+c+n)+3`。 -/
def fullStepSteps (a n c : ℕ) : ℕ :=
  HornerIter.iterStepSteps a n c + repackSteps (a * n + c) n

/-- **`fullStep_run`**：前提只在入口形 `roundIn a n L`；出口是**下一拍取数的入口形**
（工作区 = 新的左带、未读流 = `blocks [a*n+c, n]`）。 -/
theorem fullStep_run (a n c : ℕ) (L : List ΓH) :
    fullStep a n c (roundIn a n L)
      = cfH 0 (hz :: (List.replicate (a + n + 1) hz ++ L))
          (InitBridge.blocks [a * n + c, n] ++ []) := by
  unfold fullStep
  rw [HornerIter.hornerIterStep_run, repack_run]

/-- 一拍再直接把两个系数读进工作区：显式落地为 `wsOf [a*n+c, n] …`。 -/
theorem fullStep_take_run (a n c : ℕ) (L : List ΓH) :
    InitBridge.readAllTM [a * n + c, n] (fullStep a n c (roundIn a n L))
      = cfH 0 (InitBridge.wsOf [a * n + c, n]
          (hz :: (List.replicate (a + n + 1) hz ++ L))) [] := by
  rw [fullStep_run, InitBridge.readAll_run]

/-- 「一拍 + 取数」的总步数。 -/
def fullTakeSteps (a n c : ℕ) : ℕ :=
  fullStepSteps a n c + ((a * n + c) + 1 + 1) + (n + 1 + 1)

/-! ## 5. `K` 拍：`runK` + 一次再转码 -/

/-- **`fullStepsK_run`**：`K` 拍 `iterStep` 后再转码一次，落在下一拍取数入口形；
前提只在 `roundIn a n L`，左带前缀全由 `hzPrefixK` 参数化给出。 -/
theorem fullStepsK_run (n c K a : ℕ) (L : List ΓH) :
    repackTM.run (repackSteps (HornerIter.accK n c K a) n)
        (HornerIter.runK n c K a (roundIn a n L))
      = cfH 0 (HornerIter.hzPrefixK n c K a ++ L)
          (InitBridge.blocks [HornerIter.accK n c K a, n] ++ []) := by
  rw [HornerIter.runK_run, repack_run]

/-- `K` 拍 + 再转码的名义步数。 -/
def fullStepsKSteps (n c K a : ℕ) : ℕ :=
  HornerIter.iterStepsK n c K a + repackSteps (HornerIter.accK n c K a) n

/-! ## 6. `decide` 小例 -/

example : repackTM.run 3 (cfH 0 [] [hx, hz]) = cfH 0 [] (InitBridge.blocks [0, 0] ++ []) := by
  decide

example : repackTM.run 5 (cfH 0 [] [hw, hx, hz])
    = cfH 0 [] (InitBridge.blocks [1, 0] ++ []) := by
  decide

example : repackTM.run 5 (cfH 0 [] [hw, hx, hz]) = cfH 0 [] [ho, hz, hz] := by
  decide

example : repackTM.run 9 (cfH 0 [] [hw, hw, hx, hw, hz])
    = cfH 0 [] (InitBridge.blocks [2, 1] ++ []) := by
  decide

/-- 出口形静止：多跑 2 步不动（`ho` 开头）。 -/
example : repackTM.run 2 (cfH 0 [] [ho, hz]) = cfH 0 [] [ho, hz] := by decide

end IterRepack
end PvsNP

