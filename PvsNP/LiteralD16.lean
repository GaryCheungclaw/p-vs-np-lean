import PvsNP.Unflat

/-!
# D16：把「尾部多一格空白」收成**字面**相等（双空白入口形 `roundInT`）+ 不可能性 + 步数闭式 + 终点 accept

D15 的 `cycle_run` 只是 `TailEq` 意义下的闭环：出口右带比 `roundIn` 正规形多一格 `hz`。
本文件三件事：

1. **字面相等**：定义「双空白入口形」
   `roundInT a n L = cfH 0 L (hw^a ++ hx :: hw^n ++ [hz, hz])`，
   并证明 `cycle_run_literal`：从 `roundIn` 形出发跑一拍闭环，出口**字面**（`=`，不是 `TailEq`）
   等于 `roundInT (a*n+c) n (hz :: hz^{a+n+1} ++ L)`。同时证**不可能性**：
   从双空白形出发，任何机器任何步数都到不了一格空白的 `roundIn` 形
   （`cellCount` 沿任意 TM 单调不减，而双空白形比一格形恰多一格）。
2. **步数闭式**：`iterStepSteps_eq` / `fullTakeSteps_eq` / `cycleSteps_eq` /
   `cycleKSteps_eq`（分段和；`mulSteps` 作为唯一的二次原子保留）。
3. **终点 accept**：单步换相机 `haltTM`（`0 ↦ 1`，`accept = reject = 1`），
   `K` 拍跑完后一步即停机（`cycleK_accepts`）。

零 sorry、零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/

namespace PvsNP
namespace LiteralD16

open PvsNP.HeadTM3
open PvsNP.CoeffStream (hread)
open PvsNP.HornerPoly (roundIn)

set_option maxHeartbeats 1000000

/-! ## 1. 双空白入口形与字面闭环 -/

/-- 双空白入口形：`roundIn` 再在右带末尾多一格空白（`unflatTM` 的**字面**出口形）。 -/
def roundInT (a n : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate n hw ++ [hz, hz])))

/-- **`cycle_run_literal`**：从 `roundIn a n L` 跑一拍闭环，出口**字面**等于双空白入口形。
（D15 的 `cycle_run` 只到 `TailEq`；这里用的是 `unflat_run` 的逐字结论。） -/
theorem cycle_run_literal (a n c : ℕ) (L : List ΓH) :
    Unflat.cycleTM a n c (roundIn a n L)
      = roundInT (a * n + c) n (hz :: (List.replicate (a + n + 1) hz ++ L)) := by
  rw [Unflat.cycleTM, IterRepack.fullStep_take_run]
  rw [show InitBridge.wsOf [a * n + c, n] (hz :: (List.replicate (a + n + 1) hz ++ L))
      = (hread :: List.replicate n hw)
        ++ ((hread :: List.replicate (a * n + c) hw)
            ++ (hz :: (List.replicate (a + n + 1) hz ++ L))) from by
    simp [InitBridge.wsOf]]
  rw [show Unflat.unflatSteps (a * n + c) n = a * n + c + n + 5 from rfl]
  rw [Unflat.unflat_run (a * n + c) n _ _ rfl]
  rw [roundInT]
  simp only [List.append_assoc, List.cons_append]

/-! ## 2. 不可能性：一格空白形永远不是双空白形的后继 -/

/-- 配置的「格数」：左带 + 读头格 + 右带（右带外的空白不计）。 -/
def cellCount (c : Cfg ℕ ΓH) : ℕ := c.left.length + 1 + c.right.length

/-- `cfH` 形的格数：`|L| + max 1 |R|`（右带空时读头压在一格空白上）。 -/
theorem cellCount_cfH (q : ℕ) (L R : List ΓH) :
    cellCount (cfH q L R) = L.length + max 1 R.length := by
  cases R with
  | nil => simp [cellCount, cfH]
  | cons a r =>
    have h1 : (a :: r).length = r.length + 1 := rfl
    have h : max 1 (r.length + 1) = r.length + 1 := by omega
    rw [h1, h]
    simp [cellCount, cfH]
    omega

/-- **格数沿任意机器单调不减**（左行撞左端 / 右行撞右端都只会写一格新空白）。 -/
theorem cellCount_step_mono (M : TM ℕ ΓH) (c : Cfg ℕ ΓH) :
    cellCount c ≤ cellCount (M.step c) := by
  obtain ⟨s, l, a, r⟩ := c
  by_cases hh : M.halted (⟨s, l, a, r⟩ : Cfg ℕ ΓH)
  · rw [TM.step_of_halted M hh]
  · rw [TM.step, if_neg hh]
    generalize hδ : M.δ s a = t
    obtain ⟨s0, a0, d⟩ := t
    cases d with
    | stay => exact Nat.le_refl _
    | left =>
      cases l with
      | nil =>
        show cellCount (⟨s, [], a, r⟩ : Cfg ℕ ΓH)
          ≤ cellCount (⟨s0, [], M.blank, a0 :: r⟩ : Cfg ℕ ΓH)
        simp [cellCount]
      | cons b l' =>
        show cellCount (⟨s, b :: l', a, r⟩ : Cfg ℕ ΓH)
          ≤ cellCount (⟨s0, l', b, a0 :: r⟩ : Cfg ℕ ΓH)
        simp [cellCount]
        omega
    | right =>
      cases r with
      | nil =>
        show cellCount (⟨s, l, a, []⟩ : Cfg ℕ ΓH)
          ≤ cellCount (⟨s0, a0 :: l, M.blank, []⟩ : Cfg ℕ ΓH)
        simp [cellCount]
      | cons b r' =>
        show cellCount (⟨s, l, a, b :: r'⟩ : Cfg ℕ ΓH)
          ≤ cellCount (⟨s0, a0 :: l, b, r'⟩ : Cfg ℕ ΓH)
        simp [cellCount]
        omega

/-- **格数沿任意机器任意步单调不减**。 -/
theorem cellCount_run_mono (M : TM ℕ ΓH) (k : ℕ) (c : Cfg ℕ ΓH) :
    cellCount c ≤ cellCount (M.run k c) := by
  induction k generalizing c with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.le_trans (cellCount_step_mono M c) (ih (M.step c))

theorem cellCount_roundIn (a n : ℕ) (L : List ΓH) :
    cellCount (roundIn a n L) = L.length + (a + n + 2) := by
  rw [roundIn, cellCount_cfH]
  have hlen : (List.replicate a hw ++ (hx :: (List.replicate n hw ++ [hz]))).length
      = a + n + 2 := by
    simp
    omega
  have hmax : max 1 (a + n + 2) = a + n + 2 := by omega
  rw [hlen, hmax]

theorem cellCount_roundInT (a n : ℕ) (L : List ΓH) :
    cellCount (roundInT a n L) = L.length + (a + n + 3) := by
  rw [roundInT, cellCount_cfH]
  have hlen : (List.replicate a hw ++ (hx :: (List.replicate n hw ++ [hz, hz]))).length
      = a + n + 3 := by
    simp
    omega
  have hmax : max 1 (a + n + 3) = a + n + 3 := by omega
  rw [hlen, hmax]

/-- **`no_literal_descent`**：从双空白形 `roundInT` 出发，**任意**机器、**任意**步数，
都不可能字面落到一格空白的 `roundIn` 形——因为格数只增不减，而双空白形恰多一格。 -/
theorem no_literal_descent (M : TM ℕ ΓH) (a n : ℕ) (L : List ΓH) (k : ℕ) :
    M.run k (roundInT a n L) ≠ roundIn a n L := by
  intro h
  have hmono := cellCount_run_mono M k (roundInT a n L)
  rw [h] at hmono
  rw [cellCount_roundIn, cellCount_roundInT] at hmono
  omega

/-- 特例：`unflatTM` 自己（以及闭环里的任何机器）都吞不掉那格空白。 -/
theorem unflat_no_literal (a n : ℕ) (L : List ΓH) (k : ℕ) :
    Unflat.unflatTM.run k (roundInT a n L) ≠ roundIn a n L :=
  no_literal_descent Unflat.unflatTM a n L k

/-! ## 3. 步数闭式（分段和） -/

/-- 一拍 `iterStep` 的四段和：`mulSteps` + `6*(a*n+c) + 2n + 11`。 -/
theorem iterStepSteps_eq (a n c : ℕ) :
    HornerIter.iterStepSteps a n c
      = MulU.mulSteps a n + 6 * (a * n + c) + 2 * n + 11 := by
  simp [HornerIter.iterStepSteps, RoundMove.roundMoveSteps, AddU.addSteps]
  ring

/-- 「一拍 + 再转码 + 两次取数」：`mulSteps` + `9*(a*n+c) + 5n + 18`。 -/
theorem fullTakeSteps_eq (a n c : ℕ) :
    IterRepack.fullTakeSteps a n c
      = MulU.mulSteps a n + 9 * (a * n + c) + 5 * n + 18 := by
  simp [IterRepack.fullTakeSteps, IterRepack.fullStepSteps, IterRepack.repackSteps,
    iterStepSteps_eq]
  ring

/-- **一拍闭环步数闭式**：`cycleSteps a n c = mulSteps a n + 10*(a*n+c) + 6n + 23`。 -/
theorem cycleSteps_eq (a n c : ℕ) :
    Unflat.cycleSteps a n c = MulU.mulSteps a n + 10 * (a * n + c) + 6 * n + 23 := by
  simp [Unflat.cycleSteps, Unflat.unflatSteps, fullTakeSteps_eq]
  ring

/-- `K` 拍的分段和：`iterStepsK` 加上末尾的 `3*accK + 3n + 8`（再转码 + 逆转码）。 -/
theorem cycleKSteps_eq (n c K a : ℕ) :
    Unflat.cycleKSteps n c K a
      = HornerIter.iterStepsK n c K a + 3 * (HornerIter.accK n c K a) + 3 * n + 8 := by
  simp [Unflat.cycleKSteps, Unflat.unflatSteps, IterRepack.fullStepsKSteps,
    IterRepack.repackSteps]
  ring

/-- `K` 拍步数的逐层展开（`iterStepsK` 本身就是分段和：每层 `iterStepSteps`）。 -/
theorem iterStepsK_succ (n c k a : ℕ) :
    HornerIter.iterStepsK n c (k + 1) a
      = MulU.mulSteps a n + 6 * (a * n + c) + 2 * n + 11
        + HornerIter.iterStepsK n c k (a * n + c) := by
  simp [HornerIter.iterStepsK, iterStepSteps_eq]

/-! ## 4. 终点 accept：一步换相机 -/

/-- `roundIn` 形状态为 `0`。 -/
theorem roundIn_state (a n : ℕ) (L : List ΓH) : (roundIn a n L).state = 0 := by
  cases a <;> rfl

/-- `roundInT` 形状态为 `0`。 -/
theorem roundInT_state (a n : ℕ) (L : List ΓH) : (roundInT a n L).state = 0 := by
  cases a <;> rfl

/-- 终点判停机：任意状态 `0` 一格换相到 `1`（= `accept` = `reject`），带子原样不动。 -/
def haltTM : TM ℕ ΓH where
  start := 0
  accept := 1
  reject := 1
  blank := hz
  inp := fun b => if b then ho else hz
  δ := fun _ g => (1, g, Dir.stay)

theorem haltTM_not_halted (c : Cfg ℕ ΓH) (h : c.state = 0) : ¬ haltTM.halted c := by
  intro hh
  rw [TM.halted] at hh
  rcases hh with hh | hh <;> (simp [haltTM] at hh; omega)

/-- 一步换相：状态 `0` 的配置一步后状态 `1`，带子逐字不变。 -/
theorem haltTM_run_one (c : Cfg ℕ ΓH) (h : c.state = 0) :
    haltTM.run 1 c = ⟨1, c.left, c.head, c.right⟩ := by
  obtain ⟨s, l, a, r⟩ := c
  have hs : s = 0 := h
  subst hs
  show haltTM.step ⟨0, l, a, r⟩ = ⟨1, l, a, r⟩
  rw [TM.step, if_neg (haltTM_not_halted ⟨0, l, a, r⟩ rfl)]
  simp [TM.move, haltTM]

/-- **一步即停机**：状态 `0` 的任意配置，`haltTM` 跑 1 步就停机（`accept`）。 -/
theorem haltTM_accepts (c : Cfg ℕ ΓH) (h : c.state = 0) :
    haltTM.halted (haltTM.run 1 c) := by
  rw [haltTM_run_one c h]
  exact Or.inl rfl

/-- 一拍闭环出口（双空白形，状态 `0`）一步换相即停机。 -/
theorem cycle_accepts (a n c : ℕ) (L : List ΓH) :
    haltTM.halted (haltTM.run 1 (Unflat.cycleTM a n c (roundIn a n L))) := by
  refine haltTM_accepts _ ?_
  rw [cycle_run_literal]
  exact roundInT_state (a * n + c) n _

/-- `K` 拍闭环出口的状态（沿 `cycleK_run` 的 `TailEq` 取状态位）。 -/
theorem cycleK_state (n c K a : ℕ) (L : List ΓH) (L' : List ΓH) (hL : L = hz :: L') :
    (Unflat.cycleKTM n c K a (roundIn a n L)).state = 0 := by
  have h := (Unflat.cycleK_run n c K a L L' hL).1
  exact h.symm.trans (roundIn_state (HornerIter.accK n c K a) n (HornerIter.hzPrefixK n c K a ++ L))

/-- **`cycleK_accepts`**：`K` 拍闭环跑完（状态 `0`），`haltTM` 一步换相判 accept。 -/
theorem cycleK_accepts (n c K a : ℕ) (L : List ΓH) (L' : List ΓH) (hL : L = hz :: L') :
    haltTM.halted (haltTM.run 1 (Unflat.cycleKTM n c K a (roundIn a n L))) :=
  haltTM_accepts _ (cycleK_state n c K a L L' hL)

/-- 换相后带子逐字保留（accept 只是状态位，不改数据）。 -/
theorem cycleK_accept_tape (n c K a : ℕ) (L : List ΓH) (L' : List ΓH) (hL : L = hz :: L') :
    (haltTM.run 1 (Unflat.cycleKTM n c K a (roundIn a n L))).left
        = (Unflat.cycleKTM n c K a (roundIn a n L)).left
      ∧ (haltTM.run 1 (Unflat.cycleKTM n c K a (roundIn a n L))).right
        = (Unflat.cycleKTM n c K a (roundIn a n L)).right := by
  rw [haltTM_run_one _ (cycleK_state n c K a L L' hL)]
  exact ⟨rfl, rfl⟩

end LiteralD16
end PvsNP
