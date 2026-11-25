import PvsNP.StepErase

/-!
# T3 写格阶段：从格内任意位置回到本格开头（`backToCellStart`）

擦完一格之后（见 `StepErase.lean`）整格都是 `w`。要往格里写新的值，得先回到这格的左端：
往左走过这些 `w`，撞到的第一个 `z` 就是上一格的终止符，再右移一格就站在本格第一个 `w` 上。

`backToCellStart` 用 3 个状态：

* `0` 找 `z`：不是 `z` 就往左走；是 `z` 就写回、右移一格，进 `1`
* `1` 接受（站到本格第一个 `w` 上）
* `2` 拒绝（不用）

判据：零报错、零 sorry、无新 axiom。
-/
namespace PvsNP
namespace StepCellStart

open PvsNP Lookup Lookup.CfgCodec

/-- 往左找第一个 `z`。 -/
def backToCellStart : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = z then (1, g, Dir.right) else (0, g, Dir.left))
    else (q, g, Dir.stay)

/-- 一步左移（脚下不是 `z`）。 -/
theorem back_step (a : ΓL) (L : List ΓL) (g : ΓL) (R : List ΓL) (hg : g ≠ z) :
    backToCellStart.run 1 ⟨0, a :: L, g, R⟩ = ⟨0, L, a, g :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, backToCellStart, TM.move, hg]

/-- 撞到 `z`：写回 `z`，右移一格，进 `1`（站到本格第一个 `w` 上）。 -/
theorem back_step_s (L : List ΓL) (b : ΓL) (R : List ΓL) :
    backToCellStart.run 1 ⟨0, L, z, b :: R⟩ = ⟨1, z :: L, b, R⟩ := by
  simp [TM.run, TM.step, TM.halted, backToCellStart, TM.move]

/-- **回到本格开头**：从格内某处往左走到第一个 `z`，再右移一格站到本格第一个 `w` 上。
`A''` 是 `b` 右边、读写头左边的那一段（都不含 `z`）。跑 `|A''| + 3` 步。 -/
theorem backToCellStart_run : ∀ (A'' : List ΓL) (b : ΓL) (L R : List ΓL) (g : ΓL),
    (∀ c ∈ A'', c ≠ z) → g ≠ z → b ≠ z →
    backToCellStart.run (A''.length + 3) ⟨0, A'' ++ b :: z :: L, g, R⟩
      = ⟨1, z :: L, b, A''.reverse ++ g :: R⟩
  | [], b, L, R, g, _, hg, hb => by
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show backToCellStart.run 3 ⟨0, b :: z :: L, g, R⟩
        = backToCellStart.run 1 (backToCellStart.run 1 (backToCellStart.run 1 ⟨0, b :: z :: L, g, R⟩))
        from rfl,
      back_step b (z :: L) g R hg,
      back_step z L b (g :: R) hb,
      back_step_s L b (g :: R)]
  | c :: A'', b, L, R, g, hA, hg, hb => by
    have hc : c ≠ z := hA c (by simp)
    have hA' : ∀ d ∈ A'', d ≠ z := fun d hd => hA d (by simp [hd])
    have h1 : backToCellStart.run 1 ⟨0, c :: (A'' ++ b :: z :: L), g, R⟩
        = ⟨0, A'' ++ b :: z :: L, c, g :: R⟩ := back_step c (A'' ++ b :: z :: L) g R hg
    rw [show (c :: A'').length + 3 = 1 + (A''.length + 3) by
      simp [List.length_cons]; omega, TM.run_add]
    simp only [List.cons_append]
    rw [h1,
      backToCellStart_run A'' b L (g :: R) c hA' hc hb]
    simp [List.reverse_cons]

#print axioms PvsNP.StepCellStart.backToCellStart_run

end StepCellStart
end PvsNP
