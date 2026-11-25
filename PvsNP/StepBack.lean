import PvsNP.StepErase

/-!
# T3 阶段间的「回锚点」（`backToSep`）

各阶段要能串联，就得同进同出同一个锚点。配置段是

```
<状态格 encCellW W q> s <格子...>
```

所以「回到格子区开头」= **往左走到第一个 `s`，再右移一格**（那一格就是格子区的第一个符号，
一格一定以 `o` 开头）。`s` 在配置段里只出现一次，所以这个动作是确定的。

`backToSep` 用 3 个状态：

* `0` 找 `s`：不是 `s` 就往左走；是 `s` 就停下，进 `1`
* `1` 接受（脚下是 `s`）
* `2` 拒绝（不用）

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace StepBack

open PvsNP Lookup Lookup.CfgCodec

/-- 往左找第一个 `s`。 -/
def backToSep : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = s then (1, g, Dir.right) else (0, g, Dir.left))
    else (q, g, Dir.stay)

/-- 一步左移（脚下不是 `s`）。 -/
theorem back_step (a : ΓL) (L : List ΓL) (g : ΓL) (R : List ΓL) (hg : g ≠ s) :
    backToSep.run 1 ⟨0, a :: L, g, R⟩ = ⟨0, L, a, g :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, backToSep, TM.move, hg]

/-- 撞到 `s`：写回 `s`，右移一格，进 `1`（站到格子区第一个符号上）。 -/
theorem back_step_s (L : List ΓL) (b : ΓL) (R : List ΓL) :
    backToSep.run 1 ⟨0, L, s, b :: R⟩ = ⟨1, s :: L, b, R⟩ := by
  simp [TM.run, TM.step, TM.halted, backToSep, TM.move]

/-- **回锚点**：从格子区某个位置往左走到 `s`，再右移一格站到格子区第一个符号 `b` 上。
`A''` 是 `b` 右边、读写头左边的那一段（都不含 `s`）。跑 `|A''| + 3` 步。 -/
theorem backToSep_run : ∀ (A'' : List ΓL) (b : ΓL) (L R : List ΓL) (g : ΓL),
    (∀ c ∈ A'', c ≠ s) → g ≠ s → b ≠ s →
    backToSep.run (A''.length + 3) ⟨0, A'' ++ b :: s :: L, g, R⟩
      = ⟨1, s :: L, b, A''.reverse ++ g :: R⟩
  | [], b, L, R, g, _, hg, hb => by
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show backToSep.run 3 ⟨0, b :: s :: L, g, R⟩
        = backToSep.run 1 (backToSep.run 1 (backToSep.run 1 ⟨0, b :: s :: L, g, R⟩))
        from rfl,
      back_step b (s :: L) g R hg,
      back_step s L b (g :: R) hb,
      back_step_s L b (g :: R)]
  | c :: A'', b, L, R, g, hA, hg, hb => by
    have hc : c ≠ s := hA c (by simp)
    have hA' : ∀ d ∈ A'', d ≠ s := fun d hd => hA d (by simp [hd])
    have h1 : backToSep.run 1 ⟨0, c :: (A'' ++ b :: s :: L), g, R⟩
        = ⟨0, A'' ++ b :: s :: L, c, g :: R⟩ := back_step c (A'' ++ b :: s :: L) g R hg
    rw [show (c :: A'').length + 3 = 1 + (A''.length + 3) by
      simp [List.length_cons]; omega, TM.run_add]
    simp only [List.cons_append]
    rw [h1,
      backToSep_run A'' b L (g :: R) c hA' hc hb]
    simp [List.reverse_cons]

#print axioms PvsNP.StepBack.backToSep_run

end StepBack
end PvsNP
