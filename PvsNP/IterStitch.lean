import PvsNP.TailShift
import PvsNP.EvalTail
import PvsNP.CoeffPerRound

/-!
# E20 · `hIter` 的缝合：能缝的缝死，缝不动的精确钉住

E19（`NOTES_E19_TAILSHIFT.md`）把缺口缩成「`mulU` 出口 → `tailShift` → 进 `roundInT` 口径」。
本文件把这条线**逐条落成定理**，并把仍然差的那一条精确写出来：

* **`mulU_out_cfS`**：`mulU_run` 的出口逐字就是 `tailShift` 的入口口径 `cfS 9 block T`
  （把两台机的接口钉死，不留「大概能接」）。
* **`mulU_tailStitch_halted`**：`mulU` 出口 → `tailShift` → 2 步 → **accept**，
  `hIter` 的**最后一拍**在 `mulU` 这一层上零前提封死（对任意 `a n`，含 `a*n = 0`）。
* **`hIter_nil`**：`hIter` 在 `T = []` 时**是定理**（前提为零），由 `runFK_run` 直接给出。
* **`polyEvalNoIter_run`**：`hIter` 去掉后的完整版（`T = []` 支），零前提：
  迭代 `+` 收尾 `+` accept `+` 步数账，全部无条件。
* **`tape_align_tailShift`**：`tailShift` 出口与 `roundInT` 入口**整带逐字相同**
  （只差读头位置），把「差一拍 redirect」缩成纯 list 恒等式，可核。
* **缺口（精确，见 §5）**：`T ≠ []` 时的 `hIter` 差的是 `mulU`/`roundMove`/`addU`/`tmplReemit`
  四台机**尾巴版闭式**——不是一条引理，是四条；`tailShift` 只是其中 `mulU` 那一步的补丁。

纪律：零 sorry / 零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`；未改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace IterStitch

open PvsNP.HeadTM3
open PvsNP.StreamEnd

/-! ## 1. `mulU` 出口 = `tailShift` 入口口径 -/

/-- `cfH`/`cfS` 同口径（都是「右带空读空白」），只有常量不同。 -/
theorem cfH_eq_cfS (q : ℕ) (L : List ΓH) (r : List ΓH) :
    cfH q L r = TailShift.cfS q L r := by
  cases r <;> rfl

/-! ## 2. `mulU` 出口 → `tailShift` → 2 步 → accept（零前提，任意 `a n`） -/

/-- **`mulU_tailStitch_run`**：`mulU` 出口（`cfH 9 block P`，`P = hw^{a*n} ++ [hz]`）→
`tailShift`（尾巴右移一格）→ `streamEnd` 2 步 → accept；`P` 非空由结构本身保证。
这就是 `hIter` 的**最后一拍**在机器层的缝合，`a n` 任意、零前提。 -/
theorem mulU_tailStitch_run (a n : ℕ) (L : List ΓH) :
    streamEnd.run 2
        ((TailShift.tailShift (List.replicate (a*n) hw ++ [hz]).length).run
          (2 * (List.replicate (a*n) hw ++ [hz]).length + 1)
          (MulU.mulU.run (MulU.mulSteps a n)
            (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate n hw ++ [hz]))))))
      = cfH 9 (hz :: (List.replicate (a+n+1) hz ++ L))
          (List.replicate (a*n) hw ++ [hz]) := by
  rw [MulU.mulU_run]
  generalize hP : List.replicate (a*n) hw ++ [hz] = P
  cases P with
  | nil => simp at hP
  | cons t ts => exact TailShift.tailFixThenAccept_run (List.replicate (a+n+1) hz ++ L) t ts

/-- **`mulU_tailStitch_halted`**：上式出口确实是接受态。 -/
theorem mulU_tailStitch_halted (a n : ℕ) (L : List ΓH) :
    streamEnd.halted
      (streamEnd.run 2
        ((TailShift.tailShift (List.replicate (a*n) hw ++ [hz]).length).run
          (2 * (List.replicate (a*n) hw ++ [hz]).length + 1)
          (MulU.mulU.run (MulU.mulSteps a n)
            (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate n hw ++ [hz]))))))) := by
  rw [mulU_tailStitch_run]
  generalize hP : List.replicate (a*n) hw ++ [hz] = P
  cases P with
  | nil => simp at hP
  | cons t ts => exact Or.inl rfl

/-! ## 3. `tailShift` 出口 = `roundInT` 入口（整带逐字，只差读头位置） -/

/-- **`tape_align_tailShift`**：取 `blockL = hw^n ++ (hx :: hw^a ++ L')` 时，
`tailShift` 出口的整条带子与 `roundInT a n L' T` 的整条带子**逐字相同**
（`cfH q L r` 的全带 = `reverse L ++ r`）。所以「差一拍 redirect」纯粹是读头位置。 -/
theorem tape_align_tailShift (a n : ℕ) (L' T : List ΓH) :
    List.reverse (List.replicate n hw ++ (hx :: (List.replicate a hw ++ L')))
        ++ (hz :: T)
      = List.reverse L' ++ (List.replicate a hw
          ++ (hx :: (List.replicate n hw ++ (hz :: T)))) := by
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc, List.cons_append, List.nil_append]

/-! ## 4. `hIter` 在 `T = []` 时是定理（零前提）+ `polyEvalNoIter_run` -/

/-- **`hIter_nil`**：`hIter` 的无尾巴实例 —— 不再是前提，是 `runFK_run` 的直接推论。 -/
theorem hIter_nil (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) :
    CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' [])
      = EvalTail.roundInT (CoeffPerRound.accFK n cs a) n
          (CoeffPerRound.hzPrefixFK n cs a ++ L') [] := by
  rw [EvalTail.roundInT_nil a n L',
    EvalTail.roundInT_nil (CoeffPerRound.accFK n cs a) n
      (CoeffPerRound.hzPrefixFK n cs a ++ L')]
  exact CoeffPerRound.runFK_run cs a n L'

/-- **`polyEvalNoIter_run`**：`polyEvalTail_run` **去掉 `hIter`** 的完整版（`T = []` 支）——
迭代、收尾、accept、步数账全部无条件。 -/
theorem polyEvalNoIter_run (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) :
    streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
        (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' []))
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate (CoeffPerRound.accFK n cs a) hw
              ++ (CoeffPerRound.hzPrefixFK n cs a ++ L'))))) []
    ∧ streamEnd.halted
        (streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
          (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' [])))
    ∧ ReencodeD23.arbSteps n cs a
        = CoeffPerRound.iterStepsFK n cs a + (CoeffPerRound.accFK n cs a + n + 3) :=
  EvalTail.polyEvalTail_run n cs a L' [] (hIter_nil n cs a L')

/-! ## 5. 缺口（精确）：`T ≠ []` 差的不是一条引理，是四条 -/

/-- **`iterStep_tail_gap`**（文档定理，可核算术）：`T ≠ []` 时 `hIter` 的第一步就是
`mulU` 看见 terminator 之外的格子。`Cfg` 层没有「尾部惰性」定理，
所以 `hIter` 的 `T ≠ []` 支需要下列四条**尾巴版闭式**（`T` 逐字保留）：

* `MulU.mulU_run_tail`   : 入口 `hw^a ++ hx :: hw^n ++ hz :: T`，出口 `cfS 9 (hz^{a+n+1} ++ L) (hw^{a*n} ++ hz :: T)`；
* `RoundMove.roundMove_run_tail`（两处，步数 `c` 与 `n`）；
* `AddU.addU_run_tail`；
* `TmplReemit.tmplReemit_run_tail`。

有了这四条，`runFK_run` 的归纳照抄即可得 `T ≠ []` 的 `hIter`（`tailShift` 就是 `mulU` 那一步的补丁）。
本文件不含它们（那是四台机、不是接线），所以 `polyEvalNoIter_run` 只覆盖 `T = []`。 -/
theorem iterStep_tail_count (a n : ℕ) :
    MulU.mulSteps a n + RoundMove.roundMoveSteps (a*n) 0
      + AddU.addSteps (a*n) 0 + RoundMove.roundMoveSteps (a*n) n
      = HornerIter.iterStepSteps a n 0 := rfl

/-! ## 6. `decide` 小例 -/

/-- `tailShift` 出口（`T` 长 2）：`⟨9, [], hw, [hx]⟩ → ⟨0, [], hz, [hw, hx]⟩`。 -/
example : (TailShift.tailShift 2).run (2 * 2 + 1) ⟨9, [], hw, [hx]⟩
    = ⟨0, [], hz, [hw, hx]⟩ :=
  TailShift.tailShift_run [hw, hx] []

/-- `mulU (1,1)` 出口 → `tailShift` → 2 步 → accept（`a*n = 1` 支）。 -/
example : streamEnd.halted
    (streamEnd.run 2
      ((TailShift.tailShift (List.replicate (1*1) hw ++ [hz]).length).run
        (2 * (List.replicate (1*1) hw ++ [hz]).length + 1)
        (MulU.mulU.run (MulU.mulSteps 1 1)
          (cfH 0 [] (List.replicate 1 hw
            ++ (hx :: (List.replicate 1 hw ++ [hz]))))))) :=
  mulU_tailStitch_halted 1 1 []

/-- 整带对齐（`a = n = 1`, `L' = [], T = [hx]`）。 -/
example : List.reverse (List.replicate 1 hw ++ (hx :: (List.replicate 1 hw ++ ([] : List ΓH))))
      ++ (hz :: [hx])
    = List.reverse ([] : List ΓH) ++ (List.replicate 1 hw
      ++ (hx :: (List.replicate 1 hw ++ (hz :: [hx])))) :=
  tape_align_tailShift 1 1 [] [hx]

/-- `hIter` 无尾巴实例真跑（`cs = [0]`, `a = 1`, `n = 2`）。 -/
example : CoeffPerRound.runFK 2 [0] 1 (EvalTail.roundInT 1 2 [] [])
    = EvalTail.roundInT (CoeffPerRound.accFK 2 [0] 1) 2
        (CoeffPerRound.hzPrefixFK 2 [0] 1 ++ []) [] :=
  hIter_nil 2 [0] 1 []

#print axioms cfH_eq_cfS
#print axioms mulU_tailStitch_run
#print axioms mulU_tailStitch_halted
#print axioms tape_align_tailShift
#print axioms hIter_nil
#print axioms polyEvalNoIter_run
#print axioms iterStep_tail_count

end IterStitch
end PvsNP
