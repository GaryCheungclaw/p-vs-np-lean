/-
# L13x · 不变量收官：`ScratchHoldsW` 在新机 `realTM15w` 上真成立

本文件**只新建**，不改任何已有文件（`realTM15w` 原封不动）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 收官什么

- L13r：旧机 `realTM15t` 入口 12 步后右带只有 `[2,3]`（输入的编码），
  `ScratchHoldsW 4 · 0` 是**假**的，`readScratchW` 读回 `none`。
- L13v：新机 `realTM15w` 在三条入口臂（`false`/`true`/空）+ 多符号上都铺了
  `W n` 个 `0`，给了 `*_pad_right` 的前缀事实，但**没**把它写成 `ScratchHoldsW`。
- 本卡：把前缀事实转成 `ScratchHoldsW`（四例），再接回 L13n 的
  `readScratchW_of_invariant` 得 `some 0` 四例；最后给新旧机一条 `≠`。

## 数字

四例入口步数（`n = 4`）：`16 / 11 / 9 / 13`；`16 ≠ 12`（写零多走 `W n` 步）、`0 ≠ 1`。
-/

import PvsNP.SavitchPadAll
import PvsNP.SavitchScratchW
import PvsNP.SavitchScratchInit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchScratchDone

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchPadAll SavitchScratchPad

/-! 入口链起点 `init15` 直接取 `SavitchScratchPad.init15`（与 L13v 的 `*_pad_right` 同项），
    这样桥接引理与 L13v 的前缀事实类型逐字对齐。 -/

/-! ## §1 通用桥：右带前缀 = `scratchW (W n) 0` ⇒ 不变量成立 -/

/-- **桥**：只要右带以 `scratchW (W n) 0` 开头，`ScratchHoldsW n · 0` 就成立。
    这正是 L13r 缺的那一步（旧机入口一格 `0` 都不写）。 -/
theorem holds_of_pad {n s : ℕ} {x : List Bool} {rest : List Alph}
    (h : (realTM15w.run s (init15 x)).right = scratchW (W n) 0 ++ rest) :
    ScratchHoldsW n ((realTM15w.run s (init15 x)).right) 0 := by
  unfold ScratchHoldsW
  rw [h]
  simp [scratchW_len]

/-- 同一桥接上读回：不变量 + `0 < 2^(W n)` ⇒ `readScratchW = some 0`。 -/
theorem read_of_pad {n s : ℕ} {x : List Bool} {rest : List Alph}
    (h : (realTM15w.run s (init15 x)).right = scratchW (W n) 0 ++ rest) :
    readScratchW ((realTM15w.run s (init15 x)).right) (W n) = some 0 :=
  readScratchW_of_invariant n _ 0 (holds_of_pad h) (Nat.two_pow_pos (W n))

/-! ## §2 验收 1：`ScratchHoldsW` 四例真成立 -/

/-- **`false` 臂**：`12 + W n` 步后不变量成立。 -/
theorem holds_false (n : ℕ) :
    ScratchHoldsW n ((realTM15w.run (12 + W n) (init15 [false])).right) 0 :=
  holds_of_pad (false_pad_right n)

/-- **`true` 臂**：`7 + W n` 步后不变量成立。 -/
theorem holds_true (n : ℕ) :
    ScratchHoldsW n ((realTM15w.run (7 + W n) (init15 [true])).right) 0 :=
  holds_of_pad (true_pad_right n)

/-- **空输入臂**：`5 + W n` 步后不变量成立。 -/
theorem holds_empty (n : ℕ) :
    ScratchHoldsW n ((realTM15w.run (5 + W n) (init15 ([] : List Bool))).right) 0 :=
  holds_of_pad (empty_pad_right n)

/-- **多符号**：`[false,true]` 走 `popTst z1` 臂，`9 + W n` 步后不变量成立。 -/
theorem holds_multi (n : ℕ) :
    ScratchHoldsW n ((realTM15w.run (9 + W n) (init15 [false, true])).right) 0 :=
  holds_of_pad (multi_pad_right n)

/-- 用 `ScratchHoldsW_iff` 的另一面收一遍（`false` 臂）：
    右带确实可拆成 `scratchW (W n) 0 ++ 余下`，不是巧合的 `take` 相等。 -/
theorem holds_false_split (n : ℕ) :
    ∃ rest, (realTM15w.run (12 + W n) (init15 [false])).right
      = scratchW (W n) 0 ++ rest :=
  (SavitchScratchInit.ScratchHoldsW_iff n 0 _).1 (holds_false n)

/-! ## §3 验收 2：读回 `some 0` 四例（直接用 `readScratchW_of_invariant`） -/

theorem read_false (n : ℕ) :
    readScratchW ((realTM15w.run (12 + W n) (init15 [false])).right) (W n) = some 0 :=
  read_of_pad (false_pad_right n)

theorem read_true (n : ℕ) :
    readScratchW ((realTM15w.run (7 + W n) (init15 [true])).right) (W n) = some 0 :=
  read_of_pad (true_pad_right n)

theorem read_empty (n : ℕ) :
    readScratchW ((realTM15w.run (5 + W n) (init15 ([] : List Bool))).right) (W n) = some 0 :=
  read_of_pad (empty_pad_right n)

theorem read_multi (n : ℕ) :
    readScratchW ((realTM15w.run (9 + W n) (init15 [false, true])).right) (W n) = some 0 :=
  read_of_pad (multi_pad_right n)

/-! ## §4 验收 3：新旧机对照（旧机 `none` vs 新机 `some 0`） -/

/-- 旧机 `realTM15t` 上不变量仍**不成立**（L13r 反例，直接引用）。 -/
theorem old_not_holds_4 :
    ¬ ScratchHoldsW 4 (SavitchScratchInit.scratchOf
        (SavitchEntrySeam.realTM15t.run 12 (SavitchScratchInit.init15 [false]))) 0 :=
  SavitchScratchInit.entry_scratch_zero_false

/-- 旧机入口 12 步后读回 `none`（不是 `some 0`）。 -/
theorem old_read_none :
    readScratchW (SavitchScratchInit.scratchOf
        (SavitchEntrySeam.realTM15t.run 12 (SavitchScratchInit.init15 [false]))) (W 4) = none :=
  SavitchScratchInit.read_after_entry_none

/-- 新机同输入走满 `12 + W 4 = 16` 步，读回 `some 0`。 -/
theorem new_read_some_zero :
    readScratchW ((realTM15w.run (12 + W 4) (init15 [false])).right) (W 4) = some 0 :=
  read_false 4

/-- **新旧对照的 `≠`**：旧机读回 `none` ≠ 新机读回 `some 0`。 -/
theorem old_none_ne_new_some :
    readScratchW (SavitchScratchInit.scratchOf
        (SavitchEntrySeam.realTM15t.run 12 (SavitchScratchInit.init15 [false]))) (W 4)
      ≠ readScratchW ((realTM15w.run (12 + W 4) (init15 [false])).right) (W 4) := by
  rw [old_read_none, new_read_some_zero]
  exact fun h => (by decide : (none : Option ℕ) ≠ some 0) h

/-! ## §5 数字（`#eval` + 定理） -/

#eval 12 + W 4
#eval 7 + W 4
#eval 5 + W 4
#eval 9 + W 4
#eval readScratchW ((realTM15w.run 16 (init15 [false])).right) 4
#eval readScratchW ((realTM15w.run 11 (init15 [true])).right) 4
#eval readScratchW ((realTM15w.run 9 (init15 ([] : List Bool))).right) 4
#eval readScratchW ((realTM15w.run 13 (init15 [false, true])).right) 4

theorem W_four_done : W 4 = 4 := by decide

theorem steps_multi_13 : 9 + W 4 = 13 := by rw [W_four_done]

/-- **`(16:ℕ) ≠ 12`**：写零确实比不写零多走 `W n` 步。 -/
theorem sixteen_ne_twelve : (16 : ℕ) ≠ 12 := by decide

/-- **`0 ≠ 1`**（卡面点名）。 -/
theorem zero_ne_one : (0 : ℕ) ≠ 1 := by decide

/-- `n = 4` 的 `false` 臂实例：`ScratchHoldsW 4 · 0` 成立（步数 `16`）。 -/
theorem holds_false_4 :
    ScratchHoldsW 4 ((realTM15w.run 16 (init15 [false])).right) 0 := by
  rw [← SavitchPadAll.steps_false_16]
  exact holds_false 4

/-- 同实例读回 `some 0`（宽度写成 `4`）。 -/
theorem read_false_4_explicit :
    readScratchW ((realTM15w.run 16 (init15 [false])).right) 4 = some 0 := by
  rw [← W_four_done, ← SavitchPadAll.steps_false_16]
  exact read_false 4

/-! ## §6 公理表 -/

#print axioms holds_of_pad
#print axioms read_of_pad
#print axioms holds_false
#print axioms holds_true
#print axioms holds_empty
#print axioms holds_multi
#print axioms holds_false_split
#print axioms read_false
#print axioms read_true
#print axioms read_empty
#print axioms read_multi
#print axioms old_not_holds_4
#print axioms old_read_none
#print axioms new_read_some_zero
#print axioms old_none_ne_new_some
#print axioms steps_multi_13
#print axioms sixteen_ne_twelve
#print axioms zero_ne_one
#print axioms holds_false_4
#print axioms read_false_4_explicit

end SavitchScratchDone
end PvsNP
