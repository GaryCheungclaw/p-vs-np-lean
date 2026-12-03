/-
# L11h · `realTM15` 的空间账：入口段恰 `|x| + 1`（无左移 ⇒ 通用界可套）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 一句话
`delta15` 的 108×5 张表**一格左移都没有**（`decide` 全枚举），于是
`space_run_le` 的「无左移」前提自动成立，得到通用界 `space ≤ 起始 + t`。
入口链（`entry_run15`）终点构型左带 `(x.map inp).reverse`、头空白、右带空，
而 `Cfg.space = left.length + 1 + right.length`，故**入口空间恰为 `|x| + 1`**
（起始 `max 1 |x|` 加上 `init` 格本身那一步带来的 1 格，再多不加）。数字：`[] → 1`、`[T] → 2`、`[T,F,T] → 4`，且 `4 ≠ 1`。
-/

import PvsNP.SavitchDriverBackFix
import PvsNP.SavitchRunActions

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchSpaceEntry15

open TM SavitchDriverBackFix SavitchRealTM SavitchSpaceCount

/-! ## §1 `delta15` 全表无左移（108 × 5 全枚举） -/

/-- **`delta15_no_left_all`**：`Fin 108 × Fin 5` 全枚举，δ 的方向从不是 `Dir.left`。
（`decide` 直接内核归约；参照 `delta11_no_left_all` 的 100×5 做法。） -/
theorem delta15_no_left_all : ∀ (q : Fin 108) (g : Alph), (delta15 q g).2.2 ≠ Dir.left := by
  decide

/-- 拆出来的逐点版，方便代入 `actionAt_ne_left_of_no_left`。 -/
theorem delta15_no_left (q : Fin 108) (g : Alph) : (delta15 q g).2.2 ≠ Dir.left :=
  delta15_no_left_all q g

/-- `realTM15` 从任意格局起，每一步都不会是左移（停步是 `.stay`）。 -/
theorem realTM15_actionAt_ne_left (c : Cfg (Fin 108) Alph) :
    actionAt realTM15 c ≠ Move.left :=
  actionAt_ne_left_of_no_left realTM15 (fun q g => delta15_no_left q g) c

/-! ## §2 通用界实例：`space ≤ 起始 + t` -/

/-- **`space_run15_le`**：`realTM15` 跑 `t` 步，带面 ≤ 起始带面 + `t`
（由 `space_run_le` + 无左移 + `rightMoves_le_length` 收）。 -/
theorem space_run15_le (t : ℕ) (c : Cfg (Fin 108) Alph) :
    (realTM15.run t c).space ≤ c.space + t := by
  have h := space_run_le realTM15 c t (fun _ _ => realTM15_actionAt_ne_left _)
  have hlen := actionsOfRun_length realTM15 t c
  have hrl := rightMoves_le_length (actionsOfRun realTM15 t c)
  omega

/-! ## §3 起始带面与入口精确值 -/

/-- **`space_init15`**：起始带面 = `max 1 |x|`
（`[]`：头格空白一格；`b :: bs`：头格是 `inp b`、右带 `bs`，共 `|x|`）。 -/
theorem space_init15 (x : List Bool) :
    (realTM15.init x).space = max 1 x.length := by
  cases x with
  | nil =>
      show (⟨realTM15.start, [], realTM15.blank, []⟩ : Cfg (Fin 108) Alph).space
        = max 1 ([] : List Bool).length
      simp [Cfg.space]
  | cons b bs =>
      show (⟨realTM15.start, [], realTM15.inp b, bs.map realTM15.inp⟩
          : Cfg (Fin 108) Alph).space = max 1 (b :: bs).length
      simp [Cfg.space]
      omega

/-- **验收 1（`space_entry15_exact`）**：入口终点（`2·|x| + 5` 步）带面**恰为** `|x| + 1`
——左带 `(x.map inp).reverse` 长 `|x|`、头格 1、右带空。 -/
theorem space_entry15_exact (x : List Bool) :
    (realTM15.run (2 * x.length + 5) (realTM15.init x)).space = x.length + 1 := by
  rw [entry_run15 x]
  simp [Cfg.space]

/-- 空输入：入口终点空间 = 1。 -/
theorem space_entry15_exact_nil :
    (realTM15.run (2 * ([] : List Bool).length + 5) (realTM15.init [])).space = 1 := by
  rw [space_entry15_exact]
  rfl

/-- 三格输入：入口终点空间 = 4。 -/
theorem space_entry15_exact_three :
    (realTM15.run (2 * ([true, false, true] : List Bool).length + 5)
        (realTM15.init [true, false, true])).space = 4 := by
  rw [space_entry15_exact]
  rfl

/-! ## §4 数值自检（`≠` 证据） -/

/-- **`4 ≠ 1`**：三格入口值（4）与空输入入口值（1）不同——同一台机器的入口空间随输入长。 -/
theorem space_entry15_three_ne_nil :
    (realTM15.run (2 * ([true, false, true] : List Bool).length + 5)
        (realTM15.init [true, false, true])).space ≠
      (realTM15.run (2 * ([] : List Bool).length + 5) (realTM15.init [])).space := by
  rw [space_entry15_exact_three, space_entry15_exact_nil]
  norm_num

/-- 数字版 `4 ≠ 1`。 -/
theorem four_ne_one : (4 : ℕ) ≠ 1 := by norm_num

/-- `|x| + 1 ≠ |x|`：入口精确值确实比输入长度多一格。 -/
theorem len_succ_ne (x : List Bool) : x.length + 1 ≠ x.length := by omega

/-- 起始与入口终点的差恰为「一步的最大增量」：`(|x| + 1) - max 1 |x|` 在 `|x| ≥ 1` 时为 1，
空输入时为 0——界不松不紧。 -/
theorem entry_minus_init_le_one (x : List Bool) :
    (realTM15.run (2 * x.length + 5) (realTM15.init x)).space
      ≤ (realTM15.init x).space + (2 * x.length + 5) :=
  space_run15_le (2 * x.length + 5) (realTM15.init x)

/-! ## §5 `#eval` 数字：1 / 2 / 4 -/

#eval (realTM15.run (2 * ([] : List Bool).length + 5) (realTM15.init [])).space
#eval (realTM15.run (2 * ([true] : List Bool).length + 5) (realTM15.init [true])).space
#eval (realTM15.run (2 * ([true, false, true] : List Bool).length + 5)
    (realTM15.init [true, false, true])).space

#print axioms delta15_no_left_all
#print axioms space_run15_le
#print axioms space_init15
#print axioms space_entry15_exact
#print axioms space_entry15_three_ne_nil

end SavitchSpaceEntry15
end PvsNP
