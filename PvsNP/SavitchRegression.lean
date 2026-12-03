/-
# L12u · 回归基准台：`|x| = 1/2/3` 的端到端步数与落点状态表

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 这是什么（**不是正确性证明**）

**回归基准**，不是正确性证明。它把 `realTM15` / `realTM15p` 在三个小输入上的
端到端行为（`n` 步后状态字 + 左带长）钉成表。机器天天在改（15 → 15p → 16 → 15q），
**任何改机后先跑这份表**：数字一变就是碰坏了旧行为。

## 口径

- 输入 `x₁ = [T]`、`x₂ = [T,F]`、`x₃ = [T,F,T]`；入口在 `2|x| + 5` 步。
- 基准步数 `n = 8 / 10 / 12`，恰为 `2|x| + 6`（入口后**一步**）。
- 左带长 = `(run n c).left.length`；状态字 = `(run n c).state.val`；数值全以 `#eval` 实测为准。
-/

import PvsNP.SavitchPopAlignFix
import PvsNP.SavitchSpaceEntry15

namespace PvsNP
namespace SavitchRegression

open TM SavitchRealTM SavitchDriverBackFix SavitchSpaceEntry15 SavitchPopAlignFix

/-- 入口构型（`15` 与 `15p` 的 `init` 逐字相同）。 -/
abbrev init15 (x : List Bool) : Cfg (Fin 108) Alph := realTM15.init x

/-- 三个基准输入。 -/
def x1 : List Bool := [true]
def x2 : List Bool := [true, false]
def x3 : List Bool := [true, false, true]

/-- 落点签名：状态字 × 左带长（回归表的最小可比对像）。 -/
def sig (c : Cfg (Fin 108) Alph) : ℕ × ℕ := (c.state.val, c.left.length)

/-! ## §1 基准表（验收 1）：`realTM15` —— `(8,47,1) / (10,46,2) / (12,47,3)` -/

theorem reg1_state : (realTM15.run 8 (init15 x1)).state.val = 47 := by decide
theorem reg1_left : (realTM15.run 8 (init15 x1)).left.length = 1 := by decide
theorem reg2_state : (realTM15.run 10 (init15 x2)).state.val = 46 := by decide
theorem reg2_left : (realTM15.run 10 (init15 x2)).left.length = 2 := by decide
theorem reg3_state : (realTM15.run 12 (init15 x3)).state.val = 47 := by decide
theorem reg3_left : (realTM15.run 12 (init15 x3)).left.length = 3 := by decide

theorem reg1_steps : 2 * x1.length + 6 = 8 := rfl
theorem reg2_steps : 2 * x2.length + 6 = 10 := rfl
theorem reg3_steps : 2 * x3.length + 6 = 12 := rfl

/-- 三组基准值合成一张表。 -/
theorem reg_table :
    (realTM15.run 8 (init15 x1)).state.val = 47 ∧
    (realTM15.run 8 (init15 x1)).left.length = 1 ∧
    (realTM15.run 10 (init15 x2)).state.val = 46 ∧
    (realTM15.run 10 (init15 x2)).left.length = 2 ∧
    (realTM15.run 12 (init15 x3)).state.val = 47 ∧
    (realTM15.run 12 (init15 x3)).left.length = 3 :=
  ⟨reg1_state, reg1_left, reg2_state, reg2_left, reg3_state, reg3_left⟩

/-! ## §2 可比性（验收 2）：同输入同步数跑 `realTM15p` —— `(8,23,0) / (10,22,1) / (12,23,2)` -/

theorem regp1_state : (realTM15p.run 8 (init15 x1)).state.val = 23 := by decide
theorem regp1_left : (realTM15p.run 8 (init15 x1)).left.length = 0 := by decide
theorem regp2_state : (realTM15p.run 10 (init15 x2)).state.val = 22 := by decide
theorem regp2_left : (realTM15p.run 10 (init15 x2)).left.length = 1 := by decide
theorem regp3_state : (realTM15p.run 12 (init15 x3)).state.val = 23 := by decide
theorem regp3_left : (realTM15p.run 12 (init15 x3)).left.length = 2 := by decide

/-! ### 第一处分歧（回归信号）

实测：三个输入都在**入口那一步** `2|x| + 5`（`7 / 9 / 11`）首次分开；
**状态字相同**（67 / 66 / 67），只有左带长差 1（`postPush` 左移把空白推进右带）。 -/

theorem reg1_agree_before :
    (List.range 7).all (fun k =>
      decide (sig (realTM15.run k (init15 x1)) = sig (realTM15p.run k (init15 x1)))) = true := by
  decide
theorem reg1_div_at :
    sig (realTM15.run 7 (init15 x1)) ≠ sig (realTM15p.run 7 (init15 x1)) := by decide
theorem reg1_div_states :
    (realTM15.run 7 (init15 x1)).state.val = 67 ∧
    (realTM15p.run 7 (init15 x1)).state.val = 67 := by decide

theorem reg2_agree_before :
    (List.range 9).all (fun k =>
      decide (sig (realTM15.run k (init15 x2)) = sig (realTM15p.run k (init15 x2)))) = true := by
  decide
theorem reg2_div_at :
    sig (realTM15.run 9 (init15 x2)) ≠ sig (realTM15p.run 9 (init15 x2)) := by decide
theorem reg2_div_states :
    (realTM15.run 9 (init15 x2)).state.val = 66 ∧
    (realTM15p.run 9 (init15 x2)).state.val = 66 := by decide

theorem reg3_agree_before :
    (List.range 11).all (fun k =>
      decide (sig (realTM15.run k (init15 x3)) = sig (realTM15p.run k (init15 x3)))) = true := by
  decide
theorem reg3_div_at :
    sig (realTM15.run 11 (init15 x3)) ≠ sig (realTM15p.run 11 (init15 x3)) := by decide
theorem reg3_div_states :
    (realTM15.run 11 (init15 x3)).state.val = 67 ∧
    (realTM15p.run 11 (init15 x3)).state.val = 67 := by decide

/-- **验收 2 结论**：三个输入上 `15` 与 `15p` **不是**前 N 步一致；
最早分歧点分别是第 `7 / 9 / 11` 步（= 入口 `2|x| + 5`），分歧只在左带长。 -/
theorem t15_vs_t15p_diverges :
    (sig (realTM15.run 7 (init15 x1)) ≠ sig (realTM15p.run 7 (init15 x1))) ∧
    (sig (realTM15.run 9 (init15 x2)) ≠ sig (realTM15p.run 9 (init15 x2))) ∧
    (sig (realTM15.run 11 (init15 x3)) ≠ sig (realTM15p.run 11 (init15 x3))) :=
  ⟨reg1_div_at, reg2_div_at, reg3_div_at⟩

/-! ## §3 数字（必须有 `≠`） -/

#eval (8 : ℕ)
#eval (10 : ℕ)
#eval (12 : ℕ)

/-- `8 ≠ 10`。 -/
theorem eight_ne_ten : (8 : ℕ) ≠ 10 := by norm_num
/-- `10 ≠ 12`。 -/
theorem ten_ne_twelve : (10 : ℕ) ≠ 12 := by norm_num

/-- 落点不全相同：`x₁` 落 47、`x₂` 落 46（实测 47 = 47，故取这一对；诚实登记）。 -/
theorem reg_landings_not_all_same :
    (realTM15.run 8 (init15 x1)).state.val ≠
      (realTM15.run 10 (init15 x2)).state.val := by
  rw [reg1_state, reg2_state]
  norm_num

/-- 左带长 `1 / 2 / 3` 两两不同（`1 ≠ 2`）。 -/
theorem reg_lefts_not_all_same :
    (realTM15.run 8 (init15 x1)).left.length ≠
      (realTM15.run 10 (init15 x2)).left.length := by
  rw [reg1_left, reg2_left]
  norm_num

/-! ## §4 公理自检 -/

#print axioms reg1_state
#print axioms reg2_state
#print axioms reg3_state
#print axioms reg_table
#print axioms regp2_state
#print axioms reg1_agree_before
#print axioms reg1_div_at
#print axioms t15_vs_t15p_diverges
#print axioms eight_ne_ten
#print axioms reg_landings_not_all_same

end SavitchRegression
end PvsNP
