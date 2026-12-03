/-
# L13r · 不变量第一点：**入口后 `scratch` 前 `W n` 位不是 `0`**（如实反例）

本文件**只新建**，不改任何已有文件。零 `sorry` / `admit` / 新 `axiom`；
公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 卡面前提的一处口径修正（先说清，再给反例）

卡面写 `(init15 x).scratch` —— 但 `Cfg` **没有 `scratch` 字段**
（`TuringMachine.Cfg` 只有 `state / left / head / right`）。设计态 `K13` 才有
`scratch`，而 `enc13` 把它编到**右带**：`right = s.scratch.map symOf`
（`SavitchEnc13Shapes.enc13` 各 arm 逐字如此）。所以 TM 层的「草稿段」就是 `c.right`，
本文件用 `scratchOf c := c.right` 落地这个口径，并把 `ScratchHoldsW` 套在它上面。

## 结论（三条，全部已证）

1. **入口前就不成立**：`init15 []` 的右带是空表，`[] .take (W n) = []` 长度 `0`，
   而 `scratchW (W n) 0` 长度是 `W n ≥ 2`。故 `¬ ScratchHoldsW n (scratchOf (init15 [])) 0`
   —— **对任意 `n` 都假**，不是数值偶然。
2. **入口 12 步后也不成立**：`x = [false]` 跑完 `realTM15t` 的 12 步入口，
   右带恰是 `[symOf z0, symOf z1] = [2, 3]`（**输入的编码**，沿用 `enc13` 的 `scratch` 段），
   长度 2，而 `W 4 = 4`。`take 4` 只有 2 格，装不出 4 格 `0`。
   等价说法：入口后右带**不是** `scratchW (W 4) 0 ++ 任何东西`（`no_pad_after_entry`）。
3. **与 L13n 的桥接不上**（但接口照旧可用）：`readScratchW_of_invariant` 的前提被
   `not_ScratchHoldsW_after_entry` 直接否掉，所以入口后读回是 `none`，不是 `some 0`。
   L13n 的条件桥本身没错，错的是前提——它**需要入口真的往右带写 `W n` 个 `0`**。

## 修法（一句话，留给下一步）

入口（或进圈体前那一小段）必须先 `scratch := scratchW (W n) 0 ++ 原右带`
（即把 `[2,…,2]` 写到右带最前）。现入口只做「`blankA → z0` 接缝」，一格草稿都不写，
所以不变量一点都立不住。数字：`0 ≠ 1`、`2 ≠ 4`（长度差）、`12 ≠ 11`。
-/

import PvsNP.SavitchScratchW
import PvsNP.SavitchEntrySeam
import PvsNP.SavitchSpaceEntry15

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchScratchInit

open TM SavitchStackTM SavitchRealTM SavitchDriverBackFix SavitchScratchW

/-! ## §1 口径：入口起点 + TM 层的「草稿段」 -/

/-- 入口链起点：与 `SavitchRegression.init15` 逐字同义（`realTM15.init`）。 -/
abbrev init15 (x : List Bool) : Cfg (Fin 108) Alph := realTM15.init x

/-- **TM 层的草稿段 = 右带**：`enc13` 把 `K13.scratch` 编到 `Cfg.right`
（`right = s.scratch.map symOf`），`Cfg` 本身没有 `scratch` 字段。 -/
def scratchOf (c : Cfg (Fin 108) Alph) : List Alph := c.right

/-- `W n = log₂ n + 2 ≥ 2`（所以 `scratchW (W n) …` 至少两格，绝不空）。 -/
theorem W_ge_two (n : ℕ) : 2 ≤ W n := by
  unfold W
  omega

theorem W_four : W 4 = 4 := by decide

/-- 入口前的草稿（`x = []`）：空表。 -/
theorem scratchOf_init_nil : scratchOf (init15 []) = [] := rfl

/-- 入口前的草稿（`x = [false]`）：**也是空表**（`TM.init` 把首字符放在头格 `head`，
    右带只装 `tail`）——所以入口前连一个输入符号都不在右带上。 -/
theorem scratchOf_init_false : scratchOf (init15 [false]) = [] := rfl

/-! ## §2 反例一：入口前 `ScratchHoldsW n · 0` 对**任意** `n` 都是假 -/

/-- **`init_scratch_zero` 是假的**（对一切 `n`）：
    空右带 `take (W n)` 仍是 `[]`，长度 `0`；`scratchW (W n) 0` 长 `W n ≥ 2`。
    这就是卡面想要的第一点的**反例**，而且不是数值巧合，是普遍事实。 -/
theorem init_scratch_zero_false (n : ℕ) :
    ¬ ScratchHoldsW n (scratchOf (init15 [])) 0 := by
  rw [scratchOf_init_nil]
  intro h
  have hlen := congrArg List.length h
  simp [ScratchHoldsW, scratchW_len] at hlen
  have := W_ge_two n
  omega

/-- 顺着 L13n 的判据：入口前从草稿读 `0` 读不到（右带空 ⇒ `none`）。 -/
theorem read_init_none (n : ℕ) :
    readScratchW (scratchOf (init15 [])) (W n) = none := by
  rw [scratchOf_init_nil]
  apply readScratchW_short
  simp
  have := W_ge_two n
  omega

/-! ## §3 反例二：入口 12 步后右带是 `[2,3]`（输入的编码），不是 `W 4` 个 `0` -/

/-- 入口 12 步后的草稿：`[symOf z0, symOf z1] = [2,3]`（直接吃 `entry_eq_lap_full`）。 -/
theorem lap_entry_scratch :
    scratchOf (SavitchEntrySeam.realTM15t.run 12 (init15 [false]))
      = [symOf SG.z0, symOf SG.z1] := by
  show (SavitchEntrySeam.realTM15t.run 12 (SavitchEntrySeam.realTM15t.init [false])).right
      = [symOf SG.z0, symOf SG.z1]
  rw [SavitchEntrySeam.entry_eq_lap_full]
  rfl

/-- 入口后草稿只有 2 格。 -/
theorem lap_entry_scratch_len :
    (scratchOf (SavitchEntrySeam.realTM15t.run 12 (init15 [false]))).length = 2 := by
  rw [lap_entry_scratch]
  rfl

/-- **`entry_scratch_zero` 是假的**：`take (W 4) = take 4` 只到 2 格，
    而 `scratchW (W 4) 0` 是 4 格 `0`；`2 ≠ 4`。 -/
theorem entry_scratch_zero_false :
    ¬ ScratchHoldsW 4
        (scratchOf (SavitchEntrySeam.realTM15t.run 12 (init15 [false]))) 0 := by
  intro h
  have hlen := congrArg List.length h
  rw [lap_entry_scratch, W_four, scratchW_len] at hlen
  simp at hlen

/-! ## §4 与 L13n 的接口：等价刻画 + 读回是 `none`（不是 `some 0`） -/

/-- **不变量的等价刻画**：`ScratchHoldsW n sc w` ⟺ 草稿以 `scratchW (W n) w` 开头。
    这把「入口要做什么」说成了硬条件：必须**前缀写出** `W n` 格 `w`，光 `take` 相等不够松。 -/
theorem ScratchHoldsW_iff (n w : ℕ) (sc : List Alph) :
    ScratchHoldsW n sc w ↔ ∃ rest, sc = scratchW (W n) w ++ rest := by
  constructor
  · intro h
    refine ⟨sc.drop (W n), ?_⟩
    calc sc = sc.take (W n) ++ sc.drop (W n) := (List.take_append_drop (W n) sc).symm
      _ = scratchW (W n) w ++ sc.drop (W n) := by rw [h]
  · rintro ⟨rest, rfl⟩
    unfold ScratchHoldsW
    simp [scratchW_len]

/-- **反例的强形式**：入口后草稿**不是** `scratchW (W 4) 0 ++ 任何东西`。
    与 `entry_scratch_zero_false` 等价（走过 `ScratchHoldsW_iff`），但更直白地说明
    「入口一格 `0` 都没往右带前面写」。 -/
theorem no_pad_after_entry :
    ¬ ∃ rest, scratchOf (SavitchEntrySeam.realTM15t.run 12 (init15 [false]))
      = scratchW (W 4) 0 ++ rest := by
  rintro ⟨rest, h⟩
  have hlen := congrArg List.length h
  rw [List.length_append, lap_entry_scratch, scratchW_len, W_four] at hlen
  simp at hlen
  omega

/-- **接 L13n（如实版）**：入口后 `readScratchW` 给 `none`——不是 `some 0`。
    `readScratchW_of_invariant` 在本点用不上，因为它的前提刚被否掉。 -/
theorem read_after_entry_none :
    readScratchW (scratchOf (SavitchEntrySeam.realTM15t.run 12 (init15 [false]))) (W 4)
      = none := by
  apply readScratchW_short
  rw [lap_entry_scratch, W_four]
  norm_num

/-! ## §5 数字（`#eval` + 定理） -/

#eval ((init15 []).right).length
#eval ((init15 [false]).right).length
#eval ((SavitchEntrySeam.realTM15t.run 12 (init15 [false])).right)
#eval (scratchW 4 0)
#eval readScratchW ((SavitchEntrySeam.realTM15t.run 12 (init15 [false])).right) 4

/-- `0 ≠ 1`（卡面点名）。 -/
theorem zero_ne_one : (0 : ℕ) ≠ 1 := by decide

/-- `12 ≠ 11`（卡面点名；入口 12 步，不是 11 步）。 -/
theorem twelve_ne_eleven : (12 : ℕ) ≠ 11 := by decide

/-- 长度差本身：`2 ≠ 4 = W 4`（入口后草稿 2 格 vs 需要 4 格）。 -/
theorem short_by_two : (2 : ℕ) ≠ W 4 := by decide

/-! ## §6 公理表 -/

#print axioms W_ge_two
#print axioms W_four
#print axioms scratchOf_init_nil
#print axioms scratchOf_init_false
#print axioms init_scratch_zero_false
#print axioms read_init_none
#print axioms lap_entry_scratch
#print axioms lap_entry_scratch_len
#print axioms entry_scratch_zero_false
#print axioms ScratchHoldsW_iff
#print axioms no_pad_after_entry
#print axioms read_after_entry_none
#print axioms zero_ne_one
#print axioms twelve_ne_eleven
#print axioms short_by_two

end SavitchScratchInit
end PvsNP
