/-
# L12b · 接受判据的机器面：`eval2` 读什么决定 halt

只新建，不改已有文件；零 `sorry` / `admit` / 新 `axiom`；只 `import PvsNP.SavitchHaltReach`。

## 源码实形态（以源码为准）

`delta15` 在 `eval2` 相（状态字 `92 + cid`）落到
`delta12 → delta10` 的 `eval2` 支：
```
delta10 (.p10 .eval2) c g = (st10 .halt (andSG c (sgOf g)), g, .stay)
```
即：**相位恒进 `halt`（4×5 = 20 格全进，无自环、无转别处）**，
进 `halt` 时携带的进位符是 `andSG c (sgOf g)`。
`realTM15.accept = halt z1`、`reject = halt z0`，于是：

* 接受（落 `accept`）⇔ `c = z1 ∧ 头符 = symOf z1`（进位与读到的符号**都为真**）；
* 否则一律 `halt z0`（拒绝）——`andSG` 只有 `(z1,z1)` 出 `z1`，其余全出 `z0`；
* 因此落点必是停机态，`eval2` 既不卡死也不走别的相。

⚠️ 与卡面「`accept ↔ g = z1`」不符：头符单独不够，`c` 也必须是 `z1`
（反例：`c = z0`、头符 `symOf z1` → `halt z0`，拒绝）。以源码为准写成本文件定理。

数字：`halt = 36`、`eval2 = 92`（`36 ≠ 92`）；空白 `4 ≠ 3`（`symOf z1`）。
-/

import PvsNP.SavitchHaltReach

set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchAcceptFace

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverEntry SavitchDriverBackFix

/-! ## §1 `eval2` 的落点：20 格全进 `halt`，进位 = `andSG c (sgOf g)` -/

/-- `eval2` 相（任意进位 `c`、任意读符 `g`）的 δ 落点相位恒为 `halt`。 -/
theorem eval2_lands_halt : ∀ (c : SG) (g : Alph),
    phOf13 (delta15 (st13 (.p11 (.p10 .eval2)) c) g).1 = .p11 (.p10 .halt) := by
  intro c g
  cases c <;> fin_cases g <;> decide

/-- 落 `halt` 时携带的进位符：`andSG c (sgOf g)`（真值表逐字，非恒等）。 -/
theorem eval2_carry_val : ∀ (c : SG) (g : Alph),
    carryOf13 (delta15 (st13 (.p11 (.p10 .eval2)) c) g).1 = andSG c (sgOf g) := by
  intro c g
  cases c <;> fin_cases g <;> decide

/-- `eval2` 落点必是停机态：`andSG` 只出 `z0` / `z1`，恰是 `reject` / `accept`。 -/
theorem eval2_lands_halted : ∀ (c : SG) (g : Alph),
    realTM15.halted
      (⟨(delta15 (st13 (.p11 (.p10 .eval2)) c) g).1, [], blankA, []⟩ :
        Cfg (Fin 108) Alph) := by
  intro c g
  cases c <;> fin_cases g <;> decide

/-! ## §2 四格表（卡面口径：进位 `z1`，头符取 `{z1, z0, bl, md}`） -/

/-- 卡面口径的四格：进位 `z1` 固定，头符取 `{z1, z0, bl, md}` 四值。
四格全进 `halt`，只有头符 `z1` 出 `z1`（其余 `z0`）。 -/
theorem eval2_table :
    (phOf13 (delta15 (st13 (.p11 (.p10 .eval2)) SG.z1) (symOf SG.z1)).1
        = .p11 (.p10 .halt) ∧
      carryOf13 (delta15 (st13 (.p11 (.p10 .eval2)) SG.z1) (symOf SG.z1)).1 = SG.z1) ∧
    (phOf13 (delta15 (st13 (.p11 (.p10 .eval2)) SG.z1) (symOf SG.z0)).1
        = .p11 (.p10 .halt) ∧
      carryOf13 (delta15 (st13 (.p11 (.p10 .eval2)) SG.z1) (symOf SG.z0)).1 = SG.z0) ∧
    (phOf13 (delta15 (st13 (.p11 (.p10 .eval2)) SG.z1) (symOf SG.bl)).1
        = .p11 (.p10 .halt) ∧
      carryOf13 (delta15 (st13 (.p11 (.p10 .eval2)) SG.z1) (symOf SG.bl)).1 = SG.z0) ∧
    (phOf13 (delta15 (st13 (.p11 (.p10 .eval2)) SG.z1) (symOf SG.md)).1
        = .p11 (.p10 .halt) ∧
      carryOf13 (delta15 (st13 (.p11 (.p10 .eval2)) SG.z1) (symOf SG.md)).1 = SG.z0) := by
  decide

/-! ## §3 接受判据（真形态：进位 ∧ 头符，不是头符单独） -/

/-- **接受判据**：`eval2` 落 `accept`（`halt z1`）⇔ 进位 `z1` 且头符读到 `z1`。
（卡面写 `accept ↔ g = z1` 为假：`c = z0, 头符 z1` 落 `halt z0`。） -/
theorem accept_iff_z1 : ∀ (c : SG) (g : Alph),
    (delta15 (st13 (.p11 (.p10 .eval2)) c) g).1 = st13 (.p11 (.p10 .halt)) SG.z1 ↔
      c = SG.z1 ∧ sgOf g = SG.z1 := by
  intro c g
  cases c <;> fin_cases g <;> decide

/-! ## §4 短输入：旧 `init` 一律算 `z0` → 走 `eval2` 拒绝（L11g 结论） -/

/-! L11g（`SavitchInitAllLengths.run3_nil/one/two`）算过：旧 `init` 链
`init → eval1 → eval2` 在 `|x| ≤ 2` 时 `eval2` 读到的是空白，
`andSG _ sgOf blankA = andSG _ bl = z0`，故 3 步落 `halt z0`（拒绝）。 -/

/-- 旧 `init` 链（`realTM13`，`init → eval1 → eval2`）对 1 符号输入 3 步落 `halt z0`。 -/
theorem run3_one_z0 (b : Bool) :
    (realTM13.run 3 (realTM13.init [b])).state = st13 (.p11 (.p10 .halt)) SG.z0 := by
  cases b <;> decide

/-- 该终点状态字 = `38`（`halt = 36` + `carryIdx z0 = 2`）——短输入一律拒绝。 -/
theorem run3_one_val (b : Bool) :
    (realTM13.run 3 (realTM13.init [b])).state.val = 38 := by
  rw [run3_one_z0]; decide

/-! ## §5 数字（`36` / `92` / `4 ≠ 3`，全带 `≠`） -/

theorem halt_word36 : (st13 (.p11 (.p10 .halt)) SG.bl).val = 36 := by decide
theorem eval2_word92 : (st13 (.p11 (.p10 .eval2)) SG.bl).val = 92 := by decide

/-- `36 ≠ 92`：`halt` 与 `eval2` 是两个字面不同的状态（相差 `56`）。 -/
theorem halt_ne_eval2 :
    (st13 (.p11 (.p10 .halt)) SG.bl).val ≠ (st13 (.p11 (.p10 .eval2)) SG.bl).val := by
  decide

/-- 空白带符 `4` 与「读到真」的 `symOf z1 = 3` 不同（空白不是 z1）。 -/
theorem blank_ne_z1 : (blankA : ℕ) ≠ (symOf SG.z1 : ℕ) := by decide
theorem four_ne_three : (4 : ℕ) ≠ 3 := by decide

#eval (st13 (.p11 (.p10 .halt)) SG.bl).val                  -- 36
#eval (st13 (.p11 (.p10 .eval2)) SG.bl).val                 -- 92
#eval (realTM13.run 3 (realTM13.init [true])).state.val     -- 38
#eval (blankA : ℕ)                                          -- 4
#eval (symOf SG.z1 : ℕ)                                     -- 3

/-! ## §6 公理自检 -/

#print axioms eval2_lands_halt
#print axioms eval2_carry_val
#print axioms eval2_table
#print axioms accept_iff_z1
#print axioms run3_one_val
#print axioms halt_ne_eval2
#print axioms blank_ne_z1

end SavitchAcceptFace
end PvsNP
