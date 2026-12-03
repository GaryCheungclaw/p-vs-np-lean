/-
# L11d · 布局缺口审计：push 循环把头顶到空白，`popTst` 却要求头顶在栈顶

本文件**只新建**，不改任何已存在文件；零 `sorry` / `admit` / 新 `axiom`。
不 import `PvsNP.SavitchDriverEntry`（L11a 在写），只用 `SavitchDepth2` / `SavitchEdgePlan`。

## 三件事实（都在下面机检）

1. `push_one_layout`：`pushRd`（读到非空白 `a`）+ `pushWr` 两步后，
   栈（左带）压入一格 `a`，**头右移一格、落在空白上**，状态回 `pushRd`。
2. `enc8_popTst`（`SavitchEdgePlan.lean`）要求的编码形状是
   `⟨popTst c, stack.tail, headSym stack, scratch⟩`——**头格 = 栈顶符号**，左带 = 栈尾。
3. `popTst` 读空白**一律**进 `base`（`delta12_popTst_blank`），完全不看左带；
   见 `popTst_blank_ignores_left`（对任意左带 `L` / 右带 `R`）。

## 结论

push 循环结束后的构型是 `⟨popTst c, [3], 4, []⟩`（头 = 空白 `4`），
而编码要求 `⟨popTst c, [], 3, []⟩`（头 = `symOf z1 = 3`）。
`4 ≠ 3`、左带长度 `1 ≠ 0`：`popTst` 把「栈非空」误判成「栈空 → base」。

## 修法（本卡只审计，不选边）

- ① 新增一条左移边（新相位 `popAlign`：`Dir.left` + 一次 `stay`），把头顶回栈顶；
- ② 或重定义 `popTst` 入口形状（连同 push 循环的落点一起改）。
-/

import PvsNP.SavitchDepth2

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchPushLayoutGap

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchPushExit SavitchDepth2

/-! ## §1 字母表小引理：非空白的 `Alph` 符号在 `sgOf`/`symOf` 下往返 -/

/-- 非空白格 `a ≠ blankA` 满足 `symOf (sgOf a) = a`（`4` 是唯一反例，被假设排除）。 -/
theorem symOf_sgOf_local (a : Alph) (h : a ≠ blankA) : symOf (sgOf a) = a := by
  fin_cases a
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h

/-- 数字见证：`popTst` 状态字 = `64 + c`（相位 16 × 4）。 -/
theorem st_popTst_val (c : SG) :
    (st11 (.p10 .popTst) c).val = 64 + carryIdx c := by
  rw [st11_val]; rfl

/-- 数字见证：空格 = `4`，`z1` 的符号 = `3`。 -/
theorem blank_z1_vals : (blankA : Alph).val = 4 ∧ (symOf SG.z1).val = 3 := by
  constructor <;> rfl

/-! ## §2 事实 1：push 两步后头落空白 -/

/-- `pushRd` 读到非空白、任意左带：写回、`stay`，转 `pushWr`，进位 := 读到的格。 -/
theorem step_pushRd_nonblank_gen (c : SG) (L : List Alph) (g : Alph) (h : g ≠ blankA) :
    realTM12.step (⟨st11 (.p10 .pushRd) c, L, g, []⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .pushWr) (sgOf g), L, g, []⟩ := by
  have hlt := not_halted12 (p := .p10 .pushRd) (by decide) c L g []
  have hδ : delta12 (st11 (.p10 .pushRd) c) g
      = (st11 (.p10 .pushWr) (sgOf g), g, Dir.stay) := delta12_pushRd_nonblank c g h
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

/-- `pushWr` 在右带为空时：写进位、右移，头落空白，该格压进左带（任意左带 `L`）。 -/
theorem step_pushWr_nil_right (c : SG) (L : List Alph) :
    realTM12.step (⟨st11 (.p10 .pushWr) c, L, symOf c, []⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .pushRd) c, symOf c :: L, blankA, []⟩ := by
  have hlt := not_halted12 (p := .p10 .pushWr) (by decide) c L (symOf c) []
  have hδ : delta12 (st11 (.p10 .pushWr) c) (symOf c)
      = (st11 (.p10 .pushRd) c, symOf c, Dir.right) := delta12_pushWr c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

/-- **事实 1**：`pushRd`（读到非空白 `a`）+ `pushWr` 两步后，
左带压入 `a`、头落空白、状态回 `pushRd`。 -/
theorem push_one_layout (L : List Alph) (a : Alph) (c : SG) (h : a ≠ blankA) :
    realTM12.run 2 ⟨st11 (.p10 .pushRd) c, L, a, []⟩ =
      ⟨st11 (.p10 .pushRd) (sgOf a), a :: L, blankA, []⟩ := by
  have hs : symOf (sgOf a) = a := symOf_sgOf_local a h
  calc realTM12.run 2 ⟨st11 (.p10 .pushRd) c, L, a, []⟩
      = realTM12.step (realTM12.step ⟨st11 (.p10 .pushRd) c, L, a, []⟩) := rfl
    _ = realTM12.step ⟨st11 (.p10 .pushWr) (sgOf a), L, a, []⟩ := by
        rw [step_pushRd_nonblank_gen c L a h]
    _ = realTM12.step ⟨st11 (.p10 .pushWr) (sgOf a), L, symOf (sgOf a), []⟩ := by rw [hs]
    _ = ⟨st11 (.p10 .pushRd) (sgOf a), symOf (sgOf a) :: L, blankA, []⟩ :=
        step_pushWr_nil_right (sgOf a) L
    _ = ⟨st11 (.p10 .pushRd) (sgOf a), a :: L, blankA, []⟩ := by rw [hs]

/-- `pushRd` 见空白（任意左带）：转 `postPush`，带面不动。 -/
theorem step_pushRd_blank_any (c : SG) (L : List Alph) :
    realTM12.step (⟨st11 (.p10 .pushRd) c, L, blankA, []⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 .postPush c, L, blankA, []⟩ := by
  have hlt := not_halted12 (p := .p10 .pushRd) (by decide) c L blankA []
  have hδ : delta12 (st11 (.p10 .pushRd) c) blankA = (st11 .postPush c, blankA, Dir.stay) :=
    delta12_pushRd_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

/-- push 循环落点：`pushRd` 见空白 → `postPush` → `popTst`（带面一格不动）。 -/
theorem push_end_to_popTst (c : SG) :
    realTM12.run 2 ⟨st11 (.p10 .pushRd) SG.z1, [symOf SG.z1], blankA, []⟩ =
      ⟨st11 (.p10 .popTst) SG.z1, [symOf SG.z1], blankA, []⟩ := by
  calc realTM12.run 2 ⟨st11 (.p10 .pushRd) SG.z1, [symOf SG.z1], blankA, []⟩
      = realTM12.step (realTM12.step
          ⟨st11 (.p10 .pushRd) SG.z1, [symOf SG.z1], blankA, []⟩) := rfl
    _ = realTM12.step ⟨st11 .postPush SG.z1, [symOf SG.z1], blankA, []⟩ := by
        rw [step_pushRd_blank_any SG.z1 [symOf SG.z1]]
    _ = ⟨st11 (.p10 .popTst) SG.z1, [symOf SG.z1], blankA, []⟩ :=
        step_postPush12 SG.z1 [symOf SG.z1] blankA []

/-- 合并版：push 一个 `z1` 之后（4 步）就停在 `popTst`、头在空白。 -/
theorem push_four_end_popTst (c : SG) :
    realTM12.run 4 ⟨st11 (.p10 .pushRd) c, [], symOf SG.z1, []⟩ =
      ⟨st11 (.p10 .popTst) SG.z1, [symOf SG.z1], blankA, []⟩ := by
  calc realTM12.run 4 ⟨st11 (.p10 .pushRd) c, [], symOf SG.z1, []⟩
      = realTM12.run 2 (realTM12.run 2
          ⟨st11 (.p10 .pushRd) c, [], symOf SG.z1, []⟩) := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, TM.run_add]
    _ = realTM12.run 2
          ⟨st11 (.p10 .pushRd) (sgOf (symOf SG.z1)), symOf SG.z1 :: [], blankA, []⟩ := by
        rw [push_one_layout [] (symOf SG.z1) c (by decide)]
    _ = realTM12.run 2 ⟨st11 (.p10 .pushRd) SG.z1, [symOf SG.z1], blankA, []⟩ := by
        rw [sgOf_symOf]
    _ = ⟨st11 (.p10 .popTst) SG.z1, [symOf SG.z1], blankA, []⟩ := push_end_to_popTst SG.z1

/-! ## §3 事实 2：编码形状（`enc8_popTst` 逐字复述） -/

/-- 编码要求的 `popTst` 形状：头格 = 栈顶符号，左带 = 栈尾（栈为空时头格为空白）。 -/
theorem enc8_popTst_shape (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc8 n ⟨c, .popTst, stk, scr⟩ : Cfg (Fin 76) Alph) =
      ⟨st8 .popTst c, stk.tail.map symOf, headSym stk, scr.map symOf⟩ :=
  enc8_popTst n c stk scr

/-! ## §4 事实 3：`popTst` 读空白一栏进 `base`，左带被无视 -/

/-- δ 层：`popTst` 见空白 → `base`，与左右带内容无关。 -/
theorem popTst_blank_ignores_left (c : SG) (L R : List Alph) :
    delta12 (st11 (.p10 .popTst) c) blankA = (st11 (.p10 .base) c, blankA, Dir.stay) :=
  delta12_popTst_blank c

/-- 单步层：任意左带 `L`、任意右带 `R`，头格是空白就进 `base`。 -/
theorem step_popTst_blank_any_left (c : SG) (L R : List Alph) :
    realTM12.step (⟨st11 (.p10 .popTst) c, L, blankA, R⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .base) c, L, blankA, R⟩ :=
  step_popTst_blank12 c L R

/-! ## §5 核心 `≠` 见证（验收） -/

/-- **`layout_gap_witness`**：同一个非空栈 `[z1]`，两种构型给出不同的下一步。

- push 循环实际落点：`⟨popTst, [3], 4, []⟩`（左带长 1 ≠ 0，头 = 空白 4）
  → `popTst` 进 `base`（误判栈空）；
- 编码要求：`⟨popTst, [], 3, []⟩`（头 = 栈顶 `symOf z1 = 3`）
  → `popTst` 进 `popRd`。

数字：`blankA = 4`、`symOf z1 = 3`、`headSym [z1] = 3`、`popTst 状态字 = 64 + c`、`4 ≠ 3`。
-/
theorem layout_gap_witness :
    (blankA : Alph).val = 4 ∧
    (symOf SG.z1).val = 3 ∧
    (64 + carryIdx SG.z0 : ℕ) = 66 ∧
    (blankA ≠ headSym [SG.z1]) ∧
    (blankA.val ≠ (headSym [SG.z1]).val) ∧
    ([symOf SG.z1].length = 1) ∧
    ([symOf SG.z1].length ≠ 0) ∧
    (realTM12.step (⟨st11 (.p10 .popTst) SG.bl, [symOf SG.z1], blankA, []⟩
        : Cfg (Fin 100) Alph)).state = st11 (.p10 .base) SG.bl ∧
    (realTM12.step (⟨st11 (.p10 .popTst) SG.bl, [symOf SG.z1].tail, headSym [SG.z1], []⟩
        : Cfg (Fin 100) Alph)).state = st11 (.p10 .popRd) SG.bl := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact congrArg Cfg.state (step_popTst_blank12 SG.bl [symOf SG.z1] [])
  · simpa using congrArg Cfg.state (step_popTst_nonblank12 SG.bl SG.z1 [] [])

/-- **`layout_gap`**：存在非空栈，机器构型（头 = 空白）进 `base`，
而编码构型（头 = 栈顶）进 `popRd`。

`stk.map symOf` 是 push 循环留下的左带；`stk.tail.map symOf` + `headSym stk`
是 `enc8_popTst` 要求的形状。两者同时描述同一个 `stk`，下一步却不同——
这就是「栈非空但被误判为空」的形式化陈述。 -/
theorem layout_gap (c : SG) :
    ∃ stk : List SG, stk ≠ [] ∧
      (realTM12.step (⟨st11 (.p10 .popTst) c, stk.map symOf, blankA, []⟩
          : Cfg (Fin 100) Alph)).state = st11 (.p10 .base) c ∧
      (realTM12.step (⟨st11 (.p10 .popTst) c, stk.tail.map symOf, headSym stk, []⟩
          : Cfg (Fin 100) Alph)).state = st11 (.p10 .popRd) c := by
  refine ⟨[SG.z1], by simp, ?_, ?_⟩
  · exact congrArg Cfg.state (step_popTst_blank12 c [symOf SG.z1] [])
  · simpa using congrArg Cfg.state (step_popTst_nonblank12 c SG.z1 [] [])

/-- 钱镜头：push 一个符号后，下一真步 `popTst` 直接进 `base`（栈明明非空）。 -/
theorem push_then_misjudge_empty (c : SG) :
    (realTM12.step (realTM12.run 4 ⟨st11 (.p10 .pushRd) c, [], symOf SG.z1, []⟩)).state
      = st11 (.p10 .base) SG.z1 := by
  rw [push_four_end_popTst]
  exact congrArg Cfg.state (step_popTst_blank12 SG.z1 [symOf SG.z1] [])

/-! ## §6 公理审计 -/

#print axioms push_one_layout
#print axioms popTst_blank_ignores_left
#print axioms layout_gap_witness
#print axioms layout_gap
#print axioms push_then_misjudge_empty

end SavitchPushLayoutGap
end PvsNP
