/-
# L11m · 对齐验证（二）：清栈 + `back` 六条边逐条对照 `enc13`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 六条边（逐条结论）

| # | 边 | 真机单步落点（`enc13` 像） | 判定 |
|---|---|---|---|
| 1 | `popRd → popMv` | 左/右带逐字对（`stack.tail`、`blankA`）；**进位字段 = 被弹出符**（`sgOf (headSym stack)`），不是卡面写的旧 `c` | 形状 ✅ / 进位 ❌（卡面字面差 1 个 `carryIdx`） |
| 2 | `popMv → back` | `⟨back c, stack, symOf c, scratch⟩` 逐字 | ✅ |
| 3 | `back → bkShift` | `⟨bkShift c, symOf c :: stack, headSym scratch, scratch.tail⟩` 逐字 | ✅ |
| 4 | `bkShift → bkJoin` | 带面不动、状态字 `104+c` 逐字 | ✅ |
| 5 | `bkJoin → mergeAll`（τ=`z1`） | 带面不动、状态字 `48+c` 逐字 | ✅ |
| 6 | `bkJoin → mergeAny`（τ=`z0`） | 带面不动、状态字 `52+c` 逐字 | ✅ |

与已知两处并列：`base → backOpen` ✅（L11k）、`pushRd → popTst` ❌（差一格空白 vs 栈顶，L11d/L11i）。

## 数字

`popRd=20+c / popMv=24+c / back=28+c / bkShift=100+c / bkJoin=104+c / mergeAll=48+c / mergeAny=52+c`；
`20 ≠ 24`（`popRd_ne_popMv_num`）。
-/

import PvsNP.SavitchEnc13Shapes
import PvsNP.SavitchDriverBackFix
import PvsNP.SavitchBaseAlign

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchClearStackAlign

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchEnc13Shapes SavitchDriverBackFix SavitchBaseAlign SavitchDriverEntry

/-! ## §1 `enc13` 在四条「默认 arm」相位上的形状（本地补，全部 `rfl`） -/

/-- `popMv`：左 = 栈、头 = 空白、右 = 草稿（`enc13` 里无单列定理）。 -/
theorem enc13_popMv (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .popMv), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .popMv)) c,
       stk.map symOf, blankA, scr.map symOf⟩ := rfl

/-- `back`：左 = 栈、头 = 进位符、右 = 草稿。 -/
theorem enc13_back (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .back), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .back)) c,
       stk.map symOf, symOf c, scr.map symOf⟩ := rfl

/-- `mergeAny`：与 `mergeAll` 同形（同一 arm）。 -/
theorem enc13_mergeAny (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .mergeAny), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .mergeAny)) c,
       stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-- `bkShift`：落默认 arm（左 = 栈、头 = 草稿头、右 = 草稿尾）。 -/
theorem enc13_bkShift (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .bkShift, stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 .bkShift c,
       stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-- `bkJoin`：落默认 arm，形状同 `bkShift`。 -/
theorem enc13_bkJoin (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .bkJoin, stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 .bkJoin c,
       stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-! ## §2 `delta15` 的六条单支（`simp` 级） -/

/-- `popRd`：擦头格（写 `blankA`）、进位 := 读到的格、`stay`、转 `popMv`。 -/
theorem delta15_popRd (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .popRd)) c) g
      = (st13 (.p11 (.p10 .popMv)) (sgOf g), blankA, Dir.stay) := by
  have hq : phOf13 (st13 (.p11 (.p10 .popRd)) c) = .p11 (.p10 .popRd) := phOf13_st _ c
  have hc : carryOf13 (st13 (.p11 (.p10 .popRd)) c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .popRd) c) g
      = (st11 (.p10 .popMv) (sgOf g), blankA, Dir.stay) := delta12_popRd c g
  have hlift : lift3_13 (st11 (.p10 .popMv) (sgOf g), blankA, Dir.stay)
      = (st13 (.p11 (.p10 .popMv)) (sgOf g), blankA, Dir.stay) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

/-- `popMv`：写回进位符 `symOf c`、`stay`、转 `back`。 -/
theorem delta15_popMv (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .popMv)) c) g
      = (st13 (.p11 (.p10 .back)) c, symOf c, Dir.stay) := by
  have hq : phOf13 (st13 (.p11 (.p10 .popMv)) c) = .p11 (.p10 .popMv) := phOf13_st _ c
  have hc : carryOf13 (st13 (.p11 (.p10 .popMv)) c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .popMv) c) g
      = (st11 (.p10 .back) c, symOf c, Dir.stay) := delta12_popMv c g
  have hlift : lift3_13 (st11 (.p10 .back) c, symOf c, Dir.stay)
      = (st13 (.p11 (.p10 .back)) c, symOf c, Dir.stay) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

/-- `back`：写回（头格即进位符）、`right`、转 Ph13 的 `bkShift`（L11f 已证）。 -/
theorem delta15_back' (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .back)) c) g
      = (st13 .bkShift c, g, Dir.right) :=
  delta15_back c g

/-- `bkShift`：原地转 `bkJoin`（走 `_ => delta13`）。 -/
theorem delta15_bkShift (c : SG) (g : Alph) :
    delta15 (st13 .bkShift c) g = (st13 .bkJoin c, g, Dir.stay) := by
  have hq : phOf13 (st13 .bkShift c) = .bkShift := phOf13_st _ c
  have h13 : delta13 (st13 .bkShift c) g = (st13 .bkJoin c, g, Dir.stay) :=
    delta13_bkShift c g
  simp only [delta15, hq, h13]

/-- `bkJoin`（τ=`z1`）：选 ∧，转 `mergeAll`。 -/
theorem delta15_bkJoin_z1 (g : Alph) :
    delta15 (st13 .bkJoin SG.z1) g
      = (st13 (.p11 (.p10 .mergeAll)) SG.z1, g, Dir.stay) := by
  have hq : phOf13 (st13 .bkJoin SG.z1) = .bkJoin := phOf13_st _ SG.z1
  have h13 : delta13 (st13 .bkJoin SG.z1) g
      = (st13 (.p11 (.p10 .mergeAll)) SG.z1, g, Dir.stay) := delta13_bkJoin_z1 g
  simp only [delta15, hq, h13]

/-- `bkJoin`（τ=`z0`）：选 ∨，转 `mergeAny`。 -/
theorem delta15_bkJoin_z0 (g : Alph) :
    delta15 (st13 .bkJoin SG.z0) g
      = (st13 (.p11 (.p10 .mergeAny)) SG.z0, g, Dir.stay) := by
  have hq : phOf13 (st13 .bkJoin SG.z0) = .bkJoin := phOf13_st _ SG.z0
  have h13 : delta13 (st13 .bkJoin SG.z0) g
      = (st13 (.p11 (.p10 .mergeAny)) SG.z0, g, Dir.stay) := delta13_bkJoin_z0 g
  simp only [delta15, hq, h13]

/-! ## §3 `realTM15.step` 的六条精确构型 -/

/-- `popRd` 单步：头格被擦成 `blankA`，进位变成读到的 `g`，带面不动。 -/
theorem step_popRd (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .popRd)) c, L, g, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .popMv)) (sgOf g), L, blankA, R⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .popRd)) (by decide) c L g R
  have hδ : delta15 (st13 (.p11 (.p10 .popRd)) c) g
      = (st13 (.p11 (.p10 .popMv)) (sgOf g), blankA, Dir.stay) := delta15_popRd c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- `popMv` 单步：写回 `symOf c`，带面不动。 -/
theorem step_popMv (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .popMv)) c, L, g, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .back)) c, L, symOf c, R⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .popMv)) (by decide) c L g R
  have hδ : delta15 (st13 (.p11 (.p10 .popMv)) c) g
      = (st13 (.p11 (.p10 .back)) c, symOf c, Dir.stay) := delta15_popMv c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- `back` 单步：写回进位符进左带、右移一格。 -/
theorem step_back (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .back)) c, L, g, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 .bkShift c, g :: L, headAlph R, R.tail⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .back)) (by decide) c L g R
  have hδ : delta15 (st13 (.p11 (.p10 .back)) c) g
      = (st13 .bkShift c, g, Dir.right) := delta15_back' c g
  simp only [TM.step, hlt, ite_false]
  cases R with
  | nil => simp [TM.move, hδ, realTM15, headAlph]
  | cons b t => simp [TM.move, hδ, realTM15, headAlph]

/-- `bkShift` 单步：带面一格不动，只换状态字（`100+c → 104+c`）。 -/
theorem step_bkShift' (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    realTM15.step (⟨st13 .bkShift c, L, g, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 .bkJoin c, L, g, R⟩ := by
  have hlt := not_halted15 (p := .bkShift) (by decide) c L g R
  have hδ : delta15 (st13 .bkShift c) g = (st13 .bkJoin c, g, Dir.stay) :=
    delta15_bkShift c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- `bkJoin`（`z1`）单步：带面不动，转 `mergeAll`。 -/
theorem step_bkJoin_z1' (g : Alph) (L R : List Alph) :
    realTM15.step (⟨st13 .bkJoin SG.z1, L, g, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, L, g, R⟩ := by
  have hlt := not_halted15 (p := .bkJoin) (by decide) SG.z1 L g R
  have hδ : delta15 (st13 .bkJoin SG.z1) g
      = (st13 (.p11 (.p10 .mergeAll)) SG.z1, g, Dir.stay) := delta15_bkJoin_z1 g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- `bkJoin`（`z0`）单步：带面不动，转 `mergeAny`。 -/
theorem step_bkJoin_z0' (g : Alph) (L R : List Alph) :
    realTM15.step (⟨st13 .bkJoin SG.z0, L, g, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAny)) SG.z0, L, g, R⟩ := by
  have hlt := not_halted15 (p := .bkJoin) (by decide) SG.z0 L g R
  have hδ : delta15 (st13 .bkJoin SG.z0) g
      = (st13 (.p11 (.p10 .mergeAny)) SG.z0, g, Dir.stay) := delta15_bkJoin_z0 g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-! ## §4 辅助：`headAlph`/`tail` 与 `headSym`/`scratch` 的对应 -/

theorem headAlph_map_symOf (s : List SG) : headAlph (s.map symOf) = headSym s := by
  cases s <;> rfl

theorem tail_map_symOf (s : List SG) : (s.map symOf).tail = s.tail.map symOf := by
  cases s <;> rfl

/-! ## §5 六条对齐定理（`step ∘ enc13 = enc13 ∘ 设计步`） -/

/-- **边 1**：`popRd → popMv`。左/右带逐字（`stack.tail` + `blankA`）；
进位字段是**被弹出符** `sgOf (headSym stack)`——这是设计上正确的一步（`back` 要靠它写回），
但**不是**卡面字面写的旧 `c`（见 §6 `popRd_card_gap`）。 -/
theorem popRd_align (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩) =
      enc13 n ⟨sgOf (headSym stk), .p11 (.p10 .popMv), stk.tail, scr⟩ := by
  rw [enc13_popRd, enc13_popMv]
  show realTM15.step
      (⟨st13 (.p11 (.p10 .popRd)) c, stk.tail.map symOf, headSym stk,
        scr.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [step_popRd]

/-- **边 2**：`popMv → back`，逐字。 -/
theorem popMv_align (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .popMv), stk, scr⟩) =
      enc13 n ⟨c, .p11 (.p10 .back), stk, scr⟩ := by
  rw [enc13_popMv, enc13_back]
  show realTM15.step
      (⟨st13 (.p11 (.p10 .popMv)) c, stk.map symOf, blankA,
        scr.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [step_popMv]

/-- **边 3**：`back → bkShift`，逐字（左带多出写回的进位格、头落草稿头）。 -/
theorem back_align (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .back), stk, scr⟩) =
      enc13 n ⟨c, .bkShift, c :: stk, scr⟩ := by
  rw [enc13_back, enc13_bkShift]
  show realTM15.step
      (⟨st13 (.p11 (.p10 .back)) c, stk.map symOf, symOf c,
        scr.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [step_back, headAlph_map_symOf, tail_map_symOf]
  rfl

/-- **边 4**：`bkShift → bkJoin`，带面不动、状态 `104+c`。 -/
theorem bkShift_align (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13 n ⟨c, .bkShift, stk, scr⟩) =
      enc13 n ⟨c, .bkJoin, stk, scr⟩ := by
  rw [enc13_bkShift, enc13_bkJoin]
  show realTM15.step
      (⟨st13 .bkShift c, stk.map symOf, headSym scr,
        scr.tail.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [step_bkShift']

/-- **边 5**：`bkJoin → mergeAll`（τ=`z1`），带面不动、状态 `48+c`。 -/
theorem bkJoin_mergeAll_align (n : ℕ) (stk scr : List SG) :
    realTM15.step (enc13 n ⟨SG.z1, .bkJoin, stk, scr⟩) =
      enc13 n ⟨SG.z1, .p11 (.p10 .mergeAll), stk, scr⟩ := by
  rw [enc13_bkJoin, enc13_mergeAll]
  show realTM15.step
      (⟨st13 .bkJoin SG.z1, stk.map symOf, headSym scr,
        scr.tail.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [step_bkJoin_z1']

/-- **边 6**：`bkJoin → mergeAny`（τ=`z0`），带面不动、状态 `52+c`。 -/
theorem bkJoin_mergeAny_align (n : ℕ) (stk scr : List SG) :
    realTM15.step (enc13 n ⟨SG.z0, .bkJoin, stk, scr⟩) =
      enc13 n ⟨SG.z0, .p11 (.p10 .mergeAny), stk, scr⟩ := by
  rw [enc13_bkJoin, enc13_mergeAny]
  show realTM15.step
      (⟨st13 .bkJoin SG.z0, stk.map symOf, headSym scr,
        scr.tail.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [step_bkJoin_z0']

/-! ## §6 边 1 的卡面字面差项（具体实例：`c = z0`、`stack = [z1, z0]`） -/

/-- 真机落点的进位 = 被弹出符 `z1`（`st13 popMv z1`，状态字 `24+3 = 27`）。 -/
theorem popRd_actual_carry :
    (st13 (.p11 (.p10 .popMv)) (sgOf (headSym [SG.z1, SG.z0]))).val = 27 := by
  decide

/-- 卡面字面（保留旧 `c = z0`）是 `st13 popMv z0`，状态字 `24+2 = 26`。 -/
theorem popRd_card_carry :
    (st13 (.p11 (.p10 .popMv)) SG.z0).val = 26 := by
  decide

/-- **卡面字面差 1 个 `carryIdx`**：`27 ≠ 26`。 -/
theorem popRd_card_gap :
    st13 (.p11 (.p10 .popMv)) SG.z1 ≠ st13 (.p11 (.p10 .popMv)) SG.z0 := by
  decide

/-! ## §7 数字（`#eval` + 定理 + `≠`） -/

#eval (st13 (.p11 (.p10 .popRd)) SG.bl).val
#eval (st13 (.p11 (.p10 .popMv)) SG.bl).val
#eval (st13 (.p11 (.p10 .back)) SG.bl).val
#eval (st13 .bkShift SG.bl).val
#eval (st13 .bkJoin SG.bl).val
#eval (st13 (.p11 (.p10 .mergeAll)) SG.bl).val
#eval (st13 (.p11 (.p10 .mergeAny)) SG.bl).val

/-- `popRd` 状态字 = `20 + carryIdx`。 -/
theorem popRd_val (c : SG) :
    (st13 (.p11 (.p10 .popRd)) c).val = 20 + carryIdx c := rfl

/-- `popMv` 状态字 = `24 + carryIdx`。 -/
theorem popMv_val (c : SG) :
    (st13 (.p11 (.p10 .popMv)) c).val = 24 + carryIdx c := rfl

/-- `back` 状态字 = `28 + carryIdx`。 -/
theorem back_val (c : SG) :
    (st13 (.p11 (.p10 .back)) c).val = 28 + carryIdx c := rfl

/-- `bkShift` 状态字 = `100 + carryIdx`。 -/
theorem bkShift_val (c : SG) : (st13 .bkShift c).val = 100 + carryIdx c := rfl

/-- `bkJoin` 状态字 = `104 + carryIdx`。 -/
theorem bkJoin_val (c : SG) : (st13 .bkJoin c).val = 104 + carryIdx c := rfl

/-- `mergeAll` 状态字 = `48 + carryIdx`。 -/
theorem mergeAll_val (c : SG) :
    (st13 (.p11 (.p10 .mergeAll)) c).val = 48 + carryIdx c := rfl

/-- `mergeAny` 状态字 = `52 + carryIdx`。 -/
theorem mergeAny_val (c : SG) :
    (st13 (.p11 (.p10 .mergeAny)) c).val = 52 + carryIdx c := rfl

/-- **`20 ≠ 24`**：`popRd` 与 `popMv` 永不是同一状态。 -/
theorem popRd_ne_popMv_num : (20 : ℕ) ≠ 24 := by decide

/-- 状态层面同样：`st13 popRd c ≠ st13 popMv c'`。 -/
theorem popRd_ne_popMv_state {c c' : SG} :
    st13 (.p11 (.p10 .popRd)) c ≠ st13 (.p11 (.p10 .popMv)) c' := by
  intro h
  have hv : (st13 (.p11 (.p10 .popRd)) c).val = (st13 (.p11 (.p10 .popMv)) c').val := by
    rw [h]
  rw [popRd_val, popMv_val] at hv
  have h1 := carryIdx_lt c
  have h2 := carryIdx_lt c'
  omega

/-- `48 ≠ 52`：`mergeAll` 与 `mergeAny` 不同状态（同一行的两臂也要分开）。 -/
theorem mergeAll_ne_mergeAny_num : (48 : ℕ) ≠ 52 := by decide

/-! ## §8 公理表 -/

#print axioms delta15_popRd
#print axioms delta15_popMv
#print axioms delta15_bkShift
#print axioms delta15_bkJoin_z1
#print axioms delta15_bkJoin_z0
#print axioms step_popRd
#print axioms step_popMv
#print axioms step_back
#print axioms step_bkShift'
#print axioms step_bkJoin_z1'
#print axioms step_bkJoin_z0'
#print axioms popRd_align
#print axioms popMv_align
#print axioms back_align
#print axioms bkShift_align
#print axioms bkJoin_mergeAll_align
#print axioms bkJoin_mergeAny_align
#print axioms popRd_card_gap
#print axioms popRd_val
#print axioms bkShift_val
#print axioms popRd_ne_popMv_num
#print axioms popRd_ne_popMv_state

end SavitchClearStackAlign
end PvsNP
