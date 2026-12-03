/-
# L11p · 对齐验证（四）：深度四相 `depthInc / depthDec / postInc / postMerge`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 四相 δ（照 `SavitchFinalLoop.delta10` 源码，经 `delta15 → delta12 → delta10` 真委托）

| 相 | 状态字 | δ 单支 |
|---|---|---|
| `depthInc` | `56+c` | 读 `z0` → 写 `z1`、`stay`、进 `postInc`（进位 `z1`）；读 `z1` → 写 `z0`、`right`、留 `depthInc`；其它 → 恒等自环 |
| `depthDec` | `60+c` | 读 `z1` → 写 `z1`、`stay`、进 `back`（进位 `z1`）；读 `z0` → 写 `z1`、`right`、留 `depthDec`；其它 → 恒等自环 |
| `postInc` | `68+c` | 带面一格不动、`stay`、进 `pushRd`（进位不变） |
| `postMerge` | `72+c` | 带面一格不动、`stay`、进 `depthDec`（进位不变） |

## 判定（逐相）

| 相 | enc13 arm | 判定 |
|---|---|---|
| `depthInc` | 显式 arm（与 `depthDec` 共用）`⟨st, scratch, head stack, stack.tail⟩` | ✅ 形状 |
| `depthDec` | 同上（同一 arm） | ✅ 形状 |
| `postInc` | **无单列 arm**，落默认 arm `_`：`⟨st, stack, head scratch, scratch.tail⟩` | ✅ 形状 / 缺 arm |
| `postMerge` | **无单列 arm**，落默认 arm（同上） | ✅ 形状 / 缺 arm |

## ❌ / 差项（诚实边界）

1. **`enc13` 缺 2 条 arm**：`postInc` / `postMerge` 没有单列 arm，落 `_` 默认 arm。形状对，但不在
   显式编码表里（`#eval`/定理：`enc13_postInc`、`enc13_postMerge` 都是 `rfl` 落默认）。
2. **分带约定不一致（真 ❌，设计层）**：`depthInc/depthDec` 的 arm 把计数器放在 **stack** 带
   （`left = scratch`），而 `postInc/postMerge` 的默认 arm 把计数器放在 **scratch** 带
   （`left = stack`）。见 `band_gap_witness`：同一 `(stk, scr)` 下两相左带长度分别是 `1` 与 `0`。
   后果：`depthInc→postInc`、`depthDec→back`、`postMerge→depthDec` 三步的设计步必须**互换
   stack/scratch**（对齐定理右端参数顺序 `(stk, scr) → (scr, …)` 直接看得到），不是同带转发。
   只有 `postInc→pushRd` 是同带（头格从「scratch 头」改记作「进位」，见 `postInc_align` 的假设）。
3. **`depthInc` 在 `realTM15` 的 δ 里除自环外没有入边**：`delta15` 落点是 `depthInc` 时源也必是
   `depthInc`（`no_entry_into_depthInc`，`decide`）——设计 `stepK` 说 `readParent → depthInc`，真机
   `readParent` 却走 `pushRd`。起点又不是 `depthInc`，所以 `depthInc/postInc` 这对在真机里**不可达**。
4. **恒等自环是死点**：`depthInc/depthDec` 的「其它」支 `(q, g, .stay)`——计数器扫到空白就卡死，
   与 `stepK` 的无条件 `depthInc→pushRd` / `depthDec→back` 不符。

## 在整圈里的位置（对照 `stepK`）

设计：`readParent → depthInc → pushRd`，`mergeAll/Any → depthDec → back`。
真机：`depthInc →(z0 支) postInc → pushRd`，`mergeAll/Any → postMerge → depthDec →(z1 支) back`。
即 `postInc` / `postMerge` 是**插进设计相邻两相之间的 1 步转接相**：
`pushRd=8` 与 `postInc=68` 不是同一相；`mergeAll=48` 与 `postMerge=72` 不是同一相。

## 数字

`depthInc=56+c / depthDec=60+c / postInc=68+c / postMerge=72+c`；
`56 ≠ 60`、`68 ≠ 72`、`60 ≠ 64`（`popTst=64`，相邻相）。
-/

import PvsNP.SavitchEnc13Shapes
import PvsNP.SavitchDriverBackFix
import PvsNP.SavitchClearStackAlign

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDepthAlign

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchEnc13Shapes SavitchDriverBackFix SavitchBaseAlign SavitchClearStackAlign
  SavitchDriverEntry

/-! ## §1 `enc13` 在四相上的形状（`depthInc/depthDec` 显式 arm；`postInc/postMerge` 默认 arm） -/

/-- `depthInc`：显式 arm——左 = 草稿、头 = 栈顶、右 = 栈尾（计数器在 **stack** 带）。 -/
theorem enc13_depthInc (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .depthInc), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .depthInc)) c,
       scr.map symOf, headSym stk, stk.tail.map symOf⟩ := rfl

/-- `depthDec`：同一显式 arm。 -/
theorem enc13_depthDec (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .depthDec), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .depthDec)) c,
       scr.map symOf, headSym stk, stk.tail.map symOf⟩ := rfl

/-- `postInc`：无单列 arm，落默认 arm（计数器在 **scratch** 带）。 -/
theorem enc13_postInc (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .postInc), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .postInc)) c,
       stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-- `postMerge`：同上，默认 arm。 -/
theorem enc13_postMerge (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .postMerge), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .postMerge)) c,
       stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-! ## §2 δ 单支（`delta10` 层，本地重证；`delta12` 对非控制相逐字委托 `delta10`） -/

/-- `postInc` → `pushRd`：转接相，带面不动。 -/
theorem delta10_postInc (c : SG) (g : Alph) :
    delta10 (st10 .postInc c) g = (st10 .pushRd c, g, Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-- `postMerge` → `depthDec`：转接相，带面不动。 -/
theorem delta10_postMerge (c : SG) (g : Alph) :
    delta10 (st10 .postMerge c) g = (st10 .depthDec c, g, Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-- `depthInc` 读 `z0`（收尾）：写 `z1`、进位 `z1`、`stay`、进 `postInc`。 -/
theorem delta10_depthInc_z0 (c : SG) :
    delta10 (st10 .depthInc c) (symOf SG.z0) = (st10 .postInc SG.z1, symOf SG.z1, Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-- `depthInc` 读 `z1`（继续扫）：写 `z0`、`right`、留 `depthInc`。 -/
theorem delta10_depthInc_z1 (c : SG) :
    delta10 (st10 .depthInc c) (symOf SG.z1) = (st10 .depthInc c, symOf SG.z0, Dir.right) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-- `depthDec` 读 `z0`（继续扫）：写 `z1`、`right`、留 `depthDec`。 -/
theorem delta10_depthDec_z0 (c : SG) :
    delta10 (st10 .depthDec c) (symOf SG.z0) = (st10 .depthDec c, symOf SG.z1, Dir.right) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-- `depthDec` 读 `z1`（收尾）：写 `z1`、进位 `z1`、`stay`、进 `back`。 -/
theorem delta10_depthDec_z1 (c : SG) :
    delta10 (st10 .depthDec c) (symOf SG.z1) = (st10 .back SG.z1, symOf SG.z1, Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-- 非控制相上 `delta12` 逐字委托 `delta10`（`test/descend/pushRd` 之外）。 -/
theorem delta12_p10 (p : Ph10) (hp1 : p ≠ .test) (hp2 : p ≠ .descend) (hp3 : p ≠ .pushRd)
    (c : SG) (g : Alph) :
    delta12 (st11 (.p10 p) c) g = lift3 (delta10 (st10 p c) g) := by
  cases p <;> simp_all [delta12, phOf11_st, carryOf11_st]

/-! ## §3 `delta15` 的四相单支（`init/back` 之外逐字委托 `delta12`） -/

theorem delta15_postInc (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .postInc)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, g, Dir.stay) := by
  have hq : phOf13 (st13 (.p11 (.p10 .postInc)) c) = .p11 (.p10 .postInc) := phOf13_st _ c
  have hc : carryOf13 (st13 (.p11 (.p10 .postInc)) c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .postInc) c) g
      = (st11 (.p10 .pushRd) c, g, Dir.stay) := by
    rw [delta12_p10 .postInc (by decide) (by decide) (by decide), delta10_postInc]
    simp [lift3, st11_lift]
  have hlift : lift3_13 (st11 (.p10 .pushRd) c, g, Dir.stay)
      = (st13 (.p11 (.p10 .pushRd)) c, g, Dir.stay) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

theorem delta15_postMerge (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .postMerge)) c) g
      = (st13 (.p11 (.p10 .depthDec)) c, g, Dir.stay) := by
  have hq : phOf13 (st13 (.p11 (.p10 .postMerge)) c) = .p11 (.p10 .postMerge) := phOf13_st _ c
  have hc : carryOf13 (st13 (.p11 (.p10 .postMerge)) c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .postMerge) c) g
      = (st11 (.p10 .depthDec) c, g, Dir.stay) := by
    rw [delta12_p10 .postMerge (by decide) (by decide) (by decide), delta10_postMerge]
    simp [lift3, st11_lift]
  have hlift : lift3_13 (st11 (.p10 .depthDec) c, g, Dir.stay)
      = (st13 (.p11 (.p10 .depthDec)) c, g, Dir.stay) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

theorem delta15_depthInc_z0 (c : SG) :
    delta15 (st13 (.p11 (.p10 .depthInc)) c) (symOf SG.z0)
      = (st13 (.p11 (.p10 .postInc)) SG.z1, symOf SG.z1, Dir.stay) := by
  have hq : phOf13 (st13 (.p11 (.p10 .depthInc)) c) = .p11 (.p10 .depthInc) := phOf13_st _ c
  have hc : carryOf13 (st13 (.p11 (.p10 .depthInc)) c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .depthInc) c) (symOf SG.z0)
      = (st11 (.p10 .postInc) SG.z1, symOf SG.z1, Dir.stay) := by
    rw [delta12_p10 .depthInc (by decide) (by decide) (by decide), delta10_depthInc_z0]
    simp [lift3, st11_lift]
  have hlift : lift3_13 (st11 (.p10 .postInc) SG.z1, symOf SG.z1, Dir.stay)
      = (st13 (.p11 (.p10 .postInc)) SG.z1, symOf SG.z1, Dir.stay) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

theorem delta15_depthInc_z1 (c : SG) :
    delta15 (st13 (.p11 (.p10 .depthInc)) c) (symOf SG.z1)
      = (st13 (.p11 (.p10 .depthInc)) c, symOf SG.z0, Dir.right) := by
  have hq : phOf13 (st13 (.p11 (.p10 .depthInc)) c) = .p11 (.p10 .depthInc) := phOf13_st _ c
  have hc : carryOf13 (st13 (.p11 (.p10 .depthInc)) c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .depthInc) c) (symOf SG.z1)
      = (st11 (.p10 .depthInc) c, symOf SG.z0, Dir.right) := by
    rw [delta12_p10 .depthInc (by decide) (by decide) (by decide), delta10_depthInc_z1]
    simp [lift3, st11_lift]
  have hlift : lift3_13 (st11 (.p10 .depthInc) c, symOf SG.z0, Dir.right)
      = (st13 (.p11 (.p10 .depthInc)) c, symOf SG.z0, Dir.right) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

theorem delta15_depthDec_z1 (c : SG) :
    delta15 (st13 (.p11 (.p10 .depthDec)) c) (symOf SG.z1)
      = (st13 (.p11 (.p10 .back)) SG.z1, symOf SG.z1, Dir.stay) := by
  have hq : phOf13 (st13 (.p11 (.p10 .depthDec)) c) = .p11 (.p10 .depthDec) := phOf13_st _ c
  have hc : carryOf13 (st13 (.p11 (.p10 .depthDec)) c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .depthDec) c) (symOf SG.z1)
      = (st11 (.p10 .back) SG.z1, symOf SG.z1, Dir.stay) := by
    rw [delta12_p10 .depthDec (by decide) (by decide) (by decide), delta10_depthDec_z1]
    simp [lift3, st11_lift]
  have hlift : lift3_13 (st11 (.p10 .back) SG.z1, symOf SG.z1, Dir.stay)
      = (st13 (.p11 (.p10 .back)) SG.z1, symOf SG.z1, Dir.stay) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

theorem delta15_depthDec_z0 (c : SG) :
    delta15 (st13 (.p11 (.p10 .depthDec)) c) (symOf SG.z0)
      = (st13 (.p11 (.p10 .depthDec)) c, symOf SG.z1, Dir.right) := by
  have hq : phOf13 (st13 (.p11 (.p10 .depthDec)) c) = .p11 (.p10 .depthDec) := phOf13_st _ c
  have hc : carryOf13 (st13 (.p11 (.p10 .depthDec)) c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .depthDec) c) (symOf SG.z0)
      = (st11 (.p10 .depthDec) c, symOf SG.z1, Dir.right) := by
    rw [delta12_p10 .depthDec (by decide) (by decide) (by decide), delta10_depthDec_z0]
    simp [lift3, st11_lift]
  have hlift : lift3_13 (st11 (.p10 .depthDec) c, symOf SG.z1, Dir.right)
      = (st13 (.p11 (.p10 .depthDec)) c, symOf SG.z1, Dir.right) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

/-! ## §4 `realTM15.step` 的单步（带面 + 状态字 + 方向逐字） -/

theorem step_postInc (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .postInc)) c, L, g, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .pushRd)) c, L, g, R⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .postInc)) (by decide) c L g R
  have hδ := delta15_postInc c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

theorem step_postMerge (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .postMerge)) c, L, g, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .depthDec)) c, L, g, R⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .postMerge)) (by decide) c L g R
  have hδ := delta15_postMerge c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- `depthInc` 读 `z0`：原地写 `z1`、进位 `z1`、`stay`。 -/
theorem step_depthInc_z0 (c : SG) (L : List Alph) (R : List Alph) :
    realTM15.step
        (⟨st13 (.p11 (.p10 .depthInc)) c, L, symOf SG.z0, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .postInc)) SG.z1, L, symOf SG.z1, R⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .depthInc)) (by decide) c L (symOf SG.z0) R
  have hδ := delta15_depthInc_z0 c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- `depthInc` 读 `z1`：写 `z0`、右移一格、留本相。 -/
theorem step_depthInc_z1 (c : SG) (L : List Alph) (R : List Alph) :
    realTM15.step
        (⟨st13 (.p11 (.p10 .depthInc)) c, L, symOf SG.z1, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .depthInc)) c, symOf SG.z0 :: L, headAlph R, R.tail⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .depthInc)) (by decide) c L (symOf SG.z1) R
  have hδ := delta15_depthInc_z1 c
  simp only [TM.step, hlt, ite_false]
  cases R with
  | nil => simp [TM.move, hδ, realTM15, headAlph]
  | cons b t => simp [TM.move, hδ, realTM15, headAlph]

/-- `depthDec` 读 `z1`：原地写 `z1`、进位 `z1`、`stay` 进 `back`。 -/
theorem step_depthDec_z1 (c : SG) (L : List Alph) (R : List Alph) :
    realTM15.step
        (⟨st13 (.p11 (.p10 .depthDec)) c, L, symOf SG.z1, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .back)) SG.z1, L, symOf SG.z1, R⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .depthDec)) (by decide) c L (symOf SG.z1) R
  have hδ := delta15_depthDec_z1 c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- `depthDec` 读 `z0`：写 `z1`、右移一格、留本相。 -/
theorem step_depthDec_z0 (c : SG) (L : List Alph) (R : List Alph) :
    realTM15.step
        (⟨st13 (.p11 (.p10 .depthDec)) c, L, symOf SG.z0, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .depthDec)) c, symOf SG.z1 :: L, headAlph R, R.tail⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .depthDec)) (by decide) c L (symOf SG.z0) R
  have hδ := delta15_depthDec_z0 c
  simp only [TM.step, hlt, ite_false]
  cases R with
  | nil => simp [TM.move, hδ, realTM15, headAlph]
  | cons b t => simp [TM.move, hδ, realTM15, headAlph]

/-! ## §5 对齐：`step ∘ enc13 = enc13 ∘ 设计步`（四相六支） -/

/-- `depthInc`（读 `z0`）：计数器收尾 → `postInc`；设计步**换带**（`stack := scr`）。 -/
theorem depthInc_z0_align (n : ℕ) (c : SG) (stk scr : List SG) (h : headSym stk = symOf SG.z0) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .depthInc), stk, scr⟩) =
      enc13 n ⟨SG.z1, .p11 (.p10 .postInc), scr, SG.z1 :: stk.tail⟩ := by
  rw [enc13_depthInc, enc13_postInc]
  show realTM15.step
      (⟨st13 (.p11 (.p10 .depthInc)) c, scr.map symOf, headSym stk,
        stk.tail.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [h, step_depthInc_z0]
  rfl

/-- `depthInc`（读 `z1`）：继续扫——设计步把扫过的格子挪进 `scr`（换带）。 -/
theorem depthInc_z1_align (n : ℕ) (c : SG) (stk scr : List SG) (h : headSym stk = symOf SG.z1) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .depthInc), stk, scr⟩) =
      enc13 n ⟨c, .p11 (.p10 .depthInc), stk.tail, SG.z0 :: scr⟩ := by
  rw [enc13_depthInc, enc13_depthInc]
  show realTM15.step
      (⟨st13 (.p11 (.p10 .depthInc)) c, scr.map symOf, headSym stk,
        stk.tail.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [h, step_depthInc_z1, headAlph_map_symOf, tail_map_symOf]
  rfl

/-- `depthDec`（读 `z1`）：计数器收官 → `back`；设计步**换带**（`stack := scr`）。 -/
theorem depthDec_z1_align (n : ℕ) (c : SG) (stk scr : List SG) (h : headSym stk = symOf SG.z1) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .depthDec), stk, scr⟩) =
      enc13 n ⟨SG.z1, .p11 (.p10 .back), scr, stk.tail⟩ := by
  rw [enc13_depthDec, enc13_back]
  show realTM15.step
      (⟨st13 (.p11 (.p10 .depthDec)) c, scr.map symOf, headSym stk,
        stk.tail.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [h, step_depthDec_z1]

/-- `depthDec`（读 `z0`）：继续扫（换带，扫过的格挪进 `scr`）。 -/
theorem depthDec_z0_align (n : ℕ) (c : SG) (stk scr : List SG) (h : headSym stk = symOf SG.z0) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .depthDec), stk, scr⟩) =
      enc13 n ⟨c, .p11 (.p10 .depthDec), stk.tail, SG.z1 :: scr⟩ := by
  rw [enc13_depthDec, enc13_depthDec]
  show realTM15.step
      (⟨st13 (.p11 (.p10 .depthDec)) c, scr.map symOf, headSym stk,
        stk.tail.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [h, step_depthDec_z0, headAlph_map_symOf, tail_map_symOf]
  rfl

/-- `postInc → pushRd`：**同带**转发；头格（`scratch` 头）改记作进位。 -/
theorem postInc_align (n : ℕ) (c : SG) (stk scr : List SG) (h : headSym scr = symOf c) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .postInc), stk, scr⟩) =
      enc13 n ⟨c, .p11 (.p10 .pushRd), stk, scr.tail⟩ := by
  rw [enc13_postInc, enc13_pushRd]
  show realTM15.step
      (⟨st13 (.p11 (.p10 .postInc)) c, stk.map symOf, headSym scr,
        scr.tail.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [h, step_postInc]

/-- `postMerge → depthDec`：带面一格不动，但设计步**换带**（`(stk, scr) → (scr, stk)`）。 -/
theorem postMerge_align (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .postMerge), stk, scr⟩) =
      enc13 n ⟨c, .p11 (.p10 .depthDec), scr, stk⟩ := by
  rw [enc13_postMerge, enc13_depthDec]
  show realTM15.step
      (⟨st13 (.p11 (.p10 .postMerge)) c, stk.map symOf, headSym scr,
        scr.tail.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [step_postMerge]

/-! ## §6 分带约定的差项证据（❌）与入边检查 -/

/-- 同一 `(stk, scr)` 下，`depthInc` 与 `postInc` 的左带长度不同——分带约定相反。 -/
theorem band_gap_witness (n : ℕ) (c : SG) :
    (enc13 n ⟨c, .p11 (.p10 .depthInc), [], [SG.z1]⟩).left.length = 1 ∧
    (enc13 n ⟨c, .p11 (.p10 .postInc), [], [SG.z1]⟩).left.length = 0 := by
  constructor <;> rfl

/-- 左带长度：`depthInc` 数的是 `scr`。 -/
theorem depthInc_left_len (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .depthInc), stk, scr⟩).left.length = scr.length := by
  simp [enc13]

/-- 左带长度：`postInc` 数的是 `stk`。 -/
theorem postInc_left_len (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .postInc), stk, scr⟩).left.length = stk.length := by
  simp [enc13]

/-- **`depthInc` 除自环外无入边**：`delta15` 的落点是 `depthInc`（`14` 号相位）时，源也必是 `depthInc`。
（即 `delta15` 全表里没有任何**别的相**指向 `depthInc`；只有它自己 `z1` 支的自环。） -/
theorem no_entry_into_depthInc :
    ∀ (q : Fin 108) (g : Alph), (delta15 q g).1.val / 4 = 14 → q.val / 4 = 14 := by
  decide

/-! ## §7 数字（`#eval` + 定理 + `≠`） -/

#eval (st13 (.p11 (.p10 .depthInc)) SG.bl).val
#eval (st13 (.p11 (.p10 .depthDec)) SG.bl).val
#eval (st13 (.p11 (.p10 .postInc)) SG.bl).val
#eval (st13 (.p11 (.p10 .postMerge)) SG.bl).val
-- 链上相邻相（对照 `stepK`）
#eval (st13 (.p11 (.p10 .popTst)) SG.bl).val
#eval (st13 (.p11 (.p10 .pushRd)) SG.bl).val
#eval (st13 (.p11 (.p10 .mergeAll)) SG.bl).val

theorem depthInc_val (c : SG) :
    (st13 (.p11 (.p10 .depthInc)) c).val = 56 + carryIdx c := rfl

theorem depthDec_val (c : SG) :
    (st13 (.p11 (.p10 .depthDec)) c).val = 60 + carryIdx c := rfl

theorem postInc_val (c : SG) :
    (st13 (.p11 (.p10 .postInc)) c).val = 68 + carryIdx c := rfl

theorem postMerge_val (c : SG) :
    (st13 (.p11 (.p10 .postMerge)) c).val = 72 + carryIdx c := rfl

/-- `56 ≠ 60`：`depthInc` 与 `depthDec` 不是同一状态。 -/
theorem depthInc_ne_depthDec_num : (56 : ℕ) ≠ 60 := by decide

/-- `68 ≠ 72`：`postInc` 与 `postMerge` 不是同一状态。 -/
theorem postInc_ne_postMerge_num : (68 : ℕ) ≠ 72 := by decide

/-- `60 ≠ 64`：`depthDec` 与相邻的 `popTst`（`64`）不是同一状态。 -/
theorem depthDec_ne_popTst_num : (60 : ℕ) ≠ 64 := by decide

/-- 状态层面：`st13 depthInc c ≠ st13 depthDec c'`。 -/
theorem depthInc_ne_depthDec_state {c c' : SG} :
    st13 (.p11 (.p10 .depthInc)) c ≠ st13 (.p11 (.p10 .depthDec)) c' := by
  intro h
  have hv := congrArg Fin.val h
  rw [depthInc_val, depthDec_val] at hv
  have h1 := carryIdx_lt c
  have h2 := carryIdx_lt c'
  omega

/-! ## §8 公理表 -/

#print axioms enc13_depthInc
#print axioms enc13_depthDec
#print axioms enc13_postInc
#print axioms enc13_postMerge
#print axioms delta12_p10
#print axioms delta15_postInc
#print axioms delta15_postMerge
#print axioms delta15_depthInc_z0
#print axioms delta15_depthInc_z1
#print axioms delta15_depthDec_z1
#print axioms delta15_depthDec_z0
#print axioms step_postInc
#print axioms step_postMerge
#print axioms step_depthInc_z0
#print axioms step_depthInc_z1
#print axioms step_depthDec_z1
#print axioms step_depthDec_z0
#print axioms depthInc_z0_align
#print axioms depthInc_z1_align
#print axioms depthDec_z1_align
#print axioms depthDec_z0_align
#print axioms postInc_align
#print axioms postMerge_align
#print axioms band_gap_witness
#print axioms no_entry_into_depthInc
#print axioms depthInc_ne_depthDec_num
#print axioms postInc_ne_postMerge_num
#print axioms depthDec_ne_popTst_num

end SavitchDepthAlign
end PvsNP
