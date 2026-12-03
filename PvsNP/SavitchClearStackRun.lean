/-
# L11q · 第二处 run 级：清栈 4 步合成（`popRd → popMv → back → bkShift → bkJoin`）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 一句话

L11m 的四条单步对齐**串成一条 run 定理**（第一次「跑起来」）：

`run 4 (enc13 ⟨c, popRd, stk, scr⟩) = enc13 ⟨sgOf (headSym stk), bkJoin,
                                  sgOf (headSym stk) :: stk.tail, scr⟩`

即：读出栈顶符号（进位）→ 写回原位 → 左带补回读到的符号 → 落到 `bkJoin`（状态字 `104+c'`）。

## 与卡片的偏差（诚实标注）

1. 卡片第 3 项要求与 `realTM15p` 对比（L11d 的 `postPush` 布局修正）。但本卡硬规矩
   「只 import `SavitchClearStackAlign` + `SavitchDriverBackFix`」，而 `realTM15p` 定义在
   `SavitchPopAlignFix`（不在 import 闭包内）→ **不可达**。退用闭包内可用的 **`realTM14`**
   （`back` 边未修的同布局旧机）实测：结论 **`≠`**（见 §4，差 24 = L11f 记录的那个 24）。
   因此「清栈段不受 **postPush** 布局修正影响」只用**相位定理**说（§5：4 步经过的相位
   全 ≠ `.p11 .postPush`，配 L11i 的 `elsewhere` 即得），不用 `#eval` 假称。
2. 卡片示例 `104 ≠ 20`：`104` 只在进位为 `bl`（空栈）时成立；本卡实例 `stack=[z1,z0]`
   的实测终值是 `104 + 3 = 107`（`z1` 的进位号 3），故给的是 **`107 ≠ 20`**。
-/

import PvsNP.SavitchClearStackAlign
import PvsNP.SavitchDriverBackFix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchClearStackRun

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchEnc13Shapes SavitchDriverBackFix SavitchDriverEntry SavitchClearStackAlign

/-! ## §1 清栈 4 步（逐步合成，`run 1 / 2 / 3 / 4`） -/

/-- 第 1 步（`popRd`）：擦头格、进位 := 读到的栈顶符、`stay`。 -/
theorem clear_stack_run1 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.run 1 (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩) =
      enc13 n ⟨sgOf (headSym stk), .p11 (.p10 .popMv), stk.tail, scr⟩ := by
  simpa only [TM.run] using popRd_align n c stk scr

/-- 第 2 步（`popMv`）：把进位符写回头格、`stay`。 -/
theorem clear_stack_run2 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.run 2 (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩) =
      enc13 n ⟨sgOf (headSym stk), .p11 (.p10 .back), stk.tail, scr⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add realTM15 1 1, clear_stack_run1]
  simpa only [TM.run] using popMv_align n (sgOf (headSym stk)) stk.tail scr

/-- 第 3 步（`back`）：左带补回读到的符号、右移一格（头落草稿头）。 -/
theorem clear_stack_run3 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.run 3 (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩) =
      enc13 n ⟨sgOf (headSym stk), .bkShift,
        sgOf (headSym stk) :: stk.tail, scr⟩ := by
  rw [show 3 = 2 + 1 from rfl, TM.run_add realTM15 2 1, clear_stack_run2]
  simpa only [TM.run] using
    back_align n (sgOf (headSym stk)) stk.tail scr

/-- **主验收：清栈 4 步合成**（`popRd → popMv → back → bkShift → bkJoin`）。 -/
theorem clear_stack_run (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.run 4 (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩) =
      enc13 n ⟨sgOf (headSym stk), .bkJoin,
        sgOf (headSym stk) :: stk.tail, scr⟩ := by
  rw [show 4 = 3 + 1 from rfl, TM.run_add realTM15 3 1, clear_stack_run3]
  simpa only [TM.run] using
    bkShift_align n (sgOf (headSym stk)) (sgOf (headSym stk) :: stk.tail) scr

/-! ## §2 `#eval` 具体实例（`n=4`、`stack=[z1,z0]`、`scratch=[z1]`） -/

/-- 实例入口构型（进位 `bl`）。 -/
def testCfg : Cfg (Fin 108) Alph :=
  enc13 4 ⟨SG.bl, .p11 (.p10 .popRd), [SG.z1, SG.z0], [SG.z1]⟩

-- 入口（run 0）状态字 = `20 + 0 = 20`
#eval (realTM15.run 0 testCfg).state.val
-- 4 步后状态字 = `104 + 3 = 107`（进位被换成读到的 `z1`）
#eval (realTM15.run 4 testCfg).state.val
-- 4 步后左带 = 读到的 `z1` 被补回：[3, 2]
#eval (realTM15.run 4 testCfg).left
-- 4 步后头格/右带：落在草稿头 `[z1]` 的头、尾为空
#eval (realTM15.run 4 testCfg).head
#eval (realTM15.run 4 testCfg).right
-- 4 步后相位 = bkJoin
#eval (phOf13 (realTM15.run 4 testCfg).state)

/-- 实例：4 步后状态字确实是 `107`（`107 ≠ 20`）。 -/
theorem test_run4_state_val : (realTM15.run 4 testCfg).state.val = 107 := by
  decide

/-- 实例：4 步后左带是 `[3, 2]`（`z1` 被 `back` 写回）。 -/
theorem test_run4_left : (realTM15.run 4 testCfg).left = [3, 2] := by
  decide

/-- 实例：入口状态字是 `20`。 -/
theorem test_run0_state_val : (realTM15.run 0 testCfg).state.val = 20 := by
  decide

/-- **`20 ≠ 107`**：同一实例 `run 0` 与 `run 4` 的状态字不同（真跑了 4 步）。 -/
theorem test_gap_ne :
    (realTM15.run 0 testCfg).state.val ≠ (realTM15.run 4 testCfg).state.val := by
  rw [test_run0_state_val, test_run4_state_val]; decide

/-- 状态层面同一条 `≠`。 -/
theorem test_state_ne :
    (realTM15.run 0 testCfg).state ≠ (realTM15.run 4 testCfg).state := by
  intro h
  exact test_gap_ne (congrArg (fun q : Fin 108 => q.val) h)

/-! ## §3 数字（对 `clear_stack_run` 的四段状态字） -/

/-- `popRd=20+c / popMv=24+c' / back=28+c' / bkShift=100+c' / bkJoin=104+c'` 中的
五段字面差：`20 ≠ 24`、`24 ≠ 28`、`28 ≠ 100`、`100 ≠ 104`、`20 ≠ 104`。 -/
theorem popRd_ne_popMv_num : (20 : ℕ) ≠ 24 := by decide
theorem popMv_ne_back_num : (24 : ℕ) ≠ 28 := by decide
theorem back_ne_bkShift_num : (28 : ℕ) ≠ 100 := by decide
theorem bkShift_ne_bkJoin_num : (100 : ℕ) ≠ 104 := by decide
/-- **`20 ≠ 104`**（卡面要求）。 -/
theorem popRd_ne_bkJoin_num : (20 : ℕ) ≠ 104 := by decide

/-! ## §4 回头验 L11d / L11f 缺口：同一测试用 `realTM14`（`back` 未修）跑 4 步 -/

-- `realTM14`（`back` 未修）4 步后状态字：落 Ph10 的 `bkShift/bkJoin`（`76/80 + c`）
#eval (realTM14.run 4 testCfg).state.val
#eval (phOf13 (realTM14.run 4 testCfg).state)

/-- 未修机 `realTM14` 跑 4 步的状态字（实测值，见上面 `#eval`）。 -/
theorem test_run4_val_14 : (realTM14.run 4 testCfg).state.val = 83 := by
  decide

/-- **`≠`（按实测）**：`realTM14` 与 `realTM15` 的清栈 4 步终态不同——
`back` 边修正是清栈段**内部**的一条边，故清栈段受它影响（`83 ≠ 107`）。 -/
theorem run4_14_ne_15 : (realTM14.run 4 testCfg).state ≠ (realTM15.run 4 testCfg).state := by
  intro h
  have hv : (realTM14.run 4 testCfg).state.val = (realTM15.run 4 testCfg).state.val :=
    congrArg (fun q : Fin 108 => q.val) h
  rw [test_run4_val_14, test_run4_state_val] at hv
  exact absurd hv (by decide)

/-! ## §5 清栈 4 步永不经过 `postPush` 一臂（这才是「不受 L11d 布局修正影响」的内容） -/

/-- 4 步经过的五个相位（`popRd → popMv → back → bkShift → bkJoin`）**全不是**
`.p11 .postPush`；配 L11i 的 `delta15p_eq_delta15_elsewhere`（本包不可 import，
故只以定理形式陈述前置条件）即得两机清栈段一致。 -/
theorem clear_stack_off_postPush (c c' : SG) :
    phOf13 (st13 (.p11 (.p10 .popRd)) c) ≠ .p11 .postPush ∧
    phOf13 (st13 (.p11 (.p10 .popMv)) c) ≠ .p11 .postPush ∧
    phOf13 (st13 (.p11 (.p10 .back)) c) ≠ .p11 .postPush ∧
    phOf13 (st13 (.p11 (.p10 .popMv)) c') ≠ .p11 .postPush ∧
    phOf13 (st13 .bkShift c') ≠ .p11 .postPush ∧
    phOf13 (st13 .bkJoin c') ≠ .p11 .postPush := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [phOf13_st] <;> decide

/-! ## §6 公理表 -/

#print axioms clear_stack_run1
#print axioms clear_stack_run2
#print axioms clear_stack_run3
#print axioms clear_stack_run
#print axioms test_run4_state_val
#print axioms test_run4_left
#print axioms test_gap_ne
#print axioms test_state_ne
#print axioms run4_14_ne_15
#print axioms clear_stack_off_postPush
#print axioms popRd_ne_bkJoin_num

end SavitchClearStackRun
end PvsNP
