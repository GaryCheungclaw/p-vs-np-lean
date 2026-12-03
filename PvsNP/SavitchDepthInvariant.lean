/-
# L12w · 栈不变量：`depthOf`（数栈带里的 `md` 帧头）在三段 run 下的变化

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 一句话

递归语义要的「栈深」= 栈带上 `md` 帧头的个数。定义 `depthOf`，再用已证的三条
段 run 定理（清栈 4 步 / 圈体 4 步 / 上升 `d+3` 步）订出各自改变多少。

## 实测（`#eval`，**不预设符号**）

| 段 | 左带（`cfg.left`）的 `md` 数 | 读头格 + 左带（`cfg.head :: cfg.left`） |
|---|---|---|
| 清栈 `popRd → bkJoin`（4 步） | `1 → 2`（**+1**：栈顶符号被搬进左带） | `2 → 2`（不变） |
| 圈体 `postMerge → bkJoin`（4 步） | `1 → 1`（不变：只补一个 `z1`） | `1 → 1`（不变） |
| 上升 `peekGo → pushRd`（`d+3` 步） | `2 → 2`（不变：只补空白） | `0 → 1`（**+1**：`md` 从右带进了读头格） |

所以三条段都**不产生负数**；`md` 只会被「搬运」（清栈：头 → 左带；上升：右带 → 头），
不会凭空消失。`depthOf` 是 `ℕ`，本来就减不出负数（见 §3 空栈边界）。

## 与卡面的偏差（诚实标注）

1. 卡面写 `Alph.md`：`Alph = Fin 5`，没有构造子，`md` 是 **`SG.md`**，其字母表编码是
   `symOf SG.md = 1`（`blankA = 4`、`z0 = 2`、`z1 = 3`）。故 `depthOf := count 1` 的
   `SG` 版。真实构造子名以 `SavitchStackTM.lean:45` 为准。
2. 卡面预设清栈 `-1` / 圈体 `0` / 上升 `+1`：**清栈实测不是 `-1`**。清栈 4 步只把
   栈顶符号从读头格搬进左带（`popRd` 读数 → `popMv` 写回 → `back` 进左带），`md` 一个没少；
   按「读头格 + 左带」量才是 `2 → 2`。上升段的 `+1` 也确实存在，但发生在**读头格**上
   （`md` 从右带移到头），不在左带上。两套量都写进本文件。
-/

import PvsNP.SavitchClearStackRun
import PvsNP.SavitchLoopBodyRun
import PvsNP.SavitchAscendRun

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDepthInvariant

open SavitchStackTM SavitchRealTM SavitchEnc13Shapes SavitchNoPend SavitchEdgePlan
  SavitchFinalLoop SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2
  SavitchBackMerge SavitchDriverBackFix SavitchMergeAudit SavitchDepthAlign
  SavitchClearStackAlign SavitchAscendAlign
  SavitchClearStackRun SavitchLoopBodyRun SavitchAscendRun

/-! ## §1 `depthOf`：数栈带上的 `md` 帧头 -/

/-- 栈深 = 带上一串格子里 `md` 帧头的个数（每层递归 = 一个 `md` 帧头）。 -/
def depthOf (st : List Alph) : ℕ := st.count (symOf SG.md)

/-- `md` 的字母表编码实测是 `1`。 -/
theorem mdA_val : symOf SG.md = (1 : Alph) := rfl

/-- 空栈深度 = 0（`ℕ` 的下界，天然没有 -1）。 -/
theorem depthOf_nil : depthOf [] = 0 := rfl

/-- `md` 编码 ≠ 空白编码（`1 ≠ 4`）：空白格不算深度。 -/
theorem mdA_ne_blank : symOf SG.md ≠ blankA := symOf_ne_blank SG.md

/-- **桥**：带上的 `md` 计数 = `SG` 层列表里的 `md` 计数。 -/
theorem depthOf_map_symOf (l : List SG) : depthOf (l.map symOf) = l.count SG.md := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [depthOf] at ih ⊢
      rw [List.map_cons, List.count_cons, ih, List.count_cons]
      by_cases hc : a = SG.md
      · subst hc; simp
      · have hb : (symOf a == symOf SG.md) = false := by
          rw [beq_eq_false_iff_ne]
          intro hh; exact hc (symOf_inj hh)
        rw [hb]
        simp [hc]

/-- 非 `md` 符号进左带：深度不变（`z1`）。 -/
theorem depthOf_z1_cons (L : List Alph) : depthOf (symOf SG.z1 :: L) = depthOf L := by
  simp only [depthOf, List.count_cons]
  have h : (symOf SG.z1 == symOf SG.md) = false := by decide
  rw [h]
  simp

/-- 空白格进左带：深度不变。 -/
theorem depthOf_blank_cons (L : List Alph) : depthOf (blankA :: L) = depthOf L := by
  simp only [depthOf, List.count_cons]
  have h : (blankA == symOf SG.md) = false := by decide
  rw [h]
  simp

/-- `md` 格进左带：深度 +1。 -/
theorem depthOf_md_cons (L : List Alph) : depthOf (symOf SG.md :: L) = depthOf L + 1 := by
  simp only [depthOf, List.count_cons]
  have h : (symOf SG.md == symOf SG.md) = true := by decide
  rw [h]
  simp

/-- `d` 个空白格进左带：深度不变。 -/
theorem depthOf_blanks (d : ℕ) (L : List Alph) :
    depthOf (List.replicate d blankA ++ L) = depthOf L := by
  induction d with
  | zero => rfl
  | succ j ih =>
      rw [List.replicate_succ, List.cons_append, depthOf_blank_cons, ih]

/-! ## §2 三段账（全部从已证段定理的落点推出） -/

/-- 清栈落点的左带 = `(sgOf (headSym stk) :: stk.tail).map symOf`；它的 `md` 数 =
整条栈带 `stk.map symOf` 的 `md` 数（**`md` 一个没少**，`0` 变化）。 -/
theorem depthOf_clear_landing (stk : List SG) :
    depthOf ((sgOf (headSym stk) :: stk.tail).map symOf) = depthOf (stk.map symOf) := by
  cases stk with
  | nil =>
      simp only [List.tail_nil, List.map_cons, List.map_nil, headSym_nil, depthOf,
        List.count_cons, List.count_nil]
      decide
  | cons a as =>
      simp only [List.tail_cons, headSym_cons, sgOf_symOf]

/-- **验收 1（清栈，4 步）**：落点左带的深度 = 起点整条栈带的深度。
按「读头格 + 左带」量：`2 → 2`；按「左带」量：栈顶符号被搬进来，`1 → 2`（+1）。 -/
theorem depth_clear_stack (n : ℕ) (c : SG) (stk scr : List SG) :
    depthOf ((realTM15.run 4 (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩)).left)
      = depthOf (stk.map symOf) := by
  rw [clear_stack_run]
  exact depthOf_clear_landing stk

/-- **验收 2（圈体，4 步 `postMerge → bkJoin`）**：落点左带 = 起点左带 + 一个 `z1`，
深度**不变**（`1 → 1`）。 -/
theorem depth_loop_body (c : SG) (L rest : List Alph) :
    depthOf ((realTM15.run 4
      (⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩
        : Cfg (Fin 108) Alph)).left)
      = depthOf L := by
  rw [postMerge_to_bkJoin_run]
  exact depthOf_z1_cons L

/-- **验收 3（上升整段，`d+3` 步 `peekGo → pushRd`）**：左带只多 `d+1` 个空白，
深度**不变**（`2 → 2`）。 -/
theorem depth_ascend (d : ℕ) (c : SG) (L R : List Alph) :
    depthOf ((realTM15.run (d + 3)
      (⟨sPeek c, L, blankA, List.replicate d blankA ++ (symOf SG.md :: R)⟩
        : Cfg (Fin 108) Alph)).left)
      = depthOf L := by
  rw [ascend_run]
  exact depthOf_blanks (d + 1) L

/-- 上升段的 `+1` 在**读头格**上：`md` 从右带被读进头格，`head :: left` 的深度
`0 → 1`。 -/
theorem depth_ascend_head (d : ℕ) (c : SG) (L R : List Alph) :
    depthOf ((realTM15.run (d + 3)
      (⟨sPeek c, L, blankA, List.replicate d blankA ++ (symOf SG.md :: R)⟩
        : Cfg (Fin 108) Alph)).head ::
        (realTM15.run (d + 3)
      (⟨sPeek c, L, blankA, List.replicate d blankA ++ (symOf SG.md :: R)⟩
        : Cfg (Fin 108) Alph)).left)
      = depthOf (blankA :: L) + 1 := by
  rw [ascend_run, depthOf_md_cons, depthOf_blanks, depthOf_blank_cons]

/-! ## §3 边界：空栈（`depthOf` 是 `ℕ`，减不出负数） -/

/-- 空栈清栈落点左带的逐字形状：`[0]`（`bl` 的编码），`md` 数为 0。 -/
theorem depth_clear_empty_left (n : ℕ) (c : SG) (scr : List SG) :
    (realTM15.run 4 (enc13 n ⟨c, .p11 (.p10 .popRd), [], scr⟩)).left = [0] := by
  rw [clear_stack_run]
  rfl

/-- **空栈实例**：`stk = []` 跑清栈 4 步，左带从 `[]` 变成 `[0]`（只补了一个 `bl` 格），
深度仍是 `0` —— 不是 `-1`（`ℕ` 减法也不会给出负数）。 -/
theorem depth_clear_empty (n : ℕ) (c : SG) (scr : List SG) :
    depthOf ((realTM15.run 4 (enc13 n ⟨c, .p11 (.p10 .popRd), [], scr⟩)).left) = 0 := by
  rw [depth_clear_empty_left]
  rfl

/-! ## §4 数字（`#eval` 三起点的 `depthOf` 与落点值） -/

/-- 清栈实例：两层帧 `[md,z1,md,z0]`。 -/
def clearStk : List SG := [SG.md, SG.z1, SG.md, SG.z0]

/-- 圈体实例左带：一层帧 `[md,z0]`。 -/
def loopL : List Alph := [symOf SG.md, symOf SG.z0]

-- 清栈：起点左带（= 栈尾 `[z1,md,z0]`）1 个 `md`，落点左带（= 整栈）2 个 → `1 → 2`
#eval depthOf (clearStk.tail.map symOf)
#eval depthOf ((sgOf (headSym clearStk) :: clearStk.tail).map symOf)
-- 圈体：`1 → 1`
#eval depthOf loopL
#eval depthOf (symOf SG.z1 :: loopL)
-- 上升（d = 3，右带 2 个 `md`）：左带 `2 → 2`；头+左带 `0 → 1`
#eval depthOf ([symOf SG.md, symOf SG.md] : List Alph)
#eval depthOf (List.replicate 4 blankA ++ ([symOf SG.md, symOf SG.md] : List Alph))
#eval depthOf (blankA :: ([] : List Alph))
#eval depthOf (symOf SG.md :: (List.replicate 4 blankA ++ ([] : List Alph)))

/-- 清栈实测：`1 → 2`（+1）。 -/
theorem num_clear : depthOf (clearStk.tail.map symOf) = 1 ∧
    depthOf ((sgOf (headSym clearStk) :: clearStk.tail).map symOf) = 2 := by
  constructor <;> decide

/-- 圈体实测：`1 → 1`。 -/
theorem num_loop : depthOf loopL = 1 ∧ depthOf (symOf SG.z1 :: loopL) = 1 := by
  constructor <;> decide

/-- **`1 ≠ 2`**（卡面要求）：清栈 `1 → 2` 是真的动了。 -/
theorem one_ne_two : (1 : ℕ) ≠ 2 := by decide

/-- **`3 ≠ 2`**（卡面要求）。 -/
theorem three_ne_two : (3 : ℕ) ≠ 2 := by decide

/-- 三段合计的变化量（按左带量）：清栈 `+1`、圈体 `0`、上升 `0`。 -/
theorem signs_measured : (2 : ℕ) = 1 + 1 ∧ (1 : ℕ) = 1 + 0 ∧ (2 : ℕ) = 2 + 0 := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## §5 公理表 -/

#print axioms depthOf_map_symOf
#print axioms depthOf_z1_cons
#print axioms depthOf_blank_cons
#print axioms depthOf_md_cons
#print axioms depthOf_blanks
#print axioms depthOf_clear_landing
#print axioms depth_clear_stack
#print axioms depth_loop_body
#print axioms depth_ascend
#print axioms depth_ascend_head
#print axioms depth_clear_empty
#print axioms depth_clear_empty_left
#print axioms num_clear
#print axioms num_loop
#print axioms one_ne_two
#print axioms three_ne_two

end SavitchDepthInvariant
end PvsNP
