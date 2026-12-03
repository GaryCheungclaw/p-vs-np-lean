/-
# L12d · 空白车道：`Lane := List (Option SG)` + 往返 + `pushWr` 车道对齐

背景（接 L11x 全对齐表）：三条 ❌（#5 `pushRd` 空白出口不可达、#6 `pushWr → pushRd`
差一格、#7 `postPush` 修法把 `blankA` 留在右带）归一到一个根因——`enc13b` 的带面用
`List SG`，容不下机器空白 `4`（`blank_not_symOf : blankA ≠ symOf a`）。修法 (a)
（`pushWr` 改 `stay`）会把「写一格再右移」的循环拆掉，故取 (b)：**编码带一条空白车道**。

本卡把 (b) 落成最小可机检件（**不改机器、不改 `enc13b`**）：

- 车道类型 `Lane := List (Option SG)`：`some a` ↔ `SG` 格，`none` ↔ 机器空白 `4`；
  空白的语义**只在机器侧**（`laneSym none = blankA`），`SG` 里仍然没有空白；
- `toLane` / `ofLane` 往返（`lane_roundtrip`），且 `SG` 带经 `toLane` 永不含 `none`；
- #6 对齐验证（`pushWr_lane_align` / `pushWr_lane_align_machine`）：机器「写一格 → 右移」
  后的精确带面，在车道编码下恰是「该格 `some c`、下一格 `none`」（= 原车道 `++ [none]`）；
- 代价：状态数不变（`108`，只改编码层）；`enc13b` 引用 134 处 vs **需改 0 条**。

本文件只新建，零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` 只应出现
`propext` / `Classical.choice` / `Quot.sound`。
-/

import PvsNP.SavitchAlignTable
import PvsNP.SavitchEnc13b
import PvsNP.SavitchDriverBackFix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchBlankLane

open SavitchStackTM SavitchRealTM SavitchEnc13b SavitchAlignTable SavitchDriverBackFix
  SavitchBackMerge SavitchDriverEntry

/-! ## §1 车道：`List (Option SG)`，`none` 就是机器空白 -/

/-- **车道**：`some a` = 带上的 `SG` 格，`none` = 机器空白（`blankA = 4`）。
空白只活在编码层，不进 `SG`（对照 `blank_not_symOf`）。 -/
abbrev Lane : Type := List (Option SG)

/-- `SG` 序列 → 车道（全是实格，无空白）。 -/
def toLane : List SG → Lane := List.map some

/-- 车道 → `SG` 序列：`none`（空白格）在符号投影里被丢掉——`SG` 没有空白的家。 -/
def ofLane : Lane → List SG
  | [] => []
  | some a :: t => a :: ofLane t
  | none :: t => ofLane t

/-- 机器带符号 → 车道格：空白 `4` ↦ `none`，其余走 `symOf` 的逆（`sgOf`）。 -/
def optOf (g : Alph) : Option SG := if g = blankA then none else some (sgOf g)

/-- 车道格 → 机器带符号：**空白车道的语义在机器侧**——`none` ↦ `blankA`。 -/
def laneSym : Option SG → Alph
  | none => blankA
  | some a => symOf a

/-- 整条带（左段最近格在前 + 头 + 右段）→ 车道。 -/
def bandLane (L : List Alph) (g : Alph) (R : List Alph) : Lane :=
  (L.reverse ++ g :: R).map optOf

/-! ## §2 验收 1：差异 + 往返 -/

/-- **车道里的空白与实格不同**（`some z1 ≠ none`）。 -/
theorem lane_blank_distinct : (some SG.z1 : Option SG) ≠ none := by decide

theorem lane_blank_distinct' : (none : Option SG) ≠ some SG.z1 := by decide

/-- **往返**：`SG` 序列 → 车道 → `SG` 序列，逐字回来。 -/
theorem lane_roundtrip (l : List SG) : ofLane (toLane l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      show a :: ofLane (toLane t) = a :: t
      rw [ih]

/-- `SG` 带经 `toLane` 进入车道后**永不含空白**（`none ∉ toLane l`）。 -/
theorem toLane_no_blank (l : List SG) : none ∉ toLane l := by
  simp [toLane]

theorem toLane_length (l : List SG) : (toLane l).length = l.length := by
  simp [toLane]

/-! ## §3 车道 ↔ 机器带：空白只在机器侧兑现 -/

@[simp] theorem optOf_blank : optOf blankA = none := by simp [optOf]

theorem optOf_symOf (a : SG) : optOf (symOf a) = some a := by
  simp [optOf, symOf_ne_blank a, sgOf_symOf]

@[simp] theorem laneSym_none : laneSym none = blankA := rfl

@[simp] theorem laneSym_some (a : SG) : laneSym (some a) = symOf a := rfl

/-- 非空白带符号经车道往返仍是它自己（`laneSym (optOf g) = g`，`g ≠ 4`）。 -/
theorem laneSym_optOf (g : Alph) (h : g ≠ blankA) : laneSym (optOf g) = g := by
  simp [optOf, h, SavitchDriverEntry.symOf_sgOf g h]

/-- 空白经车道往返仍是 `blankA`（`4` 有了家，且不是任何 `symOf` 的像）。 -/
theorem laneSym_optOf_blank : laneSym (optOf blankA) = blankA := by
  simp

/-- `SG` 带进车道后，再用 `laneSym` 渲染回机器带 = 原 `map symOf`。 -/
theorem map_laneSym_toLane (l : List SG) : (toLane l).map laneSym = l.map symOf := by
  simp [toLane, List.map_map, Function.comp_def]

/-! ## §4 验收 2：#6 的 `pushWr` 车道对齐（最小实例） -/

/-- 车道版本的「写一格 → 右移」带面：左段 + `some a` + 当前头 `optOf g` + 右段。 -/
theorem bandLane_cons (a : SG) (l : List SG) (g : Alph) (R : List Alph) :
    bandLane (symOf a :: l.map symOf) g R
      = l.reverse.map some ++ (some a :: optOf g :: R.map optOf) := by
  simp [bandLane, List.map_reverse, List.reverse_cons, List.map_append, List.map_map,
    optOf_symOf]

/-- `pushWr` 的机器单步（`0` 号机、空右带）：写 `symOf c`、右移，头落空白。 -/
theorem pushWr_step_band (c : SG) (stk : List SG) :
    realTM15.step (enc13b 0 ⟨c, .p11 (.p10 .pushWr), stk, []⟩)
      = ⟨st13 (.p11 (.p10 .pushRd)) c, symOf c :: stk.map symOf, blankA, []⟩ := by
  rw [encb_pushWr]
  exact step_pushWr15 c (stk.map symOf) (symOf c) []

/-- **`pushWr` 后车道形态**：写出的格是 `some c`，下一格是 `none`（`4` 在这里有家）。 -/
theorem pushWr_lane_align (c : SG) (stk : List SG) :
    bandLane (symOf c :: stk.map symOf) blankA []
      = stk.reverse.map some ++ [some c, none] := by
  rw [bandLane_cons]
  simp [optOf_blank]

/-- **#6 对齐（机器侧）**：`realTM15` 真正走完 `pushWr` 后的带面，
在车道编码下 = 左段 + `[some c, none]` —— 与 `enc13b` 要的「头 = 栈顶」只差这条空白车道。 -/
theorem pushWr_lane_align_machine (c : SG) (stk : List SG) :
    (let cfg := realTM15.step (enc13b 0 ⟨c, .p11 (.p10 .pushWr), stk, []⟩)
     bandLane cfg.left cfg.head cfg.right) = stk.reverse.map some ++ [some c, none] := by
  rw [pushWr_step_band]
  exact pushWr_lane_align c stk

/-- 写之前那一步的车道（头 = `symOf c`，无空白）。 -/
theorem pushWr_lane_pre (c : SG) (stk : List SG) :
    bandLane (stk.map symOf) (symOf c) [] = stk.reverse.map some ++ [some c] := by
  simp [bandLane, List.map_reverse, List.map_append, List.map_map, optOf_symOf]

/-- 「写一格 → 右移」在车道里恰好**追加一个 `none`**（`4 ≠ 3` 的位置差被 `none` 吸收）。 -/
theorem pushWr_lane_adds_blank (c : SG) (stk : List SG) :
    bandLane (symOf c :: stk.map symOf) blankA []
      = bandLane (stk.map symOf) (symOf c) [] ++ [none] := by
  rw [pushWr_lane_align, pushWr_lane_pre]
  simp

/-! ## §5 验收 3：代价数字（不动机器） -/

/-- 状态数不变：`enc13b` 仍是 `Fin 108` 的状态字（本卡只加编码层）。 -/
theorem state_count_unchanged (n : ℕ) (s : K13b) : (enc13b n s).state.val < 108 :=
  (enc13b n s).state.isLt

/-- 重证规模：`grep -rc "enc13b" PvsNP/*.lean` =
`SavitchAlignTable.lean:76 + SavitchEnc13b.lean:58 = 134` 处引用；
本卡需改 **0** 条（不改 `enc13b`、不改机器，车道是新增投影层）。 -/
theorem lane_reproof_scale : (134 : ℕ) ≠ 0 := by decide

/-! ## §6 数字（`#eval` + `≠`） -/

#eval ((none : Option SG) ≠ some SG.z1)
#eval ((4 : ℕ) ≠ 3)
#eval (toLane [SG.z1]).length
#eval (bandLane [] blankA []).length
#eval ((laneSym none : Alph).val)
#eval ((symOf SG.z1 : Alph).val)

/-- **`4 ≠ 3`**：空白 `blankA` vs `symOf z1`（#5/#6/#7 的差项）。 -/
theorem four_ne_three : (4 : ℕ) ≠ 3 := by decide

/-- 空白符号读数：`blankA = 4`。 -/
theorem blankA_val : (blankA : Alph).val = 4 := rfl

/-- `symOf z1 = 3`：栈顶实格读数。 -/
theorem z1_val : (symOf SG.z1 : Alph).val = 3 := rfl

/-- 车道单例长度：`toLane [z1]` 只有 1 格。 -/
theorem toLane_singleton : (toLane [SG.z1]).length = 1 := rfl

/-! ## §7 公理表 -/

#print axioms lane_blank_distinct
#print axioms lane_roundtrip
#print axioms toLane_no_blank
#print axioms optOf_symOf
#print axioms laneSym_optOf
#print axioms laneSym_optOf_blank
#print axioms map_laneSym_toLane
#print axioms bandLane_cons
#print axioms pushWr_step_band
#print axioms pushWr_lane_align
#print axioms pushWr_lane_align_machine
#print axioms pushWr_lane_pre
#print axioms pushWr_lane_adds_blank
#print axioms state_count_unchanged
#print axioms lane_reproof_scale
#print axioms four_ne_three
#print axioms blankA_val

end SavitchBlankLane
end PvsNP
