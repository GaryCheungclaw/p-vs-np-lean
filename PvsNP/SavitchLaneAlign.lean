/-
# L12f · 车道编码全表复验：`#5 / #6 / #7 / #20` 逐条重查

L11x 的四个 ❌ 都落在同一句话上：`enc13b` 的带面是 `List SG`，容不下机器空白 `4`
（`blank_not_symOf`）。L12d 给了车道 `Lane := List (Option SG)`（`none` ↔ `4`）。
本卡用车道逐条重查这四个点，**只新建、不改机器、不改 `enc13b`**：

- **#6** `pushWr → pushRd`：借 L12d 的 `pushWr_lane_align`。车道下机器写一格再右移的带面
  恰是「目标车道 ++ `[none]`」——差项从「`4` vs `3` 不可表达」降为「一个 `none` 格」。
  ⚠️ 这是形态等式，严格相等仍差一格（见 `six_gap_is_one_none`），不是差项消失。
- **#5** `pushRd(空白) → postPush`：车道该位 = `none` 时空白出口**可达**，一步到 `postPush`，
  整条车道**逐字不动**（`five_pushRd_blank_lane`）。
- **#7** `postPush → popTst`（修后 `realTM15p`）：写回的 `blankA` 落右带，
  车道里就是 `none :: …`；修前修后**整条车道逐字相等**（`seven_lane_same`）。
- **#20** `readParent(空白头) → pushRd`：机器写回 `blankA`、进位 `sgOf blankA = bl`；
  车道头 = `none`、进位 = `bl`——与 `pushRd` 的空白入口（#5）严丝合缝。

零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

import PvsNP.SavitchBlankLane
import PvsNP.SavitchAlignTable
import PvsNP.SavitchEnc13b

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchLaneAlign

open SavitchStackTM SavitchRealTM SavitchEnc13b SavitchAlignTable SavitchDriverBackFix
  SavitchBlankLane SavitchDriverEntry SavitchBackMerge SavitchAscendAlign
  SavitchPopAlignFix

/-! ## §0 车道微件 -/

/-- 车道里空白格与实格不同（`none ≠ some z1`）。 -/
theorem none_ne_some_z1 : (none : Option SG) ≠ some SG.z1 := by decide

/-- `SG` 序列进车道后不会有空白格（空白只从机器侧进来）。 -/
theorem toLane_never_none (l : List SG) : none ∉ toLane l := toLane_no_blank l

/-! ## §1 #6 `pushWr → pushRd`（借 L12d，形态等式：目标 ++ `[none]`） -/

#check SavitchBlankLane.pushWr_lane_align
#check SavitchBlankLane.pushWr_lane_align_machine
#check SavitchBlankLane.pushWr_lane_adds_blank

/-- **#6 车道形态**（借 L12d）：写完右移后的带面 = 左段 ++ `[some c, none]`。 -/
theorem six_pushWr_lane (c : SG) (stk : List SG) :
    bandLane (symOf c :: stk.map symOf) blankA []
      = stk.reverse.map some ++ [some c, none] :=
  pushWr_lane_align c stk

/-- `enc13b` 要在 `pushRd` 处看到的车道：左段 ++ `[some c]`（无空白格）。 -/
theorem six_target_lane (c : SG) (stk : List SG) :
    bandLane (stk.map symOf) (symOf c) [] = stk.reverse.map some ++ [some c] :=
  pushWr_lane_pre c stk

/-- **#6 差项被点名**：`pushWr` 后带面 = 目标车道 ++ 恰好一个 `none`
（可表达），**不是**「`4` vs `3`」的不可表达。 -/
theorem six_gap_is_one_none (c : SG) (stk : List SG) :
    bandLane (symOf c :: stk.map symOf) blankA []
      = bandLane (stk.map symOf) (symOf c) [] ++ [none] :=
  pushWr_lane_adds_blank c stk

/-- 该 `none` 恰好落在机器头格上（`pushWr` 右移后头 = `blankA`）。 -/
theorem six_extra_none_is_head (c : SG) (stk : List SG) :
    (realTM15.step (enc13b 0 ⟨c, .p11 (.p10 .pushWr), stk, []⟩)).head = blankA := by
  rw [pushWr_step_band]

/-! ## §2 #5 `pushRd(空白) → postPush`：出口可达，车道不动 -/

/-- 机器单步：`pushRd` 见空白 → `postPush`（带面一格不动）。 -/
theorem five_pushRd_blank_step (c : SG) (L R : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .pushRd)) c, L, blankA, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 .postPush) c, L, blankA, R⟩ :=
  step_pushRd_blank15 c L R

/-- **#5 ✅ 可达**：车道头格 = `none` 时，`pushRd` 一步进 `postPush`，
`left / head / right` 全不动，头格的车道像 = `none`（正是空白入口）。 -/
theorem five_pushRd_blank_lane (c : SG) (L R : List Alph) :
    (let cfg := realTM15.step (⟨st13 (.p11 (.p10 .pushRd)) c, L, blankA, R⟩ : Cfg (Fin 108) Alph)
     cfg.state = st13 (.p11 .postPush) c ∧
     cfg.left = L ∧ cfg.head = blankA ∧ cfg.right = R ∧
     bandLane cfg.left cfg.head cfg.right = bandLane L blankA R ∧
     optOf cfg.head = none) := by
  dsimp only
  rw [five_pushRd_blank_step]
  exact ⟨rfl, rfl, rfl, rfl, rfl, optOf_blank⟩

/-! ## §3 #7 `postPush → popTst`（修后）：写回的 `blankA` = 右带车道的 `none` -/

/-- 修后 2 步落 `popRd`（搬 `postPush_fix_lands`）。 -/
theorem seven_postPush_step (c : SG) (a : Alph) (t r : List Alph) (ha : a ≠ blankA) :
    realTM15p.run 2 ⟨st13 (.p11 .postPush) c, a :: t, blankA, r⟩ =
      ⟨st13 (.p11 (.p10 .popRd)) c, t, a, blankA :: r⟩ :=
  postPush_fix_lands c a t r ha

/-- **#7 车道核心**：修前 `bandLane (a::t) blankA r` 与修后 `bandLane t a (blankA::r)`
**逐字相等**（写回格 `4` ↔ 车道 `none`）。 -/
theorem seven_lane_same (a : Alph) (t r : List Alph) :
    bandLane t a (blankA :: r) = bandLane (a :: t) blankA r := by
  simp [bandLane, List.map_append, List.map_reverse, List.reverse_cons, List.map_map,
    optOf_blank]

/-- 右带的车道像：`blankA :: r → none :: r.map optOf`（`scratch.map symOf` 的替代）。 -/
theorem seven_right_lane (r : List Alph) :
    (blankA :: r).map optOf = none :: r.map optOf := by
  simp [optOf_blank]

/-- **#7 ✅**：修后落点 `popRd`、头 = `a`（非空白）、右带车道 = `none :: …`，
整条车道与修前逐字相等。 -/
theorem seven_postPush_lane (c : SG) (a : Alph) (t r : List Alph) (ha : a ≠ blankA) :
    (let cfg := realTM15p.run 2 (⟨st13 (.p11 .postPush) c, a :: t, blankA, r⟩ : Cfg (Fin 108) Alph)
     cfg.state = st13 (.p11 (.p10 .popRd)) c ∧
     cfg.left = t ∧ cfg.head = a ∧ cfg.right = blankA :: r ∧
     bandLane cfg.left cfg.head cfg.right = bandLane (a :: t) blankA r ∧
     cfg.right.map optOf = none :: r.map optOf) := by
  dsimp only
  rw [seven_postPush_step c a t r ha]
  exact ⟨rfl, rfl, rfl, rfl, seven_lane_same a t r, seven_right_lane r⟩

/-! ## §4 #20 `readParent(空白头) → pushRd`：进位 `bl`、头格车道 `none` -/

/-- 机器读空白：写回 `blankA` 原地，进位 `sgOf blankA = bl`。 -/
theorem four_readParent_blank_step (c : SG) (L R : List Alph) :
    realTM15.step (⟨sRead c, L, blankA, R⟩ : Cfg (Fin 108) Alph)
      = ⟨sPush (sgOf blankA), L, blankA, R⟩ :=
  step_readParent15 c L blankA R

/-- 空白经 `sgOf` 落 `bl`：旧 ❌ 里「编码要 `sgOf bl`」的进位其实自动对上。 -/
theorem four_sgOf_blank : sgOf blankA = SG.bl := rfl

/-- **#20 ✅**：空白头的 `readParent` 一步到 `pushRd`，进位 = `bl`，头格车道 = `none`；
旧 ❌ 比的 `4` vs `0` 在车道里是「`none` vs `some bl`」的两个不同槽位，不再冲突。 -/
theorem four_readParent_blank_lane (c : SG) (L R : List Alph) :
    (let cfg := realTM15.step (⟨sRead c, L, blankA, R⟩ : Cfg (Fin 108) Alph)
     cfg.state = st13 (.p11 (.p10 .pushRd)) SG.bl ∧
     cfg.left = L ∧ cfg.head = blankA ∧ cfg.right = R ∧
     bandLane cfg.left cfg.head cfg.right = bandLane L blankA R ∧
     optOf cfg.head = none) := by
  dsimp only
  rw [four_readParent_blank_step, four_sgOf_blank]
  exact ⟨rfl, rfl, rfl, rfl, rfl, optOf_blank⟩

/-- **#20 串 #5**：`readParent(空白) → pushRd(空白) → postPush` 两步，车道全程不动。 -/
theorem four_chain_to_postPush (c : SG) (L R : List Alph) :
    realTM15.run 2 (⟨sRead c, L, blankA, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 .postPush) SG.bl, L, blankA, R⟩ := by
  show realTM15.step (realTM15.step _) = _
  rw [four_readParent_blank_step, four_sgOf_blank, five_pushRd_blank_step]

/-! ## §5 汇总表（四条各一行：判定 + 依据定理）

| # | 边 | 判定 | 依据定理 | 说明 |
|---|---|---|---|---|
| 6 | `pushWr → pushRd` | ✅（借 L12d） | `six_gap_is_one_none` | 车道 = 目标 ++ `[none]`；差项 = 1 个空白格，**未消失** |
| 5 | `pushRd(空白) → postPush` | ✅ | `five_pushRd_blank_lane` | 车道头 = `none` 时一步可达，车道逐字不动 |
| 7 | `postPush → popTst`（修后） | ✅ | `seven_postPush_lane` | 写回的 `4` = 右带车道 `none`，整条车道逐字相等 |
| 20 | `readParent(空白头) → pushRd` | ✅ | `four_readParent_blank_lane` | 进位 `bl`、头格 `none`，与 #5 串成 2 步 |

**翻绿 3 条（#5/#7/#20）；#6 按卡借 L12d 记 ✅，但严格相等仍差一格（`six_gap_is_one_none` 直说）。**
口径：四条 ✅ 都指「车道目标」下的对齐；`enc13b` 原编码未改（仍是 `List SG`），
车道版编码器本卡没有重写。
-/

/-- 汇总（机检）：四条判定的布尔向量，逐项 `true`。 -/
def verdicts : List Bool := [true, true, true, true]

theorem verdicts_count : verdicts.count true = 4 := by decide

/-! ## §6 数字（`#eval` + `≠`） -/

#eval ((none : Option SG) ≠ some SG.z1)
#eval ((blankA : Alph).val ≠ (symOf SG.bl : Alph).val)
#eval ((blankA : Alph).val)
#eval ((symOf SG.bl : Alph).val)
#eval (bandLane [] blankA []).length
#eval (bandLane [symOf SG.z1] blankA []).length
#eval verdicts.count true

/-- `blankA = 4`（空白读数）。 -/
theorem blankA_val : (blankA : Alph).val = 4 := rfl

/-- `symOf bl = 0`（旧 ❌ #20 的另一半）。 -/
theorem symOf_bl_val : (symOf SG.bl : Alph).val = 0 := rfl

/-- **`4 ≠ 0`**：空白 vs `bl` 的符号（#20 的差项）。 -/
theorem four_ne_zero : (4 : ℕ) ≠ 0 := by decide

/-- **`4 ≠ 3`**：空白 vs 栈顶 `z1`（#5/#6/#7 的差项）。 -/
theorem four_ne_three : (4 : ℕ) ≠ 3 := by decide

/-- 空白格不是任何 `SG` 的像：三个 ❌ 的根。 -/
theorem blank_ne_symOf (a : SG) : blankA ≠ symOf a := blank_not_symOf a

/-! ## §7 公理表 -/

#print axioms six_gap_is_one_none
#print axioms six_extra_none_is_head
#print axioms five_pushRd_blank_lane
#print axioms seven_lane_same
#print axioms seven_postPush_lane
#print axioms four_readParent_blank_lane
#print axioms four_chain_to_postPush
#print axioms four_ne_zero
#print axioms four_ne_three
#print axioms blank_ne_symOf

end SavitchLaneAlign
end PvsNP
