/-
# L12s · `realTM16` 立项：在 `realTM15p` 的 δ 上加两相（判零 / 分叉）

**首句**：本文件把候选机 `realTM16`（`Fin 116` = 29 相 × 4 进位）**定义出来**：
旧 108 状态的 δ **逐字复用** `delta15p`（抬号进 116），只在新状态
`depthTst = 108..111` / `depthBr = 112..115` 上加边。

## 诚实边界

1. `realTM16` 是**候选机**：`depthBr` 的 k 判据**还没**把 `scanIsZero` 全称版
   （`SavitchDepthZero.scanIsZero_cField`）接进 δ；δ 的 `depthBr` 只落 k=0 臂（→`base`），
   k>0 臂只在 spec 层（`branchSpec`），**未进 δ**。
2. `descend → depthTst` 会改旧边，与主验收冲突。故 `delta16` 里 `descend` 仍原样 →`pushRd`；
   该新边只在候选 `delta16g` 给出（真 δ 边、`decide` 验），**不满足** `delta16_extends_old`。
3. 本卡只证「**旧边不变 + 新边存在**」，不证整机语义。

零 `sorry` / `admit` / 新 `axiom`；文末公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

相数 `27 + 2 = 29`，状态 `29 * 4 = 116`：**116 ≠ 108**；`depthTst = 108`、`depthBr = 112`（`112 ≠ 108`）。
-/

import PvsNP.SavitchPopAlignFix
import PvsNP.SavitchDepthZero

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDepthBranch

open SavitchStackTM SavitchRealTM SavitchFinalLoop SavitchPushExit SavitchBackMerge
  SavitchDriverEntry SavitchDriverBackFix SavitchDepth2 SavitchPopAlignFix
  SavitchDepthZero

/-! ## §1 状态数 / 新相号（字面） -/

/-- 新状态数：`29 相 × 4 进位 = 116`（L12p 的预估账，本文件把它落成机器）。 -/
def nStates16 : ℕ := 116

/-- 判零扫描相的首状态（`108 = 27 * 4`；4 个进位变体 `108..111`）。 -/
def depthTst : Fin 116 := ⟨108, by norm_num⟩

/-- 分叉相的首状态（`112 = 28 * 4`；4 个进位变体 `112..115`）。 -/
def depthBr : Fin 116 := ⟨112, by norm_num⟩

/-- 旧 `Fin 108` 状态原样抬进 `Fin 116`（只抬状态号）。 -/
def upQ (q : Fin 108) : Fin 116 := ⟨q.val, by have := q.isLt; omega⟩

/-- 旧 δ 的三元组逐字抬进 `Fin 116`（字母 / 方向不动）。 -/
def liftOld (r : Fin 108 × Alph × Dir) : Fin 116 × Alph × Dir :=
  (upQ r.1, r.2.1, r.2.2)

/-- 新相状态：`b + (k % 4)`（进位 = 状态号低 2 位，与旧相 `st13` 同口径）。 -/
def mkNew (b k : ℕ) (hb : b + 3 < 116) : Fin 116 :=
  ⟨b + k % 4, by have := Nat.mod_lt k (by norm_num : 0 < 4); omega⟩

theorem nStates16_eq : nStates16 = 29 * 4 := rfl

/-! ## §2 `delta16`：旧块逐字复用 + 两条新相的表 -/

/-- **候选 δ**：`s.val < 108` → 逐字 `delta15p`（抬号）；
`depthTst`（`108..111`）：见 `z0` 继续右扫、见 `z1` 转 `depthBr`（其余符号保守继续扫）；
`depthBr`（`112..`）：落 k=0 臂 `base`（`44 + 进位`；k>0 臂未进 δ，见文件头）。 -/
def delta16 (s : Fin 116) (g : Alph) : Fin 116 × Alph × Dir :=
  if h : s.val < 108 then
    liftOld (delta15p ⟨s.val, h⟩ g)
  else if s.val < 112 then
    if g = symOf SG.z0 then (s, g, Dir.right)
    else if g = symOf SG.z1 then (mkNew 112 s.val (by norm_num), g, Dir.stay)
    else (s, g, Dir.right)
  else
    (mkNew 44 s.val (by norm_num), g, Dir.stay)

/-- **候选机 `realTM16`**：`Fin 116`；起/停/拒 = 旧状态抬号；字母表不变。 -/
def realTM16 : TM (Fin 116) Alph where
  start := upQ (st13 (.p11 (.p10 .init)) .bl)
  accept := upQ (st13 (.p11 (.p10 .halt)) .z1)
  reject := upQ (st13 (.p11 (.p10 .halt)) .z0)
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta16

/-! ## §3 主验收：旧 108 状态逐字不变 -/

/-- **主验收（三元组版）**：旧状态上 `delta16` = `delta15p` 逐字抬号（状态/字母/方向全等）。 -/
theorem delta16_extends_old_full (s : Fin 108) (g : Alph) :
    delta16 ⟨s.val, by omega⟩ g
      = (upQ (delta15p s g).1, (delta15p s g).2.1, (delta15p s g).2.2) := by
  unfold delta16
  rw [dite_eq_left (show (⟨s.val, by omega⟩ : Fin 116).val < 108 from s.isLt)]
  simp only [liftOld]

/-- **主验收（卡面写法）**：旧状态上 `delta16` 的落点状态号 = `delta15p` 的落点状态号。 -/
theorem delta16_extends_old (s : Fin 108) (g : Alph) :
    (delta16 ⟨s.val, by omega⟩ g).1.val = (delta15p s g).1.val := by
  rw [delta16_extends_old_full]
  rfl

/-- 抽样 1：`init`（状态 0）上两机落点状态号相同。 -/
theorem extends_sample_init :
    (delta16 (upQ (st13 (.p11 (.p10 .init)) SG.z0)) (symOf SG.z1)).1.val =
      (delta15p (st13 (.p11 (.p10 .init)) SG.z0) (symOf SG.z1)).1.val := by
  decide

/-- 抽样 2：`pushRd`（状态 8）上相同。 -/
theorem extends_sample_pushRd :
    (delta16 (upQ (st13 (.p11 (.p10 .pushRd)) SG.bl)) blankA).1.val =
      (delta15p (st13 (.p11 (.p10 .pushRd)) SG.bl) blankA).1.val := by
  decide

/-- 抽样 3：`bkShift`（状态 100）上相同。 -/
theorem extends_sample_bkShift :
    (delta16 (upQ (st13 .bkShift SG.md)) (symOf SG.z0)).1.val =
      (delta15p (st13 .bkShift SG.md) (symOf SG.z0)).1.val := by
  decide

/-! ## §4 验收 2：新相的具体边（`decide`） -/

/-- `depthTst` 读到 `z0`（`= 2`）：原地不动、继续右扫（状态逐字保持）。 -/
theorem edge_depthTst_z0_continue :
    delta16 (⟨108, by norm_num⟩ : Fin 116) (symOf SG.z0)
      = (⟨108, by norm_num⟩, symOf SG.z0, Dir.right) := by
  decide

/-- `depthTst` 读到 `z1`（`= 3`）：转 `depthBr`（`108 → 112`），进位不变（此处 carry=bl）。 -/
theorem edge_depthTst_z1_branch :
    delta16 (⟨108, by norm_num⟩ : Fin 116) (symOf SG.z1)
      = (depthBr, symOf SG.z1, Dir.stay) := by
  decide

/-- 进位保持的实例：`depthTst 的 z1 变体（111）→ depthBr 的 z1 变体（115）`。 -/
theorem edge_depthTst_z1_keeps_carry :
    delta16 (⟨111, by norm_num⟩ : Fin 116) (symOf SG.z1)
      = (⟨115, by norm_num⟩, symOf SG.z1, Dir.stay) := by
  decide

/-- `depthBr` 的 k=0 臂：落 `base`（`44 + 进位`；此处 carry=bl → 44）。 -/
theorem edge_depthBr_k0_base :
    delta16 depthBr (symOf SG.z1)
      = (⟨44, by norm_num⟩, symOf SG.z1, Dir.stay) := by
  decide

/-- `base` 的旧状态号口径：`44 + 进位`（与 L11i 的 `base = 44 + c` 一字不差）。 -/
theorem baseState_val (c : SG) :
    (st13 (.p11 (.p10 .base)) c).val = 44 + carryIdx c := rfl

/-- k=0 臂的落点确实是 `base` 的 carry=bl 状态（`44`）。 -/
theorem depthBr_k0_lands_base :
    (⟨44, by norm_num⟩ : Fin 116) = upQ (st13 (.p11 (.p10 .base)) SG.bl) := by
  decide

/-! ## §5 候选接法 `delta16g`：`descend` 出口 → `depthTst`（真 δ 边，但改了旧边） -/

/-- **更激进的候选**：只把 `descend` 一条边从 `pushRd` 改到 `depthTst`，其余逐字 `delta16`。
    ⚠️ 这一版**不满足** `delta16_extends_old`（`descend` 是旧相）；只作「新边存在」的证据。 -/
def delta16g (s : Fin 116) (g : Alph) : Fin 116 × Alph × Dir :=
  if h : s.val < 108 then
    if phOf13 ⟨s.val, h⟩ = .p11 (.p10 .descend) then
      (mkNew 108 s.val (by norm_num), g, Dir.stay)
    else delta16 s g
  else delta16 s g

/-- 新边：`descend` 出口 → `depthTst`（`16 + c` → `108 + c`，进位保持）。 -/
theorem delta16g_descend (c : SG) (g : Alph) :
    delta16g (upQ (st13 (.p11 (.p10 .descend)) c)) g
      = (⟨108 + carryIdx c, by have := carryIdx_lt c; omega⟩, g, Dir.stay) := by
  have hlt : (upQ (st13 (.p11 (.p10 .descend)) c)).val < 108 := by
    simp only [upQ, st13_val]
    have hc := carryIdx_lt c
    have hp : phIdx13 (.p11 (.p10 .descend)) = 4 := rfl
    rw [hp]; omega
  have hph : phOf13 ⟨(upQ (st13 (.p11 (.p10 .descend)) c)).val, hlt⟩
      = .p11 (.p10 .descend) := by
    have hs : (⟨(upQ (st13 (.p11 (.p10 .descend)) c)).val, hlt⟩ : Fin 108)
        = st13 (.p11 (.p10 .descend)) c := Fin.ext rfl
    rw [hs, phOf13_st]
  unfold delta16g
  rw [dite_eq_left hlt, ite_eq_left hph]
  apply Prod.ext
  · apply Fin.ext
    show 108 + (upQ (st13 (.p11 (.p10 .descend)) c)).val % 4
      = 108 + carryIdx c
    simp only [upQ, st13_val]
    have hc := carryIdx_lt c
    have hp : phIdx13 (.p11 (.p10 .descend)) = 4 := rfl
    rw [hp]; omega
  · rfl

/-- 这条新边的 `decide` 见证：`descend`（状态 16，carry=bl）→ `depthTst`（108）。 -/
theorem delta16g_descend_witness :
    (delta16g (upQ (st13 (.p11 (.p10 .descend)) SG.bl)) (symOf SG.z0)).1 = depthTst := by
  decide

/-- **对照**：`delta16` 在 `descend` 上仍**原样**走 `delta15p`（旧边不变，主验收）。 -/
theorem delta16_descend_unchanged (c : SG) (g : Alph) :
    delta16 (upQ (st13 (.p11 (.p10 .descend)) c)) g
      = liftOld (delta15p (st13 (.p11 (.p10 .descend)) c) g) := by
  have hlt : (upQ (st13 (.p11 (.p10 .descend)) c)).val < 108 := by
    simp only [upQ, st13_val]
    have hc := carryIdx_lt c
    have hp : phIdx13 (.p11 (.p10 .descend)) = 4 := rfl
    rw [hp]; omega
  unfold delta16
  rw [dite_eq_left hlt]
  simp only [liftOld]
  congr 1

/-- `delta16` 的 `descend` 落点仍是 `pushRd`（相位号 2），**不是** `depthTst`（27）。 -/
theorem delta16_descend_lands_pushRd :
    ((delta16 (upQ (st13 (.p11 (.p10 .descend)) SG.bl)) (symOf SG.z1)).1.val) / 4 = 2 := by
  decide

/-- 两个相号不同：`27 ≠ 2`（depthTst 相位 vs pushRd 相位）。 -/
theorem depthTst_ph_ne_pushRd_ph : (27 : ℕ) ≠ 2 := by norm_num

/-- `delta16g` 在旧状态（非 `descend`）上与 `delta16` 逐字一致。 -/
theorem delta16g_agrees_old_nondescend (s : Fin 108) (g : Alph)
    (h : phOf13 s ≠ .p11 (.p10 .descend)) :
    delta16g ⟨s.val, by omega⟩ g = delta16 ⟨s.val, by omega⟩ g := by
  have hlt : (⟨s.val, by omega⟩ : Fin 116).val < 108 := s.isLt
  have hph : phOf13 ⟨(⟨s.val, by omega⟩ : Fin 116).val, hlt⟩
      ≠ .p11 (.p10 .descend) := by
    intro hc
    exact h (by simpa using hc)
  unfold delta16g
  rw [dite_eq_left hlt, ite_eq_right hph]

/-- `delta16g` 在新状态（`≥ 108`）上与 `delta16` 逐字一致。 -/
theorem delta16g_agrees_new (s : Fin 116) (hs : 108 ≤ s.val) (g : Alph) :
    delta16g s g = delta16 s g := by
  unfold delta16g
  rw [dite_eq_right (show ¬ s.val < 108 by omega)]

/-! ## §6 spec 层：k 分叉（未进 δ） -/

/-- k 分叉（spec 层，未接进 δ）：`k=0 → base`，`k>0 → pushRd`。 -/
def branchSpec (k : ℕ) : Ph13 :=
  if k = 0 then .p11 (.p10 .base) else .p11 (.p10 .pushRd)

theorem branchSpec_zero : branchSpec 0 = .p11 (.p10 .base) := by decide
theorem branchSpec_one : branchSpec 1 = .p11 (.p10 .pushRd) := by decide

/-- 两臂不同（`base ≠ pushRd`），不是常函数。 -/
theorem branchSpec_neq : branchSpec 0 ≠ branchSpec 1 := by decide

-- 待接项（签名引用）：L12p 已证「c 段全零 ⟺ k=0」，但 δ 层还没用它。
#check @SavitchDepthZero.scanIsZero_cField

/-! ## §7 数字（`#eval` + 定理） -/

#eval nStates16
#eval (depthTst : Fin 116).val
#eval (depthBr : Fin 116).val
#eval (27 + 2 : ℕ)
#eval (29 * 4 : ℕ)
#eval decide (branchSpec 0 = branchSpec 1)

/-- 账不能兑水：`116 ≠ 108`。 -/
theorem states116_ne_108 : (116 : ℕ) ≠ 108 := by norm_num

/-- 新相号不等于旧状态数：`112 ≠ 108`。 -/
theorem depthBr_ne_108 : (112 : ℕ) ≠ 108 := by norm_num

/-- `depthTst ≠ depthBr`（两个新相是不同状态）。 -/
theorem depthTst_ne_depthBr : depthTst ≠ depthBr := by decide

/-- 相数账：`27 + 2 = 29`。 -/
theorem phases_29 : (27 : ℕ) + 2 = 29 := by norm_num

/-! ## §8 公理自检 -/

#print axioms delta16_extends_old_full
#print axioms delta16_extends_old
#print axioms extends_sample_init
#print axioms extends_sample_pushRd
#print axioms extends_sample_bkShift
#print axioms edge_depthTst_z0_continue
#print axioms edge_depthTst_z1_branch
#print axioms edge_depthTst_z1_keeps_carry
#print axioms edge_depthBr_k0_base
#print axioms depthBr_k0_lands_base
#print axioms delta16g_descend
#print axioms delta16g_descend_witness
#print axioms delta16_descend_unchanged
#print axioms delta16_descend_lands_pushRd
#print axioms delta16g_agrees_old_nondescend
#print axioms delta16g_agrees_new
#print axioms branchSpec_neq
#print axioms states116_ne_108
#print axioms depthBr_ne_108
#print axioms depthTst_ne_depthBr

end SavitchDepthBranch
end PvsNP
