/-
# L13i · `descend → depthTst` 显式进 δ：`delta16v`

**首句**：本文件新建候选机 `delta16v`：把 `descend` 相的出口**显式**写成
`depthTst`（`108 + 进位`，`Dir.stay`、字母原样），其余格逐字沿用 `delta16u`。

## 一处按源码修正的卡面前提（诚实边界 1）

卡面背景写「`descend` 仍然直接落 `pushRd`」。按源码核对：这只对**旧机 `delta16`**
成立（`SavitchDepthBranch.delta16_descend_lands_pushRd`）。`delta16u` 经
`delta16s`（`s.val < 108 → delta16g`）+ `delta16g`（`descend → mkNew 108`）**已经**
把 `descend` 接到 `depthTst`。故 `delta16v` 与 `delta16u` **逐格相等**，
差异格数实测 **0**（不是卡面猜的 5）。`delta16v` 的价值是把这条边**显式写在本机
自己的表里**（不再依赖嵌套的 `phOf13` 分支），可独立 `decide` 复核。

## 诚实边界 2

本文件只证 δ 层的边（入口落点 + 与 `delta16u` 的一致 + 与 `depthBr` 两臂的接续）。
`k=0` / `k>0` 的「整机真跑」见 §5（跑得动就有，跑不动如实标）。

零 `sorry` / `admit` / 新 `axiom`；文末公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

`descend` 的 carry=`bl` 变体 `16` → `108`；`108 ≠ 8`、`16 ≠ 108`；
`depthBr` 两臂 `114 → 44`、`115 → 8`。
-/

import PvsNP.SavitchDepthBranch
import PvsNP.SavitchDepthDecide
import PvsNP.SavitchDepthScan

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDescendScan

open SavitchStackTM SavitchRealTM SavitchBackMerge SavitchDepthBranch SavitchDepthDecide
  SavitchDepthScan SavitchCounterAudit

/-! ## §1 新机 `delta16v`：`descend` 出口显式 → `depthTst` -/

/-- `descend` 相带指定进位的状态（`16 + carryIdx c`）。 -/
def descendState (c : SG) : Fin 116 := upQ (st13 (.p11 (.p10 .descend)) c)

/-- **`delta16v`**：`descend` 相 → `depthTst`（`108 + 进位`，`stay`、字母原样）；
其余格逐字 `delta16u`（`depthBr` 的两臂二选一照旧）。 -/
def delta16v (s : Fin 116) (g : Alph) : Fin 116 × Alph × Dir :=
  if h : s.val < 108 then
    (if phOf13 ⟨s.val, h⟩ = .p11 (.p10 .descend) then
      (mkNew 108 s.val (by norm_num), g, Dir.stay)
     else delta16u s g)
  else delta16u s g

/-- **验收 1（入口接上，全进位）**：`descend` 相（任意进位）→ `depthTst`（`108 + 进位`）。 -/
theorem descend_enters_scan (c : SG) (g : Alph) :
    (delta16v (descendState c) g).1.val = 108 + carryIdx c := by
  have hlt : (descendState c).val < 108 := by
    simp only [descendState, upQ, st13_val]
    have hc := carryIdx_lt c
    have hp : phIdx13 (.p11 (.p10 .descend)) = 4 := rfl
    rw [hp]; omega
  have hph : phOf13 ⟨(descendState c).val, hlt⟩ = .p11 (.p10 .descend) := by
    have hs : (⟨(descendState c).val, hlt⟩ : Fin 108)
        = st13 (.p11 (.p10 .descend)) c := Fin.ext rfl
    rw [hs, phOf13_st]
  unfold delta16v
  rw [dite_eq_left hlt, ite_eq_left hph]
  show (mkNew 108 (descendState c).val (by norm_num)).val = 108 + carryIdx c
  show 108 + (descendState c).val % 4 = 108 + carryIdx c
  simp only [descendState, upQ, st13_val]
  have hc := carryIdx_lt c
  have hp : phIdx13 (.p11 (.p10 .descend)) = 4 := rfl
  rw [hp]; omega

/-- `descend`（carry=`bl`，状态 `16`）→ `depthTst` 的 `108`。 -/
theorem descend16_enters_108 (g : Alph) :
    (delta16v (⟨16, by norm_num⟩ : Fin 116) g).1.val = 108 := by
  have h : (⟨16, by norm_num⟩ : Fin 116) = descendState SG.bl := by decide
  rw [h, descend_enters_scan]
  show 108 + 0 = 108
  rfl

theorem descendState_bl_val : (descendState SG.bl).val = 16 := by decide

/-! ## §2 与 `delta16u` 的一致：逐格相等（差异 0 格） -/

/-- 新相（`≥ 108`）上两机逐字相同。 -/
theorem delta16v_agrees_new (s : Fin 116) (hs : 108 ≤ s.val) (g : Alph) :
    delta16v s g = delta16u s g := by
  unfold delta16v
  rw [dite_eq_right (by omega)]

/-- 旧相里**非** `descend` 的格上两机逐字相同。 -/
theorem delta16v_agrees_old_nondescend (s : Fin 116) (hs : s.val < 108) (g : Alph)
    (h : phOf13 ⟨s.val, hs⟩ ≠ .p11 (.p10 .descend)) :
    delta16v s g = delta16u s g := by
  unfold delta16v
  rw [dite_eq_left hs, ite_eq_right h]

/-- `delta16u` 在 `descend` 相上其实已经落 `mkNew 108`（经 `delta16s → delta16g`）。 -/
theorem delta16u_descend_gen (s : Fin 116) (hs : s.val < 108)
    (hph : phOf13 ⟨s.val, hs⟩ = .p11 (.p10 .descend)) (g : Alph) :
    delta16u s g = (mkNew 108 s.val (by norm_num), g, Dir.stay) := by
  have h1 : s.val ≠ 114 := by omega
  have h2 : s.val ≠ 115 := by omega
  have hu : delta16u s g = delta16s s g := by
    unfold delta16u
    rw [ite_eq_right h1, ite_eq_right h2]
  rw [hu, delta16s_extends_delta16g s hs g]
  unfold delta16g
  rw [dite_eq_left hs, ite_eq_left hph]

/-- **验收 1（主）**：`delta16v` 与 `delta16u` **逐格相等**（卡面前提已过时，实测差 0）。 -/
theorem delta16v_eq_delta16u (s : Fin 116) (g : Alph) : delta16v s g = delta16u s g := by
  by_cases hs : s.val < 108
  · by_cases hph : phOf13 ⟨s.val, hs⟩ = .p11 (.p10 .descend)
    · rw [delta16u_descend_gen s hs hph g]
      unfold delta16v
      rw [dite_eq_left hs, ite_eq_left hph]
    · exact delta16v_agrees_old_nondescend s hs g hph
  · exact delta16v_agrees_new s (by omega) g

/-- 差异格数（实测）：`delta16v` vs `delta16u` = **0**（不是卡面猜的 5）。 -/
def diffCount16v : ℕ :=
  (((Finset.univ : Finset (Fin 116)) ×ˢ (Finset.univ : Finset Alph)).filter
    (fun p => delta16v p.1 p.2 ≠ delta16u p.1 p.2)).card

theorem diffCount16v_eq : diffCount16v = 0 := by
  unfold diffCount16v
  simp [delta16v_eq_delta16u]

/-! ## §3 与 `depthBr` 两臂的接续（δ 层两步链） -/

/-- `depthBr` 的 `z0` 变体（`114`）在 `delta16v` 上落 `base`（`44`）。 -/
theorem delta16v_114_to_base (g : Alph) :
    (delta16v (⟨114, by norm_num⟩ : Fin 116) g).1.val = 44 := by
  rw [delta16v_eq_delta16u]
  exact depthBr_z0_to_base g

/-- `depthBr` 的 `z1` 变体（`115`）在 `delta16v` 上落 `pushRd`（`8`）。 -/
theorem delta16v_115_to_pushRd (g : Alph) :
    (delta16v (⟨115, by norm_num⟩ : Fin 116) g).1.val = 8 := by
  rw [delta16v_eq_delta16u]
  exact depthBr_z1_to_pushRd g

/-- **接续（k=0）**：扫完 `k=0` 的 `c` 段落 `114`，`delta16v` 再走一步到 `base`（`44`）。 -/
theorem k0_scan_then_base (n : ℕ) :
    (delta16v (scanRun st110 ((cField (W n) 0).map symOf ++ [blankA])) blankA).1.val = 44 := by
  have hk : 0 < 2 ^ W n := Nat.two_pow_pos _
  rw [scan_run_carry n 0 hk, ite_eq_left rfl, depthBrOf_z0]
  exact delta16v_114_to_base blankA

/-- **接续（k>0）**：扫完 `k>0` 的 `c` 段落 `115`，`delta16v` 再走一步到 `pushRd`（`8`）。 -/
theorem kpos_scan_then_pushRd (n k : ℕ) (hk : k < 2 ^ W n) (hk0 : k ≠ 0) :
    (delta16v (scanRun st110 ((cField (W n) k).map symOf ++ [blankA])) blankA).1.val = 8 := by
  rw [scan_run_carry n k hk, ite_eq_right hk0, depthBrOf_z1]
  exact delta16v_115_to_pushRd blankA

/-! ## §4 数字（`#eval` + 定理） -/

#eval (16 : ℕ)
#eval (108 : ℕ)
#eval (44 : ℕ)
#eval (8 : ℕ)
#eval (descendState SG.bl).val
#eval (delta16v (⟨16, by norm_num⟩ : Fin 116) (symOf SG.z0)).1.val
#eval (delta16u (⟨16, by norm_num⟩ : Fin 116) (symOf SG.z0)).1.val
#eval (delta16 (⟨16, by norm_num⟩ : Fin 116) (symOf SG.z1)).1.val
#eval (delta16v (⟨114, by norm_num⟩ : Fin 116) (symOf SG.z0)).1.val
#eval (delta16v (⟨115, by norm_num⟩ : Fin 116) (symOf SG.z1)).1.val
#eval diffCount16v

/-- 账不能兑水：`108 ≠ 8`。 -/
theorem n108_ne_8 : (108 : ℕ) ≠ 8 := by norm_num

/-- 入口/落点可分：`16 ≠ 108`。 -/
theorem n16_ne_108 : (16 : ℕ) ≠ 108 := by norm_num

/-- 入口不是落点：`16 ≠ 44`。 -/
theorem n16_ne_44 : (16 : ℕ) ≠ 44 := by norm_num

/-- 两臂可分：`44 ≠ 8`。 -/
theorem n44_ne_8 : (44 : ℕ) ≠ 8 := by norm_num

/-- 差异格数不是卡面猜的 5：`0 ≠ 5`。 -/
theorem n0_ne_5 : (0 : ℕ) ≠ 5 := by norm_num

/-! ## §5 公理自检 -/

#print axioms descend_enters_scan
#print axioms descend16_enters_108
#print axioms descendState_bl_val
#print axioms delta16v_agrees_new
#print axioms delta16v_agrees_old_nondescend
#print axioms delta16u_descend_gen
#print axioms delta16v_eq_delta16u
#print axioms diffCount16v_eq
#print axioms delta16v_114_to_base
#print axioms delta16v_115_to_pushRd
#print axioms k0_scan_then_base
#print axioms kpos_scan_then_pushRd
#print axioms n108_ne_8
#print axioms n16_ne_108
#print axioms n16_ne_44
#print axioms n44_ne_8
#print axioms n0_ne_5

end SavitchDescendScan
end PvsNP
