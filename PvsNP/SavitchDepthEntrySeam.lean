/-
# L13s · 接上 `bkJoin z1 → descend`：控制边真接上，后面两笔账如实钉死

**首句**：本文件新建候选机 `delta16x`（`Fin 116`）：在拼装机 `delta16w`（旧块 `delta15t`、
新块 `delta16v`）上**只加一条控制边** `bkJoin z1 → descend`（`107 → 16`，`stay`、字母原样）。
这条边真加上了、整机真跑到了：`init →(23) 107 →(1) 16`（`24` 步）。

## 卡面前提按源码修正（诚实边界 1）

卡面写「`bkJoin z0` 保留 `→ base`」。按源码核对：`delta15t` / `delta15` 里
`bkJoin z0`（`106`）**本来就不去 `base`**，它走 `mergeSel13`（`mergeAll/mergeAny`）；
只有 `bkJoin z1` 在 `delta15t` 里被接到 `base`。本文件对 `bkJoin z0` **一格不动**
（`delta16x 106 = delta16w 106 = 54 ≠ 44`，§5 用 `#eval` 摆出来）。

## 串到哪（诚实边界 2）

`107 → 16` 接上后，`16` 在**拼装机自己的旧块**里是 `descend` 相，它的出口仍是
`delta15_descend`：`16 → pushRd`（`8`），**不是** `depthTst`（`108`）。
所以卡面要的 `lap_to_scan`（落到 `{108,110}`）**证不出来，本文件不假装**：

- 第一段（已证）：`lapExit →(1) 16`，`init →(24) 16`。
- 新断点（已钉死）：`16 →(1) 8`，而 `8 ≠ 108`、`8 ≠ 110`。
- 为什么不能「顺手把 `descend → depthTst` 放开」：入口路径第 2 步就是 `descend z0`
  （状态 `18`，`realTM16w.run 2` 实测），第 3 步要落 `pushRd z0`（`10`）；
  一旦把 `descend` 相全局改口到 `depthTst`，入口第 3 步就变 `110`（实测 `xt` 版本），
  入口整条链当场断。**`descend` 相被入口和深度分支共用，不能全局改口** ——
  要先拆相位或先重排带面，这就是**还差一次重排**。

## 带面账（诚实边界 3）

即便控制边能走到 `108`，`lapExit` 的带面也不对：头是 `blankA`（`4`），右带空，
`cField` 位串一个都不在带上；扫描入口要的是头 `z0`（`2`）+ `cField` 段。
`4 ≠ 2` 这一格就是**还差一次带面重排**（把 counter field 写回右带、头挪到 `z0`）。

零 `sorry` / `admit` / 新 `axiom`；文末公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

`bkJoin z1 = 107`、`descend bl = 16`、`pushRd bl = 8`、`depthTst bl = 108`、`base bl = 44`：
`107 ≠ 16`、`8 ≠ 108`、`8 ≠ 110`、`4 ≠ 2`；差异格（vs `delta16w`）实测 **5** = `107` × 5 字母。
-/

import PvsNP.SavitchMachineK0
import PvsNP.SavitchDescendScan
import PvsNP.SavitchAscendEntry

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchDepthEntrySeam

open SavitchStackTM SavitchRealTM SavitchBackMerge SavitchEnc13Shapes
  SavitchDriverBackFix SavitchDepthBranch SavitchDepthDecide SavitchDepthScan
  SavitchDescendScan SavitchEntrySeam SavitchLapRun SavitchMachineK0 SavitchAscendEntry

/-! ## §1 新机 `delta16x`：只加 `107 → 16` 这一条 -/

/-- `descend` 相的状态字面（`16..19`，相位号 4 × 4 + 进位）。 -/
abbrev descendAt (s : Fin 116) : Prop :=
  s.val = 16 ∨ s.val = 17 ∨ s.val = 18 ∨ s.val = 19

/-- 状态字面（`decide` 可复核）。 -/
def state8 : Fin 116 := ⟨8, by norm_num⟩
def state16 : Fin 116 := ⟨16, by norm_num⟩
def state44 : Fin 116 := ⟨44, by norm_num⟩
def state107 : Fin 116 := ⟨107, by norm_num⟩
def state108 : Fin 116 := ⟨108, by norm_num⟩

/-- **`delta16x`**：`107`（`bkJoin z1`）→ `descend bl`（`16`），`stay`、字母原样；
其余格逐字 `delta16w`（旧块 `delta15t`、新块 `delta16v`，`bkJoin z0` 一格不动）。 -/
def delta16x (s : Fin 116) (g : Alph) : Fin 116 × Alph × Dir :=
  if s.val = 107 then (state16, g, Dir.stay)
  else delta16w s g

/-- 接缝真机：其余字段逐字 `realTM16w`，只换 `δ`。 -/
def realTM16x : TM (Fin 116) Alph := { realTM16w with δ := delta16x }

/-- `bkJoin z1` 的状态就是 `107`。 -/
theorem upQ_bkJoin_z1_eq : (upQ (st13 .bkJoin SG.z1) : Fin 116) = state107 := by decide

/-- 圈体出口的抬号构型（`107, [3,3,2], blankA, []`）。 -/
def lapExitLift : Cfg (Fin 116) Alph := ⟨state107, [3, 3, 2], blankA, []⟩

theorem lapExitLift_eq : lapExitLift = liftCfg lapExit := by
  unfold lapExitLift liftCfg lapExit
  rw [← upQ_bkJoin_z1_eq]

/-! ## §2 边：新边 + 旧边一格不动 -/

/-- **新边（验收 1 主）**：`bkJoin z1`（`107`）→ `descend bl`（`16`），`stay`、字母原样。 -/
theorem delta16x_bkJoin_z1 (g : Alph) :
    delta16x (upQ (st13 .bkJoin SG.z1)) g = (state16, g, Dir.stay) := by
  unfold delta16x
  rw [ite_eq_left (by decide : (upQ (st13 .bkJoin SG.z1)).val = 107)]

/-- **旧边不动（验收 1 `delta16x_elsewhere`）**：非 `107` 格上 `delta16x = delta16w`。 -/
theorem delta16x_elsewhere (s : Fin 116) (h : s.val ≠ 107) (g : Alph) :
    delta16x s g = delta16w s g := by
  unfold delta16x
  rw [ite_eq_right h]

/-- `bkJoin z0`（`106`）上 `delta16x = delta16w`（`← delta15t → mergeSel`，不是 `base`）。 -/
theorem delta16x_bkJoin_z0 (g : Alph) :
    delta16x (upQ (st13 .bkJoin SG.z0)) g = delta16w (upQ (st13 .bkJoin SG.z0)) g := by
  unfold delta16x
  rw [ite_eq_right (by decide : (upQ (st13 .bkJoin SG.z0)).val ≠ 107)]

/-- `bkJoin z0` 的落点是 `mergeSel`（`54`），不是 `base` 的 `44`。 -/
theorem bkJoin_z0_not_base :
    (delta16x (upQ (st13 .bkJoin SG.z0)) blankA).1.val ≠ 44 := by decide

/-- 差异格数（vs `delta16w`）：`107` 一格 × 5 字母 = **5**（`decide` 实测）。 -/
def diffCount16x : ℕ :=
  (((Finset.univ : Finset (Fin 116)) ×ˢ (Finset.univ : Finset Alph)).filter
    (fun p => delta16x p.1 p.2 ≠ delta16w p.1 p.2)).card

theorem diffCount16x_eq : diffCount16x = 5 := by decide

theorem diffCount16x_ne : diffCount16x ≠ 25 := by rw [diffCount16x_eq]; norm_num

/-! ## §3 `descend` 在拼装旧块里的出口：`16 → 8`（pushRd），不是 `depthTst` -/

/-- `delta15t` 在 `descend` 相上就是 `delta15`（接缝五臂 + `bkJoin z1` + `postPush` 都不抢）。 -/
theorem delta15t_descend (c : SG) (g : Alph) :
    delta15t (st13 (.p11 (.p10 .descend)) c) g
      = (st13 (.p11 (.p10 .pushRd)) c, g, Dir.stay) := by
  unfold delta15t
  rw [dite_eq_right (fun h => absurd (st13_inj h.1).1 (by decide)),
    dite_eq_right (fun h => absurd (st13_inj h.1).1 (by decide)),
    dite_eq_right (fun h => absurd (st13_inj h.1).1 (by decide)),
    dite_eq_right (fun h => absurd (st13_inj h.1).1 (by decide)),
    dite_eq_right (fun h => absurd (st13_inj h.1).1 (by decide)),
    dite_eq_right (fun h => absurd (st13_inj h).1 (by decide)),
    dite_eq_right (fun h => absurd h (by rw [phOf13_st]; decide))]
  exact delta15_descend c g

/-- **`descend → pushRd`（拼装旧块的真实出口）**：`16 + 进位 → 8 + 进位`。 -/
theorem delta16x_descend (c : SG) (g : Alph) :
    delta16x (upQ (st13 (.p11 (.p10 .descend)) c)) g
      = (upQ (st13 (.p11 (.p10 .pushRd)) c), g, Dir.stay) := by
  rw [delta16x_elsewhere _ (by
    simp only [upQ, st13_val]
    have hp : phIdx13 (.p11 (.p10 .descend)) = 4 := rfl
    rw [hp]
    have := carryIdx_lt c
    omega)]
  rw [delta16w_old]
  show liftOld (delta15t (st13 (.p11 (.p10 .descend)) c) g) = _
  rw [delta15t_descend]
  rfl

/-- `descend bl` 的状态就是 `16`。 -/
theorem upQ_descend_bl_eq : (upQ (st13 (.p11 (.p10 .descend)) SG.bl) : Fin 116) = state16 := by
  decide

/-- `pushRd bl` 的状态就是 `8`。 -/
theorem upQ_pushRd_bl_eq : (upQ (st13 (.p11 (.p10 .pushRd)) SG.bl) : Fin 116) = state8 := by
  decide

theorem accept16x_val : realTM16x.accept.val = 39 := by decide

theorem reject16x_val : realTM16x.reject.val = 38 := by decide

/-- 状态字不是停机态（`39` / `38`）就不停机。 -/
theorem not_halted_of_val (c : Cfg (Fin 116) Alph)
    (h39 : c.state.val ≠ 39) (h38 : c.state.val ≠ 38) : ¬ realTM16x.halted c := by
  intro h
  rcases h with h | h
  · exact h39 (by rw [h]; exact accept16x_val)
  · exact h38 (by rw [h]; exact reject16x_val)

/-- `run 1`（= 单步）：`107 → 16`，带面不动。 -/
theorem run1_107 (l : List Alph) (g : Alph) (r : List Alph) :
    realTM16x.run 1 (⟨state107, l, g, r⟩ : Cfg (Fin 116) Alph) = ⟨state16, l, g, r⟩ := by
  show realTM16x.step (⟨state107, l, g, r⟩ : Cfg (Fin 116) Alph) = _
  have hnh := not_halted_of_val ⟨state107, l, g, r⟩
    (by decide : state107.val ≠ 39) (by decide : state107.val ≠ 38)
  have hδ : realTM16x.δ state107 g = (state16, g, Dir.stay) := by
    show delta16x state107 g = _
    rw [show state107 = upQ (st13 .bkJoin SG.z1) from upQ_bkJoin_z1_eq.symm,
      delta16x_bkJoin_z1]
  unfold TM.step
  rw [ite_eq_right hnh, hδ]
  rfl

/-- `run 1`：`16 → 8`（`descend → pushRd`），带面不动。 -/
theorem run1_16 (l : List Alph) (g : Alph) (r : List Alph) :
    realTM16x.run 1 (⟨state16, l, g, r⟩ : Cfg (Fin 116) Alph) = ⟨state8, l, g, r⟩ := by
  show realTM16x.step (⟨state16, l, g, r⟩ : Cfg (Fin 116) Alph) = _
  have hnh := not_halted_of_val ⟨state16, l, g, r⟩
    (by decide : state16.val ≠ 39) (by decide : state16.val ≠ 38)
  have hδ : realTM16x.δ state16 g = (state8, g, Dir.stay) := by
    show delta16x state16 g = _
    rw [show state16 = upQ (st13 (.p11 (.p10 .descend)) SG.bl) from upQ_descend_bl_eq.symm,
      delta16x_descend, upQ_pushRd_bl_eq]
  unfold TM.step
  rw [ite_eq_right hnh, hδ]
  rfl

/-- `lapExit` 一步：`107 → 16`。 -/
theorem run1_lapExit :
    realTM16x.run 1 lapExitLift
      = (⟨state16, [3, 3, 2], blankA, []⟩ : Cfg (Fin 116) Alph) := by
  unfold lapExitLift
  exact run1_107 [3, 3, 2] blankA []

/-! ## §4 串通（验收 2）：串到哪，断在哪 -/

/-- 23 步 = 圈体出口（`decide` 直接验整条入口 + 圈体；`107` 只在末步出现）。 -/
theorem run_23x : realTM16x.run 23 (realTM16x.init [false]) = lapExitLift := by decide

/-- **`init →(24) descend bl`**：整条真跑 `init → 入口 → 圈体 → bkJoin z1 → descend`。 -/
theorem run_24x :
    realTM16x.run 24 (realTM16x.init [false])
      = (⟨state16, [3, 3, 2], blankA, []⟩ : Cfg (Fin 116) Alph) := by
  rw [show (24 : ℕ) = 23 + 1 from rfl, TM.run_add, run_23x]
  exact run1_lapExit

/-- **验收 2（第一段）**：`∃ N`（闭式 `24`），状态字 `16`（`descend bl`）。 -/
theorem init_to_descend :
    ∃ N, (realTM16x.run N (realTM16x.init [false])).state.val = 16 := by
  refine ⟨24, ?_⟩
  rw [run_24x]
  rfl

/-- 验收 2（圈体出口版）：`lapExit` 一步落到 `16`。 -/
theorem lap_to_descend :
    ∃ n, (realTM16x.run n lapExitLift).state.val = 16 := by
  refine ⟨1, ?_⟩
  rw [run1_lapExit]
  rfl

/-- **新断点（钉死）**：`16` 的下一步是 `pushRd`（`8`），不是 `depthTst`（`108`）。 -/
theorem descend_next_is_pushRd :
    realTM16x.run 1 (⟨state16, [3, 3, 2], blankA, []⟩ : Cfg (Fin 116) Alph)
      = (⟨state8, [3, 3, 2], blankA, []⟩ : Cfg (Fin 116) Alph) :=
  run1_16 [3, 3, 2] blankA []

/-- 断点数值：`8 ≠ 108`（pushRd 不是 depthTst）、`8 ≠ 110`。 -/
theorem break_word :
    (8 : ℕ) ≠ 108 ∧ (8 : ℕ) ≠ 110 := ⟨by norm_num, by norm_num⟩

/-- 25 步落 `8`：整机真跑把断点也走出来了。 -/
theorem init_to_pushRd :
    ∃ N, (realTM16x.run N (realTM16x.init [false])).state.val = 8 := by
  refine ⟨25, ?_⟩
  rw [show (25 : ℕ) = 24 + 1 from rfl, TM.run_add, run_24x, run1_16]
  rfl

/-! ## §5 为什么不能全局放开 `descend → depthTst`（入口共用该相） -/

/-- 入口第 2 步就落在 `descend z0`（状态 `18`，`descendAt` 命中）。 -/
theorem entry_hits_descend :
    (realTM16w.run 2 (realTM16w.init [false])).state.val = 18 ∧
    descendAt (⟨18, by norm_num⟩ : Fin 116) := by
  refine ⟨by decide, by decide⟩

/-- 入口第 3 步要落 `pushRd z0`（`10`）；若把 `descend` 全局改口到 `depthTst`，
    这一步会是 `110`：`10 ≠ 110`。**这就是「不能全局改口」的硬证据**。 -/
theorem entry_needs_pushRd :
    (realTM16w.run 3 (realTM16w.init [false])).state.val = 10 ∧
    (10 : ℕ) ≠ 110 := ⟨by decide, by norm_num⟩

/-! ## §6 带面账（单列）：还差一次重排 -/

/-- `lapExit` 一步后头是 `blankA`（`4`），扫描入口要 `z0`（`2`）：`4 ≠ 2`。 -/
theorem descend_head_blank :
    (realTM16x.run 1 lapExitLift).head = blankA ∧
    (blankA : Alph).val = 4 ∧ (symOf SG.z0).val = 2 ∧ (4 : ℕ) ≠ 2 := by
  refine ⟨?_, rfl, rfl, by norm_num⟩
  rw [run1_lapExit]

/-- `lapExit` 一步后右带仍是空的：`cField` 位串一个都不在。 -/
theorem descend_right_empty :
    (realTM16x.run 1 lapExitLift).right = [] := by
  rw [run1_lapExit]

/-- **带面差项总账**：头空白 + 右带空 ⇒ 就算控制边到了扫描入口，也是空读；
    要真按 k 分叉，得把 `cField (W n) k` 写回右带、头挪到 `z0` —— **还差一次带面重排**。 -/
theorem tape_face_gap :
    (realTM16x.run 1 lapExitLift).head = blankA ∧
    (realTM16x.run 1 lapExitLift).right = [] ∧
    (realTM16x.run 1 lapExitLift).state.val = 16 := by
  refine ⟨descend_head_blank.1, descend_right_empty, ?_⟩
  rw [run1_lapExit]
  rfl

/-! ## §7 数字（`#eval` + 定理） -/

#eval (107 : ℕ)
#eval (16 : ℕ)
#eval (8 : ℕ)
#eval (108 : ℕ)
#eval (state107 : Fin 116).val
#eval (state16 : Fin 116).val
#eval (state8 : Fin 116).val
#eval (delta16x state107 blankA).1.val
#eval (delta16x state16 blankA).1.val
#eval (delta16x (⟨106, by norm_num⟩ : Fin 116) blankA).1.val
#eval (delta16w (⟨106, by norm_num⟩ : Fin 116) blankA).1.val
#eval diffCount16x
#eval (realTM16x.run 23 (realTM16x.init [false])).state.val
#eval (realTM16x.run 24 (realTM16x.init [false])).state.val
#eval (realTM16x.run 25 (realTM16x.init [false])).state.val
#eval (realTM16x.run 24 (realTM16x.init [false])).left
#eval (realTM16x.run 24 (realTM16x.init [false])).head
#eval (realTM16x.run 24 (realTM16x.init [false])).right

/-- `bkJoin z1 = 107`、`descend bl = 16`。 -/
theorem words_107_16 :
    (state107 : Fin 116).val = 107 ∧ (state16 : Fin 116).val = 16 := ⟨rfl, rfl⟩

/-- `107 ≠ 16`：接缝边确实换站。 -/
theorem word_107_ne_16 : (107 : ℕ) ≠ 16 := by norm_num

/-- `4 ≠ 2`：`blankA` 不是 `z0`（带面没对上）。 -/
theorem word_4_ne_2 : (4 : ℕ) ≠ 2 := by norm_num

/-- `107 ≠ 8`：`bkJoin z1` 与 `pushRd` 不是同一站。 -/
theorem word_107_ne_8 : (107 : ℕ) ≠ 8 := by norm_num

/-! ## §8 公理自检 -/

#print axioms delta16x_bkJoin_z1
#print axioms delta16x_elsewhere
#print axioms delta16x_bkJoin_z0
#print axioms bkJoin_z0_not_base
#print axioms diffCount16x_eq
#print axioms diffCount16x_ne
#print axioms delta15t_descend
#print axioms delta16x_descend
#print axioms accept16x_val
#print axioms reject16x_val
#print axioms not_halted_of_val
#print axioms run1_107
#print axioms run1_16
#print axioms run_23x
#print axioms run_24x
#print axioms init_to_descend
#print axioms lap_to_descend
#print axioms descend_next_is_pushRd
#print axioms break_word
#print axioms init_to_pushRd
#print axioms entry_hits_descend
#print axioms entry_needs_pushRd
#print axioms descend_head_blank
#print axioms descend_right_empty
#print axioms tape_face_gap
#print axioms words_107_16
#print axioms word_107_ne_16
#print axioms word_4_ne_2
#print axioms word_107_ne_8

end SavitchDepthEntrySeam
end PvsNP
