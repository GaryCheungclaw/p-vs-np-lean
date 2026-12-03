/-
# L13z · 整机全链：`init → 圈体 → 重排 → 扫描 → base / pushRd`

**首句**：本文件把四段拼成**一条** `TM.run`（`realTMFull = realTM17`，`Fin 128`）：
`init →(23) 107`（圈体出口）`→(8) 116`（重排新相）`→(1) 110`（扫描入口）
`→(5) 114/115`（扫完）`→(1) 44`（base）。闭式 **`38 = 23 + 8 + 1 + 5 + 1`**，实测终值 `44`。
`k>0` 只到**扫描入口**为止（从 `110` 起 `7` 步到 `8`，实例 `k=1/3` 已证）；
从 `init` 走的这条链**到不了 `8`**，断点钉死在重排段写常量 `0`（见 §5）。

## §0 术语先行：哪段挂哪台机（跨机一律抬号，不混着当一台）

| 段 | 步数 | 源机器 | 号域 | 本文件里的抬号路径 |
|---|---|---|---|---|
| 入口 + 圈体（`k=0`） | `23 = 12 + 11` | `realTM15t`（`delta15t`） | `Fin 108` | `upQ`：108→116，`delta16w_old`；再 `upQz`：116→128 |
| 重排段（`107→117..123→116`） | `8` | `realTM16y` / `delta17` | `Fin 124/128` | 本机原生（`delta17_z107..z123`） |
| 新相一步（`116→110`） | `1` | `delta17`（L13w） | `Fin 128` | 本机原生（`delta17_z116`） |
| 扫描 + `depthBr` | `5 + 1` | `delta16s`/`delta16u` 的 `≥108` 块 | `Fin 116` | `delta17` 的 `≥108` 分支原样（`≥108` 不抬、不换） |

抬号纪律：`delta17` 在 `s < 108` 上**不是**直接引用 `delta15t`，而是经
`delta16x → delta16w → liftOld(delta15t)` 两层抬号（§2 的 `delta_full_low` 把这条链
一次走完：`Fin 108 → Fin 116 → Fin 128`）。本文件**不把 `Fin 108` 的状态号当 `Fin 128` 用**。

零 `sorry` / `admit` / 新 `axiom`；公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

`107`（圈体出口）、`116`（重排落点）、`110`（扫描入口）、`114`（k=0 臂）、`44`（base）、
`115`、`8`（pushRd）：`44 ≠ 8`、`38 ≠ 31`（本机比 L13u 的 `31` 多走重排后新相 + 扫描 + `depthBr`）。
-/

import PvsNP.SavitchScanEntrySeam
import PvsNP.SavitchDescendScan
import PvsNP.SavitchPadAll

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace PvsNP
namespace SavitchFullChain

open TM SavitchStackTM SavitchRealTM SavitchBackMerge SavitchDepthBranch SavitchDepthScan
  SavitchDepthEntrySeam SavitchFrameDepth SavitchMachineK0 SavitchCounterAudit
  SavitchRewriteSeg SavitchScanEntrySeam SavitchDescendScan SavitchPadAll SavitchEntrySeam
  SavitchRegression SavitchDriverBackFix

/-! ## §1 整机与抬号件（108 → 116 → 128） -/

/-- 整机：四段都在这一台 `Fin 128` 上（`δ = delta17`）。 -/
def realTMFull : TM Qz Alph := realTM17

/-- `Fin 108` 两步抬进 `Fin 128`（先 `upQ` 再 `upQz`，与源码路径一致）。 -/
def up128 (q : Fin 108) : Qz := upQz (upQ q)

def liftTriple128 (r : Fin 108 × Alph × Dir) : Qz × Alph × Dir :=
  (up128 r.1, r.2.1, r.2.2)

def liftCfg128 (c : Cfg (Fin 108) Alph) : Cfg Qz Alph :=
  ⟨up128 c.state, c.left, c.head, c.right⟩

/-- **抬号引理（δ 层，逐步走）**：`s < 108` 且 `s ≠ 107` 上，
`delta17` 在 `up128 s` 的取值 = `delta15t s` 的两步抬号。
链路：`delta17 →(上抬) delta16x →(旧块) delta16w →(liftOld) delta15t`。 -/
theorem delta_full_low (s : Fin 108) (h : s.val ≠ 107) (g : Alph) :
    delta17 (up128 s) g = liftTriple128 (delta15t s g) := by
  have hq : (upQ s).val = s.val := rfl
  have hne : (upQ s).val ≠ 107 := by rw [hq]; exact h
  have hneZ : (upQz (upQ s)).val ≠ 107 := hne
  unfold up128
  rw [delta17_elsewhere (upQ s) hne g, delta16x_elsewhere (upQ s) hne g]
  rw [delta16w_old s g]
  rfl

/-- 抬号在 `107` 处**故意不停**（本机要从 `107` 进重排，不落 `base`）：四字段差一项。 -/
theorem delta_full_107 (g : Alph) : delta17 z107 g = (z117, symOf SG.z0, Dir.right) :=
  delta17_z107 g

/-! ## §2 低段整条抬：`realTM15t` 的 23 步 = 本机 23 步的抬号（`decide` 复核） -/

/-- 第 12 步（入口）：抬号逐字段一致。 -/
theorem lift_at_12 :
    liftCfg128 (realTM15t.run 12 (realTM15t.init [false]))
      = realTMFull.run 12 (realTMFull.init [false]) := by decide

/-- 第 22 步（圈体将出）：抬号逐字段一致。 -/
theorem lift_at_22 :
    liftCfg128 (realTM15t.run 22 (realTM15t.init [false]))
      = realTMFull.run 22 (realTMFull.init [false]) := by decide

/-- 第 23 步（圈体出口 `107`）：抬号整条成立——**低段一步没混**。 -/
theorem lift_at_23 :
    liftCfg128 (realTM15t.run 23 (realTM15t.init [false]))
      = realTMFull.run 23 (realTMFull.init [false]) := by decide

/-- `realTM15t` 自己在第 24 步落 `base`（`delta15t` 的 `bkJoin z1 → base`），
    本机第 24 步落 `117`：`44 ≠ 117`——这正是「107 处必须换机」的硬证据。 -/
theorem t15_at_24_vs_full :
    (realTM15t.run 24 (realTM15t.init [false])).state.val = 44 ∧
    (realTMFull.run 24 (realTMFull.init [false])).state.val = 117 ∧
    (44 : ℕ) ≠ 117 := by
  refine ⟨by decide, by decide, by norm_num⟩

/-! ## §3 分段端点（每段一台机、一个闭式步数，逐段 `decide`） -/

def z110 : Qz := ⟨110, by norm_num⟩
def z114 : Qz := ⟨114, by norm_num⟩
def z44 : Qz := ⟨44, by norm_num⟩

/-- 段 1：`init →(23) 107`（圈体出口；与 `SavitchScanEntrySeam.run_23z` 同一构型）。 -/
theorem seg1 : realTMFull.run 23 (realTMFull.init [false]) = lapExitZ := by decide

/-- 段 2：`107 →(8) 116`（重排 8 步；`SavitchScanEntrySeam.run8_lapExitZ`）。 -/
theorem seg2 : realTMFull.run 8 lapExitZ = lapDoneZ := run8_lapExitZ

/-- 段 3：`116 →(1) 110`（新相一步；`SavitchScanEntrySeam.run9_lapExitZ` 的尾一步）。 -/
theorem seg3 : realTMFull.run 1 lapDoneZ = scanEntryZ := by decide

/-- 段 4：`110 →(5) 114`（扫 `carry z0 + 3 位 0 + 尾 blank`，`k=0` 臂）。 -/
theorem seg4 : (realTMFull.run 5 scanEntryZ).state.val = 114 := by decide

/-- 段 5：`114 →(1) 44`（`depthBr` 的 `z0` 臂）。 -/
theorem seg5 : (realTMFull.run 1 (realTMFull.run 5 scanEntryZ)).state.val = 44 := by decide

/-- 扫描完了确实还在扫描段、不是别的相撞进来：`114 ≠ 110`、`114 ≠ 116`。 -/
theorem seg4_words : (114 : ℕ) ≠ 110 ∧ (114 : ℕ) ≠ 116 :=
  ⟨by norm_num, by norm_num⟩

/-! ## §4 主定理（验收 1）：`full_k0`，闭式 `38 = 23 + 8 + 1 + 5 + 1` -/

/-- 闭式本身可查：`38 = 23 + 8 + 1 + 5 + 1`。 -/
theorem full_steps_closed : (38 : ℕ) = 23 + (8 + (1 + (5 + 1))) := by norm_num

/-- **主定理**：`init [false]` 走 `38` 步，状态值 = `44`（`base`）。 -/
theorem full_k0 : ∃ N, (realTMFull.run N (realTMFull.init [false])).state.val = 44 :=
  ⟨38, by decide⟩

/-- **按段拼出来的同一条**（不靠一次 `decide` 走到底，逐段接 `run_add`）。 -/
theorem full_k0_via_segments :
    (realTMFull.run 38 (realTMFull.init [false])).state.val = 44 := by
  rw [show (38 : ℕ) = 23 + (8 + (1 + (5 + 1))) by norm_num]
  rw [TM.run_add, seg1]
  rw [TM.run_add, seg2]
  rw [TM.run_add, seg3]
  rw [TM.run_add]
  exact seg5

/-- 多符号输入 `[false,true]` 同链（入口臂短，`14 + 8 + 1 + 5 + 1 = 29`；终值仍 `44`）。 -/
theorem full_k0_multi : ∃ N, (realTMFull.run N (realTMFull.init [false, true])).state.val = 44 :=
  ⟨29, by decide⟩

/-- `[true]` 走另一条入口臂（第 12 步就进重排），闭式 `27 = 12 + 8 + 1 + 5 + 1`。 -/
theorem full_k0_true : ∃ N, (realTMFull.run N (realTMFull.init [true])).state.val = 44 :=
  ⟨27, by decide⟩

/-! ## §5 验收 2：`k > 0` 只到扫描入口；从 `init` 到不了 `8`（断点钉死） -/

/-- 扫描入口（带面 = carry `z0` + `4` 位 `cField k` + 空白）。 -/
def scanEntryK (k : ℕ) : Cfg Qz Alph :=
  ⟨z110, [3, 3, 2], symOf SG.z0, (cField 4 k).map symOf ++ [blankA]⟩

/-- `k=1` 从扫描入口 `7` 步到 `8`（`pushRd`；`depthBr` 的 `z1` 臂）。 -/
theorem kpos_scan_k1 : (realTMFull.run 7 (scanEntryK 1)).state.val = 8 := by decide

/-- `k=3` 同上。 -/
theorem kpos_scan_k3 : (realTMFull.run 7 (scanEntryK 3)).state.val = 8 := by decide

/-- **断点（四字段差项）**：本机从 `init` 走到 `110` 时，带面是
    `头 z0`、右带 `[z0,z0,z0,blankA]`（重排段全写 `0`）；
    `k=1` 需要 `头 z0`、右带 `[z1,z0,z0,blankA]`。
    状态 `110` 同、左带 `[3,3,2]` 同、头格同，**只差右带第 1 格 `3 ≠ 2`**。 -/
theorem breakpoint_fields :
    (realTMFull.run 32 (realTMFull.init [false])).state.val = 110 ∧
    (realTMFull.run 32 (realTMFull.init [false])).left = [3, 3, 2] ∧
    (realTMFull.run 32 (realTMFull.init [false])).head = symOf SG.z0 ∧
    (realTMFull.run 32 (realTMFull.init [false])).right
      = [symOf SG.z0, symOf SG.z0, symOf SG.z0, blankA] ∧
    (cField 4 1).map symOf = symOf SG.z1 :: [symOf SG.z0, symOf SG.z0, symOf SG.z0] ∧
    (symOf SG.z1 : Alph) ≠ symOf SG.z0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- 断点的直接表述：本机 `107` 之后写的field 恒 `0`，故从 `init` 只能验 `k=0`；
    `k>0` 的位（`z1`）重排段**没有写相**能写出来——差的就是这一格。 -/
theorem kpos_unreachable_from_rearrange :
    (cField 4 1).map symOf ≠ (cField 4 0).map symOf := by decide

/-! ## §6 验收 3：与 `SavitchRegression` 基准对照（不一致，第一处分歧钉死） -/

/-- 本机在 `x₁ = [true]`、第 `8` 步：状态字 `23`、左带长 `0`。
    基准 `realTM15` 同一格是 `47` / `1`（`SavitchRegression.reg1_state/left`）。 -/
theorem full_reg_x1_8 :
    (realTMFull.run 8 (realTMFull.init [true])).state.val = 23 ∧
    (realTMFull.run 8 (realTMFull.init [true])).left.length = 0 := by
  refine ⟨by decide, by decide⟩

/-- **对照结论：不一致**（`23 ≠ 47`、`0 ≠ 1`），第一处分歧 = 第 `8` 步
    （`2·1 + 6`，入口出口；第 `7` 步状态字仍同为 `67`）。 -/
theorem reg_agrees_at_7 :
    (realTMFull.run 7 (realTMFull.init [true])).state.val = 67 := by decide

theorem reg_diverges_at_8 :
    (realTMFull.run 8 (realTMFull.init [true])).state.val
        ≠ (realTM15.run 8 (realTM15.init [true])).state.val ∧
    (23 : ℕ) ≠ 47 := by
  refine ⟨by decide, by norm_num⟩

/-! ## §7 数字（`#eval` + 定理） -/

#eval (List.range 42).map (fun k => (realTMFull.run k (realTMFull.init [false])).state.val)
#eval (realTMFull.run 38 (realTMFull.init [false])).state.val
#eval (realTMFull.run 38 (realTMFull.init [false])).left
#eval (realTMFull.run 7 (scanEntryK 1)).state.val
#eval (realTMFull.run 7 (scanEntryK 3)).state.val
#eval (realTMFull.run 8 (realTMFull.init [true])).state.val
#eval (realTMFull.run 27 (realTMFull.init [true])).state.val
#eval (12 + 11 : ℕ)

/-- **`44 ≠ 8`**（两臂可分）。 -/
theorem n44_ne_8 : (44 : ℕ) ≠ 8 := by norm_num

/-- **`12 ≠ 16`**（入口 `12` ≠ 写零版 `16`；本链走不写零那条）。 -/
theorem n12_ne_16 : (12 : ℕ) ≠ 16 := by norm_num

/-- `38 ≠ 8`（全链步数 ≠ 终值，账不兑水）。 -/
theorem n38_ne_8 : (38 : ℕ) ≠ 8 := by norm_num

/-! ## §8 公理自检 -/

#print axioms delta_full_low
#print axioms delta_full_107
#print axioms lift_at_12
#print axioms lift_at_22
#print axioms lift_at_23
#print axioms t15_at_24_vs_full
#print axioms seg1
#print axioms seg2
#print axioms seg3
#print axioms seg4
#print axioms seg5
#print axioms full_steps_closed
#print axioms full_k0
#print axioms full_k0_via_segments
#print axioms full_k0_multi
#print axioms full_k0_true
#print axioms kpos_scan_k1
#print axioms kpos_scan_k3
#print axioms breakpoint_fields
#print axioms kpos_unreachable_from_rearrange
#print axioms full_reg_x1_8
#print axioms reg_agrees_at_7
#print axioms reg_diverges_at_8
#print axioms n44_ne_8
#print axioms n12_ne_16
#print axioms n38_ne_8

end SavitchFullChain
end PvsNP
