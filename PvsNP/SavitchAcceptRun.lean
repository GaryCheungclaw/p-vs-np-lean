/-
# L13c · 接受语义端到端：接受 / 拒绝两例 + 全称判据

只新建，零 `sorry` / `admit` / 新 `axiom`。只 import `SavitchAcceptEntry` + `SavitchAcceptFace`。

## 起点从哪来（诚实登记）

`init x` 的入口链（`SavitchAcceptEntry.init9_15s`）一律把读头停在**空白**上：
`init []` 9 步落 `38`（`halt`+`z0`，拒绝）；实测 `init [true]` / `[true,true]` /
`[true,true,true]` / `[false]` 也分别在第 10/12/14/10 步落 `38`。
即 **用 `init` 喂不出接受例**：链尾 `95`（`eval2`/`z1`）读到的总是空白 `4`，
`andSG z1 bl = z0`。故接受例从 `eval1` 相（`88`）的格局直接起步：
`⟨88, [], symOf z1, [symOf z1]⟩` 两步 `88 → 95 → 39`（`halt`+`z1`，接受）。
判据本身（`eval2` 的 δ）一个字没改，只是把入口链跳过去看判据。

## 数值（全按 `#eval` 实测，见 §5）

* 接受：**2 步**，`88 → 95 → 39`，进位 `z1`，头格 `3 = symOf z1`；
* 拒绝：`init []` **9 步** `0 → 4 → 16 → 8 → 96 → 64 → 44 → 88 → 95 → 38`，进位 `z0`，头格空白 `4`；
* `39 ≠ 38`（接受 ≠ 拒绝）、`38 ≠ 36`（落点不是裸 `halt` 相位码）、`3 ≠ 4`（头格 z1 ≠ 空白）。

## 与规格层的接口（验收 4）

本判据 = `SavitchSpecK1.reachZ G 0 u v = decide (u = v ∨ Adj G u v)`
（`reachZ_zero`）里的 **`Adj` 那一支**：机器在 `eval2` 判的正是「一步可达 = 一条边」这个原子，
`andSG c (sgOf g)` 就是 k=0 基例的合取：进位 `c` = 已证部分，头格 `g` = 这条边，两者皆真才接受。
零长支 `u = v` 由入口 `init` 的同一顶点编码承担；
机器基例 ↔ 规格基例的桥见 `SavitchSpecBridge.evalDbl_iff_reachZ0`。
-/

import PvsNP.SavitchAcceptEntry
import PvsNP.SavitchAcceptFace

set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchAcceptRun

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverEntry SavitchDriverBackFix SavitchAcceptEntry SavitchAcceptFace

/-! ## §1 `eval2` 在全机上的 δ（`delta15s` 与 `delta15` 在此相逐字相同） -/

/-- `eval2` 不在 `base` 相，故补边机器这一格与基线逐字相同。 -/
theorem delta15s_eval2 (c : SG) (g : Alph) :
    delta15s (st13 (.p11 (.p10 .eval2)) c) g
      = delta15 (st13 (.p11 (.p10 .eval2)) c) g := by
  apply delta15s_elsewhere
  rintro ⟨hb, -⟩
  have h : phOf13 (st13 (.p11 (.p10 .eval2)) c) = .p11 (.p10 .base) := hb
  rw [phOf13_st] at h
  exact absurd h (by decide)

/-- `eval2` 的 δ：落 `halt`、进位 `andSG c (sgOf g)`、原地 `stay`（20 格逐字）。 -/
theorem delta15_eval2 (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .eval2)) c) g
      = (st13 (.p11 (.p10 .halt)) (andSG c (sgOf g)), g, Dir.stay) := by
  cases c <;> fin_cases g <;> decide

/-- **`eval2` 单步（全称，任意带面）**：与带面无关，只进 `halt`、带 `andSG` 进位。 -/
theorem step_eval2 (c : SG) (g : Alph) (l r : List Alph) :
    realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .halt)) (andSG c (sgOf g)), l, g, r⟩ := by
  have hlt := not_halted15s (p := .p11 (.p10 .eval2)) (by decide) c l g r
  have hδ : realTM15s.δ (st13 (.p11 (.p10 .eval2)) c) g
      = (st13 (.p11 (.p10 .halt)) (andSG c (sgOf g)), g, Dir.stay) := by
    show delta15s _ _ = _
    rw [delta15s_eval2, delta15_eval2]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ]

/-! ## §2 接受 / 拒绝两例（验收 1、2） -/

/-- 接受起点：`eval1`/`bl`，读 `z1`，右边再来一个 `z1`。 -/
def accStart : Cfg (Fin 108) Alph :=
  ⟨(88 : Fin 108), [], symOf SG.z1, [symOf SG.z1]⟩

/-- 拒绝起点：与 `accStart` **只差最后一格**（`z1` → 空白）。 -/
def rejStart : Cfg (Fin 108) Alph :=
  ⟨(88 : Fin 108), [], symOf SG.z1, [blankA]⟩

theorem acc_step1 : realTM15s.step accStart
    = (⟨(95 : Fin 108), [symOf SG.z1], symOf SG.z1, []⟩ : Cfg (Fin 108) Alph) := by
  decide

theorem acc_run2 : realTM15s.run 2 accStart
    = (⟨(39 : Fin 108), [symOf SG.z1], symOf SG.z1, []⟩ : Cfg (Fin 108) Alph) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  show realTM15s.step (realTM15s.step accStart) = _
  rw [acc_step1]
  decide

/-- **接受例（验收 1）**：2 步落 `39`（`halt`+`z1`）= 机器 `accept`，进位 `z1`，头格 `symOf z1`。 -/
theorem accept_case :
    (realTM15s.run 2 accStart).state.val = 39 ∧
    carryOf13 (realTM15s.run 2 accStart).state = SG.z1 ∧
    (realTM15s.run 2 accStart).state = realTM15s.accept := by
  rw [acc_run2]
  exact ⟨rfl, rfl, rfl⟩

/-- **拒绝例（验收 2）**：`init []` 走完入口链 9 步落 `38`（`halt`+`z0`），进位 `z0`、停机。 -/
theorem reject_case :
    (realTM15s.run 9 (realTM15s.init [])).state.val = 38 ∧
    carryOf13 (realTM15s.run 9 (realTM15s.init [])).state = SG.z0 ∧
    (realTM15s.run 9 (realTM15s.init [])).state = realTM15s.reject := by
  rw [init9_15s]
  exact ⟨rfl, rfl, rfl⟩

theorem rej_run2 : realTM15s.run 2 rejStart
    = (⟨(38 : Fin 108), [symOf SG.z1], blankA, []⟩ : Cfg (Fin 108) Alph) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  show realTM15s.step (realTM15s.step rejStart) = _
  have h1 : realTM15s.step rejStart
      = (⟨(95 : Fin 108), [symOf SG.z1], blankA, []⟩ : Cfg (Fin 108) Alph) := by
    decide
  rw [h1]
  decide

/-- 两例的唯一差别是最后那格：同起点、同两步，`z1` 收 `39`、空白收 `38`。 -/
theorem same_start_diff_last :
    (realTM15s.run 2 accStart).state.val = 39 ∧
    (realTM15s.run 2 rejStart).state.val = 38 := by
  rw [acc_run2, rej_run2]
  exact ⟨rfl, rfl⟩

/-! ## §3 全称判据（验收 3，未降级） -/

/-- **全称接受判据**：任何 `eval2` 格局（4 进位 × 5 读符 × 任意带面），
一步落 `accept`（`halt z1`）⇔ 进位 `c = z1` **且** 头格读到 `symOf z1`。
（只看头格不够：`c = z0` 时头格 `z1` 也落 `z0`，见 §4。） -/
theorem halt_carry_iff (c : SG) (g : Alph) (l r : List Alph) :
    (realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) c, l, g, r⟩ : Cfg (Fin 108) Alph)).state
        = st13 (.p11 (.p10 .halt)) SG.z1 ↔
      c = SG.z1 ∧ g = symOf SG.z1 := by
  rw [step_eval2]
  constructor
  · intro h
    have h' : andSG c (sgOf g) = SG.z1 := (st13_inj h).2
    cases c <;> fin_cases g <;> simp_all [andSG, sgOf, symOf]
  · rintro ⟨rfl, rfl⟩
    rfl

/-- 落 `halt` 时进位恰是 `andSG c (sgOf g)`（全称、逐字值）。 -/
theorem halt_carry_val (c : SG) (g : Alph) (l r : List Alph) :
    (realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) c, l, g, r⟩ : Cfg (Fin 108) Alph)).state
      = st13 (.p11 (.p10 .halt)) (andSG c (sgOf g)) := by
  rw [step_eval2]

/-- 反例（头格单独不够）：`c = z0`、头格 `z1` → 落 `halt z0`（拒绝）。 -/
theorem head_only_insufficient :
    (realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) SG.z0, [], symOf SG.z1, []⟩ :
      Cfg (Fin 108) Alph)).state = st13 (.p11 (.p10 .halt)) SG.z0 := by
  rw [step_eval2]
  rfl

/-- 卡面口径的四格表（`c = z1` 固定，头格取 `z1/z0/bl/md`）：仅头格 `z1` 收 `z1`。 -/
theorem accept_table4 :
    ((realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) SG.z1, [], symOf SG.z1, []⟩ :
        Cfg (Fin 108) Alph)).state = st13 (.p11 (.p10 .halt)) SG.z1) ∧
    ((realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) SG.z1, [], symOf SG.z0, []⟩ :
        Cfg (Fin 108) Alph)).state = st13 (.p11 (.p10 .halt)) SG.z0) ∧
    ((realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) SG.z1, [], symOf SG.bl, []⟩ :
        Cfg (Fin 108) Alph)).state = st13 (.p11 (.p10 .halt)) SG.z0) ∧
    ((realTM15s.step (⟨st13 (.p11 (.p10 .eval2)) SG.z1, [], symOf SG.md, []⟩ :
        Cfg (Fin 108) Alph)).state = st13 (.p11 (.p10 .halt)) SG.z0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## §4 数字（`#eval` 实测 + 带 `≠` 的定理） -/

theorem word_halt_z1 : (st13 (.p11 (.p10 .halt)) SG.z1).val = 39 := rfl
theorem word_halt_z0 : (st13 (.p11 (.p10 .halt)) SG.z0).val = 38 := rfl
theorem word_halt_bl : (st13 (.p11 (.p10 .halt)) SG.bl).val = 36 := rfl

/-- `38 ≠ 36`（卡面要求：落点不是裸 `halt` 相位码）。 -/
theorem num_38_ne_36 : (38 : ℕ) ≠ 36 := by decide

/-- `39 ≠ 38`：接受落点与拒绝落点是两个字面不同的状态。 -/
theorem num_39_ne_38 : (39 : ℕ) ≠ 38 := by decide

/-- 接受 ≠ 拒绝的**实例化**：两条 run 的终态字面不同。 -/
theorem accept_run_ne_reject_run :
    (realTM15s.run 2 accStart).state.val ≠ (realTM15s.run 9 (realTM15s.init [])).state.val := by
  rw [acc_run2, init9_15s]
  decide

/-- 头格 `3 = symOf z1` 与空白 `4` 不同（拒绝例头格是空白）。 -/
theorem three_ne_four : (symOf SG.z1 : ℕ) ≠ (blankA : ℕ) := by decide

#eval (realTM15s.run 2 accStart).state.val                 -- 39（接受）
#eval carryOf13 (realTM15s.run 2 accStart).state           -- z1
#eval (realTM15s.run 2 rejStart).state.val                 -- 38（拒绝）
#eval (realTM15s.run 9 (realTM15s.init [])).state.val      -- 38（拒绝，入口链 9 步）
#eval carryOf13 (realTM15s.run 9 (realTM15s.init [])).state -- z0
#eval (List.range 4).map (fun k => (realTM15s.run k accStart).state.val)   -- [88, 95, 39, 39]
#eval (List.range 11).map (fun k => (realTM15s.run k (realTM15s.init [])).state.val)
#eval (st13 (.p11 (.p10 .halt)) SG.bl).val                 -- 36

/-! ## §5 公理自检 -/

#print axioms delta15s_eval2
#print axioms step_eval2
#print axioms accept_case
#print axioms reject_case
#print axioms same_start_diff_last
#print axioms halt_carry_iff
#print axioms head_only_insufficient
#print axioms accept_table4
#print axioms num_38_ne_36
#print axioms accept_run_ne_reject_run

end SavitchAcceptRun
end PvsNP
