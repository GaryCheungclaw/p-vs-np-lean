/-
# L7eo · 控制边：`init → test → descend → pushRd`、`back → merge`、`popRd → base`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 做了什么（设计层 `stepK8`）

1. **`init` 出边**：`init → test`（真转发，不是恒等）。从 `start = ⟨bl, init, [], []⟩` 一步
   离开 —— `L7en` 的 `never_halts_from_start` 的病根（`init` 恒等）在这里被拔掉。
2. **`test → descend → pushRd`**：两条控制边，两相位编码形状相同（都落在 `enc` 的
   `_` 兜底支），真机器上只差状态字（见 §5「机器可实现性」）。
3. **`back → mergeAll / mergeAny`**：按 `carry`（τ 位）选门（`mergePhase`），且
   `scratch` 空时 `back → popRd`（带子结果才合并，否则上弹）。
4. **`popRd → base`**：栈空 = 到最后一级，直接进 `base` 判定；否则仍走 `popMv`。
5. **补全入边**：`backOpen → readParent`、`readParent → depthInc`、`depthInc` 收官
   `→ pushRd`、`mergeAll/Any → depthDec`、`depthDec` 收官 `→ back`（沿用 `stepK`）。

## 唯一验收 `control_complete`

16 个相位（卡写 15，`phaseList7` 实为 16）**每个都有入边，或就是 `start`（`init`）**：
`control_complete` 逐相位给出前驱状态与 `rfl` 证据；`no_dead_point` 给出反向（除 `halt`
外的每个相位都有「离开自己」的出边）—— 故除 `halt`（接受/拒绝终态）外无第二个死点。

## 诚实边界

`stepK8` 是**设计层**控制图；`realTM7` 的 δ 只有 10 个相位与 `stepK` 咬合。
其中 `init→test`、`test→descend`、`descend→pushRd` 三边两相位编码形状相同，
机器上只需改状态字即可（§6 给了 `enc` 形状引理；真 δ 单步仍未写）；其余 6 条
（`back→popRd`、`back→merge*`、`popRd→base` 的非空栈分支、`backOpen→readParent`、
`readParent→depthInc`、`merge*→depthDec`、`depthInc→pushRd`）跨帧/跨布局，需要搬运桥，
属下一卡。本卡交付的是**图完整性**（验收）而非整机 `step_eq8`。
-/

import PvsNP.SavitchFullRun

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchControl

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM SavitchRealTQBF SavitchRealTQBF2 SavitchFullRun

/-! ## §1 控制层单步 `stepK8`（在 `stepK` 上只改写控制相位） -/

/-- 设计层控制单步：活动相位沿用 `stepK`，控制相位补真转发。 -/
def stepK8 (n : ℕ) (s : K7) : K7 :=
  match s.ph with
  | .init => { s with ph := .test }
  | .test => { s with ph := .descend }
  | .descend => { s with ph := .pushRd }
  | .back =>
      match s.scratch with
      | [] => { s with ph := .popRd }
      | _ :: _ => { s with ph := mergePhase s.carry }
  | .backOpen => { s with ph := .readParent }
  | .popRd =>
      match s.stack with
      | [] => { s with ph := .base }
      | a :: t => { s with carry := a, stack := t, ph := .popMv }
  | .readParent =>
      { s with carry := peekN (parentAccOffset n) s.stack,
               stack := s.stack.take (parentAccOffset n),
               scratch := s.stack.drop (parentAccOffset n),
               ph := .depthInc }
  | .depthInc =>
      match s.stack with
      | [] => { s with ph := .pushRd }
      | .z0 :: t => { s with carry := .z1, stack := s.scratch, scratch := t, ph := .pushRd }
      | .z1 :: t => { s with scratch := .z0 :: s.scratch, stack := t, ph := .depthInc }
      | a :: t => { s with stack := a :: t }
  | .mergeAll => { s with carry := andSG s.carry (topSym s.scratch),
                          scratch := s.scratch.tail, ph := .depthDec }
  | .mergeAny => { s with carry := orSG s.carry (topSym s.scratch),
                          scratch := s.scratch.tail, ph := .depthDec }
  | _ => stepK n s

/-- 活动相位（真 δ 已咬合的那 10 个里不动的部分）上，`stepK8 = stepK`。 -/
theorem stepK8_preserved (n : ℕ) (s : K7)
    (h : s.ph = .pushRd ∨ s.ph = .pushWr ∨ s.ph = .base ∨
         s.ph = .popMv ∨ s.ph = .depthDec ∨ s.ph = .halt) :
    stepK8 n s = stepK n s := by
  obtain ⟨c, p, stk, scr⟩ := s
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## §2 控制边（逐条，`rfl` 硬核） -/

theorem edge_init_test (n : ℕ) :
    (stepK8 n ⟨SG.bl, .init, [], []⟩).ph = .test := rfl

theorem edge_test_descend (n : ℕ) :
    (stepK8 n ⟨SG.bl, .test, [], []⟩).ph = .descend := rfl

theorem edge_descend_pushRd (n : ℕ) :
    (stepK8 n ⟨SG.bl, .descend, [], []⟩).ph = .pushRd := rfl

/-- `back` 带子结果 + τ=`z1` → ∧ 支。 -/
theorem edge_back_mergeAll (n : ℕ) :
    (stepK8 n ⟨SG.z1, .back, [], [SG.z1]⟩).ph = .mergeAll := rfl

/-- `back` 带子结果 + τ=`z0` → ∨ 支（同一状态换 τ 位即换门）。 -/
theorem edge_back_mergeAny (n : ℕ) :
    (stepK8 n ⟨SG.z0, .back, [], [SG.z1]⟩).ph = .mergeAny := rfl

/-- `back` 无子结果 → 上弹 `popRd`。 -/
theorem edge_back_popRd (n : ℕ) :
    (stepK8 n ⟨SG.bl, .back, [], []⟩).ph = .popRd := rfl

/-- `popRd` 栈空（最后一级）→ `base`。 -/
theorem edge_popRd_base (n : ℕ) :
    (stepK8 n ⟨SG.bl, .popRd, [], []⟩).ph = .base := rfl

/-- `popRd` 栈非空 → 仍走 `popMv`（两相擦格不变）。 -/
theorem edge_popRd_popMv (n : ℕ) :
    (stepK8 n ⟨SG.bl, .popRd, [SG.z1], []⟩).ph = .popMv := rfl

theorem edge_popMv_back (n : ℕ) :
    (stepK8 n ⟨SG.bl, .popMv, [], []⟩).ph = .back := rfl

theorem edge_base_backOpen (n : ℕ) :
    (stepK8 n ⟨SG.bl, .base, [], []⟩).ph = .backOpen := rfl

theorem edge_backOpen_readParent (n : ℕ) :
    (stepK8 n ⟨SG.bl, .backOpen, [], []⟩).ph = .readParent := rfl

theorem edge_readParent_depthInc (n : ℕ) :
    (stepK8 n ⟨SG.bl, .readParent, [], []⟩).ph = .depthInc := rfl

theorem edge_depthInc_pushRd (n : ℕ) :
    (stepK8 n ⟨SG.bl, .depthInc, [], []⟩).ph = .pushRd := rfl

theorem edge_mergeAll_depthDec (n : ℕ) :
    (stepK8 n ⟨SG.bl, .mergeAll, [], []⟩).ph = .depthDec := rfl

theorem edge_mergeAny_depthDec (n : ℕ) :
    (stepK8 n ⟨SG.bl, .mergeAny, [], []⟩).ph = .depthDec := rfl

theorem edge_depthDec_back (n : ℕ) :
    (stepK8 n ⟨SG.bl, .depthDec, [SG.z1], []⟩).ph = .back := rfl

theorem edge_pushRd_pushWr (n : ℕ) :
    (stepK8 n ⟨SG.bl, .pushRd, [], [SG.z1]⟩).ph = .pushWr := rfl

theorem edge_pushWr_pushRd (n : ℕ) :
    (stepK8 n ⟨SG.bl, .pushWr, [], []⟩).ph = .pushRd := rfl

theorem edge_pushRd_halt (n : ℕ) :
    (stepK8 n ⟨SG.bl, .pushRd, [], []⟩).ph = .halt := rfl

/-! ## §3 验收：`control_complete`（每个相位有入边，或就是 `start`） -/

/-- **15+1 相位全覆盖**：`init` 是 `start`；其余 15 个都给出一个前驱状态，
其 `stepK8` 落进该相位（`rfl`）。 -/
theorem control_complete (n : ℕ) (p : Ph7) :
    p = .init ∨ ∃ s : K7, (stepK8 n s).ph = p := by
  cases p
  case init => exact Or.inl rfl
  case test => exact Or.inr ⟨⟨SG.bl, .init, [], []⟩, rfl⟩
  case descend => exact Or.inr ⟨⟨SG.bl, .test, [], []⟩, rfl⟩
  case pushRd => exact Or.inr ⟨⟨SG.bl, .descend, [], []⟩, rfl⟩
  case pushWr => exact Or.inr ⟨⟨SG.bl, .pushRd, [], [SG.z1]⟩, rfl⟩
  case popRd => exact Or.inr ⟨⟨SG.bl, .back, [], []⟩, rfl⟩
  case popMv => exact Or.inr ⟨⟨SG.bl, .popRd, [SG.z1], []⟩, rfl⟩
  case back => exact Or.inr ⟨⟨SG.bl, .popMv, [], []⟩, rfl⟩
  case backOpen => exact Or.inr ⟨⟨SG.bl, .base, [], []⟩, rfl⟩
  case halt => exact Or.inr ⟨⟨SG.bl, .pushRd, [], []⟩, rfl⟩
  case readParent => exact Or.inr ⟨⟨SG.bl, .backOpen, [], []⟩, rfl⟩
  case base => exact Or.inr ⟨⟨SG.bl, .popRd, [], []⟩, rfl⟩
  case mergeAll => exact Or.inr ⟨⟨SG.z1, .back, [], [SG.z1]⟩, rfl⟩
  case mergeAny => exact Or.inr ⟨⟨SG.z0, .back, [], [SG.z1]⟩, rfl⟩
  case depthInc => exact Or.inr ⟨⟨SG.bl, .readParent, [], []⟩, rfl⟩
  case depthDec => exact Or.inr ⟨⟨SG.bl, .mergeAll, [], []⟩, rfl⟩

/-- **无第二个死点**：除 `halt`（终态）外，每个相位都存在一个「离开自己」的状态。 -/
theorem no_dead_point (n : ℕ) (p : Ph7) (hp : p ≠ .halt) :
    ∃ s : K7, (stepK8 n s).ph ≠ p := by
  cases p
  case halt => exact absurd rfl hp
  case init => exact ⟨⟨SG.bl, .init, [], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case test => exact ⟨⟨SG.bl, .test, [], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case descend => exact ⟨⟨SG.bl, .descend, [], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case pushRd => exact ⟨⟨SG.bl, .pushRd, [], [SG.z1]⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case pushWr => exact ⟨⟨SG.bl, .pushWr, [], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case popRd => exact ⟨⟨SG.bl, .popRd, [SG.z1], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case popMv => exact ⟨⟨SG.bl, .popMv, [], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case back => exact ⟨⟨SG.z1, .back, [], [SG.z1]⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case backOpen => exact ⟨⟨SG.bl, .backOpen, [], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case readParent => exact ⟨⟨SG.bl, .readParent, [], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case base => exact ⟨⟨SG.bl, .base, [], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case mergeAll => exact ⟨⟨SG.bl, .mergeAll, [], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case mergeAny => exact ⟨⟨SG.bl, .mergeAny, [], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case depthInc => exact ⟨⟨SG.bl, .depthInc, [], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩
  case depthDec => exact ⟨⟨SG.bl, .depthDec, [SG.z1], []⟩, by simp [stepK8, SavitchRealTQBF2.stepK, SavitchRealTQBF2.mergePhase]⟩

/-- **验收总装**：入边完备 + 出边完备（`halt` 外无死点）。 -/
theorem control_graph_complete (n : ℕ) :
    (∀ p : Ph7, p = .init ∨ ∃ s : K7, (stepK8 n s).ph = p) ∧
    (∀ p : Ph7, p ≠ .halt → ∃ s : K7, (stepK8 n s).ph ≠ p) :=
  ⟨control_complete n, no_dead_point n⟩

/-! ## §4 拔掉 `init` 死点：从真 `start` 一步动 -/

/-- 真机器 `start` 就是 `init` 编码（沿用 `L7en`）。 -/
theorem start_is_init : startCfg = (SavitchRealTQBF2.enc 0 ⟨SG.bl, .init, [], []⟩ : Cfg (Fin 64) Alph) := start_is_enc

/-- 控制层上 `start` 一步转 `test`：不再原地不动。 -/
theorem start_moves :
    (stepK8 0 ⟨SG.bl, .init, [], []⟩).ph = .test := rfl

/-- 旧断点 `init` 恒等的对照：`stepK` 下它不动，`stepK8` 下它动。 -/
theorem init_old_fixed (n : ℕ) (c : SG) (stk scr : List SG) :
    SavitchRealTQBF2.stepK n ⟨c, .init, stk, scr⟩ = ⟨c, .init, stk, scr⟩ := rfl

theorem init_new_moves (n : ℕ) (c : SG) (stk scr : List SG) :
    (stepK8 n ⟨c, .init, stk, scr⟩).ph = .test := rfl

/-! ## §5 状态数字面：不随 `n` 变（16 × 4 = 64） -/

def stateCount8 (n : ℕ) : ℕ := phaseList7.length * 4

theorem stateCount8_eq (n : ℕ) : stateCount8 n = 64 := by
  simp [stateCount8, phaseList7_length]

theorem stateCount8_indep (n m : ℕ) : stateCount8 n = stateCount8 m := rfl

theorem stateCount8_same_as_L7em (n : ℕ) : stateCount8 n = SavitchRealTQBF2.stateCount7 n := rfl

/-! ## §6 机器可实现性（形状级）：`init→test→descend→pushRd` 三边 `enc` 形状相同 -/

/-- 这四相位的 `enc` 全落 `_` 兜底支：左 = 栈、头 = `scratch` 头、右 = `scratch` 尾。
       故控制层换相位在真机器上只差状态字（一步可达）。 -/
theorem enc_shape_ctrl (n : ℕ) (c : SG) (p : Ph7)
    (hp : p = .init ∨ p = .test ∨ p = .descend ∨ p = .pushRd)
    (stk scr : List SG) :
    (SavitchRealTQBF2.enc n ⟨c, p, stk, scr⟩ : Cfg (Fin 64) Alph) =
      ⟨st7 p c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

/-! ## §7 数值自检 -/

#eval (stepK8 4 ⟨SG.bl, .init, [], []⟩).ph
#eval (stepK8 4 ⟨SG.bl, .test, [], []⟩).ph
#eval (stepK8 4 ⟨SG.bl, .descend, [], []⟩).ph
#eval (stepK8 4 ⟨SG.z1, .back, [], [SG.z1]⟩).ph
#eval (stepK8 4 ⟨SG.z0, .back, [], [SG.z1]⟩).ph
#eval (stepK8 4 ⟨SG.bl, .back, [], []⟩).ph
#eval (stepK8 4 ⟨SG.bl, .popRd, [], []⟩).ph
#eval (stepK8 4 ⟨SG.bl, .popRd, [SG.z1], []⟩).ph
#eval (stepK8 4 ⟨SG.bl, .mergeAll, [], []⟩).ph
#eval (stepK8 4 ⟨SG.bl, .backOpen, [], []⟩).ph
#eval (stepK8 4 ⟨SG.bl, .readParent, [], []⟩).ph
#eval (stepK8 4 ⟨SG.bl, .depthInc, [], []⟩).ph
#eval stateCount8 4
#eval phaseList7.length

example : (stepK8 4 ⟨SG.bl, .init, [], []⟩).ph ≠ (stepK8 4 ⟨SG.bl, .test, [], []⟩).ph := by
  decide
example : stateCount8 9 = 64 := rfl

/-! ## §8 公理自检 -/

#print axioms stepK8_preserved
#print axioms edge_init_test
#print axioms edge_test_descend
#print axioms edge_descend_pushRd
#print axioms edge_back_mergeAll
#print axioms edge_back_mergeAny
#print axioms edge_back_popRd
#print axioms edge_popRd_base
#print axioms edge_popRd_popMv
#print axioms edge_popMv_back
#print axioms edge_backOpen_readParent
#print axioms edge_readParent_depthInc
#print axioms edge_depthInc_pushRd
#print axioms edge_mergeAll_depthDec
#print axioms edge_mergeAny_depthDec
#print axioms edge_depthDec_back
#print axioms edge_pushRd_pushWr
#print axioms edge_pushWr_pushRd
#print axioms edge_pushRd_halt
#print axioms control_complete
#print axioms no_dead_point
#print axioms control_graph_complete
#print axioms start_is_init
#print axioms start_moves
#print axioms stateCount8_eq
#print axioms stateCount8_indep
#print axioms enc_shape_ctrl

end SavitchControl
end PvsNP
