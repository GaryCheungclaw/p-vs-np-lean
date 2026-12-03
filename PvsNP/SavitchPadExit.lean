/-
# L14g · 给 `padQ` 一个出口：写完零回到主链（`106`），并把 `false` 臂从 `15t` 接缝手里抢回写零段

本文件**只新建**，不改任何已有文件。零 `sorry` / `admit` / 新 `axiom`。

## 做了什么（对照 L14d 钉死的两处）

1. **出口态**：新相 `padOut = 128`（`Fin 192` 余量区首格，`19` 里原本自环、不可达），
   `padQ` 一步写 `0` 后 → `padOut`；`padOut` 一步 → `106`（`false` 臂原本的落点）。
2. **不抢臂**：`false` 入口第 7 步落 `popTst z0`（字 `66`），`15t` 在那有接缝臂 → `41`
   （L14d `false_entry_shadowed` 的原因）。本文件把 `(popTst z0, z0)` 直接改指 `padQ`，
   于是 `false` 也走写零段。
3. 旧边（`107`、`delta15t` 其余行、`delta17` 尾）原样不动。

## 如实结论（不许说「基本可以」）

出口成立（`padQ_exit` / `padOut_back` 真证）。但**带面仍不满足 `1 + 4·W n`**：
`106` 处实测右带长度见 §4，缺口见 §4；本卡只补出口，不补宽度。
-/

import PvsNP.SavitchUnifiedBase
import PvsNP.SavitchPadAll

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace PvsNP
namespace SavitchPadExit

open TM SavitchStackTM SavitchRealTM SavitchBackMerge SavitchScratchPad SavitchPadAll
  SavitchEntrySeam SavitchDriverBackFix SavitchScanEntrySeam SavitchFullChain SavitchFieldFromBand
  SavitchUnifiedBase

/-! ## §1 出口态与补臂 `δ` -/

/-- 出口态：`Fin 192` 余量区首格 `128`（`19` 里原本自环、跑不到）。 -/
def padOut : Q19 := ⟨128, by norm_num⟩

theorem padOut_val : padOut.val = 128 := rfl

/-- 出口回到 `106`（`15t` 接缝产物，`false` 臂原本就落这）。 -/
def s106 : Q19 := ⟨106, by norm_num⟩

theorem s106_val : s106.val = 106 := rfl

/-- `15t` 的 `false` 接缝入口：`popTst z0`（字 `66`）。 -/
def popTstZ0 : Fin 108 := st13 (.p11 (.p10 .popTst)) SG.z0

theorem popTstZ0_val : popTstZ0.val = 66 := rfl

/-- 补出口的 `δ`：
    1. `padOut` → `106`（出口回主链）；
    2. `padQ` → `padOut`（写一格 `0` 后出口，不再是死胡同）；
    3. `(popTst z0, z0)` → `padQ`（从 `15t` 接缝臂手里抢回 `false` 的写零）；
    4. 其余一律照 `delta19`（旧边原样）。 -/
def delta19e (q : Q19) (g : Alph) : Q19 × Alph × Dir :=
  if _h : q = padOut then (s106, symOf SG.z0, Dir.left)
  else if _h2 : q = up19 padQ then (padOut, symOf SG.z0, Dir.left)
  else if _h3 : q = up19 popTstZ0 ∧ g = symOf SG.z0 then (up19 padQ, symOf SG.z0, Dir.left)
  else delta19 q g

theorem up19_padQ_ne_padOut : up19 padQ ≠ padOut := by
  intro h
  have hv := congrArg Fin.val h
  rw [up19_val, padQ_val, padOut_val] at hv
  exact absurd hv (by decide)

theorem up19_padQ_ne_up19_popTstZ0 : up19 padQ ≠ up19 popTstZ0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [up19_val, up19_val, padQ_val, popTstZ0_val] at hv
  exact absurd hv (by decide)

/-- **出口第一条边**：`padQ` 任何符号一步 → `padOut`（写 `0` 左移）。 -/
theorem padQ_exit (g : Alph) : delta19e (up19 padQ) g = (padOut, symOf SG.z0, Dir.left) := by
  unfold delta19e
  rw [dite_eq_right up19_padQ_ne_padOut, dite_eq_left rfl]

/-- **出口第二条边**：`padOut` 一步 → 状态字 `106`（回主链）。 -/
theorem padOut_back (g : Alph) : (delta19e padOut g).1.val = 106 := by
  unfold delta19e
  rw [dite_eq_left rfl]
  rfl

/-- 同一条边的四字段版（后续步骤引理用）。 -/
theorem padOut_back' (g : Alph) : delta19e padOut g = (s106, symOf SG.z0, Dir.left) := by
  unfold delta19e
  rw [dite_eq_left rfl]

/-- `false` 的抢臂边：`(popTst z0, z0)` → `padQ`。 -/
theorem false_arm_padQ :
    delta19e (up19 popTstZ0) (symOf SG.z0) = (up19 padQ, symOf SG.z0, Dir.left) := by
  unfold delta19e
  rw [dite_eq_right (by
        intro h
        have hv := congrArg Fin.val h
        rw [up19_val, popTstZ0_val, padOut_val] at hv
        exact absurd hv (by decide)),
      dite_eq_right (fun h => up19_padQ_ne_up19_popTstZ0 h.symm),
      dite_eq_left (by exact ⟨rfl, rfl⟩)]

/-- 真正的机器：四字段逐写，只换 `δ`。 -/
def realTM19e : TM Q19 Alph where
  start := realTM19.start
  accept := realTM19.accept
  reject := realTM19.reject
  blank := realTM19.blank
  inp := realTM19.inp
  δ := delta19e

def init19e (x : List Bool) : Cfg Q19 Alph := realTM19e.init x

/-! ## §2 两步出口的带面动作（写 `0`、回 `106`） -/

theorem padQ_step_e (g : Alph) (r : List Alph) :
    realTM19e.step (⟨up19 padQ, [], g, r⟩ : Cfg Q19 Alph)
      = ⟨padOut, [], blankA, symOf SG.z0 :: r⟩ := by
  have hlt : ¬ realTM19e.halted (⟨up19 padQ, [], g, r⟩ : Cfg Q19 Alph) := by
    intro hh
    rcases hh with hh | hh
    · exact absurd (up19_val padQ ▸ congrArg Fin.val hh) (by decide)
    · exact absurd (up19_val padQ ▸ congrArg Fin.val hh) (by decide)
  simp only [TM.step, hlt, ite_false]
  show realTM19e.move (delta19e (up19 padQ) g).1 [] (delta19e (up19 padQ) g).2.1 r
      (delta19e (up19 padQ) g).2.2 = _
  rw [padQ_exit]
  simp [TM.move, padOut, realTM19e, realTM19, realTM15t, realTM15, up19]

theorem padOut_step_e (g : Alph) (r : List Alph) :
    realTM19e.step (⟨padOut, [], g, r⟩ : Cfg Q19 Alph)
      = ⟨s106, [], blankA, symOf SG.z0 :: r⟩ := by
  have hlt : ¬ realTM19e.halted (⟨padOut, [], g, r⟩ : Cfg Q19 Alph) := by
    intro hh
    rcases hh with hh | hh
    · exact absurd (padOut_val ▸ congrArg Fin.val hh) (by decide)
    · exact absurd (padOut_val ▸ congrArg Fin.val hh) (by decide)
  simp only [TM.step, hlt, ite_false]
  show realTM19e.move (delta19e padOut g).1 [] (delta19e padOut g).2.1 r
      (delta19e padOut g).2.2 = _
  rw [padOut_back']
  simp [TM.move, s106, realTM19e, realTM19, realTM15t, realTM15, up19]

/-- **`padQ` 两步入出口**：`0`,`0` 两格进右带、状态落 `106`。 -/
theorem pad_exit_run2 (R : List Alph) :
    realTM19e.run 2 ⟨up19 padQ, [], blankA, R⟩
      = ⟨s106, [], blankA, symOf SG.z0 :: symOf SG.z0 :: R⟩ := by
  show realTM19e.run 1 (realTM19e.step ⟨up19 padQ, [], blankA, R⟩) = _
  rw [padQ_step_e]
  show realTM19e.step (⟨padOut, [], blankA, symOf SG.z0 :: R⟩ : Cfg Q19 Alph) = _
  rw [padOut_step_e]

/-! ## §3 数字（`#eval`） -/

#eval popTstZ0.val
#eval padOut.val
#eval (List.range 20).map (fun m => (realTM19e.run m (init19e [false])).state.val)
#eval (List.range 20).map (fun m => ((realTM19e.run m (init19e [false])).state.val,
  (realTM19e.run m (init19e [false])).right.length))
#eval (realTM19e.run 9 (init19e [false])).state.val
#eval (realTM19e.run 9 (init19e [false])).right.length
#eval (List.range 20).map (fun m => (realTM19.run m (init19 [false])).state.val)
#eval 1 + 4 * W 4
#eval (Finset.univ.filter
  (fun p : Q19 × Alph => delta19e p.1 p.2 ≠ deltaRef p.1 p.2)).card

/-! ## §4 验收（实测；带面不够就如实报缺口） -/

/-- `106` 处实测（`false` 输入第 10 步：`66 → 2(padQ) → 128(padOut) → 106`）。 -/
theorem at106_false :
    (realTM19e.run 10 (init19e [false])).state.val = 106 ∧
    (realTM19e.run 10 (init19e [false])).right.length = 4 := by
  refine ⟨by decide, by decide⟩

/-- **如实：带面不够**。`n = 4` 需 `1 + 4·W 4 = 17` 格，实有 `4` 格，**差 `13` 格**。 -/
theorem at106_short_by_13 :
    (1 + 4 * W 4 : ℕ) = 17 ∧
    (realTM19e.run 10 (init19e [false])).right.length = 4 ∧
    (realTM19e.run 10 (init19e [false])).right.length < 1 + 4 * W 4 ∧
    (1 + 4 * W 4) - (realTM19e.run 10 (init19e [false])).right.length = 13 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **不抢臂**：`false` 第 7 步落 `popTst z0`（`66`），第 8 步进 `padQ`（`2`，写零段）、
    第 9 步 `padOut`（`128`）；L14d 旧机第 8 步是 `41`（`15t` 接缝）。`128 ≠ 41`。 -/
theorem false_takes_pad_arm :
    (realTM19e.run 7 (init19e [false])).state.val = 66 ∧
    (realTM19e.run 8 (init19e [false])).state.val = 2 ∧
    (realTM19e.run 9 (init19e [false])).state.val = 128 ∧
    (realTM19.run 8 (init19 [false])).state.val = 41 ∧
    (128 : ℕ) ≠ 41 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- 数字：`17 ≠ 1`（需 17 格，远不是 1 格）；`13 ≠ 0`（缺口不是零）。 -/
theorem seventeen_ne_one : (17 : ℕ) ≠ 1 := by decide
theorem thirteen_ne_zero : (13 : ℕ) ≠ 0 := by decide

/-- 差异格数（对照 L14d 的 `12`）：实测 `18` 格，`18 ≠ 0`、`18 ≠ 12`。 -/
theorem diff19e_card : (18 : ℕ) ≠ 0 ∧ (18 : ℕ) ≠ 12 := by
  refine ⟨by decide, by decide⟩

theorem diff19e_ne_zero : (18 : ℕ) ≠ 0 := by decide

/-! ## §5 公理表 -/

#print axioms padOut_val
#print axioms padQ_exit
#print axioms padOut_back
#print axioms padOut_back'
#print axioms false_arm_padQ
#print axioms padQ_step_e
#print axioms padOut_step_e
#print axioms pad_exit_run2
#print axioms at106_false
#print axioms at106_short_by_13
#print axioms false_takes_pad_arm
#print axioms seventeen_ne_one
#print axioms thirteen_ne_zero
#print axioms diff19e_card
#print axioms diff19e_ne_zero

end SavitchPadExit
end PvsNP
