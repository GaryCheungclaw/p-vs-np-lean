/-
# L11b · 入口审计：`realTM13` 从输入端走不到 `pushRd`（三处断点机检）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

`realTM13` 的入口链**三处断**：1. `test` 在 `delta13` 里是固定点（`delta10` 的
`_ => (q, g, .stay)` 吃掉它，`SavitchFinalLoop.lean:157`）→ 状态/符号/方向全不变；
2. `descend` 同理是固定点；3. `postPush → test` 是旧口径（`delta12` 是 `→ popTst`）。

后果：从 `⟨st13 (.p11 (.p10 .test)) c, l, g, r⟩` 出发**任意 `k` 步构型逐字不变**，
永远到不了 `pushRd`。修法见 L11a 的 `realTM14`（同 `Fin 108`，只把 `init`
一步接到 `test`，其余委托 `delta12` 的正确控制边）。状态字（`c = .bl` ⇒ 进位 0）：
`init = 0`、`test = 4`、`pushRd = 8`、`descend = 16`、`popTst = 64`、`postPush = 96`。
-/

import PvsNP.SavitchBackMerge
import PvsNP.SavitchInitAudit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDriverAudit

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge

/-! ## §1 状态字数字（`#eval` + 逐字定理） -/

#eval (st13 (.p11 (.p10 .init)) SG.bl).val      -- 0
#eval (st13 (.p11 (.p10 .test)) SG.bl).val      -- 4
#eval (st13 (.p11 (.p10 .pushRd)) SG.bl).val    -- 8
#eval (st13 (.p11 (.p10 .descend)) SG.bl).val   -- 16
#eval (st13 (.p11 (.p10 .popTst)) SG.bl).val    -- 64
#eval (st13 (.p11 .postPush) SG.bl).val         -- 96

theorem st13_init_bl : (st13 (.p11 (.p10 .init)) SG.bl).val = 0 := rfl
theorem st13_test_bl : (st13 (.p11 (.p10 .test)) SG.bl).val = 4 := rfl
theorem st13_pushRd_bl : (st13 (.p11 (.p10 .pushRd)) SG.bl).val = 8 := rfl
theorem st13_descend_bl : (st13 (.p11 (.p10 .descend)) SG.bl).val = 16 := rfl
theorem st13_popTst_bl : (st13 (.p11 (.p10 .popTst)) SG.bl).val = 64 := rfl
theorem st13_postPush_bl : (st13 (.p11 .postPush) SG.bl).val = 96 := rfl

/-- `≠` 证据：`test` 字（4）≠ `descend` 字（16）。 -/
theorem st13_test_ne_descend :
    st13 (.p11 (.p10 .test)) SG.bl ≠ st13 (.p11 (.p10 .descend)) SG.bl := by
  intro h
  have hv := congrArg Fin.val h
  rw [st13_test_bl, st13_descend_bl] at hv
  exact absurd hv (by omega)

/-- `≠` 证据：`test` 字（4）≠ `pushRd` 字（8）。 -/
theorem st13_test_ne_pushRd :
    st13 (.p11 (.p10 .test)) SG.bl ≠ st13 (.p11 (.p10 .pushRd)) SG.bl := by
  intro h
  have hv := congrArg Fin.val h
  rw [st13_test_bl, st13_pushRd_bl] at hv
  exact absurd hv (by omega)

/-! ## §2 `delta11` 在 `test` / `descend` 上已是固定点（根因在 `delta10` 的 `_` 支） -/

theorem delta11_test_fixed (c : SG) (g : Alph) :
    delta11 (st11 (.p10 .test) c) g = (st11 (.p10 .test) c, g, Dir.stay) := by
  have h10 : delta10 (st10 .test c) g = (st10 .test c, g, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hq : phOf11 (st11 (.p10 .test) c) = .p10 .test := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .test) c) = c := carryOf11_st _ c
  have hl : liftQ (st10 .test c) = st11 (.p10 .test) c := (st11_lift .test c).symm
  simp only [delta11, hq, hc, h10, lift3, hl]

theorem delta11_descend_fixed (c : SG) (g : Alph) :
    delta11 (st11 (.p10 .descend) c) g = (st11 (.p10 .descend) c, g, Dir.stay) := by
  have h10 : delta10 (st10 .descend c) g = (st10 .descend c, g, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hq : phOf11 (st11 (.p10 .descend) c) = .p10 .descend := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .descend) c) = c := carryOf11_st _ c
  have hl : liftQ (st10 .descend c) = st11 (.p10 .descend) c := (st11_lift .descend c).symm
  simp only [delta11, hq, hc, h10, lift3, hl]

/-! ## §3 三处断点（`delta13` 层，逐字） -/

/-- 断点 1：`test` 在 `delta13` 上是固定点（状态/符号/方向全原样）。 -/
theorem delta13_test_fixed (c : SG) (g : Alph) :
    delta13 (st13 (.p11 (.p10 .test)) c) g
      = (st13 (.p11 (.p10 .test)) c, g, Dir.stay) := by
  rw [delta13_p11 (.p10 .test) (by decide) c g, delta11_test_fixed]
  simp [lift3_13, lift3, liftQ13, st13_lift]

/-- 断点 2：`descend` 在 `delta13` 上同样是固定点。 -/
theorem delta13_descend_fixed (c : SG) (g : Alph) :
    delta13 (st13 (.p11 (.p10 .descend)) c) g
      = (st13 (.p11 (.p10 .descend)) c, g, Dir.stay) := by
  rw [delta13_p11 (.p10 .descend) (by decide) c g, delta11_descend_fixed]
  simp [lift3_13, lift3, liftQ13, st13_lift]

/-- 断点 3：`postPush` 一步转 `.test`（旧口径；`delta12` 是 `→ popTst`）。 -/
theorem delta13_postPush_test (c : SG) (g : Alph) :
    delta13 (st13 (.p11 .postPush) c) g
      = (st13 (.p11 (.p10 .test)) c, g, Dir.stay) := by
  rw [delta13_p11 .postPush (by decide) c g, delta11_postPush]
  simp [lift3_13, lift3, liftQ13, st13_lift]

/-- 链条证据：`pushRd` 读空白确实进 `postPush`（这条本身是对的）。 -/
theorem delta13_pushRd_blank (c : SG) :
    delta13 (st13 (.p11 (.p10 .pushRd)) c) blankA
      = (st13 (.p11 .postPush) c, blankA, Dir.stay) := by
  rw [delta13_p11 (.p10 .pushRd) (by decide) c blankA, delta11_pushRd_blank]
  simp [lift3_13, lift3, liftQ13, st13_lift]

/-! ## §4 单步卡死 + 任意 `k` 步构型逐字不变 -/

theorem realTM13_test_step (c : SG) (l r : List Alph) (g : Alph) :
    realTM13.step ⟨st13 (.p11 (.p10 .test)) c, l, g, r⟩
      = ⟨st13 (.p11 (.p10 .test)) c, l, g, r⟩ := by
  have hnot : ¬ realTM13.halted
      (⟨st13 (.p11 (.p10 .test)) c, l, g, r⟩ : Cfg (Fin 108) Alph) :=
    not_halted13 (p := .p11 (.p10 .test)) (by decide) c l g r
  have hδ : realTM13.δ (st13 (.p11 (.p10 .test)) c) g
      = (st13 (.p11 (.p10 .test)) c, g, Dir.stay) := delta13_test_fixed c g
  simp [TM.step, TM.move, hnot, hδ]

/-- **验收**：从 `test` 入口出发，**任意** `k` 步后构型逐字不变。 -/
theorem realTM13_test_stuck (k : ℕ) (c : SG) (l r : List Alph) (g : Alph) :
    realTM13.run k ⟨st13 (.p11 (.p10 .test)) c, l, g, r⟩
      = ⟨st13 (.p11 (.p10 .test)) c, l, g, r⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show realTM13.run k (realTM13.step ⟨st13 (.p11 (.p10 .test)) c, l, g, r⟩) = _
      rw [realTM13_test_step, ih]

/-! ## §5 对照：正确口径早在 `delta12` 就有（只 `#check`） -/

#check SavitchDepth2.delta12_test
#check SavitchDepth2.delta12_descend
#check SavitchDepth2.delta12_postPush
#check SavitchDepth2.delta12_pushRd_blank

/-! ## §6 引用 `init` 审计（`init` 3 步 halt，不是入口） -/

#check SavitchInitAudit.init_halts_by_three
#check SavitchInitAudit.init_not_driver

/-! ## §7 结论定理：入口链三处断 -/

theorem realTM13_entry_broken :
    (∀ (c : SG) (g : Alph),
      delta13 (st13 (.p11 (.p10 .test)) c) g
        = (st13 (.p11 (.p10 .test)) c, g, Dir.stay))
    ∧ (∀ (c : SG) (g : Alph),
      delta13 (st13 (.p11 (.p10 .descend)) c) g
        = (st13 (.p11 (.p10 .descend)) c, g, Dir.stay))
    ∧ (∀ (c : SG) (g : Alph),
      delta13 (st13 (.p11 .postPush) c) g
        = (st13 (.p11 (.p10 .test)) c, g, Dir.stay)) :=
  ⟨delta13_test_fixed, delta13_descend_fixed, delta13_postPush_test⟩

/-! ## §8 公理表 -/

#print axioms delta13_test_fixed
#print axioms delta13_descend_fixed
#print axioms delta13_postPush_test
#print axioms realTM13_test_stuck
#print axioms realTM13_entry_broken

end SavitchDriverAudit
end PvsNP
