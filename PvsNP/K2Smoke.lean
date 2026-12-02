/-
# L7dp · 非空性烟雾测试：`k = 2` 真的能跑

泛化最阴的失败是定义域空转：`hv : v < 2^k`、`hs : s' < 2^k` 在 `k ≥ 2` 上
如果永不可满足，定理就是空话。本文件用一组**具体数值**打一枪：

* `v = 2`（`10₂`），`s' = 1`（`01₂`），都在 2 位域 `{0,1,2,3}` 内；
* `k = 2` 时总步数 `12·2+36 = 60`，八条 `m` 全落成字面量；
* `#eval` 直接把 60 步跑出来，抄回落点相位。

只新增，不改已有文件；零 sorry。
-/

import PvsNP.LegTransportM

namespace PvsNP
namespace K2Smoke

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2 (Ph PhaseSys St runSt phaseTM)

set_option autoImplicit false

/-! ## 1. 前提真的能给值：`2 < 2^2`、`1 < 2^2`（`decide` 数值核，不是 omega） -/

/-- 位宽 2 的定义域就是 `2^2 = 4`，四格里能放进两个互不相同的值。 -/
theorem two_pow_two : 2 ^ 2 = 4 := by decide

/-- `v = 2` 在两位域内（`10₂`）。 -/
theorem k2_hv : 2 < 2 ^ 2 := by decide

/-- `s' = 1` 在两位域内（`01₂`），且 `s' ≠ v`（写回的值与读回的值不同，非退化）。 -/
theorem k2_hs : 1 < 2 ^ 2 := by decide

/-- 两者确实不同：不是「写了自己」的退化实例。 -/
theorem k2_neq : (2 : ℕ) ≠ 1 := by decide

/-- 总步数账：`12·2+36 = 60`。 -/
theorem k2_steps : 12 * 2 + 36 = 60 := by norm_num

/-! ## 2. 八条 `m` 在 `k = 2` 的具体数值（全 `rfl`） -/

theorem m2 : (StepV2RunGeneral.L2 2 (by decide) 2 1 (by decide)).m = 9 := rfl
theorem m3 : (StepV2RunGeneral.L3 2 (by decide) 2 1 (by decide)).m = 1 := rfl
theorem m4 : (StepV2RunGeneral.L4 2 (by decide) 2 1 (by decide) (by decide)).m = 13 := rfl
theorem m5 : (StepV2RunGeneral.L5 2 (by decide) 2 1 (by decide) (by decide)).m = 5 := rfl
theorem m6 : (StepV2RunGeneral.L6 2 (by decide) 2 1 (by decide) (by decide)).m = 3 := rfl
theorem m7 : (StepV2RunGeneral.L7 2 (by decide) 2 1 (by decide) (by decide)).m = 4 := rfl
theorem m8 : (StepV2RunGeneral.L8 2 (by decide) 2 1 (by decide) (by decide)).m = 8 := rfl
theorem m9 : (StepV2RunGeneral.L9 2 (by decide) 2 1 (by decide) (by decide)).m = 8 := rfl

/-- 八段 `m` 之和 = 51；总账 60，其余 9 步是段间相位切换（由收口定理吸收）。 -/
theorem m_sum_check : 9 + 1 + 13 + 5 + 3 + 4 + 8 + 8 = 51 := by norm_num

/-! ## 3. `#eval`：真的把 60 步跑出来，读落点相位的**计算值** -/

/-- 从整机状态里读相位标签（`Sum.inl` 是停机标签）。 -/
def phaseTag {Γ : Type} (S : PhaseSys Γ) : St S → Option S.P
  | Sum.inl _ => none
  | Sum.inr ⟨p, _⟩ => some p

-- 60 步后的相位。期望输出 `some Ph.rew5`。
#eval phaseTag (StepTMV2General.stepV2 2 2 1)
  ((phaseTM (StepTMV2General.stepV2 2 2 1)).run 60
    ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
      StepV2RunGeneral.R0 2 2 1⟩).state

-- 出口带面左段长度（第九站 `c9g` 再回卷 9 步之后的计算值）。
#eval ((RewindV3TM.rewindV3TM.run 9
  (StepV2RunGeneral.c9g 2 2 1 9 1 13 5 3 4 8)).left.length)

-- 出口读头符号（`#eval` 打出来是构造子名字，抄进报告）。
#eval ((RewindV3TM.rewindV3TM.run 9
  (StepV2RunGeneral.c9g 2 2 1 9 1 13 5 3 4 8)).head)

/-! ## 4. 唯一验收：`k = 2` 具体数值跑通 60 步 -/

/-- **`k = 2`、`v = 2`、`s' = 1`：九段全链恰好 60 步**，
落在 `rew5` 起点，带面 = `rew5` 终局带面（八条 `m` 已归约成 `9,1,13,5,3,4,8,8`）。 -/
theorem k2_runs_60 :
    (phaseTM (StepTMV2General.stepV2 2 2 1)).run 60
        ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
          StepV2RunGeneral.R0 2 2 1⟩
      = ⟨runSt Ph.rew5 RewindV3TM.rewindV3TM.start,
          (RewindV3TM.rewindV3TM.run
            ((StepV2RunGeneral.L9 2 (by decide) 2 1 (by decide) (by decide)).m + 1)
            (StepV2RunGeneral.c9g 2 2 1
              (StepV2RunGeneral.L2 2 (by decide) 2 1 (by decide)).m
              (StepV2RunGeneral.L3 2 (by decide) 2 1 (by decide)).m
              (StepV2RunGeneral.L4 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L5 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L6 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L7 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L8 2 (by decide) 2 1 (by decide) (by decide)).m)).left,
          (RewindV3TM.rewindV3TM.run
            ((StepV2RunGeneral.L9 2 (by decide) 2 1 (by decide) (by decide)).m + 1)
            (StepV2RunGeneral.c9g 2 2 1
              (StepV2RunGeneral.L2 2 (by decide) 2 1 (by decide)).m
              (StepV2RunGeneral.L3 2 (by decide) 2 1 (by decide)).m
              (StepV2RunGeneral.L4 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L5 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L6 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L7 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L8 2 (by decide) 2 1 (by decide) (by decide)).m)).head,
          (RewindV3TM.rewindV3TM.run
            ((StepV2RunGeneral.L9 2 (by decide) 2 1 (by decide) (by decide)).m + 1)
            (StepV2RunGeneral.c9g 2 2 1
              (StepV2RunGeneral.L2 2 (by decide) 2 1 (by decide)).m
              (StepV2RunGeneral.L3 2 (by decide) 2 1 (by decide)).m
              (StepV2RunGeneral.L4 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L5 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L6 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L7 2 (by decide) 2 1 (by decide) (by decide)).m
              (StepV2RunGeneral.L8 2 (by decide) 2 1 (by decide) (by decide)).m)).right⟩ :=
  StepV2RunGeneral.stepV2_run_general_fully_closed 2 (by decide) 2 1
    (by decide) (by decide)

/-- 由 `k2_runs_60` 直接读出：60 步后整机在 `rew5` 相位（不是 `inl` 停机标签）。 -/
theorem k2_exit_phase :
    phaseTag (StepTMV2General.stepV2 2 2 1)
        ((phaseTM (StepTMV2General.stepV2 2 2 1)).run 60
          ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start,
            StepV2RunGeneral.R0 2 2 1⟩).state
      = some Ph.rew5 := by
  rw [k2_runs_60]
  rfl

/-! ## 5. 公理表 -/

#print axioms two_pow_two
#print axioms k2_hv
#print axioms k2_hs
#print axioms k2_steps
#print axioms m2
#print axioms m9
#print axioms k2_runs_60
#print axioms k2_exit_phase

end K2Smoke
end PvsNP
