/-
# L7dm · 回归验证：`k = 1` 时新定理与旧 `stepV2_run2` 逐字相等

泛化风险：`12k+36` 在 `k=1` 是 48，**数字对上 ≠ 构型对上**。
本文件把 `stepV2_run_general_fully_closed 1` 的结论与旧 `StepFinal2.stepV2_run2`
的结论逐字比一遍，并把两条中间量（`legH_general 1`、`leg_writeS_general 1` 的 `m`）
钉成护栏。

桥面：`Qph 1 = StepTMV2.Qph`、`Mph 1 = Mph` 均为 `rfl`（见 `StepTMV2General`），
`StepV2RunGeneral.R0 1 = StepFinal.R0`，八条 `m` 在 `k=1` 上退化为旧字面量
`7,1,10,4,2,3,6` 与 `6`，故 `c9g 1 … = c9 …` 也是 `rfl`。
-/
import PvsNP.LegTransportM
import PvsNP.StepFinal2

namespace PvsNP
namespace GeneralRegression

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2 (Ph Leg phaseTM runSt)

set_option autoImplicit false

/-! ## 1. 护栏：总步数账在 `k = 1` 上是 48 -/

/-- `12 * 1 + 36 = 48`。数字对了，才谈构型。 -/
theorem steps_one_is_48 : 12 * 1 + 36 = 48 := by norm_num

/-! ## 2. 中间量抽查：`k = 1` 时两条通用 `m` 退化为旧字面量 -/

/-- `legH_general 1` 的 `m` 是 `2·1+5 = 7`，与旧 `leg_readH` 的 `m = 7` 同值。 -/
theorem legH_general_one_m (v s' : ℕ) (hv : v < 2 ^ 1) :
    (LegGeneral.legH_general 1 (by decide) v s' hv).m = 7 := rfl

/-- `leg_writeS_general 1` 的 `m` 是 `2·1+4 = 6`，与旧 `leg_writeS` 的 `m = 6` 同值。 -/
theorem leg_writeS_general_one_m (v s' : ℕ) (hs : s' < 2 ^ 1) :
    (LegGeneral3.leg_writeS_general 1 (by decide) v s' hs).m = 6 := rfl

/-! ## 3. 八条 `Leg` 的 `m` 在 `k = 1` 的字面量（`rfl`，供第 4 节改写用） -/

theorem L2_m_one (v s' : ℕ) (hv : v < 2 ^ 1) :
    (StepV2RunGeneral.L2 1 (by decide) v s' hv).m = 7 := rfl

theorem L3_m_one (v s' : ℕ) (hv : v < 2 ^ 1) :
    (StepV2RunGeneral.L3 1 (by decide) v s' hv).m = 1 := rfl

theorem L4_m_one (v s' : ℕ) (hv : v < 2 ^ 1) (hs : s' < 2 ^ 1) :
    (StepV2RunGeneral.L4 1 (by decide) v s' hv hs).m = 10 := rfl

theorem L5_m_one (v s' : ℕ) (hv : v < 2 ^ 1) (hs : s' < 2 ^ 1) :
    (StepV2RunGeneral.L5 1 (by decide) v s' hv hs).m = 4 := rfl

theorem L6_m_one (v s' : ℕ) (hv : v < 2 ^ 1) (hs : s' < 2 ^ 1) :
    (StepV2RunGeneral.L6 1 (by decide) v s' hv hs).m = 2 := rfl

theorem L7_m_one (v s' : ℕ) (hv : v < 2 ^ 1) (hs : s' < 2 ^ 1) :
    (StepV2RunGeneral.L7 1 (by decide) v s' hv hs).m = 3 := rfl

theorem L8_m_one (v s' : ℕ) (hv : v < 2 ^ 1) (hs : s' < 2 ^ 1) :
    (StepV2RunGeneral.L8 1 (by decide) v s' hv hs).m = 6 := rfl

theorem L9_m_one (v s' : ℕ) (hv : v < 2 ^ 1) (hs : s' < 2 ^ 1) :
    (StepV2RunGeneral.L9 1 (by decide) v s' hv hs).m = 6 := rfl

/-! ## 4. 第九站入口：`c9g 1 …` 与旧 `c9 …` 逐字相等（`rfl`） -/

/-- `k = 1` 时通用第九站入口就是旧 `c9`（带面项、参数全同）。 -/
theorem c9g_one_eq_c9 (v s' : ℕ) :
    StepV2RunGeneral.c9g 1 v s' 7 1 10 4 2 3 6
      = StepTMV2.c9 v s' (StepFinal.R0 v s') 7 1 10 4 2 3 6 := rfl

/-- 入口带面：`StepV2RunGeneral.R0 1 = StepFinal.R0`（同一 `encodeV3 1` 尾部）。 -/
theorem R0_one_eq (v s' : ℕ) :
    StepV2RunGeneral.R0 1 v s' = StepFinal.R0 v s' := rfl

/-! ## 5. 唯一验收：`k = 1` 的新定理结论与旧 `stepV2_run2` 逐字相等

新定理在 `k=1` 的结论项与旧定理右端是同一个 `Cfg` 项：`12*1+36`、`(L9…).m+1`
都归约到 `48`、`6+1`，八条 `m` 归约到旧字面量，`c9g 1 …` 归约到 `c9 …`。
因此 `stepV2_run_general_fully_closed 1` 的项**直接**具有旧定理的型——`exact` 通过即逐字相等。 -/
theorem fully_closed_one_eq_old (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTM (StepTMV2.stepV2 v s')).run 48
        ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start, StepFinal.R0 v s'⟩
      = ⟨runSt Ph.rew5 RewindV3TM.rewindV3TM.start,
          (RewindV3TM.rewindV3TM.run (6 + 1)
            (StepTMV2.c9 v s' (StepFinal.R0 v s') 7 1 10 4 2 3 6)).left,
          (RewindV3TM.rewindV3TM.run (6 + 1)
            (StepTMV2.c9 v s' (StepFinal.R0 v s') 7 1 10 4 2 3 6)).head,
          (RewindV3TM.rewindV3TM.run (6 + 1)
            (StepTMV2.c9 v s' (StepFinal.R0 v s') 7 1 10 4 2 3 6)).right⟩ := by
  exact StepV2RunGeneral.stepV2_run_general_fully_closed 1 (by decide) v s' hv hs

/-- 由 `fully_closed_one_eq_old` 直接替换旧定理本体：新旧出口同一项。 -/
theorem old_exit_eq_new_exit (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTM (StepTMV2.stepV2 v s')).run 48
        ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start, StepFinal.R0 v s'⟩
      = ⟨runSt Ph.rew5 RewindV3TM.rewindV3TM.start,
          (RewindV3TM.rewindV3TM.run (6 + 1)
            (StepTMV2.c9 v s' (StepFinal.R0 v s') 7 1 10 4 2 3 6)).left,
          (RewindV3TM.rewindV3TM.run (6 + 1)
            (StepTMV2.c9 v s' (StepFinal.R0 v s') 7 1 10 4 2 3 6)).head,
          (RewindV3TM.rewindV3TM.run (6 + 1)
            (StepTMV2.c9 v s' (StepFinal.R0 v s') 7 1 10 4 2 3 6)).right⟩ := by
  rw [StepFinal2.stepV2_run2 v s' hv hs]

/-! ## 6. 公理表 -/

#print axioms steps_one_is_48
#print axioms legH_general_one_m
#print axioms leg_writeS_general_one_m
#print axioms c9g_one_eq_c9
#print axioms R0_one_eq
#print axioms fully_closed_one_eq_old
#print axioms old_exit_eq_new_exit

end GeneralRegression
end PvsNP
