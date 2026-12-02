import PvsNP.StepTMV2

/-!
# L7cm · `stepV2` 的通用 `k` 版（诊断结论：**B 半可松**）

诊断：`1` 只出现在 6 处实例化——`Qph` 的 readH/readS/writeH/writeS 四个 `Q 1`，
`Mph` 的四个子机 `... 1`（`StepTMV2.lean:264–291`）。**不是语义钉死**：四台子机本就带
`k` 参数（`ReadHeadV3TM.lean:87`、`ReadStateV3TM.lean:89`、`WriteHeadV3TM.lean:82`、
`WriteStateV3TM.lean:80`），blank 恒 `none`（91/93/86/84 行），故 `cases p <;> rfl` 对任意
`k` 成立；相位框架 `stepV2_run` 只吃 `Leg` 假设（`StepTMV2Run.lean:233`），与 `k` 无关。

下游必重证的只是 k=1 特化层：`StepFinal.legH`（m=7、`initCfg 1`）、`StepFinal2` 七段
m=(7,1,10,4,2,3,6)、`StepV2Compose` 的 48 步账，以及 `StepDispatch`/`StepV2Dirs`/
`TapeMirror` 等 8 个文件里 `stepV2 v s'` 的调用点（机械加参 + 步数重算成 f(k)）。

本文件只给通用定义 + 转移引理（k=1 实例定义上等于旧机，不需要重证）。
-/

namespace PvsNP
namespace StepTMV2General

open PvsNP (TM Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2 (Ph PhaseSys St)

set_option autoImplicit false

/-- 每相位子机状态类型，按位宽 `k` 通用。 -/
def Qph (k : ℕ) : Ph → Type
  | .rew1 => RewindV3TM.St
  | .readH => ReadHeadV3TM.Q k
  | .rew2 => RewindV3TM.St
  | .readS => ReadStateV3TM.Q k
  | .rew3 => RewindV3TM.St
  | .writeH => WriteHeadV3TM.Q k
  | .rew4 => RewindV3TM.St
  | .writeS => WriteStateV3TM.Q k
  | .rew5 => RewindV3TM.St

instance (k : ℕ) (p : Ph) : DecidableEq (Qph k p) := by
  cases p <;> (unfold Qph; infer_instance)

/-- 每相位子机，按位宽 `k` 通用（写头值 `v`、写状态值 `s'`）。 -/
def Mph (k v s' : ℕ) : ∀ p, TM (Qph k p) (Option V3Sym)
  | .rew1 => RewindV3TM.rewindV3TM
  | .readH => ReadHeadV3TM.readHeadV3TM k
  | .rew2 => RewindV3TM.rewindV3TM
  | .readS => ReadStateV3TM.readStateV3TM k
  | .rew3 => RewindV3TM.rewindV3TM
  | .writeH => WriteHeadV3TM.writeHeadTM k v
  | .rew4 => RewindV3TM.rewindV3TM
  | .writeS => WriteStateV3TM.writeStateV3TM k s'
  | .rew5 => RewindV3TM.rewindV3TM

/-- 所有相位子机的空白符都是 `none`，与 `k` 无关。 -/
theorem Mph_blank (k v s' : ℕ) (p : Ph) : (Mph k v s' p).blank = none := by
  cases p <;> rfl

/-- **通用 `stepV2`**：相位流水线与 `k` 无关，只把位宽传下去。 -/
def stepV2 (k v s' : ℕ) : PhaseSys (Option V3Sym) where
  P := Ph
  Q := Qph k
  M := Mph k v s'
  next := Ph.next
  startP := .rew1
  accP := .rew5
  badP := .rew5
  blank_consistent := by
    intro p
    rw [Mph_blank k v s' p, Mph_blank k v s' Ph.rew1]

/-! ### 转移引理：`k = 1` 定义上就是旧机，无需重证 -/

theorem Qph_one (p : Ph) : Qph 1 p = PvsNP.StepTMV2.Qph p := rfl

theorem Mph_one (v s' : ℕ) (p : Ph) :
    Mph 1 v s' p = PvsNP.StepTMV2.Mph v s' p := rfl

end StepTMV2General
end PvsNP
