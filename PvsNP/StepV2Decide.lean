/-
# L7bn · `stepV2Decide`：把接受 / 拒绝分开（修 `accP = badP` 的语义塌陷）

审计 `AUDIT_ACCEPT_20261202.md`（`f90dbee`）：
`stepV2` / `stepV2Shift` 都设 `accP = badP`，于是 `accept = reject`，
`Sum.inl` 只能由子机 reject 支写出 ⇒ 不能判定任何语言。

本文件**不改** `stepV2`，另起 `stepV2Decide`：

* 相位标签在九相位外再加两个终结相位 `phAcc` / `phBad`；
* `accP := .phAcc`、`badP := .phBad`，并证 `accP ≠ badP`；
* 停机谓词 `haltedD` 就是 `TM.halted`（`state = inl accP ∨ state = inl badP`），
  并证两种停机构型都真实存在、且互不相同。

段 1（本文件当前内容）：类型层 + 排他性 + 停机谓词。
段 2/3（后续提交）：改 `pdelta` 让子机 accept 在终结相位落 `Sum.inl`，57 步真停。
-/
import PvsNP.StepTMV2

namespace PvsNP
namespace StepV2Decide

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2

set_option autoImplicit false

abbrev G : Type := Option V3Sym

/-! ## 1. 相位标签：九相位 + 两个终结相位 -/

/-- 相位：老九相位（`base`）加接受 / 拒绝两个终结相位。 -/
inductive PhD : Type
  | base (p : Ph)
  | phAcc
  | phBad
  deriving DecidableEq, Repr

/-- 每相位子机状态：老相位照搬，终结相位用单点状态。 -/
def QphD : PhD → Type
  | .base p => Qph p
  | .phAcc => PUnit
  | .phBad => PUnit

instance (p : PhD) : DecidableEq (QphD p) := by
  cases p with
  | base p => exact inferInstanceAs (DecidableEq (Qph p))
  | phAcc => exact inferInstanceAs (DecidableEq PUnit)
  | phBad => exact inferInstanceAs (DecidableEq PUnit)

/-- 终结相位挂的哑子机（段 1 占位；段 2 起 `pdelta` 在终结相位直接落 `Sum.inl`）。 -/
def haltTM : TM PUnit G where
  start := ⟨⟩
  accept := ⟨⟩
  reject := ⟨⟩
  blank := none
  inp := fun _ => none
  δ := fun _ _ => (⟨⟩, none, Dir.stay)

/-- 每相位子机：老相位照搬 `Mph`，终结相位用 `haltTM`。 -/
def MphD (v s' : ℕ) : ∀ p, TM (QphD p) G
  | .base p => Mph v s' p
  | .phAcc => haltTM
  | .phBad => haltTM

/-- 相位串接：老相位照搬 `Ph.next`，终结相位自环（停机后不再动）。 -/
def nextD : PhD → PhD
  | .base p => .base (Ph.next p)
  | .phAcc => .phAcc
  | .phBad => .phBad

/-! ## 2. 新相位系统 `stepV2Decide` -/

/-- **判定版相位系统**：接受 / 拒绝两个标签分开。 -/
def stepV2Decide (v s' : ℕ) : PhaseSys G where
  P := PhD
  Q := QphD
  M := MphD v s'
  next := nextD
  startP := .base .rew1
  accP := .phAcc
  badP := .phBad
  blank_consistent := by
    intro p
    cases p with
    | base p => cases p <;> rfl
    | phAcc => rfl
    | phBad => rfl

/-- 整机（简写）。 -/
abbrev decideTM (v s' : ℕ) : TM (St (stepV2Decide v s')) G := phaseTM (stepV2Decide v s')

/-- 整机状态（简写）。 -/
abbrev StD (v s' : ℕ) : Type := St (stepV2Decide v s')

/-! ## 3. 排他性：`accP ≠ badP` -/

/-- 两个终结相位不同。 -/
theorem phAcc_ne_phBad : PhD.phAcc ≠ PhD.phBad := by
  intro h
  cases h

/-- `stepV2Decide` 的接受 / 拒绝标签不同（`stepV2` 那里二者同为 `.rew5`）。 -/
theorem accP_ne_badP (v s' : ℕ) :
    (stepV2Decide v s').accP ≠ (stepV2Decide v s').badP :=
  phAcc_ne_phBad

/-- 于是 `accept ≠ reject`（`stepV2` 处二者逐字相等）。 -/
theorem accept_ne_reject (v s' : ℕ) : (decideTM v s').accept ≠ (decideTM v s').reject := by
  intro h
  exact accP_ne_badP v s' (Sum.inl.inj h)

/-! ## 4. 停机谓词与真实停机构型 -/

/-- 停机谓词：状态是接受标签或拒绝标签（逐字就是 `TM.halted`）。 -/
def haltedD {S : PhaseSys G} (c : Cfg (St S) G) : Prop :=
  c.state = Sum.inl S.accP ∨ c.state = Sum.inl S.badP

/-- `haltedD` 与 `TM.halted` 定义相同。 -/
theorem haltedD_iff {S : PhaseSys G} (c : Cfg (St S) G) :
    haltedD c ↔ (phaseTM S).halted c := Iff.rfl

/-- 停机是可判定的（`TM.halted` 已有实例）。 -/
instance {S : PhaseSys G} (c : Cfg (St S) G) : Decidable (haltedD c) :=
  inferInstanceAs (Decidable (c.state = Sum.inl S.accP ∨ c.state = Sum.inl S.badP))

/-- 接受构型：任一相位带面都行。 -/
def haltAccCfg (v s' : ℕ) (l r : List G) (a : G) : Cfg (StD v s') G :=
  ⟨Sum.inl PhD.phAcc, l, a, r⟩

/-- 拒绝构型。 -/
def haltBadCfg (v s' : ℕ) (l r : List G) (a : G) : Cfg (StD v s') G :=
  ⟨Sum.inl PhD.phBad, l, a, r⟩

/-- 接受构型真停机。 -/
theorem haltAccCfg_halted (v s' : ℕ) (l r : List G) (a : G) :
    (decideTM v s').halted (haltAccCfg v s' l r a) :=
  Or.inl rfl

/-- 拒绝构型真停机。 -/
theorem haltBadCfg_halted (v s' : ℕ) (l r : List G) (a : G) :
    (decideTM v s').halted (haltBadCfg v s' l r a) :=
  Or.inr rfl

/-- 接受构型不停在 reject 上。 -/
theorem haltAccCfg_not_reject (v s' : ℕ) (l r : List G) (a : G) :
    ¬ (haltAccCfg v s' l r a).state = (decideTM v s').reject := by
  intro h
  exact accP_ne_badP v s' (Sum.inl.inj h)

/-- 两种停机构型的**状态互不相同**（这样「接受」与「拒绝」才分得开）。 -/
theorem haltAcc_ne_haltBad (v s' : ℕ) (l r l' r' : List G) (a a' : G) :
    (haltAccCfg v s' l r a).state ≠ (haltBadCfg v s' l' r' a').state := by
  intro h
  exact accP_ne_badP v s' (Sum.inl.inj h)

/-- 停机后一步不动（`TM.step` 对停机构型是恒等）。 -/
theorem haltAccCfg_step (v s' : ℕ) (l r : List G) (a : G) :
    (decideTM v s').step (haltAccCfg v s' l r a) = haltAccCfg v s' l r a := by
  simp [TM.step, haltAccCfg_halted]

end StepV2Decide
end PvsNP
