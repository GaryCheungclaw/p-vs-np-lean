/-
# L7bv · 接线：`base rew5` 出口 → `phAcc` / `phBad`

## 第 1 条（口径）：用**出口构型**，不是子机 `accept`

答：**接线口径必须是出口构型**（相位 `base rew5`、子机 `go`、读头在 `start` 上、
左带空），不能是「子机 accept」。理由三条，都是已证的：

1. `pdelta` 把子机 `accept` 解释成**相位跃迁**：`accept ⇒ Sum.inr ⟨next p, start⟩`，
   状态构造子仍是 `inr`，`TM.accept = Sum.inl accP` 永远碰不到
   （`StepAccept.pdelta_accept` / `StepV2Dirs` 的结论）。
2. `PhaseSys` 里 `Sum.inl` **只能由子机 reject 支**写出（`pdelta` 的第二个分支），
   所以「子机 accept」在本层不是可观测的终止点。
3. `nextD` 把 `base rew5` 映回 `base rew5`（`Ph.next rew5 = rew5`），
   运行态永远到不了终结相位；不换 `next` 就永远没有入口。

⇒ 本文件按「出口构型」接线：在新系统 `stepV2Wire` 里把 `base rew5` 的后继改成
`phAcc`（接受侧），并在 `pdeltaW` 加最高优先级「终结相位 ⇒ `Sum.inl`」分支
（同 `StepV2DecideDelta.pdeltaD` 的口径）。于是：

* 出口构型一步 → `⟨phAcc, unit⟩`（相位跃迁在 rew5 的 accept 那步被吞掉）；
* `⟨phAcc, unit⟩` 一步 → `Sum.inl phAcc`（真停机，之后不动）。

只接接受侧；拒绝侧（`rew5 ↦ phBad`）是同一形状的另一份，留给下一卡。

## 未做的缺口（明说）

`stepV2_run2` 的 48 步（或 shift 版 57 步）**前缀**还没搬到本系统：
`St (stepV2)` / `St (stepV2Shift)` 与 `St (stepV2Wire)` 之间需要 base 相位的
逐步嵌入（前 47 步逐字相同、第 48 步 `next` 改写处开始分叉）。本文件只给
「出口构型 → 停机」这段；`stepV2Decide_full` 以**前提**形式收下那个前缀等式。
-/
import PvsNP.StepV2DecideDelta

namespace PvsNP
namespace StepV2DecideWire

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2
open PvsNP.StepV2Decide

set_option autoImplicit false

/-! ## 1. 接线系统：`nextW` 把 `base rew5` 接到 `phAcc` -/

/-- 相位串接（接线版）：`base rew5` 的后继改成终结相位 `phAcc`。
其余照搬 `nextD`：老相位走 `Ph.next`，终结相位自环。 -/
def nextW : PhD → PhD
  | .base .rew5 => .phAcc
  | .base p => .base (Ph.next p)
  | .phAcc => .phAcc
  | .phBad => .phBad

/-- **接线版相位系统**：只改 `next`，相位 / 子机 / 标签全部照搬 `stepV2Decide`。 -/
def stepV2Wire (v s' : ℕ) : PhaseSys G where
  P := PhD
  Q := QphD
  M := MphD v s'
  next := nextW
  startP := .base .rew1
  accP := .phAcc
  badP := .phBad
  blank_consistent := by
    intro p
    cases p with
    | base p => cases p <;> rfl
    | phAcc => rfl
    | phBad => rfl

/-- 接线确实改了出口：`base rew5 ↦ phAcc`（`nextD` 这里是自环）。 -/
theorem nextW_rew5 : nextW (PhD.base Ph.rew5) = PhD.phAcc := rfl

/-- 老八相位的后继没被动过。 -/
theorem nextW_base_of_ne (p : Ph) (hp : p ≠ Ph.rew5) :
    nextW (PhD.base p) = PhD.base (Ph.next p) := by
  cases p <;> first | rfl | exact absurd rfl hp

/-! ## 2. 转移表：`pdelta` + 终结相位完成分支 -/

/-- `pdelta` + 最高优先级「终结相位 ⇒ `Sum.inl`」分支（口径同 `pdeltaD`）。 -/
def pdeltaW (v s' : ℕ) : (PhD ⊕ (Σ p, QphD p)) → G →
    (PhD ⊕ (Σ p, QphD p)) × G × Dir
  | Sum.inl x, a => pdelta (stepV2Wire v s') (Sum.inl x) a
  | Sum.inr ⟨p, q⟩, a =>
      if p = PhD.phAcc then (Sum.inl PhD.phAcc, a, Dir.stay)
      else if p = PhD.phBad then (Sum.inl PhD.phBad, a, Dir.stay)
      else pdelta (stepV2Wire v s') (Sum.inr ⟨p, q⟩) a

/-- 整机（接线版）：起手 / 带面照搬，`δ` 用 `pdeltaW`。 -/
def phaseTMW (v s' : ℕ) : TM (St (stepV2Wire v s')) G where
  start := Sum.inr ⟨PhD.base Ph.rew1, (MphD v s' (.base .rew1)).start⟩
  accept := Sum.inl PhD.phAcc
  reject := Sum.inl PhD.phBad
  blank := (MphD v s' (.base .rew1)).blank
  inp := (MphD v s' (.base .rew1)).inp
  δ := pdeltaW v s'

/-- 停机构型（接受侧）。 -/
def haltAccW (v s' : ℕ) (l r : List G) (a : G) : Cfg (St (stepV2Wire v s')) G :=
  ⟨Sum.inl PhD.phAcc, l, a, r⟩

/-- 出口构型：`base rew5`、子机 `go`、读头在 `start` 上（= 48 步出口 / 挪头入口）。 -/
def exitCfg (v s' : ℕ) (l r : List G) : Cfg (St (stepV2Wire v s')) G :=
  ⟨runSt (PhD.base Ph.rew5) RewindV3TM.St.go, l, some V3Sym.start, r⟩

/-! ## 3. 接线段：出口 → `phAcc` → 停机 -/

/-- 出口构型不停机（状态是 `inr`）。 -/
theorem exit_not_halted (v s' : ℕ) (l r : List G) :
    ¬ (phaseTMW v s').halted (exitCfg v s' l r) := by
  simp [TM.halted, phaseTMW, exitCfg, runSt]

/-- **接线的第一步**：出口构型一步落到 `⟨phAcc, unit⟩`。

`rew5` 的子机在 `go` 上读到 `start` 即 `accept`，`pdelta` 据此跃迁；
`nextW` 把它接到 `phAcc`，终结相位子机 `haltTM` 的起点是 `unit`。 -/
theorem wire_step_exit (v s' : ℕ) (l r : List G) :
    (phaseTMW v s').step (exitCfg v s' l r)
      = ⟨runSt PhD.phAcc PUnit.unit, l, some V3Sym.start, r⟩ := by
  have hn : ¬ (phaseTMW v s').halted (exitCfg v s' l r) := exit_not_halted v s' l r
  have hδ : RewindV3TM.δ RewindV3TM.St.go (some V3Sym.start)
      = (RewindV3TM.St.done, some V3Sym.start, Dir.stay) := RewindV3TM.δ_go_start
  simp only [TM.step]
  rw [ite_eq_right hn]
  simp [phaseTMW, pdeltaW, pdelta, stepV2Wire, nextW, MphD, Mph, QphD, Qph,
    exitCfg, runSt, hδ, RewindV3TM.rewindV3TM, TM.move]

/-- **接线的第二步**：`⟨phAcc, unit⟩` 一步落 `Sum.inl phAcc`（真停机）。 -/
theorem wire_step_phAcc (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTMW v s').step ⟨runSt PhD.phAcc PUnit.unit, l, a, r⟩
      = haltAccW v s' l r a := by
  have hn : ¬ (phaseTMW v s').halted ⟨runSt PhD.phAcc PUnit.unit, l, a, r⟩ := by
    simp [TM.halted, phaseTMW, runSt]
  simp only [TM.step]
  rw [ite_eq_right hn]
  simp [phaseTMW, pdeltaW, haltAccW, runSt, TM.move]
  rfl

/-- 停机构型一步不动（真停）。 -/
theorem haltAccW_step (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTMW v s').step (haltAccW v s' l r a) = haltAccW v s' l r a := by
  have hH : (phaseTMW v s').halted (haltAccW v s' l r a) := Or.inl rfl
  simp [TM.step, hH]

/-- 停机构型确实停机。 -/
theorem haltAccW_halted (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTMW v s').halted (haltAccW v s' l r a) := Or.inl rfl

/-- **`phase_run_wire`**：从出口构型两步落停机（跃迁 + 接纳）。 -/
theorem phase_run_wire (v s' : ℕ) (l r : List G) :
    (phaseTMW v s').run 2 (exitCfg v s' l r)
      = haltAccW v s' l r (some V3Sym.start) := by
  simp only [TM.run]
  rw [wire_step_exit, wire_step_phAcc]

/-- 单步版：前缀已经把相位跃迁吞掉的构型（`⟨phAcc, unit⟩`），一步即停机。 -/
theorem phase_run_wire_one (v s' : ℕ) (l r : List G) (a : G) :
    (phaseTMW v s').run 1 ⟨runSt PhD.phAcc PUnit.unit, l, a, r⟩
      = haltAccW v s' l r a := by
  simp only [TM.run]
  exact wire_step_phAcc v s' l r a

/-! ## 4. 端到端（以 48 步前缀为前提） -/

/-- **`stepV2Decide_full`**：若前缀 `n` 步把 init 送到出口构型，
则 `n + 2` 步落到停机接受构型。

步数说明：本接线没有 shift 相位，48 步出口直接接 `phAcc`；若沿用
`stepV2_run2` 的 48 步前缀（末步已在 `rew5` 的 accept 上），实际是 48 + 1
（用 `phase_run_wire_one`）；`57 + 1` 只属于挪头机那套（9 步挪头另算）。
这里用通用的 `n`，两种都收。 -/
theorem stepV2Decide_full (v s' : ℕ) (c₀ : Cfg (St (stepV2Wire v s')) G)
    (l r : List G) (n : ℕ)
    (h : (phaseTMW v s').run n c₀ = exitCfg v s' l r) :
    (phaseTMW v s').run (n + 2) c₀ = haltAccW v s' l r (some V3Sym.start) := by
  rw [TM.run_add, h]
  exact phase_run_wire v s' l r

/-- 端到端单步版：前缀已落 `⟨phAcc, unit⟩` ⇒ 再一步停机。 -/
theorem stepV2Decide_full_one (v s' : ℕ) (c₀ : Cfg (St (stepV2Wire v s')) G)
    (l r : List G) (a : G) (n : ℕ)
    (h : (phaseTMW v s').run n c₀ = ⟨runSt PhD.phAcc PUnit.unit, l, a, r⟩) :
    (phaseTMW v s').run (n + 1) c₀ = haltAccW v s' l r a := by
  rw [TM.run_add, h]
  exact phase_run_wire_one v s' l r a

/-- 停机后不再动（`n + 2` 与 `n + 3` 同一构型）。 -/
theorem stepV2Decide_full_stable (v s' : ℕ) (c₀ : Cfg (St (stepV2Wire v s')) G)
    (l r : List G) (n : ℕ)
    (h : (phaseTMW v s').run n c₀ = exitCfg v s' l r) :
    (phaseTMW v s').run (n + 3) c₀ = haltAccW v s' l r (some V3Sym.start) := by
  have h3 : n + 3 = (n + 2) + 1 := rfl
  rw [h3, TM.run_add, stepV2Decide_full v s' c₀ l r n h]
  simp only [TM.run]
  exact haltAccW_step v s' l r (some V3Sym.start)

/-! ## 5. 公理表 -/

#print axioms nextW_rew5
#print axioms wire_step_exit
#print axioms wire_step_phAcc
#print axioms haltAccW_step
#print axioms phase_run_wire
#print axioms stepV2Decide_full
#print axioms stepV2Decide_full_one

end StepV2DecideWire
end PvsNP
