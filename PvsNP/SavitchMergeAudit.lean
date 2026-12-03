/-
# L11t · merge 段审计：`mergeAll / mergeAny` 的推进与终止

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 只审机器行为（带语义之争归 L11s）

`realTM15` 的 merge 圈：`mergeAll / mergeAny`（读头格、写回合并位）→ `postMerge`
（原地）→ `depthDec`（扫 `z0` 写 `z1`、右移；撞 `z1` 走 `back`）→ `back`（写回、右移）
→ `bkShift` → `bkJoin`（按 τ 选门）→ 回到 `mergeAll / mergeAny`。

## 结论（诚实边界先钉死）

1. **长度度量不成立**：带总长（含头格）`tapeLen` 在整段 merge 里**守恒**
   （`merge_len_invariant`：`depthDec` 的 `z0` 步「右侧少一格、左侧多一格」；
   `back_len_invariant`：右带非空时同样守恒）。所以 `stack.length + scratch.length`
   这类长度和**不可能严格下降**。（右带空时 `back` 右移会新开一格，总长 `+1`，仍不减。）
2. **改用「头的偏移」= `left.length`**：每个右移真步（`depthDec` 的 `z0` 支、`back`）
   严格 `+1`（`depthDec_z0_left_inc` / `back_left_inc`）；换相/写回步不动。
   于是终止性落在**一圈**上：`mergeAll_measure_dec` 证一圈后 `right.length` 严格下降
   （`k+7` 步降 `k+1`），`mergeAll_cycle_left_inc` 证头偏移严格前进。
   ⚠️ `right.length` 在带尾饱和：`back` 撞空右带时 0 → 0，所以该严格下降只对
   「右带非空」（即圈里还有 `z1` 目标）成立，`mergeAny_measure_dec` 也带非空前提。
3. **出圈步数闭式**：`mergeAll → postMerge`（1 步）、`postMerge → depthDec`（1 步）、
   `depthDec` 扫 `k` 个 `z0` 撞 `z1`（`k+1` 步）、整圈 `mergeAll_cycle_run`（`k+7` 步，
   `k` = 头右侧 `z0` 个数）；`mergeAny` 当 `orSG c b = z1` 时 `mergeAny_cycle_run`（6 步）。
4. **数值**：入口状态字 `mergeAll=48 / mergeAny=52 / postMerge=72 / depthDec=60`；
   `48 ≠ 52`、`72 ≠ 60`；实例 `n=0/1/2` 的圈步数与终态状态字（`7/8/9`，字 `51`）。

## 机器事实（非语义结论）
- `depthDec` 读非 `z0/z1`（含空白）时是**恒等支**（`|_ => (q,g,stay)`）——右带扫不到
  `z1` 就会原地死循环；本文件的终止性证明因此只对「右侧有 `z1`」的良构段成立。
- `back` 的进位来自 `depthDec` 撞 `z1` 支，而该支**恒写 `z1`**，故 `bkShift→bkJoin`
  的 `bkJoin` 拿到的总是 `z1` → 圈里永远回 `mergeAll`（∧）；`mergeAny` 那条只在
  `back` 由 `popMv` 路径（进位可 `z0`）进入时可达。
-/

import PvsNP.SavitchDriverBackFix
import PvsNP.SavitchTestDepthAudit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchMergeAudit

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchBackMerge SavitchDepth2 SavitchDriverBackFix
  SavitchDriverEntry SavitchPushExit SavitchTestDepthAudit

/-! ## §1 δ 形式（`realTM15`，照源码不猜） -/

/-- `Ph10` 相位在 `Fin 108` 里的状态字 = 两次 lift。 -/
theorem st13_p10 (p : Ph10) (c : SG) :
    st13 (.p11 (.p10 p)) c = liftQ13 (liftQ (st10 p c)) := by
  rw [st13_lift, st11_lift]

/-- `mergeAll`：读 `symOf b`，写回 `andSG c b`，原地（`stay`）转 `postMerge`。 -/
theorem delta15_mergeAll (c b : SG) :
    delta15 (st13 (.p11 (.p10 .mergeAll)) c) (symOf b)
      = (st13 (.p11 (.p10 .postMerge)) (andSG c b), symOf (andSG c b), Dir.stay) := by
  have h1 : phOf13 (st13 (.p11 (.p10 .mergeAll)) c) = .p11 (.p10 .mergeAll) :=
    phOf13_st _ c
  have h2 : carryOf13 (st13 (.p11 (.p10 .mergeAll)) c) = c := carryOf13_st _ c
  simp only [delta15, h1, h2]
  have hq : phOf11 (st11 (.p10 .mergeAll) c) = .p10 .mergeAll := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .mergeAll) c) = c := carryOf11_st _ c
  have hq10 : phOf10 (st10 .mergeAll c) = .mergeAll := phOf10_st _ c
  have hc10 : carryOf10 (st10 .mergeAll c) = c := carryOf10_st _ c
  simp only [delta12, hq, hc, delta10, hq10, hc10, sgOf_symOf]
  simp [lift3, lift3_13, st11_lift, st13_lift]

/-- `mergeAny`：读 `symOf b`，写回 `orSG c b`，原地（`stay`）转 `postMerge`。 -/
theorem delta15_mergeAny (c b : SG) :
    delta15 (st13 (.p11 (.p10 .mergeAny)) c) (symOf b)
      = (st13 (.p11 (.p10 .postMerge)) (orSG c b), symOf (orSG c b), Dir.stay) := by
  have h1 : phOf13 (st13 (.p11 (.p10 .mergeAny)) c) = .p11 (.p10 .mergeAny) :=
    phOf13_st _ c
  have h2 : carryOf13 (st13 (.p11 (.p10 .mergeAny)) c) = c := carryOf13_st _ c
  simp only [delta15, h1, h2]
  have hq : phOf11 (st11 (.p10 .mergeAny) c) = .p10 .mergeAny := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .mergeAny) c) = c := carryOf11_st _ c
  have hq10 : phOf10 (st10 .mergeAny c) = .mergeAny := phOf10_st _ c
  have hc10 : carryOf10 (st10 .mergeAny c) = c := carryOf10_st _ c
  simp only [delta12, hq, hc, delta10, hq10, hc10, sgOf_symOf]
  simp [lift3, lift3_13, st11_lift, st13_lift]

/-- `postMerge`：原地（`stay`）转 `depthDec`，头符写回。 -/
theorem delta15_postMerge (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .postMerge)) c) g
      = (st13 (.p11 (.p10 .depthDec)) c, g, Dir.stay) := by
  have h1 : phOf13 (st13 (.p11 (.p10 .postMerge)) c) = .p11 (.p10 .postMerge) :=
    phOf13_st _ c
  have h2 : carryOf13 (st13 (.p11 (.p10 .postMerge)) c) = c := carryOf13_st _ c
  simp only [delta15, h1, h2]
  have hq : phOf11 (st11 (.p10 .postMerge) c) = .p10 .postMerge := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .postMerge) c) = c := carryOf11_st _ c
  have hq10 : phOf10 (st10 .postMerge c) = .postMerge := phOf10_st _ c
  have hc10 : carryOf10 (st10 .postMerge c) = c := carryOf10_st _ c
  simp only [delta12, hq, hc, delta10, hq10, hc10]
  simp [lift3, lift3_13, st11_lift, st13_lift]

/-- `depthDec` 读 `z1`：原地转 `back`（进位换成 `z1`，写回 `z1`）。 -/
theorem delta15_depthDec_z1 (c : SG) :
    delta15 (st13 (.p11 (.p10 .depthDec)) c) (symOf SG.z1)
      = (st13 (.p11 (.p10 .back)) SG.z1, symOf SG.z1, Dir.stay) := by
  have h1 : phOf13 (st13 (.p11 (.p10 .depthDec)) c) = .p11 (.p10 .depthDec) :=
    phOf13_st _ c
  have h2 : carryOf13 (st13 (.p11 (.p10 .depthDec)) c) = c := carryOf13_st _ c
  simp only [delta15, h1, h2]
  have hq : phOf11 (st11 (.p10 .depthDec) c) = .p10 .depthDec := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .depthDec) c) = c := carryOf11_st _ c
  have hq10 : phOf10 (st10 .depthDec c) = .depthDec := phOf10_st _ c
  have hc10 : carryOf10 (st10 .depthDec c) = c := carryOf10_st _ c
  simp only [delta12, hq, hc, delta10, hq10, hc10]
  simp [lift3, lift3_13, st11_lift, st13_lift, symOf]

/-- `depthDec` 读 `z0`：写 `z1`、右移（进位不变，仍 `depthDec`）。 -/
theorem delta15_depthDec_z0 (c : SG) :
    delta15 (st13 (.p11 (.p10 .depthDec)) c) (symOf SG.z0)
      = (st13 (.p11 (.p10 .depthDec)) c, symOf SG.z1, Dir.right) := by
  have h1 : phOf13 (st13 (.p11 (.p10 .depthDec)) c) = .p11 (.p10 .depthDec) :=
    phOf13_st _ c
  have h2 : carryOf13 (st13 (.p11 (.p10 .depthDec)) c) = c := carryOf13_st _ c
  simp only [delta15, h1, h2]
  have hq : phOf11 (st11 (.p10 .depthDec) c) = .p10 .depthDec := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .depthDec) c) = c := carryOf11_st _ c
  have hq10 : phOf10 (st10 .depthDec c) = .depthDec := phOf10_st _ c
  have hc10 : carryOf10 (st10 .depthDec c) = c := carryOf10_st _ c
  simp only [delta12, hq, hc, delta10, hq10, hc10]
  simp [lift3, lift3_13, st11_lift, st13_lift, symOf]

/-- `bkShift` → `bkJoin`（原地）。 -/
theorem delta15_bkShift (c : SG) (g : Alph) :
    delta15 (st13 .bkShift c) g = (st13 .bkJoin c, g, Dir.stay) := by
  have h1 : phOf13 (st13 .bkShift c) = .bkShift := phOf13_st _ c
  have h2 : carryOf13 (st13 .bkShift c) = c := carryOf13_st _ c
  simp only [delta15, h1, h2]
  simp [delta13, phOf13_st, carryOf13_st]

/-- `bkJoin`（τ=`z1`）→ `mergeAll`（原地）。 -/
theorem delta15_bkJoin_z1 (g : Alph) :
    delta15 (st13 .bkJoin SG.z1) g
      = (st13 (.p11 (.p10 .mergeAll)) SG.z1, g, Dir.stay) := by
  have h1 : phOf13 (st13 .bkJoin SG.z1) = .bkJoin := phOf13_st _ SG.z1
  have h2 : carryOf13 (st13 .bkJoin SG.z1) = SG.z1 := carryOf13_st _ SG.z1
  simp only [delta15, h1, h2]
  exact delta13_bkJoin_z1 g

/-! ## §2 单步（带面逐字） -/

theorem step_mergeAll15 (c b : SG) (l r : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .mergeAll)) c, l, symOf b, r⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .postMerge)) (andSG c b), l, symOf (andSG c b), r⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .mergeAll)) (by decide) c l (symOf b) r
  have hδ := delta15_mergeAll c b
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

theorem step_mergeAny15 (c b : SG) (l r : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .mergeAny)) c, l, symOf b, r⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .postMerge)) (orSG c b), l, symOf (orSG c b), r⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .mergeAny)) (by decide) c l (symOf b) r
  have hδ := delta15_mergeAny c b
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

theorem step_postMerge15 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .postMerge)) c, l, g, r⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .depthDec)) c, l, g, r⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .postMerge)) (by decide) c l g r
  have hδ := delta15_postMerge c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

theorem step_depthDec15_z1 (c : SG) (l : List Alph) (r : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .depthDec)) c, l, symOf SG.z1, r⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .back)) SG.z1, l, symOf SG.z1, r⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .depthDec)) (by decide) c l (symOf SG.z1) r
  have hδ := delta15_depthDec_z1 c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- `depthDec` 读 `z0`（右侧非空）：写 `z1`、右移。 -/
theorem step_depthDec15_z0 (c : SG) (l : List Alph) (x : Alph) (r : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .depthDec)) c, l, symOf SG.z0, x :: r⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .depthDec)) c, symOf SG.z1 :: l, x, r⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .depthDec)) (by decide) c l (symOf SG.z0)
    (x :: r)
  have hδ := delta15_depthDec_z0 c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- `back`：写回头符 `g`、右移；右带空则落空白（统一写成 `headD / tail`）。 -/
theorem step_back15 (c : SG) (l : List Alph) (g : Alph) (rest : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .back)) c, l, g, rest⟩ :
        Cfg (Fin 108) Alph)
      = ⟨st13 .bkShift c, g :: l, rest.headD blankA, rest.tail⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .back)) (by decide) c l g rest
  have hδ := delta15_back c g
  simp only [TM.step, hlt, ite_false]
  cases rest with
  | nil => simp [TM.move, hδ, realTM15]
  | cons b t => simp [TM.move, hδ, realTM15]

theorem step_bkShift15 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15.step (⟨st13 .bkShift c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 .bkJoin c, l, g, r⟩ := by
  have hlt := not_halted15 (p := .bkShift) (by decide) c l g r
  have hδ := delta15_bkShift c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

theorem step_bkJoin15_z1 (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15.step (⟨st13 .bkJoin SG.z1, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, l, g, r⟩ := by
  have hlt := not_halted15 (p := .bkJoin) (by decide) SG.z1 l g r
  have hδ := delta15_bkJoin_z1 g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-! ## §3 度量：长度和守恒，改「头偏移」 -/

/-- `andSG c z0 = z0`（∧ 与 0 永为 0）。 -/
theorem andSG_z0_right (c : SG) : andSG c SG.z0 = SG.z0 := by cases c <;> rfl

/-- `orSG` 只要有一边 `z1` 就是 `z1`，特别 `orSG z1 b = z1`。 -/
theorem orSG_z1_left (b : SG) : orSG SG.z1 b = SG.z1 := by cases b <;> rfl

/-- 带总长（含头格）：merge 段的长度度量。 -/
def tapeLen (c : Cfg (Fin 108) Alph) : ℕ := c.left.length + c.right.length + 1

/-- **长度度量不成立（守恒）**：`depthDec` 的 `z0` 步改写头格、右移，
带总长（含头）不变。 -/
theorem merge_len_invariant (c : SG) (l : List Alph) (x : Alph) (r : List Alph) :
    tapeLen (realTM15.step (⟨st13 (.p11 (.p10 .depthDec)) c, l, symOf SG.z0,
      x :: r⟩ : Cfg (Fin 108) Alph)) = tapeLen ⟨st13 (.p11 (.p10 .depthDec)) c, l,
      symOf SG.z0, x :: r⟩ := by
  rw [step_depthDec15_z0]
  simp [tapeLen]
  omega

/-- `back` 步守恒（右带非空时；建 `x :: rs` 两字少一格）。 -/
theorem back_len_invariant (c : SG) (l : List Alph) (g x : Alph) (rs : List Alph) :
    tapeLen (realTM15.step (⟨st13 (.p11 (.p10 .back)) c, l, g, x :: rs⟩
      : Cfg (Fin 108) Alph)) = tapeLen ⟨st13 (.p11 (.p10 .back)) c, l, g, x :: rs⟩ := by
  rw [step_back15]
  simp [tapeLen]
  omega

/-- **头偏移度量（验收 1a）**：`depthDec` 的 `z0` 右移步，`left.length` 严格 `+1`。 -/
theorem depthDec_z0_left_inc (c : SG) (l : List Alph) (x : Alph) (r : List Alph) :
    l.length < (realTM15.step (⟨st13 (.p11 (.p10 .depthDec)) c, l, symOf SG.z0,
      x :: r⟩ : Cfg (Fin 108) Alph)).left.length := by
  rw [step_depthDec15_z0]
  simp

/-- **头偏移度量（验收 1b）**：`back` 右移步，`left.length` 严格 `+1`。 -/
theorem back_left_inc (c : SG) (l : List Alph) (g : Alph) (rest : List Alph) :
    l.length < (realTM15.step (⟨st13 (.p11 (.p10 .back)) c, l, g, rest⟩
      : Cfg (Fin 108) Alph)).left.length := by
  rw [step_back15]
  simp

/-! ## §4 出圈步数：闭式 -/

/-- `mergeAll → postMerge`：1 步（任意头符，合并位写回）。 -/
theorem mergeAll_run_postMerge (c b : SG) (l r : List Alph) :
    realTM15.run 1 (⟨st13 (.p11 (.p10 .mergeAll)) c, l, symOf b, r⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .postMerge)) (andSG c b), l, symOf (andSG c b), r⟩ :=
  step_mergeAll15 c b l r

/-- `mergeAny → postMerge`：1 步。 -/
theorem mergeAny_run_postMerge (c b : SG) (l r : List Alph) :
    realTM15.run 1 (⟨st13 (.p11 (.p10 .mergeAny)) c, l, symOf b, r⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .postMerge)) (orSG c b), l, symOf (orSG c b), r⟩ :=
  step_mergeAny15 c b l r

/-- `postMerge → depthDec`：1 步。 -/
theorem postMerge_run_depthDec (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15.run 1 (⟨st13 (.p11 (.p10 .postMerge)) c, l, g, r⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .depthDec)) c, l, g, r⟩ :=
  step_postMerge15 c l g r

/-- `mergeAll` 两步入 `depthDec`（合并位 = `z0` 的情形，`andSG c z0 = z0`）。 -/
theorem mergeAll_run2_depthDec (c : SG) (l rest : List Alph) :
    realTM15.run 2 (⟨st13 (.p11 (.p10 .mergeAll)) c, l, symOf SG.z0, rest⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .depthDec)) SG.z0, l, symOf SG.z0, rest⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add realTM15 1 1]
  rw [mergeAll_run_postMerge, andSG_z0_right]
  exact postMerge_run_depthDec SG.z0 l (symOf SG.z0) rest

/-- **`depthDec` 扫格闭式**：读 `k` 个 `z0` 全写 `z1`、右移，撞 `z1` 停在同一相位，
共 `k+1` 步；左侧累积 `k+1` 个 `z1`。 -/
theorem depthDec_scan (k : ℕ) (c : SG) (L rest : List Alph) :
    realTM15.run (k + 1)
      (⟨st13 (.p11 (.p10 .depthDec)) c, L, symOf SG.z0,
        List.replicate k (symOf SG.z0) ++ symOf SG.z1 :: rest⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .depthDec)) c,
         List.replicate (k + 1) (symOf SG.z1) ++ L, symOf SG.z1, rest⟩ := by
  induction k generalizing L with
  | zero =>
      show realTM15.step (⟨st13 (.p11 (.p10 .depthDec)) c, L, symOf SG.z0,
        symOf SG.z1 :: rest⟩ : Cfg (Fin 108) Alph) = _
      rw [step_depthDec15_z0]
      rfl
  | succ k ih =>
      show realTM15.run (k + 1) (realTM15.step (⟨st13 (.p11 (.p10 .depthDec)) c, L,
        symOf SG.z0, List.replicate (k + 1) (symOf SG.z0) ++ symOf SG.z1 :: rest⟩
          : Cfg (Fin 108) Alph)) = _
      rw [List.replicate_succ, List.cons_append, step_depthDec15_z0]
      rw [ih (symOf SG.z1 :: L)]
      have hrep : List.replicate (k + 1) (symOf SG.z1) ++ (symOf SG.z1 :: L)
          = List.replicate (k + 2) (symOf SG.z1) ++ L := by
        rw [show k + 2 = (k + 1) + 1 from by omega]
        rw [show List.replicate ((k + 1) + 1) (symOf SG.z1)
            = List.replicate (k + 1) (symOf SG.z1) ++ [symOf SG.z1]
            from rep_succ_append (k + 1) (symOf SG.z1)]
        rw [List.append_assoc]
        rfl
      rw [hrep]

/-- 圈尾 4 步（进位任意）：`depthDec` 撞 `z1` → `back` → `bkShift` → `bkJoin` → `mergeAll`。 -/
theorem merge_tail_run (c : SG) (L' : List Alph) (rest : List Alph) :
    realTM15.run 4
      (⟨st13 (.p11 (.p10 .depthDec)) c, L', symOf SG.z1, rest⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, symOf SG.z1 :: L',
         rest.headD blankA, rest.tail⟩ := by
  change realTM15.step (realTM15.step (realTM15.step
    (realTM15.step (⟨st13 (.p11 (.p10 .depthDec)) c, L', symOf SG.z1, rest⟩
      : Cfg (Fin 108) Alph)))) = _
  rw [step_depthDec15_z1, step_back15, step_bkShift15, step_bkJoin15_z1]

/-- **整圈闭式（∧ 支，验收 2）**：头在 `z0`、右侧 `k` 个 `z0` 再 `z1`，
`k+7` 步回到 `mergeAll` 入口（进位 `z1`），右侧 `z0` 全变 `z1`。 -/
theorem mergeAll_cycle_run (k : ℕ) (c : SG) (L rest : List Alph) :
    realTM15.run (k + 7)
      (⟨st13 (.p11 (.p10 .mergeAll)) c, L, symOf SG.z0,
        List.replicate k (symOf SG.z0) ++ symOf SG.z1 :: rest⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAll)) SG.z1,
         List.replicate (k + 2) (symOf SG.z1) ++ L, rest.headD blankA,
         rest.tail⟩ := by
  rw [show k + 7 = 2 + (k + 1) + 4 from by omega]
  rw [TM.run_add realTM15 (2 + (k + 1)) 4, TM.run_add realTM15 2 (k + 1)]
  rw [mergeAll_run2_depthDec, depthDec_scan, merge_tail_run]
  rw [show symOf SG.z1 :: (List.replicate (k + 1) (symOf SG.z1) ++ L)
      = List.replicate (k + 2) (symOf SG.z1) ++ L from by
    rw [show k + 2 = (k + 1) + 1 from by omega]
    conv_rhs => rw [List.replicate_succ]
    rfl]

/-- **推进度量（验收 1，圈级）**：一圈后 `right.length` 严格下降（降 `k+1`）。 -/
theorem mergeAll_measure_dec (k : ℕ) (c : SG) (L rest : List Alph) :
    (realTM15.run (k + 7)
      (⟨st13 (.p11 (.p10 .mergeAll)) c, L, symOf SG.z0,
        List.replicate k (symOf SG.z0) ++ symOf SG.z1 :: rest⟩
        : Cfg (Fin 108) Alph)).right.length
      < (List.replicate k (symOf SG.z0) ++ symOf SG.z1 :: rest).length := by
  rw [mergeAll_cycle_run]
  simp [List.length_append, List.length_replicate]
  omega

/-- **推进度量（验收 1，圈级）**：一圈后头偏移 `left.length` 严格增大。 -/
theorem mergeAll_cycle_left_inc (k : ℕ) (c : SG) (L rest : List Alph) :
    L.length < (realTM15.run (k + 7)
      (⟨st13 (.p11 (.p10 .mergeAll)) c, L, symOf SG.z0,
        List.replicate k (symOf SG.z0) ++ symOf SG.z1 :: rest⟩
        : Cfg (Fin 108) Alph)).left.length := by
  rw [mergeAll_cycle_run]
  simp [List.length_append, List.length_replicate]

/-- `mergeAny` 两步入 `depthDec`（`orSG c b = z1` 时，头已是 `z1`）。 -/
theorem mergeAny_run2_depthDec (c b : SG) (L rest : List Alph)
    (h : orSG c b = SG.z1) :
    realTM15.run 2 (⟨st13 (.p11 (.p10 .mergeAny)) c, L, symOf b, rest⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .depthDec)) SG.z1, L, symOf SG.z1, rest⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add realTM15 1 1]
  rw [mergeAny_run_postMerge, h]
  exact postMerge_run_depthDec SG.z1 L (symOf SG.z1) rest

/-- **∨ 支整圈闭式**：`orSG c b = z1` 时 6 步回到 `mergeAll`（进位 `z1`），头右移一格。 -/
theorem mergeAny_cycle_run (c b : SG) (L rest : List Alph) (h : orSG c b = SG.z1) :
    realTM15.run 6 (⟨st13 (.p11 (.p10 .mergeAny)) c, L, symOf b, rest⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, symOf SG.z1 :: L,
         rest.headD blankA, rest.tail⟩ := by
  rw [show 6 = 2 + 4 from rfl, TM.run_add realTM15 2 4]
  rw [mergeAny_run2_depthDec c b L rest h, merge_tail_run]

/-- `mergeAny_measure_dec`：∨ 支一圈 `right.length` 严格下降（右带非空时）。 -/
theorem mergeAny_measure_dec (c b : SG) (L : List Alph) (x : Alph) (rs : List Alph)
    (h : orSG c b = SG.z1) :
    (realTM15.run 6 (⟨st13 (.p11 (.p10 .mergeAny)) c, L, symOf b, x :: rs⟩
        : Cfg (Fin 108) Alph)).right.length < (x :: rs).length := by
  rw [mergeAny_cycle_run c b L (x :: rs) h]
  simp [List.length_cons]

/-! ## §5 数字：入口状态字 + 实例 -/

/-- 入口状态字：`mergeAll=48 / mergeAny=52 / postMerge=72 / depthDec=60`。 -/
theorem phase_words :
    (st13 (.p11 (.p10 .mergeAll)) SG.bl).val = 48 ∧
    (st13 (.p11 (.p10 .mergeAny)) SG.bl).val = 52 ∧
    (st13 (.p11 (.p10 .postMerge)) SG.bl).val = 72 ∧
    (st13 (.p11 (.p10 .depthDec)) SG.bl).val = 60 := by
  decide

/-- `48 ≠ 52`（`mergeAll` 与 `mergeAny` 不同状态）。 -/
theorem mergeAll_ne_mergeAny : (48 : ℕ) ≠ 52 := by decide

/-- `72 ≠ 60`（`postMerge` 与 `depthDec` 不同状态）。 -/
theorem postMerge_ne_depthDec : (72 : ℕ) ≠ 60 := by decide

/-- 实例 `k = 0/1/2`：圈步数 `7/8/9`，终态都是 `mergeAll`（进位 `z1`，状态字 `51`）。 -/
theorem mergeAll_cycle_inst :
    (realTM15.run 7 (⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, [], symOf SG.z0,
        [symOf SG.z1]⟩ : Cfg (Fin 108) Alph)).state.val = 51 ∧
    (realTM15.run 8 (⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, [], symOf SG.z0,
        symOf SG.z0 :: [symOf SG.z1]⟩ : Cfg (Fin 108) Alph)).state.val = 51 ∧
    (realTM15.run 9 (⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, [], symOf SG.z0,
        symOf SG.z0 :: symOf SG.z0 :: [symOf SG.z1]⟩ : Cfg (Fin 108) Alph)).state.val = 51 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- 实例终态逐字（`k=0`）：`mergeAll z1`、左带 `[z1,z1]`、头空白（右带空）。 -/
theorem mergeAll_cycle_zero_cfg :
    realTM15.run 7 (⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, [], symOf SG.z0,
        [symOf SG.z1]⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAll)) SG.z1,
         [symOf SG.z1, symOf SG.z1], blankA, []⟩ := by
  have h := mergeAll_cycle_run 0 SG.z1 [] []
  simpa using h

/-- 圈步数闭式与实例对账：`k=0/1/2` → `7/8/9`。 -/
theorem cycle_steps_inst : (0 + 7, 1 + 7, 2 + 7) = (7, 8, 9) := rfl

/-! ## §6 数值自检 -/

#eval (st13 (.p11 (.p10 .mergeAll)) SG.bl).val   -- 48
#eval (st13 (.p11 (.p10 .mergeAny)) SG.bl).val   -- 52
#eval (st13 (.p11 (.p10 .postMerge)) SG.bl).val  -- 72
#eval (st13 (.p11 (.p10 .depthDec)) SG.bl).val   -- 60
#eval (realTM15.run 7 (⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, [], symOf SG.z0,
  [symOf SG.z1]⟩ : Cfg (Fin 108) Alph)).state.val  -- 51

/-! ## §7 公理自检 -/

#print axioms st13_p10
#print axioms delta15_mergeAll
#print axioms delta15_mergeAny
#print axioms delta15_postMerge
#print axioms delta15_depthDec_z1
#print axioms delta15_depthDec_z0
#print axioms delta15_bkShift
#print axioms delta15_bkJoin_z1
#print axioms step_mergeAll15
#print axioms step_mergeAny15
#print axioms step_postMerge15
#print axioms step_depthDec15_z1
#print axioms step_depthDec15_z0
#print axioms step_back15
#print axioms step_bkShift15
#print axioms step_bkJoin15_z1
#print axioms merge_len_invariant
#print axioms back_len_invariant
#print axioms depthDec_z0_left_inc
#print axioms back_left_inc
#print axioms depthDec_scan
#print axioms merge_tail_run
#print axioms mergeAll_cycle_run
#print axioms mergeAll_measure_dec
#print axioms mergeAll_cycle_left_inc
#print axioms mergeAny_cycle_run
#print axioms mergeAny_measure_dec
#print axioms phase_words
#print axioms mergeAll_ne_mergeAny
#print axioms postMerge_ne_depthDec
#print axioms mergeAll_cycle_inst
#print axioms mergeAll_cycle_zero_cfg

end SavitchMergeAudit
end PvsNP
