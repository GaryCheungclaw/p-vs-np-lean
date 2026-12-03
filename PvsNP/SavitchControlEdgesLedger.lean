/-
# L10i · 五条控制边总账（**同一台** `realTM13`，`Fin 108`）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 这份总账干什么

五条「单带一步做不到、必须补相位」的控制边，此前散在三个文件里：

| # | 边 | 步数（真 δ） | 原文件 |
|---|---|---|---|
| 1 | `popTst → base`（空栈支） | **1** | `SavitchEdgePlan`（`realTM9`） |
| 2 | `depthInc → pushRd`（经 `postInc`） | **2** | `SavitchEdgePlan`（`realTM9`） |
| 3 | `mergeAll/mergeAny → depthDec`（经 `postMerge`） | **2** | `SavitchEdgePlan`（`realTM9`） |
| 4 | `back → mergeAll/mergeAny` | **3** | `SavitchBackMerge`（`realTM13`） |
| 5 | `backOpen → readParent` | `readParentSteps n = 2W+3` | `SavitchBackOpenReadParent`（`realTM13`） |

本文件把这五条**全部抬到同一台 `realTM13`（`delta13`，27 相 × 4 = `Fin 108`）**：
1–3 逐字重证在 `delta13` 上（委托链 `delta13 → delta11 → delta10`，不换机器），
4–5 直接引用既有结果（不重证），最后给出单条 `∧` 总账 `five_edges_complete`。

## 诚实边界

* **边 3 的出口带面是「栈/草稿换位」**：合并结果写进头格并进 `postMerge`，
  两步后到 `depthDec` 入口面（左=`stack`、头=合并结果、右=`scratch` tail），
  与 `SavitchEdgePlan.edge_mergeAll_depthDec` 的 `K8` 编码逐字一致（`stack := 结果::t`、
  `scratch := stk`）。这不是硬凑，是原设计的相位对齐。
* **边 5 的「2W+3 相」其实是步数**：真 δ 里 `peekGo` 是**单相自环走格器**，
  一个相位扛 `2W+3` 步；相数与 `n` 无关。见 `steps_not_one` / `state_count_indep`。
* **边 1 是唯一真 1 步的边**（`popTst` 测空即走），其余四条都 `≠ 1`。
-/

import PvsNP.SavitchBackOpenReadParent

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchControlEdgesLedger

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM
  SavitchRealTQBF2 SavitchFinalLoop SavitchPushExit SavitchBackMerge
  SavitchBackOpenReadParent

/-! ## §1 状态字速记（全部是 `Ph13` 里已有的相，零新相） -/

/-- `popTst`（测空相，`16*4+cid = 64+cid`）。 -/
abbrev sPop (c : SG) : Fin 108 := st13 (.p11 (.p10 .popTst)) c
/-- `base`（`11*4+cid = 44+cid`）。 -/
abbrev sBase (c : SG) : Fin 108 := st13 (.p11 (.p10 .base)) c
/-- `popRd`（`5*4+cid = 20+cid`）。 -/
abbrev sPopRd (c : SG) : Fin 108 := st13 (.p11 (.p10 .popRd)) c
/-- `depthInc`（`14*4+cid = 56+cid`）。 -/
abbrev sInc (c : SG) : Fin 108 := st13 (.p11 (.p10 .depthInc)) c
/-- `postInc`（`17*4+cid = 68+cid`）。 -/
abbrev sPostInc (c : SG) : Fin 108 := st13 (.p11 (.p10 .postInc)) c
/-- `pushRd`（`2*4+cid = 8+cid`）。 -/
abbrev sPushRd (c : SG) : Fin 108 := st13 (.p11 (.p10 .pushRd)) c
/-- `mergeAll`（`12*4+cid = 48+cid`）。 -/
abbrev sMergeA (c : SG) : Fin 108 := st13 (.p11 (.p10 .mergeAll)) c
/-- `mergeAny`（`13*4+cid = 52+cid`）。 -/
abbrev sMergeO (c : SG) : Fin 108 := st13 (.p11 (.p10 .mergeAny)) c
/-- `postMerge`（`18*4+cid = 72+cid`）。 -/
abbrev sPostMerge (c : SG) : Fin 108 := st13 (.p11 (.p10 .postMerge)) c
/-- `depthDec`（`15*4+cid = 60+cid`）。 -/
abbrev sDepthDec (c : SG) : Fin 108 := st13 (.p11 (.p10 .depthDec)) c
/-- `backOpen`（`8*4+cid = 32+cid`）。 -/
abbrev sBackOpen (c : SG) : Fin 108 := st13 (.p11 (.p10 .backOpen)) c
/-- `readParent`（`10*4+cid = 40+cid`）。 -/
abbrev sReadP (c : SG) : Fin 108 := st13 (.p11 (.p10 .readParent)) c

/-- 十个入口状态字的具体数值（`z1`/`bl` 进位，字面）。 -/
theorem ledger_state_vals :
    (sPop SG.z1).val = 67 ∧ (sBase SG.z1).val = 47 ∧
    (sInc SG.bl).val = 56 ∧ (sPostInc SG.bl).val = 68 ∧ (sPushRd SG.bl).val = 8 ∧
    (sMergeA SG.z1).val = 51 ∧ (sPostMerge SG.z1).val = 75 ∧
    (sDepthDec SG.z1).val = 63 ∧
    (sBackOpen SG.z1).val = 35 ∧ (sReadP SG.z1).val = 43 := by
  decide

/-- 同进位下两相状态必不同（下面所有 `≠` 的原子）。 -/
theorem state_ne_of_phase_ne {p p' : Ph10} (h : p ≠ p') {c c' : SG} :
    st13 (.p11 (.p10 p)) c ≠ st13 (.p11 (.p10 p')) c' := by
  intro he
  exact absurd (st13_inj he).1 (by simpa using h)

/-! ## §2 委托链的两个转接引理（`delta13 → delta11 → delta10`） -/

/-- `Ph10` 的相（除 `back`）在 `delta13` 上逐字交给 `delta11`。 -/
theorem delta13_p10 (p : Ph10) (hp : p ≠ .back) (c : SG) (g : Alph) :
    delta13 (st13 (.p11 (.p10 p)) c) g
      = lift3_13 (delta11 (st11 (.p10 p) c) g) := by
  refine delta13_p11 (.p10 p) ?_ c g
  intro h
  exact hp (Ph11.p10.inj h)

/-- `Ph10` 的相（除 `pushRd`）在 `delta11` 上逐字交给 `delta10`。 -/
theorem delta11_p10 (p : Ph10) (hp : p ≠ .pushRd) (c : SG) (g : Alph) :
    delta11 (st11 (.p10 p) c) g = lift3 (delta10 (st10 p c) g) := by
  cases p <;> first
    | exact absurd rfl hp
    | simp [delta11, phOf11_st, carryOf11_st]

/-! ## §3 δ 的单支（逐字，`delta10` 层） -/

/-- `popTst` 读空白（栈空）→ `base`。 -/
theorem delta10_popTst_blank (c : SG) :
    delta10 (st10 .popTst c) blankA = (st10 .base c, blankA, Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-- `popTst` 读非空白（栈非空）→ `popRd`。 -/
theorem delta10_popTst_sym (c : SG) (a : SG) :
    delta10 (st10 .popTst c) (symOf a) = (st10 .popRd c, symOf a, Dir.stay) := by
  have h : symOf a ≠ blankA := symOf_ne_blank a
  simp [delta10, phOf10_st, carryOf10_st, h]

/-- `postInc` → `pushRd`（转接相，带面不动）。 -/
theorem delta10_postInc (c : SG) (g : Alph) :
    delta10 (st10 .postInc c) g = (st10 .pushRd c, g, Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-- `depthInc` 见 `z0`（收尾）→ `postInc`，进位 `z1`、头格写 `z1`。 -/
theorem delta10_depthInc_z0 (c : SG) :
    delta10 (st10 .depthInc c) (symOf SG.z0) = (st10 .postInc SG.z1, symOf SG.z1, Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-- `mergeAll` 合成（∧）→ `postMerge`，进位=合成值、头格写合成值。 -/
theorem delta10_mergeAll (c b : SG) :
    delta10 (st10 .mergeAll c) (symOf b)
      = (st10 .postMerge (andSG c b), symOf (andSG c b), Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st, sgOf_symOf]

/-- `mergeAny` 合成（∨）→ `postMerge`。 -/
theorem delta10_mergeAny (c b : SG) :
    delta10 (st10 .mergeAny c) (symOf b)
      = (st10 .postMerge (orSG c b), symOf (orSG c b), Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st, sgOf_symOf]

/-- `postMerge` → `depthDec`（转接相，带面不动）。 -/
theorem delta10_postMerge (c : SG) (g : Alph) :
    delta10 (st10 .postMerge c) g = (st10 .depthDec c, g, Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-! ## §4 δ 的单支（`delta13` 层，逐字；全部真委托，不换机器） -/

theorem delta13_popTst_blank (c : SG) :
    delta13 (sPop c) blankA = (sBase c, blankA, Dir.stay) := by
  have h11 : delta11 (st11 (.p10 .popTst) c) blankA
      = (st11 (.p10 .base) c, blankA, Dir.stay) := by
    rw [delta11_p10 .popTst (by decide) c blankA, delta10_popTst_blank]
    simp [lift3, liftQ, st11_lift]
  rw [delta13_p10 .popTst (by decide) c blankA, h11]
  simp [lift3_13, lift3, liftQ13, liftQ, st13_lift, st11_lift]

theorem delta13_popTst_sym (c : SG) (a : SG) :
    delta13 (sPop c) (symOf a) = (sPopRd c, symOf a, Dir.stay) := by
  have h11 : delta11 (st11 (.p10 .popTst) c) (symOf a)
      = (st11 (.p10 .popRd) c, symOf a, Dir.stay) := by
    rw [delta11_p10 .popTst (by decide) c (symOf a), delta10_popTst_sym]
    simp [lift3, liftQ, st11_lift]
  rw [delta13_p10 .popTst (by decide) c (symOf a), h11]
  simp [lift3_13, lift3, liftQ13, liftQ, st13_lift, st11_lift]

theorem delta13_postInc (c : SG) (g : Alph) :
    delta13 (sPostInc c) g = (sPushRd c, g, Dir.stay) := by
  have h11 : delta11 (st11 (.p10 .postInc) c) g
      = (st11 (.p10 .pushRd) c, g, Dir.stay) := by
    rw [delta11_p10 .postInc (by decide) c g, delta10_postInc]
    simp [lift3, liftQ, st11_lift]
  rw [delta13_p10 .postInc (by decide) c g, h11]
  simp [lift3_13, lift3, liftQ13, liftQ, st13_lift, st11_lift]

theorem delta13_depthInc_z0 (c : SG) :
    delta13 (sInc c) (symOf SG.z0) = (sPostInc SG.z1, symOf SG.z1, Dir.stay) := by
  have h11 : delta11 (st11 (.p10 .depthInc) c) (symOf SG.z0)
      = (st11 (.p10 .postInc) SG.z1, symOf SG.z1, Dir.stay) := by
    rw [delta11_p10 .depthInc (by decide) c (symOf SG.z0), delta10_depthInc_z0]
    simp [lift3, liftQ, st11_lift]
  rw [delta13_p10 .depthInc (by decide) c (symOf SG.z0), h11]
  simp [lift3_13, lift3, liftQ13, liftQ, st13_lift, st11_lift]

theorem delta13_mergeAll (c b : SG) :
    delta13 (sMergeA c) (symOf b)
      = (sPostMerge (andSG c b), symOf (andSG c b), Dir.stay) := by
  have h11 : delta11 (st11 (.p10 .mergeAll) c) (symOf b)
      = (st11 (.p10 .postMerge) (andSG c b), symOf (andSG c b), Dir.stay) := by
    rw [delta11_p10 .mergeAll (by decide) c (symOf b), delta10_mergeAll]
    simp [lift3, liftQ, st11_lift]
  rw [delta13_p10 .mergeAll (by decide) c (symOf b), h11]
  simp [lift3_13, lift3, liftQ13, liftQ, st13_lift, st11_lift]

theorem delta13_mergeAny (c b : SG) :
    delta13 (sMergeO c) (symOf b)
      = (sPostMerge (orSG c b), symOf (orSG c b), Dir.stay) := by
  have h11 : delta11 (st11 (.p10 .mergeAny) c) (symOf b)
      = (st11 (.p10 .postMerge) (orSG c b), symOf (orSG c b), Dir.stay) := by
    rw [delta11_p10 .mergeAny (by decide) c (symOf b), delta10_mergeAny]
    simp [lift3, liftQ, st11_lift]
  rw [delta13_p10 .mergeAny (by decide) c (symOf b), h11]
  simp [lift3_13, lift3, liftQ13, liftQ, st13_lift, st11_lift]

theorem delta13_postMerge (c : SG) (g : Alph) :
    delta13 (sPostMerge c) g = (sDepthDec c, g, Dir.stay) := by
  have h11 : delta11 (st11 (.p10 .postMerge) c) g
      = (st11 (.p10 .depthDec) c, g, Dir.stay) := by
    rw [delta11_p10 .postMerge (by decide) c g, delta10_postMerge]
    simp [lift3, liftQ, st11_lift]
  rw [delta13_p10 .postMerge (by decide) c g, h11]
  simp [lift3_13, lift3, liftQ13, liftQ, st13_lift, st11_lift]

/-! ## §5 真单步（`Cfg` 逐字段，带面逐字） -/

theorem step_popTst_blank13 (c : SG) (scr : List SG) :
    realTM13.step (⟨sPop c, [], blankA, scr.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨sBase c, [], blankA, scr.map symOf⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .popTst)) (by decide) c ([] : List Alph) blankA
    (scr.map symOf)
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, delta13_popTst_blank, realTM13]

theorem step_popTst_cons13 (c a : SG) (t scr : List SG) :
    realTM13.step (⟨sPop c, t.map symOf, symOf a, scr.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨sPopRd c, t.map symOf, symOf a, scr.map symOf⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .popTst)) (by decide) c (t.map symOf) (symOf a)
    (scr.map symOf)
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, delta13_popTst_sym, realTM13]

theorem step_postInc13 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM13.step (⟨sPostInc c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨sPushRd c, l, g, r⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .postInc)) (by decide) c l g r
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, delta13_postInc, realTM13]

theorem step_depthInc_z013 (c : SG) (t scr : List SG) :
    realTM13.step (⟨sInc c, scr.map symOf, symOf SG.z0, t.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨sPostInc SG.z1, scr.map symOf, symOf SG.z1, t.map symOf⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .depthInc)) (by decide) c (scr.map symOf)
    (symOf SG.z0) (t.map symOf)
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, delta13_depthInc_z0, realTM13]

theorem step_mergeAll13 (c : SG) (stk : List SG) (b : SG) (t : List SG) :
    realTM13.step (⟨sMergeA c, stk.map symOf, symOf b, t.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨sPostMerge (andSG c b), stk.map symOf, symOf (andSG c b), t.map symOf⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .mergeAll)) (by decide) c (stk.map symOf)
    (symOf b) (t.map symOf)
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, delta13_mergeAll, realTM13]

theorem step_mergeAny13 (c : SG) (stk : List SG) (b : SG) (t : List SG) :
    realTM13.step (⟨sMergeO c, stk.map symOf, symOf b, t.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨sPostMerge (orSG c b), stk.map symOf, symOf (orSG c b), t.map symOf⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .mergeAny)) (by decide) c (stk.map symOf)
    (symOf b) (t.map symOf)
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, delta13_mergeAny, realTM13]

theorem step_postMerge13 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM13.step (⟨sPostMerge c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨sDepthDec c, l, g, r⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .postMerge)) (by decide) c l g r
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, delta13_postMerge, realTM13]

/-! ## §6 边 1：`popTst → base`（**1 步**，唯一真 1 步的边） -/

theorem edge_popTst_base13 (c : SG) (scr : List SG) :
    realTM13.run 1 (⟨sPop c, [], blankA, scr.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨sBase c, [], blankA, scr.map symOf⟩ :=
  step_popTst_blank13 c scr

/-- 非空支：`popTst → popRd`，也是 1 步（`popRd` 自己再测一次头，语义无缝）。 -/
theorem edge_popTst_popRd13 (c a : SG) (t scr : List SG) :
    realTM13.run 1 (⟨sPop c, t.map symOf, symOf a, scr.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨sPopRd c, t.map symOf, symOf a, scr.map symOf⟩ :=
  step_popTst_cons13 c a t scr

/-! ## §7 边 2：`depthInc → pushRd`（**2 步**，经 `postInc`） -/

theorem edge_depthInc_pushRd13 (c : SG) (t scr : List SG) :
    realTM13.run 2 (⟨sInc c, scr.map symOf, symOf SG.z0, t.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨sPushRd SG.z1, scr.map symOf, symOf SG.z1, t.map symOf⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add realTM13 1 1]
  rw [show realTM13.run 1 (⟨sInc c, scr.map symOf, symOf SG.z0, t.map symOf⟩
        : Cfg (Fin 108) Alph)
      = ⟨sPostInc SG.z1, scr.map symOf, symOf SG.z1, t.map symOf⟩
      from step_depthInc_z013 c t scr]
  exact step_postInc13 SG.z1 _ _ _

/-! ## §8 边 3：`mergeAll/mergeAny → depthDec`（**2 步**，经 `postMerge`） -/

theorem edge_mergeAll_depthDec13 (c : SG) (stk : List SG) (b : SG) (t : List SG) :
    realTM13.run 2 (⟨sMergeA c, stk.map symOf, symOf b, t.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨sDepthDec (andSG c b), stk.map symOf, symOf (andSG c b), t.map symOf⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add realTM13 1 1]
  rw [show realTM13.run 1 (⟨sMergeA c, stk.map symOf, symOf b, t.map symOf⟩
        : Cfg (Fin 108) Alph)
      = ⟨sPostMerge (andSG c b), stk.map symOf, symOf (andSG c b), t.map symOf⟩
      from step_mergeAll13 c stk b t]
  exact step_postMerge13 (andSG c b) _ _ _

theorem edge_mergeAny_depthDec13 (c : SG) (stk : List SG) (b : SG) (t : List SG) :
    realTM13.run 2 (⟨sMergeO c, stk.map symOf, symOf b, t.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨sDepthDec (orSG c b), stk.map symOf, symOf (orSG c b), t.map symOf⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add realTM13 1 1]
  rw [show realTM13.run 1 (⟨sMergeO c, stk.map symOf, symOf b, t.map symOf⟩
        : Cfg (Fin 108) Alph)
      = ⟨sPostMerge (orSG c b), stk.map symOf, symOf (orSG c b), t.map symOf⟩
      from step_mergeAny13 c stk b t]
  exact step_postMerge13 (orSG c b) _ _ _

/-- **边 3（两支合装）**：`merge*` 两真步落 `depthDec`（1 个转接相 `postMerge`）。 -/
theorem edge_merge_depthDec13 (c : SG) (stk : List SG) (b : SG) (t : List SG) :
    (realTM13.run 2 (⟨sMergeA c, stk.map symOf, symOf b, t.map symOf⟩ : Cfg (Fin 108) Alph)
       = ⟨sDepthDec (andSG c b), stk.map symOf, symOf (andSG c b), t.map symOf⟩) ∧
    (realTM13.run 2 (⟨sMergeO c, stk.map symOf, symOf b, t.map symOf⟩ : Cfg (Fin 108) Alph)
       = ⟨sDepthDec (orSG c b), stk.map symOf, symOf (orSG c b), t.map symOf⟩) :=
  ⟨edge_mergeAll_depthDec13 c stk b t, edge_mergeAny_depthDec13 c stk b t⟩

/-! ## §9 边 4（引用）：`back → merge*`，**3 步**，`SavitchBackMerge` 原文 -/

/-- 边 4：直接引用 `SavitchBackMerge.edge_back_merge`（3 步，∧/∨ 两支，不重证）。 -/
theorem edge_back_merge13 :
    (∀ (stk scr : List SG), realTM13.run 3
        (⟨st13 (.p11 (.p10 .back)) SG.z1, stk.map symOf, symOf SG.z1, scr.map symOf⟩
          : Cfg (Fin 108) Alph)
        = ⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, symOf SG.z1 :: stk.map symOf,
           headSym scr, scr.tail.map symOf⟩) ∧
    (∀ (stk scr : List SG), realTM13.run 3
        (⟨st13 (.p11 (.p10 .back)) SG.z0, stk.map symOf, symOf SG.z0, scr.map symOf⟩
          : Cfg (Fin 108) Alph)
        = ⟨st13 (.p11 (.p10 .mergeAny)) SG.z0, symOf SG.z0 :: stk.map symOf,
           headSym scr, scr.tail.map symOf⟩) :=
  SavitchBackMerge.edge_back_merge

/-! ## §10 边 5（引用）：`backOpen → readParent`，**`readParentSteps n` 步** -/

/-- 边 5：直接引用 `SavitchBackOpenReadParent.edge_backOpen_readParent13`（不重证）。 -/
theorem edge_backOpen_readParent13 (n : ℕ) (c : SG) (L tail : List Alph) :
    realTM13.run (readParentSteps n)
      (⟨sBackOpen c, L, blankA,
        List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩
        : Cfg (Fin 108) Alph)
      = ⟨sReadP c, List.replicate (parentAccOffset n - 1) blankA ++ L,
         symOf SG.md, tail⟩ :=
  SavitchBackOpenReadParent.edge_backOpen_readParent13 n c L tail

/-! ## §11 五条边名单与精确步数表 -/

/-- 五条边的名字（顺序：1 popTst / 2 depthInc / 3 merge* / 4 back / 5 backOpen）。 -/
def edgeNames : List String :=
  ["popTst→base", "depthInc→pushRd", "merge*→depthDec", "back→merge*", "backOpen→readParent"]

theorem edgeNames_length : edgeNames.length = 5 := rfl

/-- 五条边的精确步数（`n` 只进第 5 条）。 -/
def edgeStepCounts (n : ℕ) : List ℕ := [1, 2, 2, 3, readParentSteps n]

theorem edgeStepCounts_eq (n : ℕ) :
    edgeStepCounts n = [1, 2, 2, 3, 2 * W n + 3] := by
  simp [edgeStepCounts, readParentSteps_closed13]

theorem edgeStepCounts_length (n : ℕ) : (edgeStepCounts n).length = 5 := rfl

/-! ## §12 唯一验收：五条边在同一台 `realTM13` 上的 `∧` 总账 -/

/-- **唯一验收 `five_edges_complete`**：五条边全部在 `realTM13` 的 `delta13` 上闭合，
每条带**精确步数**（1 / 2 / 2 / 3 / `readParentSteps n`），一条不少。 -/
theorem five_edges_complete (n : ℕ) :
    -- 边 1：popTst → base，1 步（空栈支）
    (∀ (c : SG) (scr : List SG),
      realTM13.run 1 (⟨sPop c, [], blankA, scr.map symOf⟩ : Cfg (Fin 108) Alph)
        = ⟨sBase c, [], blankA, scr.map symOf⟩) ∧
    -- 边 2：depthInc → pushRd，2 步（经 postInc）
    (∀ (c : SG) (t scr : List SG),
      realTM13.run 2 (⟨sInc c, scr.map symOf, symOf SG.z0, t.map symOf⟩ : Cfg (Fin 108) Alph)
        = ⟨sPushRd SG.z1, scr.map symOf, symOf SG.z1, t.map symOf⟩) ∧
    -- 边 3：mergeAll/mergeAny → depthDec，各 2 步（经 postMerge）
    (∀ (c : SG) (stk : List SG) (b : SG) (t : List SG),
      (realTM13.run 2 (⟨sMergeA c, stk.map symOf, symOf b, t.map symOf⟩ : Cfg (Fin 108) Alph)
         = ⟨sDepthDec (andSG c b), stk.map symOf, symOf (andSG c b), t.map symOf⟩) ∧
      (realTM13.run 2 (⟨sMergeO c, stk.map symOf, symOf b, t.map symOf⟩ : Cfg (Fin 108) Alph)
         = ⟨sDepthDec (orSG c b), stk.map symOf, symOf (orSG c b), t.map symOf⟩)) ∧
    -- 边 4：back → merge*，3 步（∧/∨ 两支逐字）
    ((∀ (stk scr : List SG), realTM13.run 3
        (⟨st13 (.p11 (.p10 .back)) SG.z1, stk.map symOf, symOf SG.z1, scr.map symOf⟩
          : Cfg (Fin 108) Alph)
        = ⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, symOf SG.z1 :: stk.map symOf,
           headSym scr, scr.tail.map symOf⟩) ∧
     (∀ (stk scr : List SG), realTM13.run 3
        (⟨st13 (.p11 (.p10 .back)) SG.z0, stk.map symOf, symOf SG.z0, scr.map symOf⟩
          : Cfg (Fin 108) Alph)
        = ⟨st13 (.p11 (.p10 .mergeAny)) SG.z0, symOf SG.z0 :: stk.map symOf,
           headSym scr, scr.tail.map symOf⟩)) ∧
    -- 边 5：backOpen → readParent，readParentSteps n = 2W+3 步
    (∀ (c : SG) (L tail : List Alph),
      realTM13.run (readParentSteps n)
        (⟨sBackOpen c, L, blankA,
          List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩
          : Cfg (Fin 108) Alph)
        = ⟨sReadP c, List.replicate (parentAccOffset n - 1) blankA ++ L, symOf SG.md, tail⟩) :=
  ⟨fun c scr => edge_popTst_base13 c scr,
   fun c t scr => edge_depthInc_pushRd13 c t scr,
   fun c stk b t => edge_merge_depthDec13 c stk b t,
   edge_back_merge13,
   fun c L tail => edge_backOpen_readParent13 n c L tail⟩

/-- 总账的步数侧写：五条边的 `run` 指数就是这些数，且第 5 条 = `2W+3`。 -/
theorem five_edges_step_counts (n : ℕ) :
    edgeStepCounts n = [1, 2, 2, 3, 2 * W n + 3] ∧ (edgeStepCounts n).length = 5 :=
  ⟨edgeStepCounts_eq n, rfl⟩

/-! ## §13 `≠` 证据（字面数） -/

/-- 步数账：`3 ≠ 1`、两条 `2 ≠ 1`、`2W+3 ≠ 1`——只有边 1 是真 1 步。 -/
theorem steps_not_one (n : ℕ) :
    (3 : ℕ) ≠ 1 ∧ (2 : ℕ) ≠ 1 ∧ (2 : ℕ) ≠ 1 ∧ readParentSteps n ≠ 1 :=
  ⟨by decide, by decide, by decide, readParentSteps_ne_one n⟩

/-- 边 1 是**唯一真 1 步**的边：1 步落 `base`，且入口相 ≠ `base` 相。 -/
theorem popTst_one_step_ne {c c' : SG} : sPop c ≠ sBase c' :=
  state_ne_of_phase_ne (by decide)

/-- 边 2 的 `1 步`（`postInc`）≠ `2 步`（`pushRd`）。 -/
theorem depthInc_one_ne_two (c : SG) (t scr : List SG) :
    (realTM13.run 1 (⟨sInc c, scr.map symOf, symOf SG.z0, t.map symOf⟩
        : Cfg (Fin 108) Alph)).state ≠
    (realTM13.run 2 (⟨sInc c, scr.map symOf, symOf SG.z0, t.map symOf⟩
        : Cfg (Fin 108) Alph)).state := by
  rw [show realTM13.run 1 (⟨sInc c, scr.map symOf, symOf SG.z0, t.map symOf⟩
        : Cfg (Fin 108) Alph)
      = ⟨sPostInc SG.z1, scr.map symOf, symOf SG.z1, t.map symOf⟩
      from step_depthInc_z013 c t scr,
    edge_depthInc_pushRd13]
  exact state_ne_of_phase_ne (c := SG.z1) (c' := SG.z1) (by decide)

/-- 边 3 的 `1 步`（`postMerge`）≠ `2 步`（`depthDec`）。 -/
theorem merge_one_ne_two (c : SG) (stk : List SG) (b : SG) (t : List SG) :
    (realTM13.run 1 (⟨sMergeA c, stk.map symOf, symOf b, t.map symOf⟩
        : Cfg (Fin 108) Alph)).state ≠
    (realTM13.run 2 (⟨sMergeA c, stk.map symOf, symOf b, t.map symOf⟩
        : Cfg (Fin 108) Alph)).state := by
  rw [show realTM13.run 1 (⟨sMergeA c, stk.map symOf, symOf b, t.map symOf⟩
        : Cfg (Fin 108) Alph)
      = ⟨sPostMerge (andSG c b), stk.map symOf, symOf (andSG c b), t.map symOf⟩
      from step_mergeAll13 c stk b t,
    edge_mergeAll_depthDec13]
  exact state_ne_of_phase_ne (c := andSG c b) (c' := andSG c b) (by decide)

/-- 边 4 的 `1 步`（`bkShift`，`100+cid`）≠ `3 步`（`mergeAll`，`48+cid`）。 -/
theorem back_one_ne_three (stk scr : List SG) :
    (realTM13.run 1
        (⟨st13 (.p11 (.p10 .back)) SG.z1, stk.map symOf, symOf SG.z1, scr.map symOf⟩
          : Cfg (Fin 108) Alph)).state ≠
    (realTM13.run 3
        (⟨st13 (.p11 (.p10 .back)) SG.z1, stk.map symOf, symOf SG.z1, scr.map symOf⟩
          : Cfg (Fin 108) Alph)).state := by
  rw [show realTM13.run 1 (⟨st13 (.p11 (.p10 .back)) SG.z1, stk.map symOf, symOf SG.z1,
        scr.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 .bkShift SG.z1, symOf SG.z1 :: stk.map symOf, headSym scr,
         scr.tail.map symOf⟩ from SavitchBackMerge.edge_back_bkShift stk scr SG.z1,
    (SavitchBackMerge.edge_back_merge).1 stk scr]
  intro h
  exact absurd (st13_inj h).1 (by decide)

/-- 边 5 的 `1 步`（`peekGo`，`87`）≠ `readParentSteps n` 步（`readParent`，`43`）。 -/
theorem backOpen_one_ne_final (n : ℕ) (c : SG) (L tail : List Alph) :
    (realTM13.run 1
        (⟨sBackOpen c, L, blankA,
          List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩
          : Cfg (Fin 108) Alph)).state ≠
    (realTM13.run (readParentSteps n)
        (⟨sBackOpen c, L, blankA,
          List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩
          : Cfg (Fin 108) Alph)).state :=
  SavitchBackOpenReadParent.one_step_state_ne_final_state n c L tail

/-- 相 ≠ 步：边上只有 1 个走格相，却要走 `2W+3` 步；状态数 `108` 与 `n` 无关。 -/
theorem steps_more_than_phases (n : ℕ) :
    1 < readParentSteps n ∧ stateCount13 n = 108 ∧ stateCount13 (n + 1) = 108 :=
  ⟨SavitchBackOpenReadParent.more_steps_than_phases n, rfl, rfl⟩

/-! ## §14 数值自检 -/

#eval edgeNames.length
#eval edgeStepCounts 4
#eval readParentSteps 4
#eval readParentSteps 8
#eval (sPop SG.z1).val
#eval (sBase SG.z1).val
#eval (sInc SG.bl).val
#eval (sPostInc SG.bl).val
#eval (sMergeA SG.z1).val
#eval (sPostMerge SG.z1).val
#eval (sDepthDec SG.z1).val

example : edgeNames = ["popTst→base", "depthInc→pushRd", "merge*→depthDec", "back→merge*",
    "backOpen→readParent"] := rfl
example : (5 : ℕ) = 5 := rfl

/-! ## §15 公理自检 -/

#print axioms delta13_p10
#print axioms delta11_p10
#print axioms delta10_popTst_blank
#print axioms delta10_postInc
#print axioms delta10_depthInc_z0
#print axioms delta10_mergeAll
#print axioms delta10_mergeAny
#print axioms delta10_postMerge
#print axioms delta13_popTst_blank
#print axioms delta13_postInc
#print axioms delta13_depthInc_z0
#print axioms delta13_mergeAll
#print axioms delta13_mergeAny
#print axioms delta13_postMerge
#print axioms step_popTst_blank13
#print axioms step_depthInc_z013
#print axioms step_mergeAll13
#print axioms step_postMerge13
#print axioms edge_popTst_base13
#print axioms edge_depthInc_pushRd13
#print axioms edge_merge_depthDec13
#print axioms edge_back_merge13
#print axioms edge_backOpen_readParent13
#print axioms edgeNames_length
#print axioms edgeStepCounts_eq
#print axioms five_edges_complete
#print axioms five_edges_step_counts
#print axioms steps_not_one
#print axioms back_one_ne_three
#print axioms steps_more_than_phases

end SavitchControlEdgesLedger
end PvsNP
