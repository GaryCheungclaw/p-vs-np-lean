/-
# L10b · 补 `back → merge*` 两相（`bkShift` + `bkJoin`）到 `Fin 108`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 承接

`realTM12`（`Fin 100`，25 相位）之上加 **2 相** `bkShift` / `bkJoin` → **27 相**，
`stateCount13 = 108`（字面 `27 * 4 = 108`）。新机器 `realTM13`（`Fin 108`）。

## δ（三条新边，逐字）

| 边 | 动作 | 出口 |
|---|---|---|
| `back`（头在进位格）→ `bkShift` | 写回进位符、`Dir.right` | 头落 `scratch` 头，状态字 `100+cid` |
| `bkShift` → `bkJoin` | 读 `scratch` 头、原地 `stay`（进位原样） | 带面一格不动，状态字 `104+cid` |
| `bkJoin` → `mergeAll` / `mergeAny` | 按进位的 τ 位选门（真分支） | `12*4+cid` / `13*4+cid` |

## 实测结论（诚实边界）

**`back` 到 `merge*` 入口面是 3 步，不是 2 步**：`back→bkShift`（1）、`bkShift→bkJoin`（2）、
`bkJoin→merge*`（3）。第 2 步落在的是 `bkJoin`（状态字 `104+cid`），它与 `merge*`
（`12*4+cid` / `13*4+cid`）是**不同状态**（`two_steps_lands_bkJoin` / `bkJoin_ne_mergeAll`）。
卡上「2 步」不成立——要让 2 步到 `merge*` 必须把 join 与选门并进 `bkShift` 一步
（那样 `bkJoin` 就不在路径上，与卡的三条边规格矛盾）。本文件把三边逐条证清、
把 `run 2` 的落点钉死，并按卡要求交付已证半边（`back → bkShift`，`run 1`）。
-/

import PvsNP.SavitchDepth2

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchBackMerge

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2

/-! ## §1 27 相位 / 108 状态（字面） -/

/-- 相位：`Ph11` 的 25 个 + `bkShift` + `bkJoin` = **27**。 -/
inductive Ph13
  | p11 (p : Ph11)
  | bkShift
  | bkJoin
  deriving DecidableEq, Repr

/-- 相位表（27 项，两个新相在末尾）。 -/
def phaseList13 : List Ph13 :=
  phaseList11.map Ph13.p11 ++ [Ph13.bkShift, Ph13.bkJoin]

theorem phaseList13_length : phaseList13.length = 27 := by
  simp [phaseList13, phaseList11_length]

def phIdx13 : Ph13 → ℕ
  | .p11 p => phIdx11 p
  | .bkShift => 25
  | .bkJoin => 26

theorem phIdx13_lt (p : Ph13) : phIdx13 p < 27 := by
  cases p with
  | bkShift => decide
  | bkJoin => decide
  | p11 p =>
      have h := phIdx11_lt p
      have hh : phIdx13 (.p11 p) = phIdx11 p := rfl
      omega

/-- 状态字面 `Fin 108` = 相位 × 4 + 进位符（新相 `100..103` / `104..107`）。 -/
def st13 (p : Ph13) (c : SG) : Fin 108 :=
  ⟨phIdx13 p * 4 + carryIdx c, by
    have h1 := phIdx13_lt p; have h2 := carryIdx_lt c; omega⟩

theorem st13_val (p : Ph13) (c : SG) :
    (st13 p c).val = phIdx13 p * 4 + carryIdx c := rfl

/-- `Ph11` 状态在 `Fin 108` 里的字面值与 `Fin 100` 完全一致。 -/
def liftQ13 (q : Fin 100) : Fin 108 := ⟨q.val, by have := q.isLt; omega⟩

def lift3_13 (t : Fin 100 × Alph × Dir) : Fin 108 × Alph × Dir :=
  (liftQ13 t.1, t.2.1, t.2.2)

theorem st13_lift (p : Ph11) (c : SG) : st13 (.p11 p) c = liftQ13 (st11 p c) :=
  Fin.ext rfl

/-- `bkShift` 状态字：`100 + 进位符`。 -/
theorem st13_bkShift (c : SG) : (st13 .bkShift c).val = 100 + carryIdx c := rfl

/-- `bkJoin` 状态字：`104 + 进位符`。 -/
theorem st13_bkJoin (c : SG) : (st13 .bkJoin c).val = 104 + carryIdx c := rfl

/-- 相位编号 `k` 的相位码：`phIdx11 p * 4` 是 `st11 p c` 的相位部分，`phOf11` 解得回 `p`。 -/
theorem phOf11_scale (p : Ph11) :
    phOf11 (⟨phIdx11 p * 4, by have := phIdx11_lt p; omega⟩ : Fin 100) = p := by
  cases p with
  | postPush =>
      have hd : (phIdx11 Ph11.postPush * 4) / 4 = 24 := rfl
      simp [phOf11, hd]
  | p10 p =>
      have hlt := phIdx10_lt p
      have hd : phIdx11 (Ph11.p10 p) * 4 / 4 = phIdx10 p := by
        have hh : phIdx11 (Ph11.p10 p) = phIdx10 p := rfl
        omega
      have hne : phIdx10 p ≠ 24 := by omega
      simp [phOf11, hd, hne, phOfNat10_phIdx10]

/-- 状态 → 相位。前两个分支是新增相；其余折回 `Ph11` 的编号（`min 24` 只是总化，
`q.val/4 ≤ 26` 时分支已排除 25/26）。 -/
def phOf13 (q : Fin 108) : Ph13 :=
  if q.val / 4 = 25 then .bkShift
  else if q.val / 4 = 26 then .bkJoin
  else .p11 (phOf11 ⟨min (q.val / 4) 24 * 4, by
    have := Nat.min_le_left (q.val / 4) 24; omega⟩)

def carryOf13 (q : Fin 108) : SG := carryOfNat (q.val % 4)

theorem phOf13_st (p : Ph13) (c : SG) : phOf13 (st13 p c) = p := by
  cases p with
  | bkShift =>
      have hv : (st13 .bkShift c).val = 25 * 4 + carryIdx c := rfl
      have hd : (st13 .bkShift c).val / 4 = 25 := by
        rw [hv]; have := carryIdx_lt c; omega
      simp [phOf13, hd]
  | bkJoin =>
      have hv : (st13 .bkJoin c).val = 26 * 4 + carryIdx c := rfl
      have hd1 : ¬ ((st13 .bkJoin c).val / 4 = 25) := by
        rw [hv]; have := carryIdx_lt c; omega
      have hd2 : (st13 .bkJoin c).val / 4 = 26 := by
        rw [hv]; have := carryIdx_lt c; omega
      simp [phOf13, hd1, hd2]
  | p11 p =>
      have hv : (st13 (.p11 p) c).val = phIdx11 p * 4 + carryIdx c := rfl
      have hq : (st13 (.p11 p) c).val / 4 = phIdx11 p := by
        rw [hv]; have := phIdx11_lt p; have := carryIdx_lt c; omega
      have hq1 : ¬ ((st13 (.p11 p) c).val / 4 = 25) := by
        rw [hq]; have := phIdx11_lt p; omega
      have hq2 : ¬ ((st13 (.p11 p) c).val / 4 = 26) := by
        rw [hq]; have := phIdx11_lt p; omega
      have hq' : (⟨min ((st13 (.p11 p) c).val / 4) 24 * 4, by
          have := Nat.min_le_left ((st13 (.p11 p) c).val / 4) 24; omega⟩ : Fin 100) =
          ⟨phIdx11 p * 4, by have := phIdx11_lt p; omega⟩ := by
        apply Fin.ext
        show min ((st13 (.p11 p) c).val / 4) 24 * 4 = phIdx11 p * 4
        rw [hq, Nat.min_eq_left (by have := phIdx11_lt p; omega)]
      simp only [phOf13, hq1, hq2, hq']
      exact congrArg Ph13.p11 (phOf11_scale p)

theorem carryOf13_st (p : Ph13) (c : SG) : carryOf13 (st13 p c) = c := by
  unfold carryOf13
  rw [st13_val]
  have hc := carryIdx_lt c
  have hm : (phIdx13 p * 4 + carryIdx c) % 4 = carryIdx c := by omega
  rw [hm, carryOfNat_carryIdx]

theorem st13_inj {p p' : Ph13} {c c' : SG} (h : st13 p c = st13 p' c') : p = p' ∧ c = c' := by
  have hp := congrArg phOf13 h
  have hc := congrArg carryOf13 h
  rw [phOf13_st, phOf13_st] at hp
  rw [carryOf13_st, carryOf13_st] at hc
  exact ⟨hp, hc⟩

/-! ## §2 δ 表 + 真机器 `realTM13` -/

/-- 选门：τ=`z1` 走 ∧（`mergeAll`），否则走 ∨（`mergeAny`）——真分支，不是常数。 -/
def mergeSel13 (c : SG) : Ph11 := if c = SG.z1 then .p10 .mergeAll else .p10 .mergeAny

/-- δ：`delta11` 逐字（经 `lift3_13` 抬到 `Fin 108`），另加三处：
`back` 写回+右移进 `bkShift`；`bkShift` 原地进 `bkJoin`；`bkJoin` 按 τ 选门。 -/
def delta13 (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  match phOf13 q with
  | .bkShift => (st13 .bkJoin (carryOf13 q), g, Dir.stay)
  | .bkJoin => (st13 (.p11 (mergeSel13 (carryOf13 q))) (carryOf13 q), g, Dir.stay)
  | .p11 (.p10 .back) => (st13 .bkShift (carryOf13 q), g, Dir.right)
  | .p11 p => lift3_13 (delta11 (st11 p (carryOf13 q)) g)

/-- **真机器 `realTM13`**：`Fin 108` 状态（27 相 × 4 进位）。 -/
def realTM13 : TM (Fin 108) Alph where
  start := st13 (.p11 (.p10 .init)) .bl
  accept := st13 (.p11 (.p10 .halt)) .z1
  reject := st13 (.p11 (.p10 .halt)) .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta13

theorem not_halted13 {p : Ph13} (hp : p ≠ .p11 (.p10 .halt)) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM13.halted (⟨st13 p c, l, a, r⟩ : Cfg (Fin 108) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st13_inj (show st13 p c = st13 (.p11 (.p10 .halt)) .z1 from hh)).1
  · exact hp (st13_inj (show st13 p c = st13 (.p11 (.p10 .halt)) .z0 from hh)).1

/-! ## §3 δ 的单支（逐字） -/

/-- `back` 写回进位符、`right`，转 `bkShift`（头落 `scratch` 头）。 -/
theorem delta13_back (c : SG) (g : Alph) :
    delta13 (st13 (.p11 (.p10 .back)) c) g = (st13 .bkShift c, g, Dir.right) := by
  simp [delta13, phOf13_st, carryOf13_st]

/-- `bkShift` 原地转 `bkJoin`（带面一格不动）。 -/
theorem delta13_bkShift (c : SG) (g : Alph) :
    delta13 (st13 .bkShift c) g = (st13 .bkJoin c, g, Dir.stay) := by
  simp [delta13, phOf13_st, carryOf13_st]

/-- `bkJoin`（τ=`z1`，∧ 支）转 `mergeAll`。 -/
theorem delta13_bkJoin_z1 (g : Alph) :
    delta13 (st13 .bkJoin SG.z1) g = (st13 (.p11 (.p10 .mergeAll)) SG.z1, g, Dir.stay) := by
  simp [delta13, phOf13_st, carryOf13_st, mergeSel13]

/-- `bkJoin`（τ=`z0`，∨ 支）转 `mergeAny`。 -/
theorem delta13_bkJoin_z0 (g : Alph) :
    delta13 (st13 .bkJoin SG.z0) g = (st13 (.p11 (.p10 .mergeAny)) SG.z0, g, Dir.stay) := by
  simp [delta13, phOf13_st, carryOf13_st, mergeSel13]

/-- 其余相位（除 `back`）逐字照抄 `delta11`。 -/
theorem delta13_p11 (p : Ph11) (hp : p ≠ .p10 .back) (c : SG) (g : Alph) :
    delta13 (st13 (.p11 p) c) g = lift3_13 (delta11 (st11 p c) g) := by
  cases p with
  | p10 p =>
      cases p <;> simp_all [delta13, phOf13_st, carryOf13_st]
  | postPush => simp [delta13, phOf13_st, carryOf13_st]

/-! ## §4 三边的单步（逐字带面） -/

/-- `back` 一步：写回进位格、`right`，头落 `scratch` 头，转 `bkShift`。 -/
theorem step_back_bk13 (c : SG) (stk scr : List SG) :
    realTM13.step (⟨st13 (.p11 (.p10 .back)) c, stk.map symOf, symOf c, scr.map symOf⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 .bkShift c, symOf c :: stk.map symOf, headSym scr, scr.tail.map symOf⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .back)) (by decide) c (stk.map symOf) (symOf c)
    (scr.map symOf)
  have hδ : delta13 (st13 (.p11 (.p10 .back)) c) (symOf c)
      = (st13 .bkShift c, symOf c, Dir.right) := delta13_back c (symOf c)
  simp only [TM.step, hlt, ite_false]
  cases scr with
  | nil => simp [TM.move, hδ, realTM13]
  | cons b t => simp [TM.move, hδ, realTM13, List.map_cons]

/-- `bkShift` 一步：带面一格不动，只换状态字（`100+cid → 104+cid`）。 -/
theorem step_bkShift_bkJoin13 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM13.step (⟨st13 .bkShift c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 .bkJoin c, l, g, r⟩ := by
  have hlt := not_halted13 (p := .bkShift) (by decide) c l g r
  have hδ : delta13 (st13 .bkShift c) g = (st13 .bkJoin c, g, Dir.stay) := delta13_bkShift c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-- `bkJoin`（τ=`z1`）一步：带面一格不动，转 `mergeAll`。 -/
theorem step_bkJoin_mergeAll13 (l : List Alph) (g : Alph) (r : List Alph) :
    realTM13.step (⟨st13 .bkJoin SG.z1, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, l, g, r⟩ := by
  have hlt := not_halted13 (p := .bkJoin) (by decide) SG.z1 l g r
  have hδ : delta13 (st13 .bkJoin SG.z1) g
      = (st13 (.p11 (.p10 .mergeAll)) SG.z1, g, Dir.stay) := delta13_bkJoin_z1 g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-- `bkJoin`（τ=`z0`）一步：带面一格不动，转 `mergeAny`。 -/
theorem step_bkJoin_mergeAny13 (l : List Alph) (g : Alph) (r : List Alph) :
    realTM13.step (⟨st13 .bkJoin SG.z0, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAny)) SG.z0, l, g, r⟩ := by
  have hlt := not_halted13 (p := .bkJoin) (by decide) SG.z0 l g r
  have hδ : delta13 (st13 .bkJoin SG.z0) g
      = (st13 (.p11 (.p10 .mergeAny)) SG.z0, g, Dir.stay) := delta13_bkJoin_z0 g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-! ## §5 边的合成（`run 1 / 2 / 3`） -/

/-- **边 `back → bkShift`**：1 步，带面逐字（左带多回写格、头落 `scratch` 头）。 -/
theorem edge_back_bkShift (stk scr : List SG) (c : SG) :
    realTM13.run 1
      (⟨st13 (.p11 (.p10 .back)) c, stk.map symOf, symOf c, scr.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 .bkShift c, symOf c :: stk.map symOf, headSym scr, scr.tail.map symOf⟩ :=
  step_back_bk13 c stk scr

/-- **边 `back → bkJoin`**：2 步，带面逐字。**第 2 步落的是 `bkJoin`，不是 `merge*`**。 -/
theorem edge_back_bkJoin (stk scr : List SG) (c : SG) :
    realTM13.run 2
      (⟨st13 (.p11 (.p10 .back)) c, stk.map symOf, symOf c, scr.map symOf⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 .bkJoin c, symOf c :: stk.map symOf, headSym scr, scr.tail.map symOf⟩ := by
  rw [show 2 = 1 + 1 from rfl, TM.run_add realTM13 1 1, edge_back_bkShift]
  exact step_bkShift_bkJoin13 c _ (headSym scr) _

/-- **边 `back → mergeAll`**：3 步（`back→bkShift→bkJoin→mergeAll`），带面逐字。 -/
theorem edge_back_mergeAll (stk scr : List SG) :
    realTM13.run 3
      (⟨st13 (.p11 (.p10 .back)) SG.z1, stk.map symOf, symOf SG.z1, scr.map symOf⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAll)) SG.z1, symOf SG.z1 :: stk.map symOf,
         headSym scr, scr.tail.map symOf⟩ := by
  rw [show 3 = 2 + 1 from rfl, TM.run_add realTM13 2 1, edge_back_bkJoin]
  exact step_bkJoin_mergeAll13 _ (headSym scr) _

/-- **边 `back → mergeAny`**：3 步（`back→bkShift→bkJoin→mergeAny`），带面逐字。 -/
theorem edge_back_mergeAny (stk scr : List SG) :
    realTM13.run 3
      (⟨st13 (.p11 (.p10 .back)) SG.z0, stk.map symOf, symOf SG.z0, scr.map symOf⟩
        : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAny)) SG.z0, symOf SG.z0 :: stk.map symOf,
         headSym scr, scr.tail.map symOf⟩ := by
  rw [show 3 = 2 + 1 from rfl, TM.run_add realTM13 2 1, edge_back_bkJoin]
  exact step_bkJoin_mergeAny13 _ (headSym scr) _

/-- **`edge_back_merge`（落地面，两支合装）**：3 真步到 `mergeAll` / `mergeAny` 入口面。 -/
theorem edge_back_merge :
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
  ⟨edge_back_mergeAll, edge_back_mergeAny⟩

/-- **不是停机**：落到 `merge*` 时不在 `halt`，真能继续（不是死点）。 -/
theorem edge_back_merge_not_halted (stk scr : List SG) :
    ¬ realTM13.halted (realTM13.run 3
      (⟨st13 (.p11 (.p10 .back)) SG.z1, stk.map symOf, symOf SG.z1, scr.map symOf⟩
        : Cfg (Fin 108) Alph)) := by
  rw [edge_back_mergeAll]
  exact not_halted13 (p := .p11 (.p10 .mergeAll)) (by decide) _ _ _ _

/-! ## §6 `≠` 证据（字面数） -/

/-- **2 步 vs 1 步**：一步后是 `bkShift`，两步后是 `bkJoin`，状态字 `100+cid ≠ 104+cid`。 -/
theorem one_step_state_ne_two_step_state (stk scr : List SG) (c : SG) :
    (realTM13.run 1
      (⟨st13 (.p11 (.p10 .back)) c, stk.map symOf, symOf c, scr.map symOf⟩
        : Cfg (Fin 108) Alph)).state ≠
    (realTM13.run 2
      (⟨st13 (.p11 (.p10 .back)) c, stk.map symOf, symOf c, scr.map symOf⟩
        : Cfg (Fin 108) Alph)).state := by
  rw [edge_back_bkShift, edge_back_bkJoin]
  intro h
  exact absurd (st13_inj h).1 (by decide)

/-- **3 步 vs 2 步**：两步是 `bkJoin`（`107`），三步才是 `mergeAll`（`51`）——2 步不够。 -/
theorem two_step_state_ne_three_step_state (stk scr : List SG) :
    (realTM13.run 2
      (⟨st13 (.p11 (.p10 .back)) SG.z1, stk.map symOf, symOf SG.z1, scr.map symOf⟩
        : Cfg (Fin 108) Alph)).state ≠
    (realTM13.run 3
      (⟨st13 (.p11 (.p10 .back)) SG.z1, stk.map symOf, symOf SG.z1, scr.map symOf⟩
        : Cfg (Fin 108) Alph)).state := by
  rw [edge_back_bkJoin, edge_back_mergeAll]
  intro h
  exact absurd (st13_inj h).1 (by decide)

/-- **2 步落在 `bkJoin`，不是 `mergeAll`**：`104+cid ≠ 12*4+cid'`。 -/
theorem two_steps_lands_bkJoin {c c' : SG} : st13 .bkJoin c ≠ st13 (.p11 (.p10 .mergeAll)) c' := by
  intro h
  exact absurd (st13_inj h).1 (by decide)

/-- **2 步落在 `bkJoin`，不是 `mergeAny`**：`104+cid ≠ 13*4+cid'`。 -/
theorem two_steps_not_mergeAny {c c' : SG} : st13 .bkJoin c ≠ st13 (.p11 (.p10 .mergeAny)) c' := by
  intro h
  exact absurd (st13_inj h).1 (by decide)

/-- **具体数值（字面）**：`mergeAll z1 = 51`、`mergeAny z0 = 54`、`bkJoin z1 = 107`。 -/
theorem merge_state_vals :
    (st13 (.p11 (.p10 .mergeAll)) SG.z1).val = 51 ∧
    (st13 (.p11 (.p10 .mergeAny)) SG.z0).val = 54 ∧
    (st13 .bkJoin SG.z1).val = 107 := by
  decide

/-- **两支状态字差 4**（`12*4+cid` vs `13*4+cid`），不是同一个合并相。 -/
theorem mergeAll_ne_mergeAny {c c' : SG} :
    st13 (.p11 (.p10 .mergeAll)) c ≠ st13 (.p11 (.p10 .mergeAny)) c' := by
  intro h
  exact absurd (st13_inj h).1 (by decide)

/-! ## §7 状态数（`27 * 4 = 108`，字面） -/

def stateCount13 (_n : ℕ) : ℕ := 27 * 4

theorem stateCount13_eq (n : ℕ) : stateCount13 n = 108 := rfl

theorem stateCount13_decomp : 100 + 2 * 4 = 108 := rfl

theorem machineStates13 : Fintype.card (Fin 108) = 108 := Fintype.card_fin 108

/-! ## §8 数值自检 -/

#eval phaseList13.length
#eval (st13 (.p11 (.p10 .back)) SG.z1).val
#eval (st13 .bkShift SG.z1).val
#eval (st13 .bkJoin SG.z1).val
#eval (st13 (.p11 (.p10 .mergeAll)) SG.z1).val
#eval (st13 (.p11 (.p10 .mergeAny)) SG.z0).val
#eval (realTM13.run 1 (⟨st13 (.p11 (.p10 .back)) SG.z1, [], symOf SG.z1, [symOf SG.z1]⟩
        : Cfg (Fin 108) Alph)).state.val
#eval (realTM13.run 2 (⟨st13 (.p11 (.p10 .back)) SG.z1, [], symOf SG.z1, [symOf SG.z1]⟩
        : Cfg (Fin 108) Alph)).state.val
#eval (realTM13.run 3 (⟨st13 (.p11 (.p10 .back)) SG.z1, [], symOf SG.z1, [symOf SG.z1]⟩
        : Cfg (Fin 108) Alph)).state.val

example : stateCount13 5 = 108 := rfl
example : (realTM13.run 1 (⟨st13 (.p11 (.p10 .back)) SG.z1, [], symOf SG.z1, [symOf SG.z1]⟩
    : Cfg (Fin 108) Alph)).head = symOf SG.z1 := rfl

/-! ## §9 公理自检 -/

#print axioms phOf13_st
#print axioms carryOf13_st
#print axioms st13_inj
#print axioms delta13_back
#print axioms delta13_bkShift
#print axioms delta13_bkJoin_z1
#print axioms delta13_bkJoin_z0
#print axioms step_back_bk13
#print axioms step_bkShift_bkJoin13
#print axioms step_bkJoin_mergeAll13
#print axioms step_bkJoin_mergeAny13
#print axioms edge_back_bkShift
#print axioms edge_back_bkJoin
#print axioms edge_back_mergeAll
#print axioms edge_back_mergeAny
#print axioms edge_back_merge
#print axioms edge_back_merge_not_halted
#print axioms one_step_state_ne_two_step_state
#print axioms two_step_state_ne_three_step_state
#print axioms two_steps_lands_bkJoin
#print axioms two_steps_not_mergeAny
#print axioms merge_state_vals
#print axioms mergeAll_ne_mergeAny
#print axioms stateCount13_eq

end SavitchBackMerge
end PvsNP
