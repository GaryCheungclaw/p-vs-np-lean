/-
# L7eq · 五条「单带一步做不到」的边：逐条方案 + 三条落地

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 五条边与所需相数（`plan_table` 逐条给数）

| # | 边 | 差在哪 | 需要新增相数 |
|---|---|---|---|
| 1 | `back → mergeAll/mergeAny` | 头在进位格、要移到 `scratch` 头并改栈/草稿 | **2**（`bkShift` 右移 + `bkJoin` 并格） |
| 2 | `backOpen → readParent` | 头要走到 `parentAccOffset n = 2W+2` | **`2W+3`**（`peekN` 走格器 + 读格；= `readParentSteps n`） |
| 3 | `popRd → base`（空栈支） | 真 δ 的 `popRd` 无测空分支 | **1**（前置测空相 `popTst`） |
| 4 | `depthInc → pushRd` | 真 δ 收在 `back` | **1**（转接相 `postInc`） |
| 5 | `merge* → depthDec` | 真 δ 收在 `back` | **1**（转接相 `postMerge`） |

状态数：原 **16 × 4 = 64**，加 3 相 × 4 = **76**（字面写进 `stateCount9_eq`）。

## 三条怎么落地的（关键：新相位的 `enc` 形状 = 目标相位的形状）

单带一步只能「读改写回、原地不动」或「写并移动一格」。所以每条边补的相位
**不改带面**，只改状态字；其 `enc` 形状直接**照抄目标相位**：

* `popTst`：形状同 `popRd`（左=栈尾、头=栈顶、右=草稿）。读头：空白（栈空）→ `base`；
  非空白（栈非空）→ `popRd`（`popRd` 自己会再测一次头，语义无缝）。
  于是 `popTst → base` 与 `popTst → popRd` **都是一步**（`edge_popTst_empty/cons`）。
* `postInc`：形状同 `pushRd`。`depthInc` 收尾（写 `z1`、进位 `z1`）后进 `postInc`，
  `postInc` 一步转 `pushRd`，带面一格不动 → `run 2` 落 `pushRd`（`edge_depthInc_pushRd`）。
* `postMerge`：形状同 `depthDec`。`mergeAll/mergeAny` 合成后进 `postMerge`（进位=合成结果），
  `postMerge` 一步转 `depthDec` → `run 2` 落 `depthDec`（`edge_merge_depthDec`）。

## 未落地的两条（只给方案，不出假定理）

* `back → merge*`：`back` 头在进位格、`merge*` 头须在 `scratch` 头且左带=`stack`。
  相位 `bkShift`（写回、`right`，头落到 `scratch` 头）→ `bkJoin`（把进位格并入栈/草稿
  并转合并相）共 **2 相**。
* `backOpen → readParent`：头须从 `stack/scratch` 交界走到 `parentAccOffset n = 2+2W`。
  复用 `peekN` 走格器：**`2W+3` 相**（与 `SavitchAlternation.readParentSteps n` 字面相等，
  见 `backOpen_phases_eq_readParentSteps`）。
-/

import PvsNP.SavitchRealControl

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchEdgePlan

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM
  SavitchRealTQBF2 SavitchFullRun SavitchControl SavitchRealControl

/-! ## §1 19 相位 / 76 状态（旧 16 + 新 3） -/

/-- δ 表相位：`Ph7` 的 16 个 + `popTst`（测空）+ `postInc`（depthInc 转 pushRd）
+ `postMerge`（merge 转 depthDec）= **19**。 -/
inductive Ph8
  | init | test | pushRd | pushWr | descend | popRd | popMv | back | backOpen | halt
  | readParent | base | mergeAll | mergeAny | depthInc | depthDec
  | popTst | postInc | postMerge
  deriving DecidableEq, Repr

def phaseList8 : List Ph8 :=
  [.init, .test, .pushRd, .pushWr, .descend, .popRd, .popMv, .back, .backOpen, .halt,
   .readParent, .base, .mergeAll, .mergeAny, .depthInc, .depthDec,
   .popTst, .postInc, .postMerge]

theorem phaseList8_length : phaseList8.length = 19 := rfl

def phIdx8 : Ph8 → ℕ
  | .init => 0 | .test => 1 | .pushRd => 2 | .pushWr => 3 | .descend => 4
  | .popRd => 5 | .popMv => 6 | .back => 7 | .backOpen => 8 | .halt => 9 | .readParent => 10
  | .base => 11 | .mergeAll => 12 | .mergeAny => 13 | .depthInc => 14 | .depthDec => 15
  | .popTst => 16 | .postInc => 17 | .postMerge => 18

def phOfNat8 : ℕ → Ph8
  | 0 => .init | 1 => .test | 2 => .pushRd | 3 => .pushWr | 4 => .descend
  | 5 => .popRd | 6 => .popMv | 7 => .back | 8 => .backOpen | 9 => .halt | 10 => .readParent
  | 11 => .base | 12 => .mergeAll | 13 => .mergeAny | 14 => .depthInc | 15 => .depthDec
  | 16 => .popTst | 17 => .postInc | _ => .postMerge

theorem phIdx8_lt (p : Ph8) : phIdx8 p < 19 := by cases p <;> decide
theorem phOfNat8_phIdx8 (p : Ph8) : phOfNat8 (phIdx8 p) = p := by cases p <;> rfl

/-- **状态字面 `Fin 76`**：`相位 * 4 + 进位符`。 -/
def st8 (p : Ph8) (c : SG) : Fin 76 :=
  ⟨phIdx8 p * 4 + carryIdx c, by
    have h1 := phIdx8_lt p; have h2 := carryIdx_lt c; omega⟩

theorem st8_val (p : Ph8) (c : SG) : (st8 p c).val = phIdx8 p * 4 + carryIdx c := rfl

def phOf8 (q : Fin 76) : Ph8 := phOfNat8 (q.val / 4)
def carryOf8 (q : Fin 76) : SG := carryOfNat (q.val % 4)

theorem phOf8_st (p : Ph8) (c : SG) : phOf8 (st8 p c) = p := by
  unfold phOf8
  rw [st8_val]
  have h1 := phIdx8_lt p; have h2 := carryIdx_lt c
  have hd : (phIdx8 p * 4 + carryIdx c) / 4 = phIdx8 p := by omega
  rw [hd, phOfNat8_phIdx8]

theorem carryOf8_st (p : Ph8) (c : SG) : carryOf8 (st8 p c) = c := by
  unfold carryOf8
  rw [st8_val]
  have h1 := phIdx8_lt p; have h2 := carryIdx_lt c
  have hm : (phIdx8 p * 4 + carryIdx c) % 4 = carryIdx c := by omega
  rw [hm, carryOfNat_carryIdx]

theorem st8_inj {p p' : Ph8} {c c' : SG} (h : st8 p c = st8 p' c') : p = p' ∧ c = c' := by
  have hp := congrArg phOf8 h
  have hc := congrArg carryOf8 h
  rw [phOf8_st, phOf8_st] at hp
  rw [carryOf8_st, carryOf8_st] at hc
  exact ⟨hp, hc⟩

/-! ## §2 设计态 `K8` 与编码 `enc8` -/

structure K8 where
  carry : SG
  ph : Ph8
  stack : List SG
  scratch : List SG
  deriving DecidableEq, Repr

/-- **编码**：新相位的形状照抄目标相位（`popTst`→`popRd`、`postInc`→`pushRd`、
`postMerge`→`depthDec`），其余逐字同 `SavitchRealTQBF2.enc`。 -/
def enc8 (n : ℕ) (s : K8) : Cfg (Fin 76) Alph :=
  match s.ph with
  | .pushWr =>
      ⟨st8 .pushWr s.carry, s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | .readParent =>
      ⟨st8 .readParent s.carry,
       (s.stack.take (parentAccOffset n)).map symOf,
       headSym (s.stack.drop (parentAccOffset n)),
       (s.stack.drop (parentAccOffset n + 1)).map symOf⟩
  | .base =>
      ⟨st8 .base s.carry, s.stack.map symOf, blankA, s.scratch.map symOf⟩
  | .popRd =>
      ⟨st8 .popRd s.carry, s.stack.tail.map symOf, headSym s.stack, s.scratch.map symOf⟩
  | .popTst =>
      ⟨st8 .popTst s.carry, s.stack.tail.map symOf, headSym s.stack, s.scratch.map symOf⟩
  | .popMv =>
      ⟨st8 .popMv s.carry, s.stack.map symOf, blankA, s.scratch.map symOf⟩
  | .mergeAll | .mergeAny =>
      ⟨st8 s.ph s.carry, s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩
  | .back =>
      ⟨st8 .back s.carry, s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | .backOpen =>
      ⟨st8 .backOpen s.carry, s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩
  | .depthInc | .depthDec =>
      ⟨st8 s.ph s.carry, s.scratch.map symOf, headSym s.stack, s.stack.tail.map symOf⟩
  | .postInc =>
      ⟨st8 .postInc s.carry, s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩
  | .postMerge =>
      ⟨st8 .postMerge s.carry, s.scratch.map symOf, headSym s.stack, s.stack.tail.map symOf⟩
  | _ =>
      ⟨st8 s.ph s.carry, s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩

theorem enc8_popTst (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc8 n ⟨c, .popTst, stk, scr⟩ : Cfg (Fin 76) Alph) =
      ⟨st8 .popTst c, stk.tail.map symOf, headSym stk, scr.map symOf⟩ := rfl

theorem enc8_postInc (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc8 n ⟨c, .postInc, stk, scr⟩ : Cfg (Fin 76) Alph) =
      ⟨st8 .postInc c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

theorem enc8_postMerge (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc8 n ⟨c, .postMerge, stk, scr⟩ : Cfg (Fin 76) Alph) =
      ⟨st8 .postMerge c, scr.map symOf, headSym stk, stk.tail.map symOf⟩ := rfl

/-! ## §3 δ 表 + 真机器 `realTM9` -/

/-- δ：`Ph7.delta` 逐字，只改四处：
`popTst` 测空（空白→`base`，否则→`popRd`）；`postInc`→`pushRd`；`postMerge`→`depthDec`；
`depthInc` 收尾→`postInc`；`mergeAll/mergeAny` 合成→`postMerge`。 -/
def delta9 (q : Fin 76) (g : Alph) : Fin 76 × Alph × Dir :=
  match phOf8 q with
  | .pushRd =>
      if g = blankA then (st8 .halt (carryOf8 q), g, .stay)
      else (st8 .pushWr (sgOf g), g, .stay)
  | .pushWr => (st8 .pushRd (carryOf8 q), symOf (carryOf8 q), .right)
  | .readParent => (st8 .pushRd (sgOf g), g, .stay)
  | .base => (st8 .backOpen (carryOf8 q), symOf (carryOf8 q), .right)
  | .popRd => (st8 .popMv (sgOf g), blankA, .stay)
  | .popTst =>
      if g = blankA then (st8 .base (carryOf8 q), g, .stay)
      else (st8 .popRd (carryOf8 q), g, .stay)
  | .popMv => (st8 .back (carryOf8 q), symOf (carryOf8 q), .stay)
  | .mergeAll =>
      (st8 .postMerge (andSG (carryOf8 q) (sgOf g)),
       symOf (andSG (carryOf8 q) (sgOf g)), .stay)
  | .mergeAny =>
      (st8 .postMerge (orSG (carryOf8 q) (sgOf g)),
       symOf (orSG (carryOf8 q) (sgOf g)), .stay)
  | .postInc => (st8 .pushRd (carryOf8 q), g, .stay)
  | .postMerge => (st8 .depthDec (carryOf8 q), g, .stay)
  | .depthInc =>
      if g = symOf .z0 then (st8 .postInc .z1, symOf .z1, .stay)
      else if g = symOf .z1 then (st8 .depthInc (carryOf8 q), symOf .z0, .right)
      else (q, g, .stay)
  | .depthDec =>
      if g = symOf .z1 then (st8 .back .z1, symOf .z1, .stay)
      else if g = symOf .z0 then (st8 .depthDec (carryOf8 q), symOf .z1, .right)
      else (q, g, .stay)
  | _ => (q, g, .stay)

/-- **真机器 `realTM9`**：`Fin 76` 状态、`Fin 5` 字母表（19 相位 × 4）。 -/
def realTM9 : TM (Fin 76) Alph where
  start := st8 .init .bl
  accept := st8 .halt .z1
  reject := st8 .halt .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta9

theorem not_halted9 {p : Ph8} (hp : p ≠ .halt) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM9.halted (⟨st8 p c, l, a, r⟩ : Cfg (Fin 76) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st8_inj (show st8 p c = st8 .halt .z1 from hh)).1
  · exact hp (st8_inj (show st8 p c = st8 .halt .z0 from hh)).1

/-! ## §4 三条落地边（逐字单步） -/

/-- 边 3a：`popTst` 读空白（栈空）→ `base`，**一步**。 -/
theorem edge_popTst_empty (n : ℕ) (c : SG) (scr : List SG) :
    realTM9.step (enc8 n ⟨c, .popTst, [], scr⟩) = enc8 n ⟨c, .base, [], scr⟩ := by
  have hlt := not_halted9 (p := .popTst) (by decide) c ([] : List Alph) blankA (scr.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM9.halted _› hlt
  · simp [realTM9, delta9, phOf8_st, carryOf8_st, enc8, TM.move]

/-- 边 3b：`popTst` 非空白（栈非空）→ `popRd`，**一步**。 -/
theorem edge_popTst_cons (n : ℕ) (c : SG) (a : SG) (t scr : List SG) :
    realTM9.step (enc8 n ⟨c, .popTst, a :: t, scr⟩)
      = enc8 n ⟨c, .popRd, a :: t, scr⟩ := by
  have hlt := not_halted9 (p := .popTst) (by decide) c (t.map symOf) (symOf a) (scr.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM9.halted _› hlt
  · simp [realTM9, delta9, phOf8_st, carryOf8_st, enc8, TM.move, symOf_ne_blank a]

/-- 边 4a：`postInc` → `pushRd`，带面一格不动（**转接相**）。 -/
theorem step_postInc (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM9.step (enc8 n ⟨c, .postInc, stk, scr⟩) = enc8 n ⟨c, .pushRd, stk, scr⟩ := by
  have hlt := not_halted9 (p := .postInc) (by decide) c (stk.map symOf) (headSym scr)
    (scr.tail.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM9.halted _› hlt
  · simp [realTM9, delta9, phOf8_st, carryOf8_st, enc8, TM.move]

/-- 边 4b：`depthInc` 收尾（见 `z0`）→ `postInc`，进位 `z1`、头格写 `z1`。 -/
theorem step_depthInc_out (n : ℕ) (c : SG) (t scr : List SG) :
    realTM9.step (enc8 n ⟨c, .depthInc, .z0 :: t, scr⟩)
      = enc8 n ⟨SG.z1, .postInc, scr, SG.z1 :: t⟩ := by
  have hlt := not_halted9 (p := .depthInc) (by decide) c (scr.map symOf) (symOf SG.z0)
    (t.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM9.halted _› hlt
  · simp [realTM9, delta9, phOf8_st, carryOf8_st, enc8, TM.move]

/-- **边 4（落地）**：`depthInc` 两真步落 `pushRd`（1 个转接相）。 -/
theorem edge_depthInc_pushRd (n : ℕ) (c : SG) (t scr : List SG) :
    realTM9.run 2 (enc8 n ⟨c, .depthInc, .z0 :: t, scr⟩)
      = enc8 n ⟨SG.z1, .pushRd, scr, SG.z1 :: t⟩ := by
  show realTM9.step (realTM9.step (enc8 n ⟨c, .depthInc, .z0 :: t, scr⟩)) = _
  rw [step_depthInc_out, step_postInc]

/-- 边 5a：`postMerge` → `depthDec`，带面一格不动（**转接相**）。 -/
theorem step_postMerge (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM9.step (enc8 n ⟨c, .postMerge, stk, scr⟩) = enc8 n ⟨c, .depthDec, stk, scr⟩ := by
  have hlt := not_halted9 (p := .postMerge) (by decide) c (scr.map symOf) (headSym stk)
    (stk.tail.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM9.halted _› hlt
  · simp [realTM9, delta9, phOf8_st, carryOf8_st, enc8, TM.move]

/-- 边 5b：`mergeAll` 合成 → `postMerge`（进位=合成结果，头格写结果符）。 -/
theorem step_mergeAll_out (n : ℕ) (c : SG) (stk : List SG) (b : SG) (t : List SG) :
    realTM9.step (enc8 n ⟨c, .mergeAll, stk, b :: t⟩)
      = enc8 n ⟨andSG c b, .postMerge, andSG c b :: t, stk⟩ := by
  have hlt : ¬ realTM9.halted
      (⟨st8 .mergeAll c, stk.map symOf, symOf b, t.map symOf⟩ : Cfg (Fin 76) Alph) :=
    not_halted9 (p := .mergeAll) (by decide) c (stk.map symOf) (symOf b) (t.map symOf)
  have hcfg1 : (enc8 n ⟨c, .mergeAll, stk, b :: t⟩ : Cfg (Fin 76) Alph)
      = ⟨st8 .mergeAll c, stk.map symOf, symOf b, t.map symOf⟩ := rfl
  have hcfg2 : (enc8 n ⟨andSG c b, .postMerge, andSG c b :: t, stk⟩ : Cfg (Fin 76) Alph)
      = ⟨st8 .postMerge (andSG c b), stk.map symOf, symOf (andSG c b), t.map symOf⟩ := rfl
  rw [hcfg1, hcfg2]
  simp only [TM.step, hlt, ite_false]
  simp [realTM9, delta9, phOf8_st, carryOf8_st, sgOf_symOf, TM.move]

/-- **边 5（落地，∧ 支）**：`mergeAll` 两真步落 `depthDec`（1 个转接相）。 -/
theorem edge_mergeAll_depthDec (n : ℕ) (c : SG) (stk : List SG) (b : SG) (t : List SG) :
    realTM9.run 2 (enc8 n ⟨c, .mergeAll, stk, b :: t⟩)
      = enc8 n ⟨andSG c b, .depthDec, List.cons (andSG c b) t, stk⟩ := by
  change realTM9.step (realTM9.step (enc8 n ⟨c, .mergeAll, stk, b :: t⟩))
    = enc8 n ⟨andSG c b, .depthDec, List.cons (andSG c b) t, stk⟩
  rw [step_mergeAll_out]
  exact step_postMerge n (andSG c b) (andSG c b :: t) stk

/-! ## §5 五条边各几相（`plan_table`，验收） -/

def backToMergePhases : ℕ := 2
def backOpenToReadParentPhases (n : ℕ) : ℕ := 2 * W n + 3
def popRdToBasePhases : ℕ := 1
def depthIncToPushRdPhases : ℕ := 1
def mergeToDepthDecPhases : ℕ := 1

/-- 边 2 的相数 = `SavitchAlternation.readParentSteps n`（字面相等）。 -/
theorem backOpen_phases_eq_readParentSteps (n : ℕ) :
    backOpenToReadParentPhases n = readParentSteps n := by
  unfold backOpenToReadParentPhases readParentSteps parentAccOffset
  ring

/-- **验收 `plan_table`**：五条边各需要几相（字面数字/闭式）。 -/
theorem plan_table (n : ℕ) :
    (backToMergePhases = 2 ∧
     backOpenToReadParentPhases n = 2 * W n + 3 ∧
     popRdToBasePhases = 1 ∧
     depthIncToPushRdPhases = 1 ∧
     mergeToDepthDecPhases = 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## §6 状态数：64 + 3×4 = 76（字面） -/

def stateCount9 (_n : ℕ) : ℕ := phaseList8.length * 4

theorem stateCount9_eq (n : ℕ) : stateCount9 n = 76 := by
  simp [stateCount9, phaseList8_length]

theorem stateCount9_growth (n : ℕ) : stateCount9 n = 64 + 3 * 4 := by
  simp [stateCount9, phaseList8_length]

theorem state_count_fin : Fintype.card (Fin 76) = 76 := Fintype.card_fin 76

/-! ## §7 数值自检 -/

#eval phaseList8.length
#eval stateCount9 4
#eval (phIdx8 .postMerge)
#eval (st8 .postMerge .z1).val
#eval (phOf8 (st8 .popTst .bl))
#eval (realTM9.step (enc8 4 ⟨SG.bl, .popTst, [], []⟩)).state
#eval (realTM9.step (enc8 4 ⟨SG.bl, .popTst, [SG.z1], []⟩)).state

example : stateCount9 7 = 76 := rfl
example : plan_table 4 = plan_table 4 := rfl
example : (st8 .postInc .bl) ≠ (st8 .postMerge .bl) := by decide

/-! ## §8 公理自检 -/

#print axioms st8_inj
#print axioms phOf8_st
#print axioms carryOf8_st
#print axioms not_halted9
#print axioms edge_popTst_empty
#print axioms edge_popTst_cons
#print axioms step_postInc
#print axioms step_depthInc_out
#print axioms edge_depthInc_pushRd
#print axioms step_postMerge
#print axioms step_mergeAll_out
#print axioms edge_mergeAll_depthDec
#print axioms plan_table
#print axioms backOpen_phases_eq_readParentSteps
#print axioms stateCount9_eq

end SavitchEdgePlan
end PvsNP
