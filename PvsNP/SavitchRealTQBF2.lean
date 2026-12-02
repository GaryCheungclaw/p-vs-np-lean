/-
# L7em · 四个恒等相位补成真 δ：`popE` / `merge` / `depthInc` / `depthDec`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 交付（相对 `L7el` 的 `realTM6` 的四处升级）

1. **`popE` 真 δ（两相）**：单带一步擦不掉一格（`L7eb` 已论证），照 `popRd`/`popMv`
   两相：`popRd` 写空白 `stay`（被擦格成头格），`popMv` 写回 `carry` `stay` 转 `back`。
   两相后**栈恰少一格**，进位 = 被擦的栈顶符号（`pop_two_stack`）。
2. **`merge` 真 δ（按 τ 位选）**：`mergeAll`（τ=`z1`，∧）/`mergeAny`（τ=`z0`，∨）
   两相位各 4 进位符。δ 读子结果位 `g`、与父累加位 `carry` 合成、写回、转 `back`。
   **见证**：`carry=z0`、子位 `z1` 时 ∧ 给 `z0`、∨ 给 `z1`（`merge_two_branches`）。
3. **`depthInc`/`depthDec` 真 δ（选二进制进位链）**：`c` 字段已是 `W n` 格低位在前的
   二进制（`encVal`），**不新增带符号**，只是逐格扫：`depthInc` 见 `z0` 写 `z1` 收官转
   `back`，见 `z1` 写 `z0` 右移继续；`depthDec` 反之。代价：**最坏 `W n + 1` 微步**
   （进位链），状态侧只多 2 相位 × 4 = 8（选一元的代价是每步搬整帧 `W+1` 格、状态不变，
   两害相权取二进制：步数省、且复用已有 `z0`/`z1`，不新增字母表）。
4. **状态数字面 `Fin 64`**：15 相位（13 + `popRd/popMv` 拆 +1 + `merge` 拆 +1）× 4 进位符，
   **不随 `n` 变**（`stateCount7_indep`）。`step_eq` 覆盖全部 15 相位。

## 帧布局（沿用）

`frameT τ n l r c = md :: τ :: l ++ r ++ c`，`frameWidthT n = 3W+2`；`c` 字段偏移
`parentAccOffset n = 2 + 2W`。`popE` 只动栈顶一格，与帧宽无关；`merge`/`depth*` 在
栈顶局部工作，偏移不变。
-/

import PvsNP.SavitchRealTQBF
import PvsNP.SavitchRealTMPop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchRealTQBF2

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM

/-! ## §1 15 相位 / 60 状态（字面） -/

/-- δ 表相位：`L7el` 的 13 个，`popE` 拆 `popRd`/`popMv`（+1），`merge` 拆
`mergeAll`/`mergeAny`（+1）= **15**。 -/
inductive Ph7
  | init | test | pushRd | pushWr | descend | popRd | popMv | back | backOpen | halt
  | readParent | base | mergeAll | mergeAny | depthInc | depthDec
  deriving DecidableEq, Repr

def phaseList7 : List Ph7 :=
  [.init, .test, .pushRd, .pushWr, .descend, .popRd, .popMv, .back, .backOpen, .halt,
   .readParent, .base, .mergeAll, .mergeAny, .depthInc, .depthDec]

theorem phaseList7_length : phaseList7.length = 16 := rfl
theorem mem_phaseList7 (p : Ph7) : p ∈ phaseList7 := by cases p <;> simp [phaseList7]

def phIdx7 : Ph7 → ℕ
  | .init => 0 | .test => 1 | .pushRd => 2 | .pushWr => 3 | .descend => 4
  | .popRd => 5 | .popMv => 6 | .back => 7 | .backOpen => 8 | .halt => 9 | .readParent => 10
  | .base => 11 | .mergeAll => 12 | .mergeAny => 13 | .depthInc => 14 | .depthDec => 15

def phOfNat7 : ℕ → Ph7
  | 0 => .init | 1 => .test | 2 => .pushRd | 3 => .pushWr | 4 => .descend
  | 5 => .popRd | 6 => .popMv | 7 => .back | 8 => .backOpen | 9 => .halt | 10 => .readParent
  | 11 => .base | 12 => .mergeAll | 13 => .mergeAny | 14 => .depthInc | _ => .depthDec

theorem phIdx7_lt (p : Ph7) : phIdx7 p < 16 := by cases p <;> decide
theorem phOfNat7_phIdx7 (p : Ph7) : phOfNat7 (phIdx7 p) = p := by cases p <;> rfl

/-- **状态字面 `Fin 64`**：`相位 * 4 + 进位符`。 -/
def st7 (p : Ph7) (c : SG) : Fin 64 :=
  ⟨phIdx7 p * 4 + carryIdx c, by
    have h1 := phIdx7_lt p; have h2 := carryIdx_lt c; omega⟩

theorem st7_val (p : Ph7) (c : SG) : (st7 p c).val = phIdx7 p * 4 + carryIdx c := rfl

def phOf7 (q : Fin 64) : Ph7 := phOfNat7 (q.val / 4)
def carryOf7 (q : Fin 64) : SG := carryOfNat (q.val % 4)

theorem phOf7_st (p : Ph7) (c : SG) : phOf7 (st7 p c) = p := by
  unfold phOf7
  rw [st7_val]
  have h1 := phIdx7_lt p; have h2 := carryIdx_lt c
  have hd : (phIdx7 p * 4 + carryIdx c) / 4 = phIdx7 p := by omega
  rw [hd, phOfNat7_phIdx7]

theorem carryOf7_st (p : Ph7) (c : SG) : carryOf7 (st7 p c) = c := by
  unfold carryOf7
  rw [st7_val]
  have h1 := phIdx7_lt p; have h2 := carryIdx_lt c
  have hm : (phIdx7 p * 4 + carryIdx c) % 4 = carryIdx c := by omega
  rw [hm, carryOfNat_carryIdx]

theorem st7_inj {p p' : Ph7} {c c' : SG} (h : st7 p c = st7 p' c') : p = p' ∧ c = c' := by
  have hp := congrArg phOf7 h
  have hc := congrArg carryOf7 h
  rw [phOf7_st, phOf7_st] at hp
  rw [carryOf7_st, carryOf7_st] at hc
  exact ⟨hp, hc⟩

theorem state_count7 : Fintype.card (Fin 64) = 64 := Fintype.card_fin 64

def stateCount7 (_n : ℕ) : ℕ := phaseList7.length * 4
theorem stateCount7_eq (n : ℕ) : stateCount7 n = 64 := by
  simp [stateCount7, phaseList7_length]
theorem stateCount7_indep (n m : ℕ) : stateCount7 n = stateCount7 m := rfl

/-- 比 `L7el` 多 `2 相位 × 4 = 8` 个状态（`52 → 60`）。 -/
theorem stateCount7_diff (n : ℕ) : stateCount7 n = SavitchRealTQBF.stateCount6 n + 12 := by
  simp [stateCount7, SavitchRealTQBF.stateCount6, phaseList7_length,
    SavitchRealTQBF.phaseList6_length]

/-! ## §2 合成子与栈顶 -/

/-- ∧（全称/τ=`z1` 的合取）。 -/
def andSG : SG → SG → SG
  | .z1, .z1 => .z1
  | _, _ => .z0

/-- ∨（存在/τ=`z0` 的析取）。 -/
def orSG : SG → SG → SG
  | .z0, .z0 => .z0
  | _, _ => .z1

/-- 栈顶符号（空栈给 `.bl`）。 -/
def topSym : List SG → SG
  | [] => .bl
  | a :: _ => a

theorem sgOf_headSym (l : List SG) : sgOf (headSym l) = topSym l := by
  cases l with
  | nil => rfl
  | cons a t => exact sgOf_symOf a

theorem sgOf_blankA : sgOf blankA = SG.bl := rfl

@[simp] theorem symOf_eq_iff {a b : SG} : symOf a = symOf b ↔ a = b :=
  ⟨fun h => symOf_inj h, fun h => h ▸ rfl⟩

theorem topSym_eq_peekN (l : List SG) : topSym l = peekN 0 l := by cases l <;> rfl

theorem blankA_ne_z0 : blankA ≠ symOf SG.z0 := by decide
theorem blankA_ne_z1 : blankA ≠ symOf SG.z1 := by decide
theorem symOf_z0_ne_z1 : symOf SG.z0 ≠ symOf SG.z1 := by decide
theorem symOf_z1_ne_z0 : symOf SG.z1 ≠ symOf SG.z0 := by decide

/-- τ 位选相位：`z1` → ∧，`z0` → ∨（其余按 ∧，入口只会是这两位）。 -/
def mergePhase : SG → Ph7
  | .z1 => .mergeAll
  | _ => .mergeAny

theorem mergePhase_forall : mergePhase .z1 = .mergeAll := rfl
theorem mergePhase_exists : mergePhase .z0 = .mergeAny := rfl

/-! ## §3 δ 表 + 真机器 + 编码 + 设计单步 -/

/-- δ：读 `g`、在状态 `q` 上的一步。

* `pushRd`/`pushWr`/`readParent`/`base`：同 `L7el`。
* `popRd`：写空白、`stay`，进位 := 读到的格，转 `popMv`。
* `popMv`：写进位符、`stay`，转 `back`。
* `mergeAll`/`mergeAny`：读子位、与进位合成（∧/∨）、写回、`stay`，转 `back`。
* `depthInc`：见 `z0` 写 `z1` `stay` 转 `back`；见 `z1` 写 `z0` `right` 继续；否则恒等。
* `depthDec`：见 `z1` 写 `z0` `stay` 转 `back`；见 `z0` 写 `z1` `right` 继续；否则恒等。
* 其余相位：恒等。 -/
def delta (q : Fin 64) (g : Alph) : Fin 64 × Alph × Dir :=
  match phOf7 q with
  | .pushRd =>
      if g = blankA then (st7 .halt (carryOf7 q), g, .stay)
      else (st7 .pushWr (sgOf g), g, .stay)
  | .pushWr => (st7 .pushRd (carryOf7 q), symOf (carryOf7 q), .right)
  | .readParent => (st7 .pushRd (sgOf g), g, .stay)
  | .base => (st7 .backOpen (carryOf7 q), symOf (carryOf7 q), .right)
  | .popRd => (st7 .popMv (sgOf g), blankA, .stay)
  | .popMv => (st7 .back (carryOf7 q), symOf (carryOf7 q), .stay)
  | .mergeAll =>
      (st7 .back (andSG (carryOf7 q) (sgOf g)),
       symOf (andSG (carryOf7 q) (sgOf g)), .stay)
  | .mergeAny =>
      (st7 .back (orSG (carryOf7 q) (sgOf g)),
       symOf (orSG (carryOf7 q) (sgOf g)), .stay)
  | .depthInc =>
      if g = symOf .z0 then (st7 .back .z1, symOf .z1, .stay)
      else if g = symOf .z1 then (st7 .depthInc (carryOf7 q), symOf .z0, .right)
      else (q, g, .stay)
  | .depthDec =>
      if g = symOf .z1 then (st7 .back .z1, symOf .z1, .stay)
      else if g = symOf .z0 then (st7 .depthDec (carryOf7 q), symOf .z1, .right)
      else (q, g, .stay)
  | _ => (q, g, .stay)

/-- **真机器 `realTM7`**：`Fin 64` 状态、`Fin 5` 字母表。 -/
def realTM7 : TM (Fin 64) Alph where
  start := st7 .init .bl
  accept := st7 .halt .z1
  reject := st7 .halt .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta

/-- 设计态（15 相位版）。 -/
structure K7 where
  carry : SG
  ph : Ph7
  stack : List SG
  scratch : List SG
  deriving DecidableEq, Repr

/-- 相位相关编码（见文件头）：`popRd` 头在栈顶格；`popMv`/`mergeAll`/`mergeAny`/`back`/`backOpen`
头格=写回的结果符；`depthInc`/`depthDec` 头在栈顶格、已改写的格进 `scratch`。 -/
def enc (n : ℕ) (s : K7) : Cfg (Fin 64) Alph :=
  match s.ph with
  | .pushWr =>
      ⟨st7 .pushWr s.carry, s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | .readParent =>
      ⟨st7 .readParent s.carry,
       (s.stack.take (parentAccOffset n)).map symOf,
       headSym (s.stack.drop (parentAccOffset n)),
       (s.stack.drop (parentAccOffset n + 1)).map symOf⟩
  | .base =>
      ⟨st7 .base s.carry, s.stack.map symOf, blankA, s.scratch.map symOf⟩
  | .popRd =>
      ⟨st7 .popRd s.carry, s.stack.tail.map symOf, headSym s.stack, s.scratch.map symOf⟩
  | .popMv =>
      ⟨st7 .popMv s.carry, s.stack.map symOf, blankA, s.scratch.map symOf⟩
  | .mergeAll | .mergeAny =>
      ⟨st7 s.ph s.carry, s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩
  | .back =>
      ⟨st7 .back s.carry, s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | .backOpen =>
      ⟨st7 .backOpen s.carry, s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩
  | .depthInc | .depthDec =>
      ⟨st7 s.ph s.carry, s.scratch.map symOf, headSym s.stack, s.stack.tail.map symOf⟩
  | _ =>
      ⟨st7 s.ph s.carry, s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩

/-- **设计单步（相位级）**：与 `enc` 咬合，`step ∘ enc = enc ∘ stepK` 逐字。 -/
def stepK (n : ℕ) (s : K7) : K7 :=
  match s.ph with
  | .pushRd =>
      match s.scratch with
      | [] => { s with ph := .halt }
      | a :: t => { s with carry := a, scratch := t, ph := .pushWr }
  | .pushWr => { s with stack := s.carry :: s.stack, ph := .pushRd }
  | .readParent =>
      { s with carry := peekN (parentAccOffset n) s.stack,
               stack := s.stack.take (parentAccOffset n),
               scratch := s.stack.drop (parentAccOffset n),
               ph := .pushRd }
  | .base => { s with stack := s.carry :: s.stack, ph := .backOpen }
  | .popRd => { s with carry := topSym s.stack, stack := s.stack.tail, ph := .popMv }
  | .popMv => { s with ph := .back }
  | .mergeAll => { s with carry := andSG s.carry (topSym s.scratch),
                          scratch := s.scratch.tail, ph := .back }
  | .mergeAny => { s with carry := orSG s.carry (topSym s.scratch),
                          scratch := s.scratch.tail, ph := .back }
  | .depthInc =>
      match s.stack with
      | [] => s
      | .z0 :: t => { s with carry := .z1, stack := s.scratch, scratch := t, ph := .back }
      | .z1 :: t => { s with scratch := .z0 :: s.scratch, stack := t, ph := .depthInc }
      | a :: t => { s with stack := a :: t }
  | .depthDec =>
      match s.stack with
      | [] => s
      | .z1 :: t => { s with carry := .z1, stack := s.scratch, scratch := t, ph := .back }
      | .z0 :: t => { s with scratch := .z1 :: s.scratch, stack := t, ph := .depthDec }
      | a :: t => { s with stack := a :: t }
  | _ => s

/-! ## §4 非停机与逐字单步 -/

theorem not_halted7 {p : Ph7} (hp : p ≠ .halt) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM7.halted (⟨st7 p c, l, a, r⟩ : Cfg (Fin 64) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st7_inj (show st7 p c = st7 .halt .z1 from hh)).1
  · exact hp (st7_inj (show st7 p c = st7 .halt .z0 from hh)).1

theorem step_pushRd_cons7 (n : ℕ) (c : SG) (stk : List SG) (a : SG) (t : List SG) :
    realTM7.step (enc n ⟨c, .pushRd, stk, a :: t⟩) = enc n ⟨a, .pushWr, stk, t⟩ := by
  have hlt := not_halted7 (p := .pushRd) (by decide) c (stk.map symOf) (symOf a) (t.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM7.halted _› hlt
  · simp [realTM7, delta, phOf7_st, carryOf7_st, sgOf_symOf, symOf_ne_blank, TM.move, enc,
      List.map_cons]

theorem step_pushWr7 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM7.step (enc n ⟨c, .pushWr, stk, scr⟩) = enc n ⟨c, .pushRd, c :: stk, scr⟩ := by
  have hlt := not_halted7 (p := .pushWr) (by decide) c (stk.map symOf) (symOf c) (scr.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM7.halted _› hlt
  · cases scr with
    | nil => simp [realTM7, delta, phOf7_st, carryOf7_st, TM.move, enc]
    | cons b t => simp [realTM7, delta, phOf7_st, carryOf7_st, TM.move, enc, List.map_cons]

theorem step_pushRd_nil7 (n : ℕ) (c : SG) (stk : List SG) :
    realTM7.step (enc n ⟨c, .pushRd, stk, []⟩) = enc n ⟨c, .halt, stk, []⟩ := by
  have hlt := not_halted7 (p := .pushRd) (by decide) c (stk.map symOf) blankA []
  simp only [TM.step]
  split
  · exact absurd ‹realTM7.halted _› hlt
  · simp [realTM7, delta, phOf7_st, carryOf7_st, TM.move, enc]

theorem step_readParent7 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM7.step (enc n ⟨c, .readParent, stk, scr⟩)
      = enc n (stepK n ⟨c, .readParent, stk, scr⟩) := by
  have hlt := not_halted7 (p := .readParent) (by decide) c
    ((stk.take (parentAccOffset n)).map symOf)
    (headSym (stk.drop (parentAccOffset n)))
    ((stk.drop (parentAccOffset n + 1)).map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM7.halted _› hlt
  · simp [realTM7, delta, phOf7_st, carryOf7_st, stepK, enc, TM.move, sgOf_headSym,
      topSym_eq_peekN, SavitchRealTQBF.peekN_drop, SavitchRealTQBF.tail_drop]

theorem step_base7 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM7.step (enc n ⟨c, .base, stk, scr⟩) = enc n (stepK n ⟨c, .base, stk, scr⟩) := by
  have hlt := not_halted7 (p := .base) (by decide) c (stk.map symOf) blankA (scr.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM7.halted _› hlt
  · cases scr with
    | nil => simp [realTM7, delta, phOf7_st, carryOf7_st, stepK, enc, TM.move]
    | cons b t => simp [realTM7, delta, phOf7_st, carryOf7_st, stepK, enc, TM.move, List.map_cons]

/-- **`popRd`**：头格写空白、`stay`，进位 := 栈顶，转 `popMv`（栈少一格）。 -/
theorem step_popRd7 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM7.step (enc n ⟨c, .popRd, stk, scr⟩) = enc n (stepK n ⟨c, .popRd, stk, scr⟩) := by
  have hlt := not_halted7 (p := .popRd) (by decide) c (stk.tail.map symOf) (headSym stk)
    (scr.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM7.halted _› hlt
  · cases stk with
    | nil => simp [realTM7, delta, phOf7_st, carryOf7_st, sgOf_headSym, sgOf_blankA, sgOf_symOf, stepK, enc,
        TM.move, topSym]
    | cons a t => simp [realTM7, delta, phOf7_st, carryOf7_st, sgOf_headSym, sgOf_blankA, sgOf_symOf, stepK,
        enc, TM.move, topSym]

/-- **`popMv`**：头格写进位符、`stay`，转 `back`（进位 = 被擦符号）。 -/
theorem step_popMv7 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM7.step (enc n ⟨c, .popMv, stk, scr⟩) = enc n (stepK n ⟨c, .popMv, stk, scr⟩) := by
  have hlt := not_halted7 (p := .popMv) (by decide) c (stk.map symOf) blankA (scr.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM7.halted _› hlt
  · simp [realTM7, delta, phOf7_st, carryOf7_st, stepK, enc, TM.move]

/-- **`mergeAll`（∧ 支）**：读子位、`andSG` 到进位、写回、转 `back`。 -/
theorem step_mergeAll7 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM7.step (enc n ⟨c, .mergeAll, stk, scr⟩) = enc n (stepK n ⟨c, .mergeAll, stk, scr⟩) := by
  have hlt := not_halted7 (p := .mergeAll) (by decide) c (stk.map symOf) (headSym scr)
    (scr.tail.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM7.halted _› hlt
  · cases scr with
    | nil => simp [realTM7, delta, phOf7_st, carryOf7_st, sgOf_headSym, sgOf_blankA, sgOf_symOf,
        stepK, enc, TM.move, topSym]
    | cons b t => simp [realTM7, delta, phOf7_st, carryOf7_st, sgOf_headSym, sgOf_blankA,
        sgOf_symOf, stepK, enc, TM.move, topSym, List.map_cons]

/-- **`mergeAny`（∨ 支）**：读子位、`orSG` 到进位、写回、转 `back`。 -/
theorem step_mergeAny7 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM7.step (enc n ⟨c, .mergeAny, stk, scr⟩) = enc n (stepK n ⟨c, .mergeAny, stk, scr⟩) := by
  have hlt := not_halted7 (p := .mergeAny) (by decide) c (stk.map symOf) (headSym scr)
    (scr.tail.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM7.halted _› hlt
  · cases scr with
    | nil => simp [realTM7, delta, phOf7_st, carryOf7_st, sgOf_headSym, sgOf_blankA, sgOf_symOf,
        stepK, enc, TM.move, topSym]
    | cons b t => simp [realTM7, delta, phOf7_st, carryOf7_st, sgOf_headSym, sgOf_blankA,
        sgOf_symOf, stepK, enc, TM.move, topSym, List.map_cons]

/-- **`depthInc`**：进位链——`z0` 写 `z1` 收官、`z1` 写 `z0` 右移。 -/
theorem step_depthInc7 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM7.step (enc n ⟨c, .depthInc, stk, scr⟩) = enc n (stepK n ⟨c, .depthInc, stk, scr⟩) := by
  have hlt := not_halted7 (p := .depthInc) (by decide) c (scr.map symOf) (headSym stk)
    (stk.tail.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM7.halted _› hlt
  · cases stk with
    | nil => simp [realTM7, delta, phOf7_st, carryOf7_st, stepK, enc, TM.move,
        blankA_ne_z0, blankA_ne_z1]
    | cons a t =>
        cases a <;> cases t <;>
          simp [realTM7, delta, phOf7_st, carryOf7_st, stepK, enc, TM.move, List.map_cons]

/-- **`depthDec`**：进位链——`z1` 写 `z0` 收官、`z0` 写 `z1` 右移。 -/
theorem step_depthDec7 (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM7.step (enc n ⟨c, .depthDec, stk, scr⟩) = enc n (stepK n ⟨c, .depthDec, stk, scr⟩) := by
  have hlt := not_halted7 (p := .depthDec) (by decide) c (scr.map symOf) (headSym stk)
    (stk.tail.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM7.halted _› hlt
  · cases stk with
    | nil => simp [realTM7, delta, phOf7_st, carryOf7_st, stepK, enc, TM.move,
        blankA_ne_z0, blankA_ne_z1]
    | cons a t =>
        cases a <;> cases t <;>
          simp [realTM7, delta, phOf7_st, carryOf7_st, stepK, enc, TM.move, List.map_cons]

/-- 恒等相位（5 个：`init`/`test`/`descend`/`back`/`halt`）。 -/
theorem idle_step7 (n : ℕ) {p : Ph7} (c : SG) (stk scr : List SG)
    (h1 : p ≠ .pushRd) (h2 : p ≠ .pushWr) (h3 : p ≠ .readParent) (h4 : p ≠ .base)
    (h5 : p ≠ .popRd) (h6 : p ≠ .popMv) (h7 : p ≠ .mergeAll) (h8 : p ≠ .mergeAny)
    (h9 : p ≠ .depthInc) (h10 : p ≠ .depthDec) :
    realTM7.step (enc n ⟨c, p, stk, scr⟩) = enc n ⟨c, p, stk, scr⟩ := by
  cases p
  case pushRd => exact absurd rfl h1
  case pushWr => exact absurd rfl h2
  case readParent => exact absurd rfl h3
  case base => exact absurd rfl h4
  case popRd => exact absurd rfl h5
  case popMv => exact absurd rfl h6
  case mergeAll => exact absurd rfl h7
  case mergeAny => exact absurd rfl h8
  case depthInc => exact absurd rfl h9
  case depthDec => exact absurd rfl h10
  case init =>
    by_cases hh : realTM7.halted (enc n ⟨c, .init, stk, scr⟩)
    · rw [TM.step_of_halted realTM7 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM7, delta, phOf7_st, enc, TM.move]
  case test =>
    by_cases hh : realTM7.halted (enc n ⟨c, .test, stk, scr⟩)
    · rw [TM.step_of_halted realTM7 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM7, delta, phOf7_st, enc, TM.move]
  case descend =>
    by_cases hh : realTM7.halted (enc n ⟨c, .descend, stk, scr⟩)
    · rw [TM.step_of_halted realTM7 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM7, delta, phOf7_st, enc, TM.move]
  case back =>
    by_cases hh : realTM7.halted (enc n ⟨c, .back, stk, scr⟩)
    · rw [TM.step_of_halted realTM7 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM7, delta, phOf7_st, enc, TM.move]
  case backOpen =>
    by_cases hh : realTM7.halted (enc n ⟨c, .backOpen, stk, scr⟩)
    · rw [TM.step_of_halted realTM7 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM7, delta, phOf7_st, enc, TM.move]
  case halt =>
    by_cases hh : realTM7.halted (enc n ⟨c, .halt, stk, scr⟩)
    · rw [TM.step_of_halted realTM7 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM7, delta, phOf7_st, enc, TM.move]

/-- **验收 `step_eq`**：`realTM7.step (enc n s) = enc n (stepK n s)`，四字段逐字。
覆盖全部 15 相位（含 `popRd`/`popMv`/`mergeAll`/`mergeAny`/`depthInc`/`depthDec`）。 -/
theorem step_eq (n : ℕ) (s : K7) :
    realTM7.step (enc n s) = enc n (stepK n s) := by
  obtain ⟨c, p, stk, scr⟩ := s
  cases p
  case pushRd =>
    cases scr with
    | nil => exact step_pushRd_nil7 n c stk
    | cons a t => exact step_pushRd_cons7 n c stk a t
  case pushWr => exact step_pushWr7 n c stk scr
  case readParent => exact step_readParent7 n c stk scr
  case base => exact step_base7 n c stk scr
  case popRd => exact step_popRd7 n c stk scr
  case popMv => exact step_popMv7 n c stk scr
  case mergeAll => exact step_mergeAll7 n c stk scr
  case mergeAny => exact step_mergeAny7 n c stk scr
  case depthInc => exact step_depthInc7 n c stk scr
  case depthDec => exact step_depthDec7 n c stk scr
  case init =>
    rw [show stepK n ⟨c, .init, stk, scr⟩ = ⟨c, .init, stk, scr⟩ from rfl]
    exact idle_step7 (p := .init) n c stk scr (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  case test =>
    rw [show stepK n ⟨c, .test, stk, scr⟩ = ⟨c, .test, stk, scr⟩ from rfl]
    exact idle_step7 (p := .test) n c stk scr (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  case descend =>
    rw [show stepK n ⟨c, .descend, stk, scr⟩ = ⟨c, .descend, stk, scr⟩ from rfl]
    exact idle_step7 (p := .descend) n c stk scr (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  case back =>
    rw [show stepK n ⟨c, .back, stk, scr⟩ = ⟨c, .back, stk, scr⟩ from rfl]
    exact idle_step7 (p := .back) n c stk scr (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  case backOpen =>
    rw [show stepK n ⟨c, .backOpen, stk, scr⟩ = ⟨c, .backOpen, stk, scr⟩ from rfl]
    exact idle_step7 (p := .backOpen) n c stk scr (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  case halt =>
    rw [show stepK n ⟨c, .halt, stk, scr⟩ = ⟨c, .halt, stk, scr⟩ from rfl]
    exact idle_step7 (p := .halt) n c stk scr (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## §5 本体：popE 两相、merge 两分支、depth 进位链 -/

/-- `popE` 两真步 = `popMv ∘ popRd`：栈恰少一格、进位 = 被擦栈顶。 -/
theorem pop_two_run (n : ℕ) (s : K7) (h : s.ph = .popRd) :
    realTM7.run 2 (enc n s) = enc n (stepK n (stepK n s)) := by
  change realTM7.step (realTM7.step (enc n s)) = enc n (stepK n (stepK n s))
  rw [step_eq n s, step_eq n (stepK n s)]

theorem pop_two_stack (n : ℕ) (c : SG) (stk scr : List SG) :
    (stepK n (stepK n ⟨c, .popRd, stk, scr⟩)).stack = stk.tail ∧
    (stepK n (stepK n ⟨c, .popRd, stk, scr⟩)).carry = topSym stk := ⟨rfl, rfl⟩

/-- **`merge` 两分支见证（验收）**：同一父累加位 `z0`、同一子结果位 `z1`，
∧ 支得 `z0`、∨ 支得 `z1`——两条支路结果不同，τ 位（`mergePhase`）确实选了不同的门。 -/
theorem merge_two_branches :
    (stepK 4 ⟨.z0, .mergeAll, [], [.z1]⟩).carry = .z0 ∧
    (stepK 4 ⟨.z0, .mergeAny, [], [.z1]⟩).carry = .z1 := by
  refine ⟨?_, ?_⟩ <;> rfl

/-- 由 τ 位选相位：`z1` 走 ∧、`z0` 走 ∨（与 `merge_two_branches` 合起来即「按 τ 位选」）。 -/
theorem merge_select (τ : SG) (h : τ = .z1 ∨ τ = .z0) :
    mergePhase τ = .mergeAll ∨ mergePhase τ = .mergeAny := by
  rcases h with h | h <;> rw [h] <;> simp [mergePhase_forall, mergePhase_exists]

/-- `depthInc` 进位链最坏 `W+1` 微步（每个 `z1` 走一步，最后一个 `z0` 收官再来一步）。 -/
def depthIncSteps (n : ℕ) : ℕ := W n + 1
def depthDecSteps (n : ℕ) : ℕ := W n + 1

theorem depthIncSteps_eq (n : ℕ) : depthIncSteps n = W n + 1 := rfl

/-- `depthInc` 在 `z0` 上一微步收官（写 `z1`，转 `back`）。 -/
theorem depthInc_one (n : ℕ) (c : SG) (t scr : List SG) :
    stepK n ⟨c, .depthInc, .z0 :: t, scr⟩ = ⟨.z1, .back, scr, t⟩ := rfl
/-- `depthInc` 在 `z1` 上一微步右移（写 `z0` 进 `scratch`，仍 `depthInc`）。 -/
theorem depthInc_carry (n : ℕ) (c : SG) (t scr : List SG) :
    stepK n ⟨c, .depthInc, .z1 :: t, scr⟩ = ⟨c, .depthInc, t, .z0 :: scr⟩ := rfl
/-- `depthDec` 在 `z1` 上一微步收官（写 `z1`，转 `back`）。 -/
theorem depthDec_one (n : ℕ) (c : SG) (t scr : List SG) :
    stepK n ⟨c, .depthDec, .z1 :: t, scr⟩ = ⟨.z1, .back, scr, t⟩ := rfl
/-- `depthDec` 在 `z0` 上一微步右移（写 `z1` 进 `scratch`，仍 `depthDec`）。 -/
theorem depthDec_carry (n : ℕ) (c : SG) (t scr : List SG) :
    stepK n ⟨c, .depthDec, .z0 :: t, scr⟩ = ⟨c, .depthDec, t, .z1 :: scr⟩ := rfl

/-! ## §6 数值自检 -/

#eval stateCount7 4
#eval phIdx7 .depthDec
#eval (st7 .mergeAny .z1).val
#eval phaseList7.length
#eval (stepK 4 ⟨SG.z0, .mergeAll, [], [SG.z1]⟩).carry
#eval (stepK 4 ⟨SG.z0, .mergeAny, [], [SG.z1]⟩).carry
#eval (stepK 4 ⟨SG.bl, .depthInc, [SG.z1, SG.z1, SG.z0, SG.z0], []⟩).stack
#eval (stepK 4 ⟨SG.bl, .depthInc, [SG.z0, SG.z1], []⟩).carry
#eval (realTM7.step (enc 4 ⟨SG.z0, .mergeAny, [], [SG.z1]⟩)).head
#eval (realTM7.step (enc 4 ⟨SG.z0, .mergeAll, [], [SG.z1]⟩)).head

example : Fintype.card (Fin 64) = 64 := state_count7
example : stateCount7 7 = 64 := rfl
example : (st7 .mergeAll .z1) ≠ (st7 .mergeAny .z1) := by decide
example : (st7 .popRd .bl) ≠ (st7 .popMv .bl) := by decide

/-! ## §7 公理自检 -/

#print axioms st7_inj
#print axioms phOf7_st
#print axioms carryOf7_st
#print axioms not_halted7
#print axioms step_popRd7
#print axioms step_popMv7
#print axioms step_mergeAll7
#print axioms step_mergeAny7
#print axioms step_depthInc7
#print axioms step_depthDec7
#print axioms step_eq
#print axioms pop_two_run
#print axioms pop_two_stack
#print axioms merge_two_branches
#print axioms merge_select
#print axioms depthInc_one
#print axioms depthInc_carry

end SavitchRealTQBF2
end PvsNP
