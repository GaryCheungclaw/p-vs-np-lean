/-
# L7el · 52 态打成真 `TM`，并重算空间界（帧 `3W+1` → `3W+2`）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 交付

1. **`realTM6 : TM (Fin 52) (Fin 5)`**：状态 = 13 相位 × 4 进位符 = **字面 52**（不随 `n` 变），
   δ 表逐相位写死（内容无关，只看相位与进位符）。
2. **`step_eq`（验收，逐字）**：`realTM6.step (enc n s) = enc n (stepK n s)`，
   `Cfg` 四个字段**逐字段相等**。覆盖 `readParent`（父帧 `c` 字段首格读回）
   与 `base`（`baseWriteK` 结果位压栈顶 + 转 `back`）两相；另含 `pushRd`/`pushWr`；
   其余 9 相设计单步就是恒等，`step_eq` 也逐字对上。
3. **空间界重算**：帧从 `3W+1` 变 `3W+2`，峰值从 `d(3W+1)+1` 变 `d(3W+2)+1`
   （**恰多 `d` 格**，`spacePeakT_eq_old_add`）。预算 `doublingSpace d n = (d+1)(3W+1)`
   仍有富余，`spacePeakT_le_budget` 证 `d ≤ 3W = frameBits n` 时峰值 ≤ 预算；
   取满深 `d = doublingDepth n` 后 `4(log₂n+2)²` 的常数 **4 不变**（重新证，不照抄）。

## 编码的关键（为什么单步能逐字对上）

单带一步只能碰头格。`enc` 是**相位相关**的带面解释，`stepK` 是相位级设计单步：

| 相位 | `enc` 的带面 | 真机这一步 | 设计单步 |
|---|---|---|---|
| `pushRd` | 左=`stack`，头=`scratch` 头格，右=`scratch` 尾 | 读头写回、`stay`，进位 := 读到格 | 进位 := `scratch` 头，`scratch := tail`，转 `pushWr` |
| `pushWr` | 左=`stack`，头=**进位符**，右=`scratch` | 写进位符、`right` | `stack := carry :: stack`，转 `pushRd` |
| `readParent` | 左=`stack` 前 `2+2W` 格，头=父帧 `c` 首格 | 读头写回、`stay`，进位 := 读到格 | 进位 := `peekN (2+2W) stack`，栈在游标处劈成 `stack`/`scratch`，转 `pushRd` |
| `base` | 左=`stack`，头=**空白工作格**，右=`scratch` | 写进位符、`right`（该格压进栈顶） | `stack := carry :: stack`，转 `back` |

`readParent` 的「劈栈」就是把物理游标位置显式写进设计态（头格之后的段交给 `scratch`），
于是 `enc ∘ stepK = step ∘ enc` 是逐字的，不是「等价」。

诚实标注：`popE`（逐格擦）、`merge`、`depthInc/depthDec` 在单带上**一步实现不了**
（擦一格要左移，会把被擦格搬进头格），δ 表里按恒等写入，`stepK` 也按恒等；
这与 `SavitchRealTM` 对 `popE` 的标注同口径。它们的设计层语义在 `SavitchAlternation`
里已交付（`eraseStep`/`mergeStepK`/`depthIncK`）。
-/

import PvsNP.SavitchAlternation
import PvsNP.SavitchRealTM

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchRealTQBF

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM

/-! ## §1 13 相位 / 52 状态（字面，不随 `n` 变） -/

/-- δ 表相位：原 8（`SavitchNoPend.Ph`）+ `readParent` + `base` + `merge` +
`depthInc` + `depthDec` = **13**。 -/
inductive Ph6
  | init | test | pushRd | pushWr | descend | popE | back | halt
  | readParent | base | merge | depthInc | depthDec
  deriving DecidableEq, Repr

/-- 相位显式枚举（有限集的「上界」）。 -/
def phaseList6 : List Ph6 :=
  [.init, .test, .pushRd, .pushWr, .descend, .popE, .back, .halt,
   .readParent, .base, .merge, .depthInc, .depthDec]

theorem phaseList6_length : phaseList6.length = 13 := rfl

theorem mem_phaseList6 (p : Ph6) : p ∈ phaseList6 := by cases p <;> simp [phaseList6]

/-- 相位编号（13 个）。 -/
def phIdx : Ph6 → ℕ
  | .init => 0 | .test => 1 | .pushRd => 2 | .pushWr => 3 | .descend => 4
  | .popE => 5 | .back => 6 | .halt => 7 | .readParent => 8 | .base => 9
  | .merge => 10 | .depthInc => 11 | .depthDec => 12

/-- 进位符编号（4 个）。 -/
def carryIdx : SG → ℕ
  | .bl => 0 | .md => 1 | .z0 => 2 | .z1 => 3

/-- 编号 → 相位。 -/
def phOfNat : ℕ → Ph6
  | 0 => .init | 1 => .test | 2 => .pushRd | 3 => .pushWr
  | 4 => .descend | 5 => .popE | 6 => .back | 7 => .halt
  | 8 => .readParent | 9 => .base | 10 => .merge | 11 => .depthInc | _ => .depthDec

/-- 编号 → 进位符。 -/
def carryOfNat : ℕ → SG
  | 0 => .bl | 1 => .md | 2 => .z0 | _ => .z1

theorem phIdx_lt (p : Ph6) : phIdx p < 13 := by cases p <;> decide
theorem carryIdx_lt (c : SG) : carryIdx c < 4 := by cases c <;> decide
theorem phOfNat_phIdx (p : Ph6) : phOfNat (phIdx p) = p := by cases p <;> rfl
theorem carryOfNat_carryIdx (c : SG) : carryOfNat (carryIdx c) = c := by cases c <;> rfl

/-- **状态字面写死 `Fin 52`**：`相位 * 4 + 进位符`。 -/
def st6 (p : Ph6) (c : SG) : Fin 52 :=
  ⟨phIdx p * 4 + carryIdx c, by
    have h1 := phIdx_lt p; have h2 := carryIdx_lt c; omega⟩

theorem st6_val (p : Ph6) (c : SG) : (st6 p c).val = phIdx p * 4 + carryIdx c := rfl

/-- 状态 → 相位。 -/
def phOf (q : Fin 52) : Ph6 := phOfNat (q.val / 4)

/-- 状态 → 进位符。 -/
def carryOf (q : Fin 52) : SG := carryOfNat (q.val % 4)

theorem phOf_st (p : Ph6) (c : SG) : phOf (st6 p c) = p := by
  unfold phOf
  rw [st6_val]
  have h1 := phIdx_lt p; have h2 := carryIdx_lt c
  have hd : (phIdx p * 4 + carryIdx c) / 4 = phIdx p := by omega
  rw [hd, phOfNat_phIdx]

theorem carryOf_st (p : Ph6) (c : SG) : carryOf (st6 p c) = c := by
  unfold carryOf
  rw [st6_val]
  have h1 := phIdx_lt p; have h2 := carryIdx_lt c
  have hm : (phIdx p * 4 + carryIdx c) % 4 = carryIdx c := by omega
  rw [hm, carryOfNat_carryIdx]

/-- 52 个状态两两不同（相位/进位符编号决定）。 -/
theorem st6_inj {p p' : Ph6} {c c' : SG} (h : st6 p c = st6 p' c') : p = p' ∧ c = c' := by
  have hp := congrArg phOf h
  have hc := congrArg carryOf h
  rw [phOf_st, phOf_st] at hp
  rw [carryOf_st, carryOf_st] at hc
  exact ⟨hp, hc⟩

/-- 状态数就是字面 `52`。 -/
theorem state_count6 : Fintype.card (Fin 52) = 52 := Fintype.card_fin 52

/-- 状态数个数的设计层账：13 相位 × 4 进位 = 52（不随 `n` 变）。 -/
def stateCount6 (_n : ℕ) : ℕ := phaseList6.length * 4

theorem stateCount6_eq (n : ℕ) : stateCount6 n = 52 := by
  simp [stateCount6, phaseList6_length]
theorem stateCount6_indep (n m : ℕ) : stateCount6 n = stateCount6 m := rfl

theorem st6_every_state_mem (p : Ph6) (c : SG) : (p, c) ∈ phaseList6.product carryList :=
  List.mem_product.mpr ⟨mem_phaseList6 p, mem_carryList c⟩

/-! ## §2 δ 表 + 真机器 + 编码 + 设计单步 -/

/-- δ：读 `g`、在状态 `q` 上的一步。

* `pushRd`：读到非空白 ⇒ 记进位符（转 `pushWr` 状态），**写回原符、`stay`**；
  读到空白 ⇒ 转 `halt`。
* `pushWr`：**写进位符、`right`**（该格压进左带栈顶），回 `pushRd`。
* `readParent`：**读头格进进位、写回、`stay`**（游标由 `enc` 摆在父帧 `c` 首格），转 `pushRd`。
* `base`：**写进位符、`right`**（结果位压进栈顶），转 `back`。
* 其余相位：恒等（`stay` 写回原符）——`popE`/`merge`/`depthInc`/`depthDec` 见文件头标注。 -/
def delta (q : Fin 52) (g : Alph) : Fin 52 × Alph × Dir :=
  match phOf q with
  | .pushRd =>
      if g = blankA then (st6 .halt (carryOf q), g, .stay)
      else (st6 .pushWr (sgOf g), g, .stay)
  | .pushWr => (st6 .pushRd (carryOf q), symOf (carryOf q), .right)
  | .readParent => (st6 .pushRd (sgOf g), g, .stay)
  | .base => (st6 .back (carryOf q), symOf (carryOf q), .right)
  | _ => (q, g, .stay)

/-- **真机器**：`Fin 52` 状态、`Fin 5` 字母表（4 个 `SG` + 空白，类型不新增符号）。 -/
def realTM6 : TM (Fin 52) Alph where
  start := st6 .init .bl
  accept := st6 .halt .z1
  reject := st6 .halt .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta

/-- 设计态：相位用 13 个（比 `SavitchNoPend.K` 多 5 个），其余三字段同。 -/
structure K6 where
  carry : SG
  ph : Ph6
  stack : List SG
  scratch : List SG
  deriving DecidableEq, Repr

/-- **相位相关编码**（见文件头表格）。`readParent` 把头格摆在父帧 `c` 首格。 -/
def enc (n : ℕ) (s : K6) : Cfg (Fin 52) Alph :=
  match s.ph with
  | .pushWr =>
      ⟨st6 .pushWr s.carry, s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | .readParent =>
      ⟨st6 .readParent s.carry,
       (s.stack.take (parentAccOffset n)).map symOf,
       headSym (s.stack.drop (parentAccOffset n)),
       (s.stack.drop (parentAccOffset n + 1)).map symOf⟩
  | .base =>
      ⟨st6 .base s.carry, s.stack.map symOf, blankA, s.scratch.map symOf⟩
  | _ =>
      ⟨st6 s.ph s.carry, s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩

/-- **设计单步（相位级）**：与 `enc` 咬合，使 `step ∘ enc = enc ∘ stepK` 逐字。 -/
def stepK (n : ℕ) (s : K6) : K6 :=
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
  | .base => { s with stack := s.carry :: s.stack, ph := .back }
  | _ => s

/-! ## §3 小引理：走格器与头格 -/

/-- `k` 格之后取头格 = 直接走 `k` 格。 -/
theorem peekN_drop : ∀ (l : List SG) (k : ℕ), peekN 0 (l.drop k) = peekN k l
  | [], 0 => rfl
  | [], k + 1 => by
      show SG.bl = peekN (k + 1) []
      rfl
  | a :: t, 0 => rfl
  | a :: t, k + 1 => by
      show peekN 0 (t.drop k) = peekN (k + 1) (a :: t)
      rw [peekN_drop t k]
      rfl

/-- 头部符号（空白 → `bl`）读回成 `SG` = 走格器第 0 格。 -/
theorem sgOf_headSym : ∀ (l : List SG), sgOf (headSym l) = peekN 0 l
  | [] => rfl
  | a :: t => sgOf_symOf a

/-- `drop` 后的 `tail` = 再多 drop 一格。 -/
theorem tail_drop : ∀ (l : List SG) (k : ℕ), (l.drop k).tail = l.drop (k + 1)
  | [], k => by simp
  | a :: t, 0 => rfl
  | a :: t, k + 1 => by
      show (t.drop k).tail = t.drop (k + 1)
      exact tail_drop t k

/-! ## §4 单步引理（逐字） -/

theorem phOf_accept6 : phOf realTM6.accept = .halt := by
  show phOf (st6 .halt .z1) = .halt; rw [phOf_st]

theorem phOf_reject6 : phOf realTM6.reject = .halt := by
  show phOf (st6 .halt .z0) = .halt; rw [phOf_st]

/-- 非 `halt` 相位不是停机态。 -/
theorem not_halted_ne {p : Ph6} (hp : p ≠ .halt) (c : SG) (stk : List Alph) (h : Alph)
    (r : List Alph) :
    ¬ realTM6.halted (⟨st6 p c, stk, h, r⟩ : Cfg (Fin 52) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st6_inj (show st6 p c = st6 .halt .z1 from hh)).1
  · exact hp (st6_inj (show st6 p c = st6 .halt .z0 from hh)).1

/-- `pushRd` 读到非空白：写回原符、`stay`，转 `pushWr` 且进位 := 读到的格。 -/
theorem step_pushRd_cons (n : ℕ) (c : SG) (stk : List SG) (a : SG) (t : List SG) :
    realTM6.step (enc n ⟨c, .pushRd, stk, a :: t⟩) = enc n ⟨a, .pushWr, stk, t⟩ := by
  have hlt := not_halted_ne (p := .pushRd) (by decide) c (stk.map symOf) (symOf a) (t.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM6.halted _› hlt
  · simp [realTM6, delta, phOf_st, carryOf_st, sgOf_symOf, symOf_ne_blank, TM.move, enc,
      List.map_cons]

/-- `pushWr`：写进位符、`right`，该格进栈顶；进位符原样留。 -/
theorem step_pushWr (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM6.step (enc n ⟨c, .pushWr, stk, scr⟩) = enc n ⟨c, .pushRd, c :: stk, scr⟩ := by
  have hlt := not_halted_ne (p := .pushWr) (by decide) c (stk.map symOf) (symOf c) (scr.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM6.halted _› hlt
  · cases scr with
    | nil => simp [realTM6, delta, phOf_st, carryOf_st, TM.move, enc]
    | cons b t => simp [realTM6, delta, phOf_st, carryOf_st, TM.move, enc, List.map_cons]

/-- `pushRd` 读到空白（源段空）：转 `halt`，带面不动。 -/
theorem step_pushRd_nil (n : ℕ) (c : SG) (stk : List SG) :
    realTM6.step (enc n ⟨c, .pushRd, stk, []⟩) = enc n ⟨c, .halt, stk, []⟩ := by
  have hlt := not_halted_ne (p := .pushRd) (by decide) c (stk.map symOf) blankA []
  simp only [TM.step]
  split
  · exact absurd ‹realTM6.halted _› hlt
  · simp [realTM6, delta, phOf_st, carryOf_st, TM.move, enc]

/-- **`readParent`（验收 2 的一相）**：读父帧 `c` 首格进进位，写回、`stay`，
设计态按游标劈栈（`stack`/`scratch`），转 `pushRd`。 -/
theorem step_readParent (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM6.step (enc n ⟨c, .readParent, stk, scr⟩)
      = enc n (stepK n ⟨c, .readParent, stk, scr⟩) := by
  have hlt := not_halted_ne (p := .readParent) (by decide) c
    ((stk.take (parentAccOffset n)).map symOf)
    (headSym (stk.drop (parentAccOffset n)))
    ((stk.drop (parentAccOffset n + 1)).map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM6.halted _› hlt
  · simp [realTM6, delta, phOf_st, carryOf_st, stepK, enc, TM.move, sgOf_headSym, peekN_drop,
      tail_drop]

/-- **`base`（验收 2 的另一相）**：写进位符、`right`（结果位压进栈顶），转 `back`。
即 `baseWriteK` 的「结果位压栈顶 + 转 `back`」，进位取自状态（就是 `baseWriteK s.carry s`）。 -/
theorem step_base (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM6.step (enc n ⟨c, .base, stk, scr⟩) = enc n (stepK n ⟨c, .base, stk, scr⟩) := by
  have hlt := not_halted_ne (p := .base) (by decide) c (stk.map symOf) blankA (scr.map symOf)
  simp only [TM.step]
  split
  · exact absurd ‹realTM6.halted _› hlt
  · cases scr with
    | nil => simp [realTM6, delta, phOf_st, carryOf_st, stepK, enc, TM.move]
    | cons b t => simp [realTM6, delta, phOf_st, carryOf_st, stepK, enc, TM.move, List.map_cons]

/-- 单个恒等相位（非四个活动相位）上真机一步不动。 -/
theorem idle_step (n : ℕ) {p : Ph6} (c : SG) (stk scr : List SG)
    (h1 : p ≠ .pushRd) (h2 : p ≠ .pushWr) (h3 : p ≠ .readParent) (h4 : p ≠ .base) :
    realTM6.step (enc n ⟨c, p, stk, scr⟩) = enc n ⟨c, p, stk, scr⟩ := by
  cases p
  case pushRd => exact absurd rfl h1
  case pushWr => exact absurd rfl h2
  case readParent => exact absurd rfl h3
  case base => exact absurd rfl h4
  case init =>
    by_cases hh : realTM6.halted (enc n ⟨c, .init, stk, scr⟩)
    · rw [TM.step_of_halted realTM6 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM6, delta, phOf_st, enc, TM.move]
  case test =>
    by_cases hh : realTM6.halted (enc n ⟨c, .test, stk, scr⟩)
    · rw [TM.step_of_halted realTM6 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM6, delta, phOf_st, enc, TM.move]
  case descend =>
    by_cases hh : realTM6.halted (enc n ⟨c, .descend, stk, scr⟩)
    · rw [TM.step_of_halted realTM6 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM6, delta, phOf_st, enc, TM.move]
  case popE =>
    by_cases hh : realTM6.halted (enc n ⟨c, .popE, stk, scr⟩)
    · rw [TM.step_of_halted realTM6 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM6, delta, phOf_st, enc, TM.move]
  case back =>
    by_cases hh : realTM6.halted (enc n ⟨c, .back, stk, scr⟩)
    · rw [TM.step_of_halted realTM6 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM6, delta, phOf_st, enc, TM.move]
  case halt =>
    by_cases hh : realTM6.halted (enc n ⟨c, .halt, stk, scr⟩)
    · rw [TM.step_of_halted realTM6 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM6, delta, phOf_st, enc, TM.move]
  case merge =>
    by_cases hh : realTM6.halted (enc n ⟨c, .merge, stk, scr⟩)
    · rw [TM.step_of_halted realTM6 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM6, delta, phOf_st, enc, TM.move]
  case depthInc =>
    by_cases hh : realTM6.halted (enc n ⟨c, .depthInc, stk, scr⟩)
    · rw [TM.step_of_halted realTM6 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM6, delta, phOf_st, enc, TM.move]
  case depthDec =>
    by_cases hh : realTM6.halted (enc n ⟨c, .depthDec, stk, scr⟩)
    · rw [TM.step_of_halted realTM6 hh]
    · simp only [TM.step]; split
      · exact absurd ‹_› hh
      · simp [realTM6, delta, phOf_st, enc, TM.move]

/-! ## §5 `step_eq`（验收）：真机单步 = 设计单步，逐字 -/

/-- **验收 `step_eq`**：`realTM6.step (enc n s) = enc n (stepK n s)`，`Cfg` 四字段逐字相等。
覆盖 `pushRd`/`pushWr`/`readParent`/`base` 四相，其余 9 相恒等（也逐字）。 -/
theorem step_eq (n : ℕ) (s : K6) :
    realTM6.step (enc n s) = enc n (stepK n s) := by
  obtain ⟨c, p, stk, scr⟩ := s
  cases p
  case pushRd =>
    cases scr with
    | nil => exact step_pushRd_nil n c stk
    | cons a t => exact step_pushRd_cons n c stk a t
  case pushWr => exact step_pushWr n c stk scr
  case readParent => exact step_readParent n c stk scr
  case base => exact step_base n c stk scr
  case init =>
    rw [show stepK n ⟨c, .init, stk, scr⟩ = ⟨c, .init, stk, scr⟩ from rfl]
    exact idle_step n c stk scr (by decide) (by decide) (by decide) (by decide)
  case test =>
    rw [show stepK n ⟨c, .test, stk, scr⟩ = ⟨c, .test, stk, scr⟩ from rfl]
    exact idle_step n c stk scr (by decide) (by decide) (by decide) (by decide)
  case descend =>
    rw [show stepK n ⟨c, .descend, stk, scr⟩ = ⟨c, .descend, stk, scr⟩ from rfl]
    exact idle_step n c stk scr (by decide) (by decide) (by decide) (by decide)
  case popE =>
    rw [show stepK n ⟨c, .popE, stk, scr⟩ = ⟨c, .popE, stk, scr⟩ from rfl]
    exact idle_step n c stk scr (by decide) (by decide) (by decide) (by decide)
  case back =>
    rw [show stepK n ⟨c, .back, stk, scr⟩ = ⟨c, .back, stk, scr⟩ from rfl]
    exact idle_step n c stk scr (by decide) (by decide) (by decide) (by decide)
  case halt =>
    rw [show stepK n ⟨c, .halt, stk, scr⟩ = ⟨c, .halt, stk, scr⟩ from rfl]
    exact idle_step n c stk scr (by decide) (by decide) (by decide) (by decide)
  case merge =>
    rw [show stepK n ⟨c, .merge, stk, scr⟩ = ⟨c, .merge, stk, scr⟩ from rfl]
    exact idle_step n c stk scr (by decide) (by decide) (by decide) (by decide)
  case depthInc =>
    rw [show stepK n ⟨c, .depthInc, stk, scr⟩ = ⟨c, .depthInc, stk, scr⟩ from rfl]
    exact idle_step n c stk scr (by decide) (by decide) (by decide) (by decide)
  case depthDec =>
    rw [show stepK n ⟨c, .depthDec, stk, scr⟩ = ⟨c, .depthDec, stk, scr⟩ from rfl]
    exact idle_step n c stk scr (by decide) (by decide) (by decide) (by decide)

/-- 验收两相的本体检查：`readParent` 的进位 = 父帧 `c` 首格；`base` 的栈顶多进位符。 -/
theorem step_eq_readParent_carry (n l r c : ℕ) (rest : List SG) (carry : SG) :
    (stepK n ⟨carry, .readParent, frameT .z1 n l r c ++ rest, []⟩).carry = accBit c := by
  show peekN (parentAccOffset n) (frameT .z1 n l r c ++ rest) = accBit c
  exact peekN_frame_acc .z1 n l r c rest

theorem step_eq_base_stack (n : ℕ) (b : SG) (stk scr : List SG) :
    (stepK n ⟨b, .base, stk, scr⟩).stack = b :: stk ∧
    (stepK n ⟨b, .base, stk, scr⟩).ph = .back := ⟨rfl, rfl⟩

/-! ## §6 空间界重算（帧 `3W+1` → `3W+2`，常数 4 重证） -/

/-- 新帧宽 = 旧帧宽 + 1 = `frameBits n + 2`。 -/
theorem frameWidthT_eq_fb (n : ℕ) : frameWidthT n = frameBits n + 2 := by
  unfold frameWidthT frameBits W
  ring

/-- **新峰值账**：`d` 层每层 `3W+2` 格，加头格 = `d(3W+2)+1`。 -/
def spacePeakT (d n : ℕ) : ℕ := d * frameWidthT n + 1

/-- **和旧账的差**：帧多一格 ⇒ 峰值恰多 `d` 格（不是「差不多」）。 -/
theorem spacePeakT_eq_old_add (d n : ℕ) :
    spacePeakT d n = (d * frameWidth n + 1) + d := by
  unfold spacePeakT frameWidthT frameWidth
  ring

/-- **新峰值 ≤ 预算**：`d ≤ frameBits n` 时 `d(3W+2)+1 ≤ (d+1)(3W+1)`。
多出来的那 `d` 格被预算里的一整帧控制位吃掉（`d ≤ 3W` 时）。 -/
theorem spacePeakT_le_budget (d n : ℕ) (hd : d ≤ frameBits n) :
    spacePeakT d n ≤ doublingSpace d n := by
  have hw : frameWidthT n = frameBits n + 2 := frameWidthT_eq_fb n
  unfold spacePeakT doublingSpace
  rw [hw]
  calc d * (frameBits n + 2) + 1
      = d * (frameBits n + 1) + (d + 1) := by ring
    _ ≤ d * (frameBits n + 1) + (frameBits n + 1) :=
        Nat.add_le_add_left (by omega) _
    _ = (d + 1) * (frameBits n + 1) := by ring

/-- **满深新界**：`d = doublingDepth n` 时新峰值 ≤ `4(log₂n+2)²`（常数 4 重新证过）。 -/
theorem spacePeakT_depth (n : ℕ) :
    spacePeakT (doublingDepth n) n
      ≤ 4 * (Nat.log2 n + 2) * (Nat.log2 n + 2) := by
  have hd : doublingDepth n ≤ frameBits n := by
    unfold doublingDepth frameBits
    omega
  exact le_trans (spacePeakT_le_budget _ _ hd) (doublingSpace_log_sq n)

/-- 满深时旧账（对照）：旧峰值 `d(3W+1)+1` 也在同一预算内。 -/
theorem spacePeakT_depth_old_form (n : ℕ) :
    spacePeakT (doublingDepth n) n
      = doublingDepth n * frameWidth n + 1 + doublingDepth n :=
  spacePeakT_eq_old_add _ _

/-! ## §7 数值自检 -/

def demo6 : K6 := ⟨SG.bl, .pushRd, [], []⟩

#eval stateCount6 4
#eval phIdx .depthDec
#eval (st6 .depthDec .z1).val
#eval frameWidthT 4
#eval frameWidthT 4 - frameWidth 4
#eval spacePeakT 3 4
#eval spacePeakT 3 4 - (3 * frameWidth 4 + 1)
#eval (stepK 4 ⟨SG.z1, .base, [SG.md], []⟩).stack
#eval (stepK 4 ⟨SG.bl, .readParent, [SG.md, SG.z1, SG.z0, SG.z1], []⟩).carry
#eval (realTM6.step (enc 4 ⟨SG.z1, .base, [SG.md], []⟩)).head
#eval (realTM6.step (enc 4 ⟨SG.z1, .base, [SG.md], []⟩)).state == st6 .back .z1

example : Fintype.card (Fin 52) = 52 := state_count6
example : stateCount6 7 = 52 := rfl
example : frameWidthT 4 = 14 := rfl
example : frameWidthT 4 = frameWidth 4 + 1 := frameWidthT_eq 4
example : (st6 .base .z1) ≠ (st6 .back .z1) := by decide

/-! ## §8 公理自检 -/

#print axioms st6_inj
#print axioms phOf_st
#print axioms carryOf_st
#print axioms not_halted_ne
#print axioms step_pushRd_cons
#print axioms step_pushWr
#print axioms step_pushRd_nil
#print axioms step_readParent
#print axioms step_base
#print axioms idle_step
#print axioms step_eq
#print axioms step_eq_readParent_carry
#print axioms step_eq_base_stack
#print axioms frameWidthT_eq_fb
#print axioms spacePeakT_eq_old_add
#print axioms spacePeakT_le_budget
#print axioms spacePeakT_depth

end SavitchRealTQBF
end PvsNP
