/-
# L7eb · 补 `popE` / `back` 的真机器相位（一步擦不掉 ⇒ 两相）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 为什么一步擦不掉（先把话说死）

单带一步只能做两件事之一：把**当前头格**改写成某个新符号，然后原地 / 左 / 右挪一格。
擦栈顶要求「`left` 少一格、头格不动」，这不属于上面两类：

* 若「写空白 + `stay`」：空白格仍留在 `left[0]`。下回想让它出 `left` 只能再动头，
  届时要么把头推进栈、要么把空白推进 `left`——都不能与 `eraseStep` 的单步格局逐字相等。
* 若「写空白 + `left`」：被擦格被推进 `right`、旧头格被搬成新头格，`right` 多一格，
  同样逐字不等。

所以**必须分两相**，把「被擦的那一格」交给头格吸收：

1. `popRd`：头格就在栈顶格上，读进进位符、把该格写成空白、`stay`。
   这一步之后被擦格**变成头格**，不再属于 `left` —— 栈真的少了一格。
2. `popMv`：把头格写成进位符（它现在是「父帧恢复位」那一格），转 `back`。

两真步之后：`left` 恰少一格、`scratch` 一格不动、进位符 = 被擦掉的栈顶符号，
与设计层 `eraseStep` 的**栈面效果逐字一致**（`pop_two_run` / `pop_two_stack_erase`）。

## 状态数（字面）

`popE` 拆成 `popRd` / `popMv`：相位 `8 → 9`，乘 4 个进位符 = **36**（`Fin 36`）。
不随 `n` 变：`stateCount2_eq`（`rfl`）/ `stateCount2_indep`（`rfl`）。
-/

import PvsNP.SavitchRealTM

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchRealTMPop

open SavitchStackTM SavitchNoPend SavitchRealTM

/-! ## §1 相位：9 个（`popE` 拆 `popRd` / `popMv`） -/

inductive Ph2
  | init | test | pushRd | pushWr | descend | popRd | popMv | back | halt
  deriving DecidableEq, Repr

def phIdx2 : Ph2 → ℕ
  | .init => 0 | .test => 1 | .pushRd => 2 | .pushWr => 3
  | .descend => 4 | .popRd => 5 | .popMv => 6 | .back => 7 | .halt => 8

def phOfNat2 : ℕ → Ph2
  | 0 => .init | 1 => .test | 2 => .pushRd | 3 => .pushWr
  | 4 => .descend | 5 => .popRd | 6 => .popMv | 7 => .back | _ => .halt

theorem phIdx2_lt (p : Ph2) : phIdx2 p < 9 := by cases p <;> decide
theorem phOfNat2_phIdx2 (p : Ph2) : phOfNat2 (phIdx2 p) = p := by cases p <;> rfl

/-! ## §2 状态 `Fin 36` = 相位(9) × 进位符(4)，字面写死 -/

/-- **状态字面 `Fin 36`**：`相位 * 4 + 进位符`。 -/
def st2 (p : Ph2) (c : SG) : Fin 36 :=
  ⟨phIdx2 p * 4 + carryIdx c, by
    have h1 := phIdx2_lt p; have h2 := carryIdx_lt c; omega⟩

theorem st2_val (p : Ph2) (c : SG) : (st2 p c).val = phIdx2 p * 4 + carryIdx c := rfl

def phOf2 (q : Fin 36) : Ph2 := phOfNat2 (q.val / 4)
def carryOf2 (q : Fin 36) : SG := carryOfNat (q.val % 4)

theorem phOf2_st (p : Ph2) (c : SG) : phOf2 (st2 p c) = p := by
  unfold phOf2
  rw [st2_val]
  have h1 := phIdx2_lt p; have h2 := carryIdx_lt c
  have hd : (phIdx2 p * 4 + carryIdx c) / 4 = phIdx2 p := by omega
  rw [hd, phOfNat2_phIdx2]

theorem carryOf2_st (p : Ph2) (c : SG) : carryOf2 (st2 p c) = c := by
  unfold carryOf2
  rw [st2_val]
  have h1 := phIdx2_lt p; have h2 := carryIdx_lt c
  have hm : (phIdx2 p * 4 + carryIdx c) % 4 = carryIdx c := by omega
  rw [hm, carryOfNat_carryIdx]

/-- 36 个状态两两不同。 -/
theorem st2_inj {p p' : Ph2} {c c' : SG} (h : st2 p c = st2 p' c') : p = p' ∧ c = c' := by
  have hp := congrArg phOf2 h
  have hc := congrArg carryOf2 h
  rw [phOf2_st, phOf2_st] at hp
  rw [carryOf2_st, carryOf2_st] at hc
  exact ⟨hp, hc⟩

/-- 相位个数：9，写成 `n` 的函数但证与 `n` 无关。 -/
def phaseCount2 (_n : ℕ) : ℕ := 9
theorem phaseCount2_eq (n : ℕ) : phaseCount2 n = 9 := rfl
theorem phaseCount2_indep (n m : ℕ) : phaseCount2 n = phaseCount2 m := rfl

/-- 状态个数 = 9 × 4 = 36。 -/
def stateCount2 (_n : ℕ) : ℕ := 9 * 4
theorem stateCount2_eq (n : ℕ) : stateCount2 n = 36 := rfl
theorem stateCount2_indep (n m : ℕ) : stateCount2 n = stateCount2 m := rfl

/-- 状态数就是字面 `36`（比 L7ea 的 32 多 4：多一个相位乘 4 个进位符）。 -/
theorem state_count2 : Fintype.card (Fin 36) = 36 := Fintype.card_fin 36

theorem state_diff : Fintype.card (Fin 36) = Fintype.card (Fin 32) + 4 := by
  rw [state_count2, SavitchRealTM.state_count]

/-! ## §3 设计层 `K2`（同 `K`，相位换成 `Ph2`）与设计步骤 -/

structure K2 where
  carry : SG
  ph : Ph2
  stack : List SG
  scratch : List SG
  deriving DecidableEq, Repr

def spaceOfK2 (s : K2) : ℕ := s.stack.length + 1 + s.scratch.length

/-- 栈顶符号（空栈给 `.bl`）。 -/
def topSym : List SG → SG
  | [] => .bl
  | a :: _ => a

theorem sgOf_headSym (l : List SG) : sgOf (headSym l) = topSym l := by
  cases l with
  | nil => rfl
  | cons a t => exact sgOf_symOf a

theorem sgOf_blankA : sgOf blankA = .bl := rfl

/-- `popRd` 相：读栈顶进进位符，栈顶出栈，转 `popMv`（头上那格已被写成空白）。 -/
def popStep (s : K2) : K2 :=
  { s with carry := topSym s.stack, stack := s.stack.tail, ph := .popMv }

/-- `popMv` 相：头格写成进位符（父帧恢复位），转 `back`。 -/
def popMvStep (s : K2) : K2 := { s with ph := .back }

/-- 设计层的「擦一格」（`K2` 版；对应 `SavitchNoPend.eraseStep`）。 -/
def eraseStep2 (s : K2) : K2 := { s with stack := s.stack.drop 1 }

/-- `back` 相：只把 **1 比特** 装回进位符。 -/
def backStep2 (b : SG) (s : K2) : K2 := { s with carry := b }

theorem pop_two_ph (s : K2) : (popMvStep (popStep s)).ph = .back := rfl
theorem pop_two_carry (s : K2) : (popMvStep (popStep s)).carry = topSym s.stack := rfl
theorem pop_two_scratch (s : K2) : (popMvStep (popStep s)).scratch = s.scratch := rfl

/-- 两相跑完，栈面 = 没了一格，与 `eraseStep2` 的栈面**逐字一致**。 -/
theorem pop_two_stack (s : K2) :
    (popMvStep (popStep s)).stack = (eraseStep2 s).stack := by
  obtain ⟨c, ph, stk, scr⟩ := s
  cases stk <;> rfl

/-- `back` 相位只动进位符、不动带面两段。 -/
theorem back_step_stack (b : SG) (s : K2) : (backStep2 b s).stack = s.stack := rfl
theorem back_step_scratch (b : SG) (s : K2) : (backStep2 b s).scratch = s.scratch := rfl

/-- `back` 只带 1 比特：入口给 `z0`/`z1`，出口还是这二选一，状态不长。 -/
theorem back_one_bit (b : SG) (hb : b = SG.z0 ∨ b = SG.z1) (s : K2) :
    (backStep2 b s).carry = SG.z0 ∨ (backStep2 b s).carry = SG.z1 := by
  rw [backStep2]; simpa using hb

/-! ## §4 δ 表（逐相位；无任何 `na/nq'/na'` 参数入口） -/

/-- δ：读 `g`、在状态 `q` 上的一步。

* `pushRd` / `pushWr`：同 `L7ea`（压帧两相）。
* `popRd`：写空白、`stay`（被擦格成为头格），进位符 := 读到的符号，转 `popMv`。
* `popMv`：把头格写成进位符、`stay`，转 `back`（`back` 需要的 1 比特由此落到带上）。
* `back`：读那一格进进位符、写回、`stay`（状态维度 ×4 就是为这个 1 比特留的）。
* 其余：恒等。 -/
def delta (q : Fin 36) (g : Alph) : Fin 36 × Alph × Dir :=
  match phOf2 q with
  | .pushRd =>
      if g = blankA then (st2 .halt (carryOf2 q), g, .stay)
      else (st2 .pushWr (sgOf g), g, .stay)
  | .pushWr => (st2 .pushRd (carryOf2 q), symOf (carryOf2 q), .right)
  | .popRd => (st2 .popMv (sgOf g), blankA, .stay)
  | .popMv => (st2 .back (carryOf2 q), symOf (carryOf2 q), .stay)
  | .back => (st2 .back (sgOf g), g, .stay)
  | _ => (q, g, .stay)

/-- **真机器 `realTM2`**：`Fin 36` 状态、`Fin 5` 字母表。 -/
def realTM2 : TM (Fin 36) Alph where
  start := st2 .init .bl
  accept := st2 .halt .z1
  reject := st2 .halt .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta

/-! ## §5 编码（逐相位，见文件头） -/

/-- 相位相关编码。`popRd` 把头放在栈顶格上，`popMv` 的头格是空白（被吸收的擦格），
`back` 的头格放 1 比特（= 当前进位符），其余沿用 `L7ea` 的排法。 -/
def enc (s : K2) : Cfg (Fin 36) Alph :=
  match s.ph with
  | .pushWr => ⟨st2 .pushWr s.carry, s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | .popRd =>
      ⟨st2 .popRd s.carry, s.stack.tail.map symOf, headSym s.stack, s.scratch.map symOf⟩
  | .popMv => ⟨st2 .popMv s.carry, s.stack.map symOf, blankA, s.scratch.map symOf⟩
  | .back => ⟨st2 .back s.carry, s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | _ =>
      ⟨st2 s.ph s.carry, s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩

/-- `back` 相位的**入口**格局：带上那一格放着要装回的 1 比特 `b`，状态里的进位符还是旧值。 -/
def encBack (c b : SG) (stk scr : List SG) : Cfg (Fin 36) Alph :=
  ⟨st2 .back c, stk.map symOf, symOf b, scr.map symOf⟩

/-- 非 `halt` 相位绝不落在停机态（`st2` 单射）。 -/
theorem not_halted_of_ph {p : Ph2} (hp : p ≠ .halt)
    (c : SG) (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM2.halted ⟨st2 p c, l, a, r⟩ := by
  intro hh
  rcases hh with hh | hh
  · have h' : st2 p c = st2 .halt .z1 := hh
    exact hp (st2_inj h').1
  · have h' : st2 p c = st2 .halt .z0 := hh
    exact hp (st2_inj h').1

/-! ## §6 单步引理（逐字） -/

/-- **验收 `step_eq_pop`**：`popRd` 相一步 = 设计 `popStep`，`Cfg` 四字段逐字。

`stk = a :: t`：头格 `symOf a` 写空白、`stay` ⇒ 左带 `t`、头格空白、右带 `scr`，
正是 `enc ⟨a, .popMv, t, scr⟩`；`stk = []`：头格空白写空白，进位符 `.bl`，同样逐字。 -/
theorem step_eq_pop (s : K2) (h : s.ph = .popRd) :
    realTM2.step (enc s) = enc (popStep s) := by
  obtain ⟨c, ph, stk, scr⟩ := s
  cases ph
  case popRd =>
    simp only [TM.step]
    split
    · exfalso
      exact not_halted_of_ph (p := .popRd) (by decide) c (stk.tail.map symOf)
        (headSym stk) (scr.map symOf) ‹_›
    · cases stk with
      | nil =>
          simp [realTM2, delta, phOf2_st, carryOf2_st, sgOf_blankA, TM.move,
            enc, popStep, topSym]
      | cons a t =>
          simp [realTM2, delta, phOf2_st, carryOf2_st, sgOf_symOf, TM.move,
            enc, popStep, topSym]
  all_goals (simp at h)

/-- `popMv` 相一步 = 设计 `popMvStep`：头格空白写成进位符、转 `back`，逐字。 -/
theorem step_eq_popMv (s : K2) (h : s.ph = .popMv) :
    realTM2.step (enc s) = enc (popMvStep s) := by
  obtain ⟨c, ph, stk, scr⟩ := s
  cases ph
  case popMv =>
    simp only [TM.step]
    split
    · exfalso
      exact not_halted_of_ph (p := .popMv) (by decide) c (stk.map symOf) blankA
        (scr.map symOf) ‹_›
    · simp [realTM2, delta, phOf2_st, carryOf2_st, TM.move, enc, popMvStep]
  all_goals (simp at h)

/-- **`step_eq_back`**：`back` 相一步把带上那 1 比特读进进位符（写回原格、`stay`），
与设计 `backStep2 b` 逐字；`b` 只允许 `z0`/`z1`（`back_one_bit`）。 -/
theorem step_eq_back (c b : SG) (hb : b = SG.z0 ∨ b = SG.z1) (stk scr : List SG) :
    realTM2.step (encBack c b stk scr) = enc (backStep2 b ⟨c, .back, stk, scr⟩) := by
  simp only [TM.step]
  split
  · exfalso
    exact not_halted_of_ph (p := .back) (by decide) c (stk.map symOf) (symOf b)
      (scr.map symOf) ‹_›
  · simp [realTM2, delta, phOf2_st, carryOf2_st, sgOf_symOf, TM.move, enc,
      encBack, backStep2]

/-! ## §7 两相合成：一次「擦」= 两真步 -/

/-- 两真步 = `popMvStep ∘ popStep`（设计层的整次擦除）。 -/
theorem pop_two_run (s : K2) (h : s.ph = .popRd) :
    realTM2.run 2 (enc s) = enc (popMvStep (popStep s)) := by
  change realTM2.step (realTM2.step (enc s)) = enc (popMvStep (popStep s))
  rw [step_eq_pop s h]
  exact step_eq_popMv (popStep s) rfl

/-- 两真步之后：`left` 恰少一格、`right` = 原 scratch、进位符 = 被擦的栈顶。 -/
theorem pop_two_stack_erase (s : K2) (h : s.ph = .popRd) :
    (realTM2.run 2 (enc s)).left = s.stack.tail.map symOf ∧
    (realTM2.run 2 (enc s)).right = s.scratch.map symOf ∧
    (realTM2.run 2 (enc s)).head = symOf (topSym s.stack) := by
  rw [pop_two_run s h]
  refine ⟨?_, ?_, ?_⟩
  · simp [enc, popMvStep, popStep]
  · simp [enc, popMvStep, popStep]
  · simp [enc, popMvStep, popStep]

/-- 带格总数在两相后不变：被擦格并进了头格（单带不能凭空删格，这正是要两相的原因）。 -/
theorem pop_two_space (s : K2) (h : s.ph = .popRd) :
    (realTM2.run 2 (enc s)).left.length + 1 + (realTM2.run 2 (enc s)).right.length
      = s.stack.tail.length + 1 + s.scratch.length := by
  obtain ⟨h1, h2, _⟩ := pop_two_stack_erase s h
  rw [h1, h2]
  simp

/-! ## §8 自检与公理 -/

example : Fintype.card (Fin 36) = 36 := state_count2
example : phIdx2 .popRd = 5 := rfl
example : phIdx2 .popMv = 6 := rfl
example : (st2 .popRd .bl) ≠ (st2 .popMv .bl) := by decide
example : (st2 .halt .z1) ≠ (st2 .halt .z0) := by decide

#print axioms phOf2_st
#print axioms carryOf2_st
#print axioms st2_inj
#print axioms stateCount2_indep
#print axioms pop_two_stack
#print axioms step_eq_pop
#print axioms step_eq_popMv
#print axioms step_eq_back
#print axioms pop_two_run
#print axioms pop_two_stack_erase

end SavitchRealTMPop
end PvsNP
