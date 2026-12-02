/-
# L7ea · 造真机器：`Fin 32` 状态的 `TM` 实例（δ 表逐项写死）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`。

## 交付

1. `realTM : TM (Fin 32) Alph`：状态 = 相位 × 进位符 = `8 × 4 = 32`（字面 `32`），
   字母表 `Alph = Fin 5`（4 个 `SG` + 空白）。
2. `step_eq`：**真机器的单步 = 设计单步逐字**。不是「等价」，是 `Cfg` 逐字段相等：
   `realTM.step (enc s) = enc (copyStep s)`（`s.ph ∈ {pushRd, pushWr}`）。
   其余相位设计单步就是恒等，`step_eq_idle` 给逐字恒等。
3. `run_eq`：跑 `2·frameWidth n` 步 = `pushNoPend`，`pushNoPend_run` 的结论原样搬过来。

## 编码的关键（为什么单步能对上）

单带一步只能碰一格：要么「读并在原地写回」（`stay`），要么「写并右移一格」。
设计 `copyStep` 的两步恰是这两种动作，靠**相位相关编码**咬合：

| 相位 | `enc` 的带面 | 真机这一步 |
|---|---|---|
| `pushRd` | 左=`stack`，头=`scratch` 头格，右=`scratch` 尾 | 读头写回、`stay`；进位符 := 读到的那格 |
| `pushWr` | 左=`stack`，头=**进位符**，右=`scratch` | 写进位符、`right`（该格压进栈顶） |

`pushRd` 只读不动，`pushWr` 写并把头格压进左带；两种编码在转移处逐字咬合
（`step_pushRd_cons` / `step_pushWr`），栈面/源段/进位符一步不差。

## 未完成（诚实标注）

`popE`（擦栈顶）在单带上**一步擦不掉**：左移会把被擦格搬进头格、旧头格塞进右带，
无法与 `eraseStep` 的单步逐字对齐。故 `popE`/`back` 相位在 δ 表里按恒等写入并标 TODO。
按卡片第 4 条，压帧两类（`pushRd`/`pushWr`）已全交付。
-/

import PvsNP.SavitchNoPend

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchRealTM

open SavitchStackTM SavitchNoPend

/-! ## §1 字母表：4 个 `SG` 值 + 空白 -/

/-- 带字母表 `Fin 5`：`0..3` = `SG`，`4` = 空白。 -/
abbrev Alph : Type := Fin 5

/-- `SG` → 带符号。 -/
def symOf : SG → Alph
  | .bl => 0
  | .md => 1
  | .z0 => 2
  | .z1 => 3

/-- 带符号 → `SG`（`4` 送 `.bl`，入口处不用）。 -/
def sgOf : Alph → SG
  | ⟨0, _⟩ => .bl
  | ⟨1, _⟩ => .md
  | ⟨2, _⟩ => .z0
  | ⟨3, _⟩ => .z1
  | ⟨_, _⟩ => .bl

/-- 空白符号。 -/
def blankA : Alph := 4

theorem sgOf_symOf (a : SG) : sgOf (symOf a) = a := by cases a <;> rfl

theorem symOf_inj : Function.Injective symOf := by
  intro a b h; cases a <;> cases b <;> simp_all [symOf]

theorem symOf_ne_blank (a : SG) : symOf a ≠ blankA := by cases a <;> decide

/-- 段头格（空段给空白）。 -/
def headSym : List SG → Alph
  | [] => blankA
  | a :: _ => symOf a

@[simp] theorem headSym_cons (a : SG) (t : List SG) : headSym (a :: t) = symOf a := rfl
@[simp] theorem headSym_nil : headSym [] = blankA := rfl

/-! ## §2 状态 `Fin 32` = 相位 × 进位符 -/

/-- 相位编号（8 个）。 -/
def phIdx : Ph → ℕ
  | .init => 0 | .test => 1 | .pushRd => 2 | .pushWr => 3
  | .descend => 4 | .popE => 5 | .back => 6 | .halt => 7

/-- 进位符编号（4 个）。 -/
def carryIdx : SG → ℕ
  | .bl => 0 | .md => 1 | .z0 => 2 | .z1 => 3

/-- 编号 → 相位。 -/
def phOfNat : ℕ → Ph
  | 0 => .init | 1 => .test | 2 => .pushRd | 3 => .pushWr
  | 4 => .descend | 5 => .popE | 6 => .back | _ => .halt

/-- 编号 → 进位符。 -/
def carryOfNat : ℕ → SG
  | 0 => .bl | 1 => .md | 2 => .z0 | _ => .z1

theorem phIdx_lt (p : Ph) : phIdx p < 8 := by cases p <;> decide
theorem carryIdx_lt (c : SG) : carryIdx c < 4 := by cases c <;> decide
theorem phOfNat_phIdx (p : Ph) : phOfNat (phIdx p) = p := by cases p <;> rfl
theorem carryOfNat_carryIdx (c : SG) : carryOfNat (carryIdx c) = c := by cases c <;> rfl

/-- **状态字面写死 `Fin 32`**：`相位 * 4 + 进位符`。 -/
def st (p : Ph) (c : SG) : Fin 32 :=
  ⟨phIdx p * 4 + carryIdx c, by
    have h1 := phIdx_lt p; have h2 := carryIdx_lt c; omega⟩

theorem st_val (p : Ph) (c : SG) : (st p c).val = phIdx p * 4 + carryIdx c := rfl

/-- 状态 → 相位。 -/
def phOf (q : Fin 32) : Ph := phOfNat (q.val / 4)

/-- 状态 → 进位符。 -/
def carryOf (q : Fin 32) : SG := carryOfNat (q.val % 4)

theorem phOf_st (p c) : phOf (st p c) = p := by
  unfold phOf
  rw [st_val]
  have h1 := phIdx_lt p; have h2 := carryIdx_lt c
  have hd : (phIdx p * 4 + carryIdx c) / 4 = phIdx p := by omega
  rw [hd, phOfNat_phIdx]

theorem carryOf_st (p c) : carryOf (st p c) = c := by
  unfold carryOf
  rw [st_val]
  have h1 := phIdx_lt p; have h2 := carryIdx_lt c
  have hm : (phIdx p * 4 + carryIdx c) % 4 = carryIdx c := by omega
  rw [hm, carryOfNat_carryIdx]

/-- 32 个状态两两不同（相位/进位符编号决定）。 -/
theorem st_inj {p p' : Ph} {c c' : SG} (h : st p c = st p' c') : p = p' ∧ c = c' := by
  have hp := congrArg phOf h
  have hc := congrArg carryOf h
  rw [phOf_st, phOf_st] at hp
  rw [carryOf_st, carryOf_st] at hc
  exact ⟨hp, hc⟩

/-- 状态数就是字面 `32`。 -/
theorem state_count : Fintype.card (Fin 32) = 32 := Fintype.card_fin 32

/-- 32 个状态全在「相位 × 进位符」表里（接 `SavitchNoPend.every_state_mem`）。 -/
theorem st_every_state_mem (p : Ph) (c : SG) : (p, c) ∈ phaseList.product carryList :=
  every_state_mem p c

/-! ## §3 δ 表（逐相位，进位符由状态字给出） -/

/-- δ：读 `g`、在状态 `q` 上的一步。

* `pushRd`：读到非空白 ⇒ 记进位符（转 `pushWr` 状态），**写回原符、`stay`**（只读一步）；
  读到空白（源段已空）⇒ 转 `halt`。
* `pushWr`：**写进位符、`right`**（把该格压进左带栈顶），回 `pushRd`。
* 其余相位：恒等（`stay` 写回原符）——其中 `popE`/`back` 标 TODO。 -/
def delta (q : Fin 32) (g : Alph) : Fin 32 × Alph × Dir :=
  match phOf q with
  | .pushRd =>
      if g = blankA then (st .halt (carryOf q), g, .stay)
      else (st .pushWr (sgOf g), g, .stay)
  | .pushWr => (st .pushRd (carryOf q), symOf (carryOf q), .right)
  | _ => (q, g, .stay)

/-- **真机器**：`Fin 32` 状态、`Fin 5` 字母表。 -/
def realTM : TM (Fin 32) Alph where
  start := st .init .bl
  accept := st .halt .z1
  reject := st .halt .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta

/-! ## §4 编码：`K` → 真机格局 -/

/-- 相位相关的编码（见文件头表格）。 -/
def enc (s : K) : Cfg (Fin 32) Alph :=
  match s.ph with
  | .pushWr =>
      ⟨st .pushWr s.carry, s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | _ =>
      ⟨st s.ph s.carry, s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩

/-! ## §5 单步引理（逐字） -/

theorem phOf_accept : phOf realTM.accept = .halt := by
  show phOf (st .halt .z1) = .halt; rw [phOf_st]

theorem phOf_reject : phOf realTM.reject = .halt := by
  show phOf (st .halt .z0) = .halt; rw [phOf_st]

theorem not_halted_pushRd (c : SG) (stk : List SG) (h : Alph) (r : List SG) :
    ¬ realTM.halted ⟨st .pushRd c, stk.map symOf, h, r.map symOf⟩ := by
  intro hh
  have key : ∀ q : Fin 32,
      (⟨st .pushRd c, stk.map symOf, h, r.map symOf⟩ : Cfg (Fin 32) Alph).state = q →
      phOf q = .halt → False := by
    intro q hq hph
    rw [← hq, phOf_st] at hph
    exact absurd hph (by decide)
  rcases hh with hh | hh
  · exact key _ hh phOf_accept
  · exact key _ hh phOf_reject

theorem not_halted_pushWr (c : SG) (stk : List SG) (h : Alph) (r : List SG) :
    ¬ realTM.halted ⟨st .pushWr c, stk.map symOf, h, r.map symOf⟩ := by
  intro hh
  have key : ∀ q : Fin 32,
      (⟨st .pushWr c, stk.map symOf, h, r.map symOf⟩ : Cfg (Fin 32) Alph).state = q →
      phOf q = .halt → False := by
    intro q hq hph
    rw [← hq, phOf_st] at hph
    exact absurd hph (by decide)
  rcases hh with hh | hh
  · exact key _ hh phOf_accept
  · exact key _ hh phOf_reject

/-- `pushRd` 读到非空白：写回原符、`stay`，状态转 `pushWr` 且进位符 := 读到的格。 -/
theorem step_pushRd_cons (c : SG) (stk : List SG) (a : SG) (t : List SG) :
    realTM.step ⟨st .pushRd c, stk.map symOf, symOf a, t.map symOf⟩
      = enc ⟨a, .pushWr, stk, t⟩ := by
  have hlt := not_halted_pushRd c stk (symOf a) t
  simp only [TM.step]
  split
  · exfalso; exact hlt ‹_›
  · simp [realTM, delta, phOf_st, carryOf_st, sgOf_symOf, symOf_ne_blank,
      TM.move, enc, List.map_cons]

/-- `pushWr`：写进位符、`right`，该格进栈顶；进位符原样留。 -/
theorem step_pushWr (c : SG) (stk : List SG) (scr : List SG) :
    realTM.step ⟨st .pushWr c, stk.map symOf, symOf c, scr.map symOf⟩
      = enc ⟨c, .pushRd, c :: stk, scr⟩ := by
  have hlt := not_halted_pushWr c stk (symOf c) scr
  simp only [TM.step]
  split
  · exfalso; exact hlt ‹_›
  · cases scr with
    | nil => simp [realTM, delta, phOf_st, carryOf_st, TM.move, enc]
    | cons b t' => simp [realTM, delta, phOf_st, carryOf_st, TM.move, enc, List.map_cons]

/-- `pushRd` 读到空白（源段空）：转 `halt`，带面不动。 -/
theorem step_pushRd_nil (c : SG) (stk : List SG) :
    realTM.step ⟨st .pushRd c, stk.map symOf, blankA, []⟩
      = enc ⟨c, .halt, stk, []⟩ := by
  by_cases hh : realTM.halted ⟨st .pushRd c, stk.map symOf, blankA, []⟩
  · exact absurd hh (not_halted_pushRd c stk blankA [])
  · simp only [TM.step]
    split
    · exfalso; exact hh ‹_›
    · simp [realTM, delta, phOf_st, carryOf_st, TM.move, enc]

/-- 单个恒等相位（非 pushRd/pushWr）上真机一步不动。 -/
theorem idle_step {p : Ph} (c : SG) (stk scr : List SG) (hp : p ≠ .pushRd) (hp2 : p ≠ .pushWr) :
    realTM.step (enc ⟨c, p, stk, scr⟩) = enc ⟨c, p, stk, scr⟩ := by
  cases p
  case pushRd => exact absurd rfl hp
  case pushWr => exact absurd rfl hp2
  case init =>
    by_cases hh : realTM.halted (enc ⟨c, .init, stk, scr⟩)
    · rw [TM.step_of_halted realTM hh]
    · simp only [TM.step]
      split
      · exfalso; exact hh ‹_›
      · simp [realTM, delta, phOf_st, enc, TM.move]
  case test =>
    by_cases hh : realTM.halted (enc ⟨c, .test, stk, scr⟩)
    · rw [TM.step_of_halted realTM hh]
    · simp only [TM.step]
      split
      · exfalso; exact hh ‹_›
      · simp [realTM, delta, phOf_st, enc, TM.move]
  case descend =>
    by_cases hh : realTM.halted (enc ⟨c, .descend, stk, scr⟩)
    · rw [TM.step_of_halted realTM hh]
    · simp only [TM.step]
      split
      · exfalso; exact hh ‹_›
      · simp [realTM, delta, phOf_st, enc, TM.move]
  case popE =>
    by_cases hh : realTM.halted (enc ⟨c, .popE, stk, scr⟩)
    · rw [TM.step_of_halted realTM hh]
    · simp only [TM.step]
      split
      · exfalso; exact hh ‹_›
      · simp [realTM, delta, phOf_st, enc, TM.move]
  case back =>
    by_cases hh : realTM.halted (enc ⟨c, .back, stk, scr⟩)
    · rw [TM.step_of_halted realTM hh]
    · simp only [TM.step]
      split
      · exfalso; exact hh ‹_›
      · simp [realTM, delta, phOf_st, enc, TM.move]
  case halt =>
    by_cases hh : realTM.halted (enc ⟨c, .halt, stk, scr⟩)
    · rw [TM.step_of_halted realTM hh]
    · simp only [TM.step]
      split
      · exfalso; exact hh ‹_›
      · simp [realTM, delta, phOf_st, enc, TM.move]

/-- 恒等相位（`init/test/descend/back/halt/popE`）：设计单步就是恒等，真机一步也不动。 -/
theorem step_idle (s : K) (h : s.ph ≠ .pushRd) (h2 : s.ph ≠ .pushWr) :
    realTM.step (enc s) = enc s := by
  obtain ⟨c, ph, stk, scr⟩ := s
  cases ph
  case pushRd => exact absurd rfl h
  case pushWr => exact absurd rfl h2
  case init => exact idle_step c stk scr (by simp) (by simp)
  case test => exact idle_step c stk scr (by simp) (by simp)
  case descend => exact idle_step c stk scr (by simp) (by simp)
  case popE => exact idle_step c stk scr (by simp) (by simp)
  case back => exact idle_step c stk scr (by simp) (by simp)
  case halt => exact idle_step c stk scr (by simp) (by simp)

/-! ## §6 `step_eq`（验收）：真机器单步 = 设计单步，逐字 -/

/-- 恒等相位也逐字对上（`copyStep` 的 `_ => s` 分支）。 -/
theorem step_eq_idle (s : K) (h : s.ph ≠ .pushRd) (h2 : s.ph ≠ .pushWr) :
    realTM.step (enc s) = enc (copyStep s) := by
  obtain ⟨c, ph, stk, scr⟩ := s
  cases ph
  case pushRd => exact absurd rfl h
  case pushWr => exact absurd rfl h2
  case init => exact step_idle _ (by simp) (by simp)
  case test => exact step_idle _ (by simp) (by simp)
  case descend => exact step_idle _ (by simp) (by simp)
  case popE => exact step_idle _ (by simp) (by simp)
  case back => exact step_idle _ (by simp) (by simp)
  case halt => exact step_idle _ (by simp) (by simp)

/-- **验收 `step_eq`**：`s.ph ∈ {pushRd, pushWr}` 时，真机单步 `= enc (copyStep s)`，
`Cfg` 四个字段逐字相等。 -/
theorem step_eq (s : K) (h : s.ph = .pushRd ∨ s.ph = .pushWr) :
    realTM.step (enc s) = enc (copyStep s) := by
  obtain ⟨c, ph, stk, scr⟩ := s
  cases ph
  case pushRd =>
    cases scr with
    | nil => exact step_pushRd_nil c stk
    | cons a t => exact step_pushRd_cons c stk a t
  case pushWr => exact step_pushWr c stk scr
  case init => exact step_eq_idle _ (by simp) (by simp)
  case test => exact step_eq_idle _ (by simp) (by simp)
  case descend => exact step_eq_idle _ (by simp) (by simp)
  case popE => exact step_eq_idle _ (by simp) (by simp)
  case back => exact step_eq_idle _ (by simp) (by simp)
  case halt => exact step_eq_idle _ (by simp) (by simp)

/-! ## §7 `run_eq`：`frameWidth n` 个周期 -/

/-- `copyOne = copyStep ∘ copyStep`（定义即此）。 -/
theorem copyOne_eq (s : K) : copyOne s = copyStep (copyStep s) := rfl

/-- 一个完整周期（读+写）恰好两真步。 -/
theorem run_two_eq (s : K) (h : s.ph = .pushRd) (hne : s.scratch ≠ []) :
    realTM.run 2 (enc s) = enc (copyOne s) := by
  have hstep₁ : realTM.step (enc s) = enc (copyStep s) := step_eq s (Or.inl h)
  have hph : (copyStep s).ph = .pushWr := by
    obtain ⟨c, ph, stk, scr⟩ := s
    have hp : ph = .pushRd := h
    cases hp
    cases scr with
    | nil => exfalso; exact hne rfl
    | cons a t => rfl
  have hstep₂ : realTM.step (enc (copyStep s)) = enc (copyStep (copyStep s)) :=
    step_eq (copyStep s) (Or.inr hph)
  change realTM.step (realTM.step (enc s)) = enc (copyOne s)
  rw [hstep₁, hstep₂]
  rfl

/-- **`k` 个周期的精确轨迹**：`2k` 真步 = `copyOne^[k]`。 -/
theorem run_cycles (k : ℕ) (c : SG) (stk src : List SG) (h : k ≤ src.length) :
    realTM.run (2 * k) (enc ⟨c, .pushRd, stk, src⟩)
      = enc (copyOne^[k] ⟨c, .pushRd, stk, src⟩) := by
  induction k generalizing c stk src with
  | zero => simp [TM.run]
  | succ k ih =>
      have hk : k ≤ src.length := Nat.le_trans (Nat.le_succ k) h
      have hne : src.drop k ≠ [] := by
        intro hd
        have hlen : (src.drop k).length = 0 := by rw [hd]; rfl
        rw [List.length_drop] at hlen
        omega
      obtain ⟨hstk, hscr, hph⟩ := copyN_spec k c src stk hk
      rw [show 2 * (k + 1) = 2 * k + 2 from by ring, TM.run_add, ih c stk src hk]
      have hX : (copyOne^[k] ⟨c, .pushRd, stk, src⟩).ph = .pushRd := hph
      have hXn : (copyOne^[k] ⟨c, .pushRd, stk, src⟩).scratch ≠ [] := by
        rw [hscr]; exact hne
      rw [run_two_eq _ hX hXn, Function.iterate_succ_apply']

/-- **`run_eq`**：真机跑 `2·frameWidth n` 步 = `pushNoPend`（逐字）。 -/
theorem run_eq (n l r c : ℕ) (s : K) :
    realTM.run (2 * frameWidth n)
        (enc ⟨s.carry, .pushRd, s.stack, (frame n l r c).reverse⟩)
      = enc (pushNoPend n l r c s) := by
  unfold pushNoPend
  rw [run_cycles (frameWidth n) s.carry s.stack (frame n l r c).reverse
    (by simp [frame_length])]

/-- 把 `pushNoPend_run` 的结论接到真机终端格局上（栈面/源段逐字）。 -/
theorem run_eq_stack (n l r c : ℕ) (s : K) :
    (realTM.run (2 * frameWidth n)
        (enc ⟨s.carry, .pushRd, s.stack, (frame n l r c).reverse⟩)).left
      = (frame n l r c ++ s.stack).map symOf ∧
    (realTM.run (2 * frameWidth n)
        (enc ⟨s.carry, .pushRd, s.stack, (frame n l r c).reverse⟩)).right = [] := by
  rw [run_eq]
  obtain ⟨h1, h2, h3⟩ := pushNoPend_run n l r c s
  constructor
  · simp [enc, h1, h2, h3, List.map_append]
  · simp [enc, h1, h2, h3]

/-! ## §8 自检与公理 -/

example : Fintype.card (Fin 32) = 32 := state_count
example : phIdx .pushRd = 2 := rfl
example : (st .halt .z1) ≠ (st .halt .z0) := by decide

#print axioms phOf_st
#print axioms st_inj
#print axioms step_eq
#print axioms step_eq_idle
#print axioms run_cycles
#print axioms run_eq
#print axioms run_eq_stack

end SavitchRealTM
end PvsNP
