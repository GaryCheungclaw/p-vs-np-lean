/-
# L8e · 补 `postPush`：压完帧转 `test`（接 L8b 断点 `ab3c89b`）

本文件**只新建**，不改任何已存在文件（`SavitchRound96.lean` 原封不动）。
零 `sorry` / `admit` / 新 `axiom`；公理只 `propext` / `Classical.choice` / `Quot.sound`
（文末 `#print axioms`）。

## 断点与修法

`ab3c89b` 证死：`realTM10` 的 `pushRd` 读到空白直接转 `halt`，而 `halt` 是死点
（`halt_run_stuck`），所以 `test` / `descend` 永不可达（`round_never_test`）。
缺的正是「`pushRd` 终止 → `test`」这一条边。

修法：加一个转接相 **`postPush`**：
`pushRd` 读完空白 → `postPush`（原地、带面一格不动）→ `test`（原地）。
压帧整段仍是 `2·|L|` 步，终止 + 转接共 2 步。

## 交付

1. `postPush` 相：δ 一条 `postPush → test`，状态字真变（`delta11_postPush`）。
2. `pushRd` 空白支出边改指 `postPush`（`delta11_pushRd_blank`）。
3. `edge_push_post`：压完整帧 + 1 步到 `postPush`，带面逐字。
4. `edge_post_test`：`postPush` 1 步到 `test`。
5. **`push_then_test`（唯一验收）**：从 `pushRd` 入口起 `2·|L|+2` 步真落到 `test`，
   带面逐字，且 `¬ halted`（`push_then_test_not_halted`），另给 `≠` 证据。
6. `stateCount11`：`96 + 4 = 100`（字面 `Fin 100`）。
-/

import PvsNP.SavitchRound96

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchPushExit

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2

/-! ## §1 新相位 `postPush`、`Fin 100` 状态字（字面） -/

/-- 相位：`Ph10` 的 24 个 + `postPush` = **25 相**。 -/
inductive Ph11
  | p10 (p : Ph10)
  | postPush
  deriving DecidableEq, Repr

/-- 相位表（25 项，`postPush` 末尾）。 -/
def phaseList11 : List Ph11 :=
  phaseList10.map Ph11.p10 ++ [Ph11.postPush]

theorem phaseList11_length : phaseList11.length = 25 := by
  simp [phaseList11, phaseList10_length]

def phIdx11 : Ph11 → ℕ
  | .p10 p => phIdx10 p
  | .postPush => 24

theorem phIdx11_lt (p : Ph11) : phIdx11 p < 25 := by
  cases p with
  | postPush => decide
  | p10 p =>
      have h := phIdx10_lt p
      have hh : phIdx11 (.p10 p) = phIdx10 p := rfl
      omega

/-- 状态字面 `Fin 100` = 相位 × 4 + 进位符（`postPush` 落在 `96..99`）。 -/
def st11 (p : Ph11) (c : SG) : Fin 100 :=
  ⟨phIdx11 p * 4 + carryIdx c, by
    have h1 := phIdx11_lt p; have h2 := carryIdx_lt c; omega⟩

theorem st11_val (p : Ph11) (c : SG) :
    (st11 p c).val = phIdx11 p * 4 + carryIdx c := rfl

/-- `Ph10` 相位在 `Fin 100` 里的字面值与原 `Fin 96` 完全一致。 -/
def liftQ (q : Fin 96) : Fin 100 := ⟨q.val, by have := q.isLt; omega⟩

def lift3 (t : Fin 96 × Alph × Dir) : Fin 100 × Alph × Dir :=
  (liftQ t.1, t.2.1, t.2.2)

theorem st11_lift (p : Ph10) (c : SG) : st11 (.p10 p) c = liftQ (st10 p c) :=
  Fin.ext rfl

/-- `postPush` 状态字：`96 + 进位符`。 -/
theorem st11_postPush (c : SG) : (st11 .postPush c).val = 96 + carryIdx c := rfl

def phOf11 (q : Fin 100) : Ph11 :=
  if q.val / 4 = 24 then .postPush else .p10 (phOfNat10 (q.val / 4))

def carryOf11 (q : Fin 100) : SG := carryOfNat (q.val % 4)

theorem phOf11_st (p : Ph11) (c : SG) : phOf11 (st11 p c) = p := by
  cases p with
  | postPush =>
      have hv : (st11 .postPush c).val = 24 * 4 + carryIdx c := rfl
      unfold phOf11
      rw [hv, show (24 * 4 + carryIdx c) / 4 = 24 from by have := carryIdx_lt c; omega]
      rfl
  | p10 p =>
      have hv : (st11 (.p10 p) c).val = phIdx10 p * 4 + carryIdx c := rfl
      unfold phOf11
      rw [hv, show (phIdx10 p * 4 + carryIdx c) / 4 = phIdx10 p from by
        have := carryIdx_lt c; omega]
      have hne : phIdx10 p ≠ 24 := by have := phIdx10_lt p; omega
      simp [hne, phOfNat10_phIdx10]

theorem carryOf11_st (p : Ph11) (c : SG) : carryOf11 (st11 p c) = c := by
  unfold carryOf11
  rw [st11_val]
  have hc := carryIdx_lt c
  have hm : (phIdx11 p * 4 + carryIdx c) % 4 = carryIdx c := by omega
  rw [hm, carryOfNat_carryIdx]

theorem st11_inj {p p' : Ph11} {c c' : SG} (h : st11 p c = st11 p' c') : p = p' ∧ c = c' := by
  have hp := congrArg phOf11 h
  have hc := congrArg carryOf11 h
  rw [phOf11_st, phOf11_st] at hp
  rw [carryOf11_st, carryOf11_st] at hc
  exact ⟨hp, hc⟩

/-! ## §2 δ 表 + 真机器 `realTM11` -/

/-- δ：`Ph10` 相位逐字照搬 `delta10`（数值经 `lift3` 抬到 `Fin 100`）；
`pushRd` 的**空白**支改指 `postPush`；`postPush` 一条边转 `test`。 -/
def delta11 (q : Fin 100) (g : Alph) : Fin 100 × Alph × Dir :=
  match phOf11 q with
  | .postPush => (st11 (.p10 .test) (carryOf11 q), g, Dir.stay)
  | .p10 .pushRd =>
      if g = blankA then (st11 .postPush (carryOf11 q), g, Dir.stay)
      else (st11 (.p10 .pushWr) (sgOf g), g, Dir.stay)
  | .p10 p => lift3 (delta10 (st10 p (carryOf11 q)) g)

/-- **真机器 `realTM11`**：`Fin 100` 状态（25 相 × 4 进位）。 -/
def realTM11 : TM (Fin 100) Alph where
  start := st11 (.p10 .init) .bl
  accept := st11 (.p10 .halt) .z1
  reject := st11 (.p10 .halt) .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta11

theorem not_halted11 {p : Ph11} (hp : p ≠ .p10 .halt) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM11.halted (⟨st11 p c, l, a, r⟩ : Cfg (Fin 100) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st11_inj (show st11 p c = st11 (.p10 .halt) .z1 from hh)).1
  · exact hp (st11_inj (show st11 p c = st11 (.p10 .halt) .z0 from hh)).1

/-! ## §3 δ 的单支（逐字，供单步定理用） -/

/-- `postPush` 一条边：转 `test`，带面一格不动（状态字 `96+cid → 4+cid`，真变）。 -/
theorem delta11_postPush (c : SG) (g : Alph) :
    delta11 (st11 .postPush c) g = (st11 (.p10 .test) c, g, Dir.stay) := by
  simp [delta11, phOf11_st, carryOf11_st]

/-- `pushRd` 读到空白：转 `postPush`（不再转 `halt`），带面一格不动。 -/
theorem delta11_pushRd_blank (c : SG) :
    delta11 (st11 (.p10 .pushRd) c) blankA = (st11 .postPush c, blankA, Dir.stay) := by
  simp [delta11, phOf11_st, carryOf11_st]

/-- `pushRd` 读到非空白：照旧转 `pushWr`。 -/
theorem delta11_pushRd_nonblank (c : SG) (g : Alph) (h : g ≠ blankA) :
    delta11 (st11 (.p10 .pushRd) c) g
      = (st11 (.p10 .pushWr) (sgOf g), g, Dir.stay) := by
  simp [delta11, phOf11_st, carryOf11_st, h]

/-- `pushWr`：写进位符、`right`，转 `pushRd`（与 `delta10` 逐字一致）。 -/
theorem delta11_pushWr (c : SG) :
    delta11 (st11 (.p10 .pushWr) c) (symOf c)
      = (st11 (.p10 .pushRd) c, symOf c, Dir.right) := by
  have hq : phOf11 (st11 (.p10 .pushWr) c) = .p10 .pushWr := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .pushWr) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .pushWr c) (symOf c)
      = (st10 .pushRd c, symOf c, Dir.right) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hfin : lift3 (st10 .pushRd c, symOf c, Dir.right)
      = (st11 (.p10 .pushRd) c, symOf c, Dir.right) := by
    simp [lift3, st11_lift]
  simp only [delta11, hq, hc, hδ10, hfin]

/-! ## §4 压相单步（`pushRd`/`pushWr`/空白转 `postPush`/`postPush → test`） -/

/-- `pushRd` 读到非空白：写回原符、`stay`，转 `pushWr`，进位 := 读到的格。 -/
theorem step_pushRd_cons11 (c : SG) (stk : List SG) (a : SG) (t : List SG) :
    realTM11.step (⟨st11 (.p10 .pushRd) c, stk.map symOf, symOf a, t.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .pushWr) a, stk.map symOf, symOf a, t.map symOf⟩ := by
  have hlt := not_halted11 (p := .p10 .pushRd) (by decide) c (stk.map symOf) (symOf a) (t.map symOf)
  have hδ : delta11 (st11 (.p10 .pushRd) c) (symOf a)
      = (st11 (.p10 .pushWr) a, symOf a, Dir.stay) := by
    rw [delta11_pushRd_nonblank c (symOf a) (symOf_ne_blank a), sgOf_symOf]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM11]

/-- `pushWr`：写进位符、`right`，该格压进左带栈顶，转 `pushRd`（进位原样）。 -/
theorem step_pushWr11 (c : SG) (stk scr : List SG) :
    realTM11.step (⟨st11 (.p10 .pushWr) c, stk.map symOf, symOf c, scr.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .pushRd) c, symOf c :: stk.map symOf, headSym scr, scr.tail.map symOf⟩ := by
  have hlt := not_halted11 (p := .p10 .pushWr) (by decide) c (stk.map symOf) (symOf c) (scr.map symOf)
  have hδ : delta11 (st11 (.p10 .pushWr) c) (symOf c)
      = (st11 (.p10 .pushRd) c, symOf c, Dir.right) := delta11_pushWr c
  simp only [TM.step, hlt, ite_false]
  cases scr with
  | nil => simp [TM.move, hδ, realTM11]
  | cons b t => simp [TM.move, hδ, realTM11, List.map_cons]

/-- `pushRd` 读到空白（源段搬空）：转 **`postPush`**，带面一格不动。 -/
theorem step_pushRd_blank11 (c : SG) (stk : List SG) :
    realTM11.step (⟨st11 (.p10 .pushRd) c, stk.map symOf, blankA, []⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 .postPush c, stk.map symOf, blankA, []⟩ := by
  have hlt := not_halted11 (p := .p10 .pushRd) (by decide) c (stk.map symOf) blankA []
  have hδ : delta11 (st11 (.p10 .pushRd) c) blankA = (st11 .postPush c, blankA, Dir.stay) :=
    delta11_pushRd_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM11]

/-- **`postPush → test`**：1 步，带面一格不动，状态字真变。 -/
theorem step_postPush11 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM11.step (⟨st11 .postPush c, l, g, r⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .test) c, l, g, r⟩ := by
  have hlt := not_halted11 (p := .postPush) (by decide) c l g r
  have hδ : delta11 (st11 .postPush c) g = (st11 (.p10 .test) c, g, Dir.stay) :=
    delta11_postPush c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM11]

/-! ## §5 压相整段：`2·|L|` 步连续跑（归纳） -/

/-- 进位沿源段滚到最后读的那格（`L = []` 时就是入参 `c`）。 -/
def lastCarry11 (c : SG) (L : List SG) : SG := L.foldl (fun _ a => a) c

/-- **压相整段跑通**：从 `pushRd` 入口起 `2·|L|` 个真步，出口回到 `pushRd`，
栈面 `L.reverse ++ stk`、进位 `lastCarry11 c L`、头空白、右带空。 -/
theorem pushLoop_run11 (L : List SG) (stk : List SG) (c : SG) :
    realTM11.run (2 * L.length)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym L, L.tail.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .pushRd) (lastCarry11 c L), (L.reverse ++ stk).map symOf, blankA, []⟩ := by
  induction L generalizing stk c with
  | nil => rfl
  | cons a t ih =>
      have hlen : 2 * (a :: t).length = 2 + 2 * t.length := by
        simp only [List.length_cons]; ring
      rw [hlen, TM.run_add realTM11 2 (2 * t.length)]
      show realTM11.run (2 * t.length)
        (realTM11.step (realTM11.step
          (⟨st11 (.p10 .pushRd) c, stk.map symOf, symOf a, t.map symOf⟩
            : Cfg (Fin 100) Alph)))
        = ⟨st11 (.p10 .pushRd) (lastCarry11 c (a :: t)), ((a :: t).reverse ++ stk).map symOf,
           blankA, []⟩
      rw [step_pushRd_cons11, step_pushWr11, ← List.map_cons]
      rw [ih (a :: stk) a]
      simp [lastCarry11, List.foldl_cons, List.reverse_cons, List.map_cons, List.append_assoc]

/-! ## §6 两条验收边 -/

/-- **边 `pushRd(压完) → postPush`**：整段压相 `2·|L|` 步 + 撞空白 1 步，
共 `2·|L| + 1` 步；出口 `postPush`、栈面 `L.reverse ++ stk`、头空白、右带空（逐字）。 -/
theorem edge_push_post (L : List SG) (stk : List SG) (c : SG) :
    realTM11.run (2 * L.length + 1)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym L, L.tail.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 .postPush (lastCarry11 c L), (L.reverse ++ stk).map symOf, blankA, []⟩ := by
  rw [TM.run_add realTM11 (2 * L.length) 1, pushLoop_run11 L stk c]
  show realTM11.step ⟨st11 (.p10 .pushRd) (lastCarry11 c L),
    (L.reverse ++ stk).map symOf, blankA, []⟩ = _
  rw [step_pushRd_blank11]

/-- **边 `postPush → test`**：1 步，带面逐字不动，状态字真变。 -/
theorem edge_post_test (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM11.step (⟨st11 .postPush c, l, g, r⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .test) c, l, g, r⟩ := step_postPush11 c l g r

/-! ## §7 唯一验收：压完帧**落到 `test`**（且不是 `halt`） -/

/-- **`push_then_test`**：从 `pushRd` 入口（头在源段首格）起 `2·|L| + 2` 个真步，
压完整段 + 转接后**落到 `test`**，状态/带面逐字：进位 `lastCarry11 c L`、
左带 `L.reverse ++ stk`、头空白、右带空。 -/
theorem push_then_test (L : List SG) (stk : List SG) (c : SG) :
    realTM11.run (2 * L.length + 2)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym L, L.tail.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .test) (lastCarry11 c L), (L.reverse ++ stk).map symOf, blankA, []⟩ := by
  rw [show 2 * L.length + 2 = (2 * L.length + 1) + 1 from rfl,
    TM.run_add realTM11 (2 * L.length + 1) 1, edge_push_post]
  show realTM11.step ⟨st11 .postPush (lastCarry11 c L),
    (L.reverse ++ stk).map symOf, blankA, []⟩ = _
  rw [step_postPush11]

/-- 验收的带面逐字：落到 `test` 时带上恰好 `L.reverse ++ stk`（左带）、头空白、右带空。 -/
theorem push_then_test_face (L : List SG) (stk : List SG) (c : SG) :
    (realTM11.run (2 * L.length + 2)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym L, L.tail.map symOf⟩
        : Cfg (Fin 100) Alph)).left = (L.reverse ++ stk).map symOf ∧
    (realTM11.run (2 * L.length + 2)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym L, L.tail.map symOf⟩
        : Cfg (Fin 100) Alph)).head = blankA ∧
    (realTM11.run (2 * L.length + 2)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym L, L.tail.map symOf⟩
        : Cfg (Fin 100) Alph)).right = [] := by
  rw [push_then_test]; exact ⟨rfl, rfl, rfl⟩

/-- **落到 `test` 后不是停机**：`test` 相位不是 `halt`，所以 `¬ halted`（真能往下跑）。 -/
theorem push_then_test_not_halted (L : List SG) (stk : List SG) (c : SG) :
    ¬ realTM11.halted (realTM11.run (2 * L.length + 2)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym L, L.tail.map symOf⟩
        : Cfg (Fin 100) Alph)) := by
  rw [push_then_test]
  exact not_halted11 (p := .p10 .test) (by decide) _ _ _ _

/-- **`≠` 证据（字面）**：`test` 状态字与任何 `halt` 状态字不同；且 `test`(96 进制) `≠` `postPush`。 -/
theorem test_ne_halt (c c' : SG) : st11 (.p10 .test) c ≠ st11 (.p10 .halt) c' := by
  intro h
  exact absurd (st11_inj h).1 (by decide)

theorem test_ne_postPush (c c' : SG) : st11 (.p10 .test) c ≠ st11 .postPush c' := by
  intro h
  exact absurd (st11_inj h).1 (by decide)

/-- 数值差（`≠` 的另一形态）：`test` 字面 `4 + cid`，`postPush` 字面 `96 + cid`。 -/
theorem test_val_ne_postPush_val (c : SG) :
    (st11 (.p10 .test) c).val ≠ (st11 .postPush c).val := by
  rw [st11_val, st11_postPush]
  simp only [phIdx11, phIdx10]
  have := carryIdx_lt c
  omega

/-! ## §8 帧实例：步数闭式 -/

/-- 压一整帧（源段 = `frame` 反序）到 `postPush`：`2·frameWidth n + 1` 步。 -/
theorem edge_push_post_frame (n l r c' : ℕ) (stk : List SG) (c : SG) :
    realTM11.run (2 * (frame n l r c').length + 1)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym (frame n l r c').reverse,
        (frame n l r c').reverse.tail.map symOf⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 .postPush (lastCarry11 c (frame n l r c').reverse),
         (frame n l r c' ++ stk).map symOf, blankA, []⟩ := by
  rw [show 2 * (frame n l r c').length + 1
        = 2 * ((frame n l r c').reverse).length + 1 from by simp,
    edge_push_post, List.reverse_reverse]

/-- **整帧到 `test`**：`2·frameWidth n + 2` 步，落到 `test`。 -/
theorem push_then_test_frame_run (n l r c' : ℕ) (stk : List SG) (c : SG) :
    realTM11.run (2 * frameWidth n + 2)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym (frame n l r c').reverse,
        (frame n l r c').reverse.tail.map symOf⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .test) (lastCarry11 c (frame n l r c').reverse),
         (frame n l r c' ++ stk).map symOf, blankA, []⟩ := by
  simpa [frame_length, List.length_reverse, List.reverse_reverse]
    using push_then_test (frame n l r c').reverse stk c

/-- **步数闭式**：`2·frameWidth n + 2 = 6·W n + 4`（多出的 2 步 = 转 `postPush` + 转 `test`）。 -/
theorem push_then_test_steps_closed (n : ℕ) :
    2 * frameWidth n + 2 = 6 * W n + 4 := by
  unfold frameWidth; ring

/-! ## §9 状态数（`96 + 4 = 100`，字面） -/

def stateCount11 (_n : ℕ) : ℕ := 24 * 4 + 4

theorem stateCount11_eq (n : ℕ) : stateCount11 n = 100 := rfl

/-- 字面：`96 + 4 = 100`，`postPush` 占 `96..99` 四个字。 -/
theorem stateCount11_decomp : 96 + 4 = 100 := rfl

theorem machineStates11 : Fintype.card (Fin 100) = 100 := Fintype.card_fin 100

/-! ## §10 数值自检 -/

#eval (2 * frameWidth 4 + 2, 6 * W 4 + 4)
#eval (st11 (.p10 .test) SG.bl).val
#eval (st11 .postPush SG.bl).val
#eval (st11 .postPush SG.z1).val
#eval (realTM11.run 1 (⟨st11 (.p10 .pushRd) SG.bl, [], blankA, []⟩
        : Cfg (Fin 100) Alph)).state.val
#eval (realTM11.run 6 (⟨st11 (.p10 .pushRd) SG.bl, [],
        headSym [SG.z1, SG.z0], ([SG.z1, SG.z0]).tail.map symOf⟩
        : Cfg (Fin 100) Alph)).state.val

example : 2 * frameWidth 1024 + 2 = 6 * W 1024 + 4 := by
  rw [push_then_test_steps_closed]

/-! ## §11 公理自检 -/

#print axioms phOf11_st
#print axioms carryOf11_st
#print axioms st11_inj
#print axioms delta11_postPush
#print axioms delta11_pushRd_blank
#print axioms delta11_pushWr
#print axioms step_pushRd_cons11
#print axioms step_pushWr11
#print axioms step_pushRd_blank11
#print axioms step_postPush11
#print axioms pushLoop_run11
#print axioms edge_push_post
#print axioms edge_post_test
#print axioms push_then_test
#print axioms push_then_test_face
#print axioms push_then_test_not_halted
#print axioms test_ne_halt
#print axioms push_then_test_frame_run
#print axioms push_then_test_steps_closed

end SavitchPushExit
end PvsNP
