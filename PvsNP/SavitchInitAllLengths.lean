/-
# L11g · `init` 全覆盖：任意长度输入都是 3 步 halt

本文件**只新建**，不改任何已有文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 结论（先说死）

`realTM13.init x` 对**任意** `x : List Bool` 都在 `3` 步内 `halt`：

* `|x| ≥ 3`：L10m 的 `SavitchInitAudit.init_halts_by_three`（直接引用，不重证）；
  终点进位 = `andSG (orSG (sgOf b0) (sgOf b1)) (sgOf b2)`。
* `|x| = 0 / 1 / 2`：本文件逐字算出终点构型。

⚠️ **与卡面不符处（实测修正）**：卡面猜 `|x|=0/1/2` 的终点进位分别是
`SG.bl / sgOf (inp b0) / orSG …`。**实算不是**——因为读到「右带空白」时
`sgOf blankA = SG.bl`，而 `orSG _ SG.bl = z1`、`andSG _ SG.bl = z0`
（空白在这两个合成子里**不是**单位元）。于是 `eval2` 一读到空白，进位就被打成 `z0`：

* `|x| = 0`：`init` 读空白 → `eval1` 读空白（`orSG bl bl = z1`）→ `eval2` 读空白
  （`andSG z1 bl = z0`）→ `halt z0`（**reject**）；
* `|x| = 1`：`init` 读 `b0` → `eval1` 读空白（`orSG c0 bl = z1`）→ `eval2` 读空白
  （`andSG z1 bl = z0`）→ `halt z0`（**reject**）；
* `|x| = 2`：`init` 读 `b0` → `eval1` 读 `b1`（`orSG c0 c1`）→ `eval2` 读空白
  （`andSG _ bl = z0`）→ `halt z0`（**reject**）。

即：**`init` 对短输入一律拒绝**，与卡面猜的 `bl/sgOf/orSG` 不同。下面的定理是实算值。

## 交付

1. 空右带的两条单步（`move .right` 在 `r = []` 时补空白）：`step_init_empty` / `step_eval1_empty`。
2. `run3_nil / run3_one / run3_two`：0/1/2 长度输入的 3 步终点构型**逐字**。
3. 四案：`init_halts_len0 / len1 / len2 / len3plus`。
4. 全称：`init_always_halts_by_three`（按长度四案）与 `init_never_reaches_pushRd`
   （任意步数都到不了 `pushRd` 相）。
5. 数字：`#eval` 四个例子的 3 步状态字；`0 ≠ 8`（`start` vs `pushRd` 相）。
-/

import PvsNP.SavitchInitAudit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchInitAllLengths

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchPushExit SavitchBackMerge SavitchInitAudit

/-! ## §1 空右带的两条单步（`move .right` 在 `r = []` 时补空白） -/

/-- `init` 一步、读 `g`、右带为空：`move .right` 补空白，头落到 `blankA`。 -/
theorem step_init_empty (c : SG) (l : List Alph) (g : Alph) :
    realTM13.step (⟨st13 (.p11 (.p10 .init)) c, l, g, []⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .eval1)) (sgOf g), g :: l, blankA, []⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .init)) (by decide) c l g []
  have hδ := delta13_init c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-- `eval1` 一步、读 `g`、右带为空：`move .right` 补空白。 -/
theorem step_eval1_empty (c : SG) (l : List Alph) (g : Alph) :
    realTM13.step (⟨st13 (.p11 (.p10 .eval1)) c, l, g, []⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .eval2)) (orSG c (sgOf g)), g :: l, blankA, []⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .eval1)) (by decide) c l g []
  have hδ := delta13_eval1 c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-- 只取 `init` 一步的**状态**（右带任意，含空）。 -/
theorem step_init_state (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    (realTM13.step (⟨st13 (.p11 (.p10 .init)) c, l, g, r⟩ : Cfg (Fin 108) Alph)).state
      = st13 (.p11 (.p10 .eval1)) (sgOf g) := by
  have hlt := not_halted13 (p := .p11 (.p10 .init)) (by decide) c l g r
  have hδ := delta13_init c g
  simp only [TM.step, hlt, ite_false]
  cases r <;> simp [TM.move, hδ, realTM13]

/-- 只取 `eval1` 一步的**状态**（右带任意，含空）。 -/
theorem step_eval1_state (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    (realTM13.step (⟨st13 (.p11 (.p10 .eval1)) c, l, g, r⟩ : Cfg (Fin 108) Alph)).state
      = st13 (.p11 (.p10 .eval2)) (orSG c (sgOf g)) := by
  have hlt := not_halted13 (p := .p11 (.p10 .eval1)) (by decide) c l g r
  have hδ := delta13_eval1 c g
  simp only [TM.step, hlt, ite_false]
  cases r <;> simp [TM.move, hδ, realTM13]

/-! ## §2 空白作右操作数：`orSG _ bl = z1`、`andSG _ bl = z0`（空白不是单位元） -/

theorem orSG_blank_right (c : SG) : orSG c SG.bl = SG.z1 := by cases c <;> rfl

theorem andSG_blank_right (c : SG) : andSG c SG.bl = SG.z0 := by cases c <;> rfl

/-! ## §3 0/1/2 长度输入的 3 步终点（逐字） -/

/-- `init []`：`init` 读空白、`eval1` 读空白、`eval2` 读空白 → `halt z0`。 -/
theorem run3_nil :
    realTM13.run 3 (realTM13.init []) =
      ⟨st13 (.p11 (.p10 .halt)) SG.z0, [blankA, blankA], blankA, []⟩ := by
  change realTM13.step (realTM13.step (realTM13.step
    (⟨st13 (.p11 (.p10 .init)) SG.bl, [], blankA, []⟩ : Cfg (Fin 108) Alph))) = _
  rw [step_init_empty, step_eval1_empty, step_eval2_13]
  rfl

/-- `init [b0]`：`init` 读 `b0`，`eval1`/`eval2` 读空白 → `halt z0`。 -/
theorem run3_one (b0 : Bool) :
    realTM13.run 3 (realTM13.init [b0]) =
      ⟨st13 (.p11 (.p10 .halt)) SG.z0, [blankA, realTM13.inp b0], blankA, []⟩ := by
  change realTM13.step (realTM13.step (realTM13.step
    (⟨st13 (.p11 (.p10 .init)) SG.bl, [], realTM13.inp b0, []⟩ : Cfg (Fin 108) Alph))) = _
  rw [step_init_empty, step_eval1_empty, step_eval2_13, sgOf_blankA,
    orSG_blank_right, andSG_blank_right]

/-- `init [b0, b1]`：`init` 读 `b0`、`eval1` 读 `b1`、`eval2` 读空白 → `halt z0`。 -/
theorem run3_two (b0 b1 : Bool) :
    realTM13.run 3 (realTM13.init [b0, b1]) =
      ⟨st13 (.p11 (.p10 .halt)) SG.z0,
        [realTM13.inp b1, realTM13.inp b0], blankA, []⟩ := by
  change realTM13.step (realTM13.step (realTM13.step
    (⟨st13 (.p11 (.p10 .init)) SG.bl, [], realTM13.inp b0,
      [realTM13.inp b1]⟩ : Cfg (Fin 108) Alph))) = _
  rw [step_init13 SG.bl [] (realTM13.inp b0) (realTM13.inp b1) [],
    step_eval1_empty, step_eval2_13, sgOf_blankA, andSG_blank_right]

/-! ## §4 四案 halt -/

/-- `|x| = 0`：3 步后 halted，终点进位 = `SG.z0`（卡面猜 `bl`，实为 `z0`）。 -/
theorem init_halts_len0 :
    realTM13.halted (realTM13.run 3 (realTM13.init []))
    ∧ (realTM13.run 3 (realTM13.init [])).state =
        st13 (.p11 (.p10 .halt)) SG.z0 := by
  refine ⟨?_, by rw [run3_nil]⟩
  rw [run3_nil]; exact Or.inr rfl

/-- `|x| = 1`：3 步后 halted，终点进位 = `SG.z0`（卡面猜 `sgOf b0`，实为 `z0`）。 -/
theorem init_halts_len1 (b0 : Bool) :
    realTM13.halted (realTM13.run 3 (realTM13.init [b0]))
    ∧ (realTM13.run 3 (realTM13.init [b0])).state =
        st13 (.p11 (.p10 .halt)) SG.z0 := by
  refine ⟨?_, by rw [run3_one]⟩
  rw [run3_one]; exact Or.inr rfl

/-- `|x| = 2`：3 步后 halted，终点进位 = `SG.z0`（卡面猜 `orSG …`，实为 `z0`）。 -/
theorem init_halts_len2 (b0 b1 : Bool) :
    realTM13.halted (realTM13.run 3 (realTM13.init [b0, b1]))
    ∧ (realTM13.run 3 (realTM13.init [b0, b1])).state =
        st13 (.p11 (.p10 .halt)) SG.z0 := by
  refine ⟨?_, by rw [run3_two]⟩
  rw [run3_two]; exact Or.inr rfl

/-- `|x| ≥ 3`：直接引用 L10m（不重证）。 -/
theorem init_halts_len3plus (b0 b1 b2 : Bool) (rest : List Bool) :
    realTM13.halted (realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest))) :=
  (SavitchInitAudit.init_halts_by_three b0 b1 b2 rest).1

/-! ## §5 全称：任意长度输入 3 步内 halt -/

/-- **全称版本**：任意 `x : List Bool`，`run 3 (init x)` 已 halted。 -/
theorem init_always_halts_by_three (x : List Bool) :
    realTM13.halted (realTM13.run 3 (realTM13.init x)) := by
  cases x with
  | nil => exact init_halts_len0.1
  | cons b0 x1 =>
    cases x1 with
    | nil => exact init_halts_len1 b0 |>.1
    | cons b1 x2 =>
      cases x2 with
      | nil => exact init_halts_len2 b0 b1 |>.1
      | cons b2 rest => exact init_halts_len3plus b0 b1 b2 rest

/-! ## §6 `init` 永不达 `pushRd` 相 -/

/-- 相位不同 ⇒ 状态字不同（`st13` 单射的第一分量）。 -/
theorem ne_pushRd_of_phase {p : Ph13} (hp : p ≠ .p11 (.p10 .pushRd)) (c c' : SG) :
    st13 p c ≠ st13 (.p11 (.p10 .pushRd)) c' := by
  intro h
  exact hp (st13_inj h).1

/-- 已 halted 的构型其状态是 `halt` 相（`accept`/`reject`），到不了 `pushRd`。 -/
theorem halted_ne_pushRd {c : Cfg (Fin 108) Alph} (h : realTM13.halted c) (c' : SG) :
    c.state ≠ st13 (.p11 (.p10 .pushRd)) c' := by
  rcases h with hh | hh
  · rw [hh]; exact ne_pushRd_of_phase (by decide) _ _
  · rw [hh]; exact ne_pushRd_of_phase (by decide) _ _

/-- `init [b0]` 一步的全配置（用在 `run 2` 拆解里）。 -/
theorem run1_one (b0 : Bool) :
    realTM13.run 1 (realTM13.init [b0]) =
      ⟨st13 (.p11 (.p10 .eval1)) (sgOf (realTM13.inp b0)),
        [realTM13.inp b0], blankA, []⟩ := by
  change realTM13.step
    (⟨st13 (.p11 (.p10 .init)) SG.bl, [], realTM13.inp b0, []⟩ : Cfg (Fin 108) Alph) = _
  rw [step_init_empty]

/-- `init (b0 :: b1 :: rest)` 一步的全配置。 -/
theorem run1_two (b0 b1 : Bool) (rest : List Bool) :
    realTM13.run 1 (realTM13.init (b0 :: b1 :: rest)) =
      ⟨st13 (.p11 (.p10 .eval1)) (sgOf (realTM13.inp b0)),
        [realTM13.inp b0], realTM13.inp b1, rest.map realTM13.inp⟩ := by
  change realTM13.step
    (⟨st13 (.p11 (.p10 .init)) SG.bl, [], realTM13.inp b0,
      realTM13.inp b1 :: rest.map realTM13.inp⟩ : Cfg (Fin 108) Alph) = _
  rw [step_init13]

/-- `init (b0 :: bs)` 一步后的状态（`eval1` 相）。 -/
theorem run1_state_cons (b0 : Bool) (bs : List Bool) :
    (realTM13.run 1 (realTM13.init (b0 :: bs))).state
      = st13 (.p11 (.p10 .eval1)) (sgOf (realTM13.inp b0)) := by
  change (realTM13.step
    (⟨st13 (.p11 (.p10 .init)) SG.bl, [], realTM13.inp b0,
      bs.map realTM13.inp⟩ : Cfg (Fin 108) Alph)).state = _
  rw [step_init_state]

/-- **任意步数**都到不了 `pushRd`：`k < 3` 时状态在 `init/eval1/eval2` 相；
`k ≥ 3` 时已 halted（`halt` 相），都与 `pushRd` 相不同。 -/
theorem init_never_reaches_pushRd (x : List Bool) (k : ℕ) (c : SG) :
    (realTM13.run k (realTM13.init x)).state ≠ st13 (.p11 (.p10 .pushRd)) c := by
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k
    · -- k = 0：起点是 `init` 相
      cases x <;> exact ne_pushRd_of_phase (p := .p11 (.p10 .init)) (by decide) _ _
    · -- k = 1：`eval1` 相
      cases x with
      | nil =>
        exact ne_pushRd_of_phase
          (p := .p11 (.p10 .eval1)) (by decide) (sgOf blankA) c
      | cons b0 bs =>
        rw [run1_state_cons]
        exact ne_pushRd_of_phase
          (p := .p11 (.p10 .eval1)) (by decide)
          (sgOf (realTM13.inp b0)) c
    · -- k = 2：`eval2` 相
      cases x with
      | nil =>
        have hstep : realTM13.run 2 (realTM13.init []) =
            realTM13.step (⟨st13 (.p11 (.p10 .eval1)) (sgOf blankA),
              [blankA], blankA, []⟩ : Cfg (Fin 108) Alph) := by
          change realTM13.step (realTM13.step
            (⟨st13 (.p11 (.p10 .init)) SG.bl, [], blankA, []⟩ : Cfg (Fin 108) Alph)) = _
          rw [step_init_empty]
        rw [hstep, step_eval1_state]
        exact ne_pushRd_of_phase
          (p := .p11 (.p10 .eval2)) (by decide) _ _
      | cons b0 bs =>
        cases bs with
        | nil =>
          have hstep : realTM13.run 2 (realTM13.init [b0]) =
              realTM13.step (realTM13.run 1 (realTM13.init [b0])) := rfl
          rw [hstep, run1_one, step_eval1_state]
          exact ne_pushRd_of_phase
            (p := .p11 (.p10 .eval2)) (by decide) _ _
        | cons b1 rest =>
          have hstep : realTM13.run 2 (realTM13.init (b0 :: b1 :: rest)) =
              realTM13.step (realTM13.run 1 (realTM13.init (b0 :: b1 :: rest))) := rfl
          rw [hstep, run1_two, step_eval1_state]
          exact ne_pushRd_of_phase
            (p := .p11 (.p10 .eval2)) (by decide) _ _
  · -- k ≥ 3：3 步已 halted，之后不变
    have h3 : realTM13.haltsWithin x 3 := init_always_halts_by_three x
    rw [TM.run_stable realTM13 h3 hk]
    exact halted_ne_pushRd h3 c

/-! ## §7 数字：`#eval` 四例 + `0 ≠ 8` -/

theorem init_start_ne_pushRd :
    realTM13.start ≠ st13 (.p11 (.p10 .pushRd)) SG.bl :=
  ne_pushRd_of_phase (p := .p11 (.p10 .init)) (by decide) _ _

#eval (realTM13.run 3 (realTM13.init [])).state.val              -- 38 = 9*4+2 (halt,z0)
#eval (realTM13.run 3 (realTM13.init [true])).state.val          -- 38 同上
#eval (realTM13.run 3 (realTM13.init [true, false])).state.val   -- 38 同上
#eval (realTM13.run 3 (realTM13.init [true, true, true])).state.val -- 39 = 9*4+3 (halt,z1)
#eval realTM13.start.val                                          -- 0
#eval (st13 (.p11 (.p10 .pushRd)) SG.bl).val                      -- 8

/-! ## §8 公理自检 -/

#print axioms step_init_empty
#print axioms step_eval1_empty
#print axioms run3_nil
#print axioms run3_one
#print axioms run3_two
#print axioms init_halts_len0
#print axioms init_halts_len1
#print axioms init_halts_len2
#print axioms init_halts_len3plus
#print axioms init_always_halts_by_three
#print axioms init_never_reaches_pushRd
#print axioms init_start_ne_pushRd

end SavitchInitAllLengths
end PvsNP
