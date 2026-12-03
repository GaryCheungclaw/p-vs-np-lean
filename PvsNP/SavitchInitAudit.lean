/-
# L10m · `realTM13.init` 的入口语义审计（诚实结论）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 结论（先说死）

`realTM13`（`Fin 108`、27 相）的 `init` **不是完整 Savitch 驱动入口**，而是
一个**三符号基例求值器**：

* `init` 相读第 1 个输入符号（写回 + 右移，进位 := `sgOf` 该符号）；
* `eval1` 读第 2 个符号（进位 := `orSG 旧进位 该符号`，写回 + 右移）；
* `eval2` 读第 3 个符号（进位 := `andSG 旧进位 该符号`，**原地 `stay`**）→ `halt`。

于是 `run 3 (init x)` **恰好 3 步命中 `halt`**，最终进位逐字是
`andSG (orSG (sgOf (inp b0)) (sgOf (inp b1))) (sgOf (inp b2))`（即 `andSG ∘ orSG`）。
输入尾巴 `rest` **一格没读**：3 步后 `state/left/head` 只看前三个符号，
右带仍是原封未动的 `rest.map inp`。

**没有**从 `init` 接进 `test / pushRd / descend / pop*` 那条递归求值循环的入口——
`init` 3 步直接 `halt`，永远到不了 `test`。真正的栈机驱动循环在 `realTM13` 里存在
（`test → pushRd → … → back → merge*`），但那是从 `test` 相进入的；`init` 自身
只是一段隔离的 ∀∃（`∨` 再 `∧`）三符号基例读数链。本文件把这段结论逐条证清，
并给出「3 步就 halt、只读 3 符」的可机检证据。

## 交付

1. `st13_p10`：`st13 (.p11 (.p10 p)) c = liftQ13 (liftQ (st10 p c))`（相位链升降一致）。
2. `delta13_init/eval1/eval2`：三段 δ 的单支（逐字）。
3. `step_init13 / step_eval1_13 / step_eval2_13`：三步的单步（带面逐字，右移/原地）。
4. `run_init_one/two/three`：`init` → `eval1` → `eval2` → `halt` 的 1/2/3 步全配置。
5. `init_trace`：四相状态序列（item 1 的「只读 3 个输入符号」机检）。
6. `init_ignores_tail`：同前三符、异尾巴 → 3 步后 `state/left/head` 完全相同。
7. `init_halted_by_three` / `init_halts_by_three`：3 步即 halted，`run 4 = run 3`。
8. `init_not_driver`：把「3 步就 halt」写成定理（结论定理）。
9. 具体值：`init_ttt_accept`（`[T,T,T] → z1 → accept`）、`init_ttf_reject`
   （`[T,T,F] → z0 → reject`）——一对 `≠` 证据（z1 ≠ z0）。
-/

import PvsNP.SavitchBackMerge

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchInitAudit

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchPushExit SavitchBackMerge

/-! ## §1 相位链升降：`st13 (.p11 (.p10 p)) c = liftQ13 (liftQ (st10 p c))` -/

/-- `Ph10` 的状态字面经两级 `lift` 抬到 `Fin 108`，值与 `st13` 直接写法一致。 -/
theorem st13_p10 (p : Ph10) (c : SG) :
    st13 (.p11 (.p10 p)) c = liftQ13 (liftQ (st10 p c)) := by
  rw [st13_lift, st11_lift]

/-- `sgOf` 把输入编码读回来：`true → z1`、`false → z0`。 -/
theorem sgOf_inp (b : Bool) : sgOf (realTM13.inp b) = if b then SG.z1 else SG.z0 := by
  cases b <;> rfl

/-- `andSG` 的值永远落在 `{z0, z1}`（因此 `halt` 相一定是接受或拒绝）。 -/
theorem andSG_z (x y : SG) : andSG x y = .z1 ∨ andSG x y = .z0 := by
  cases x <;> cases y <;> simp [andSG]

/-! ## §2 δ 三段单支（逐字） -/

/-- `init` 读首符：进位 := `sgOf g`，写回、右移，转 `eval1`。 -/
theorem delta13_init (c : SG) (g : Alph) :
    delta13 (st13 (.p11 (.p10 .init)) c) g
      = (st13 (.p11 (.p10 .eval1)) (sgOf g), g, Dir.right) := by
  have step1 : delta13 (st13 (.p11 (.p10 .init)) c) g
      = lift3_13 (delta11 (st11 (.p10 .init) c) g) := by
    simp [delta13, phOf13_st, carryOf13_st]
  have step2 : delta11 (st11 (.p10 .init) c) g = lift3 (delta10 (st10 .init c) g) := by
    simp [delta11, phOf11_st, carryOf11_st]
  have step3 : delta10 (st10 .init c) g = (st10 .eval1 (sgOf g), g, Dir.right) := by
    simp [delta10, phOf10_st]
  rw [step1, step2, step3]
  simp only [lift3_13, lift3]
  rw [st13_p10]

/-- `eval1` 读第二符：进位 := `orSG 旧进位 (sgOf g)`，写回、右移，转 `eval2`。 -/
theorem delta13_eval1 (c : SG) (g : Alph) :
    delta13 (st13 (.p11 (.p10 .eval1)) c) g
      = (st13 (.p11 (.p10 .eval2)) (orSG c (sgOf g)), g, Dir.right) := by
  have step1 : delta13 (st13 (.p11 (.p10 .eval1)) c) g
      = lift3_13 (delta11 (st11 (.p10 .eval1) c) g) := by
    simp [delta13, phOf13_st, carryOf13_st]
  have step2 : delta11 (st11 (.p10 .eval1) c) g = lift3 (delta10 (st10 .eval1 c) g) := by
    simp [delta11, phOf11_st, carryOf11_st]
  have step3 : delta10 (st10 .eval1 c) g = (st10 .eval2 (orSG c (sgOf g)), g, Dir.right) := by
    simp [delta10, phOf10_st, carryOf10_st]
  rw [step1, step2, step3]
  simp only [lift3_13, lift3]
  rw [st13_p10]

/-- `eval2` 读第三符：进位 := `andSG 旧进位 (sgOf g)`，写回、原地，转 `halt`。 -/
theorem delta13_eval2 (c : SG) (g : Alph) :
    delta13 (st13 (.p11 (.p10 .eval2)) c) g
      = (st13 (.p11 (.p10 .halt)) (andSG c (sgOf g)), g, Dir.stay) := by
  have step1 : delta13 (st13 (.p11 (.p10 .eval2)) c) g
      = lift3_13 (delta11 (st11 (.p10 .eval2) c) g) := by
    simp [delta13, phOf13_st, carryOf13_st]
  have step2 : delta11 (st11 (.p10 .eval2) c) g = lift3 (delta10 (st10 .eval2 c) g) := by
    simp [delta11, phOf11_st, carryOf11_st]
  have step3 : delta10 (st10 .eval2 c) g = (st10 .halt (andSG c (sgOf g)), g, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  rw [step1, step2, step3]
  simp only [lift3_13, lift3]
  rw [st13_p10]

/-! ## §3 三步单步（带面逐字） -/

/-- `init` 一步：读 `g`、右移，头落到第二符 `b`，转 `eval1`。 -/
theorem step_init13 (c : SG) (l : List Alph) (g b : Alph) (r : List Alph) :
    realTM13.step (⟨st13 (.p11 (.p10 .init)) c, l, g, b :: r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .eval1)) (sgOf g), g :: l, b, r⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .init)) (by decide) c l g (b :: r)
  have hδ := delta13_init c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-- `eval1` 一步：读 `g`、右移，头落到第三符 `b`，转 `eval2`。 -/
theorem step_eval1_13 (c : SG) (l : List Alph) (g b : Alph) (r : List Alph) :
    realTM13.step (⟨st13 (.p11 (.p10 .eval1)) c, l, g, b :: r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .eval2)) (orSG c (sgOf g)), g :: l, b, r⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .eval1)) (by decide) c l g (b :: r)
  have hδ := delta13_eval1 c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-- `eval2` 一步：读 `g`、原地 `stay`（头不动），转 `halt`。 -/
theorem step_eval2_13 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM13.step (⟨st13 (.p11 (.p10 .eval2)) c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .halt)) (andSG c (sgOf g)), l, g, r⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .eval2)) (by decide) c l g r
  have hδ := delta13_eval2 c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-! ## §4 从 `init` 起 1/2/3 步的全配置 -/

/-- `TM.init` 打开成显式配置（头在首符，右带是尾巴的编码）。 -/
theorem init_cfg (b0 b1 b2 : Bool) (rest : List Bool) :
    realTM13.init (b0 :: b1 :: b2 :: rest)
      = ⟨st13 (.p11 (.p10 .init)) .bl, [],
          realTM13.inp b0, realTM13.inp b1 :: realTM13.inp b2 :: rest.map realTM13.inp⟩ := by
  simp [TM.init, realTM13]

/-- **1 步**：`init` 读 `b0`，头到 `b1`。 -/
theorem run_init_one (b0 b1 b2 : Bool) (rest : List Bool) :
    realTM13.run 1 (realTM13.init (b0 :: b1 :: b2 :: rest))
      = ⟨st13 (.p11 (.p10 .eval1)) (sgOf (realTM13.inp b0)),
          [realTM13.inp b0], realTM13.inp b1, realTM13.inp b2 :: rest.map realTM13.inp⟩ := by
  change realTM13.step (realTM13.init (b0 :: b1 :: b2 :: rest)) = _
  rw [init_cfg, step_init13]

/-- **2 步**：`eval1` 读 `b1`，头到 `b2`。 -/
theorem run_init_two (b0 b1 b2 : Bool) (rest : List Bool) :
    realTM13.run 2 (realTM13.init (b0 :: b1 :: b2 :: rest))
      = ⟨st13 (.p11 (.p10 .eval2))
            (orSG (sgOf (realTM13.inp b0)) (sgOf (realTM13.inp b1))),
          [realTM13.inp b1, realTM13.inp b0], realTM13.inp b2, rest.map realTM13.inp⟩ := by
  change realTM13.step (realTM13.step (realTM13.init (b0 :: b1 :: b2 :: rest))) = _
  rw [init_cfg, step_init13, step_eval1_13]

/-- **3 步（验收，卡第 2 条）**：`eval2` 读 `b2`、原地转 `halt`；
最终进位 = `andSG (orSG 旧 旧) 旧`，左带 `[b1, b0]`、头 `b2`、右带 = 未动的 `rest`。 -/
theorem run_init_three (b0 b1 b2 : Bool) (rest : List Bool) :
    realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest))
      = ⟨st13 (.p11 (.p10 .halt))
            (andSG (orSG (sgOf (realTM13.inp b0)) (sgOf (realTM13.inp b1)))
              (sgOf (realTM13.inp b2))),
          [realTM13.inp b1, realTM13.inp b0], realTM13.inp b2, rest.map realTM13.inp⟩ := by
  change realTM13.step (realTM13.step (realTM13.step
    (realTM13.init (b0 :: b1 :: b2 :: rest)))) = _
  rw [init_cfg, step_init13, step_eval1_13, step_eval2_13]

/-! ## §5 item 1：`init → eval1 → eval2 → halt`，只读 3 个输入符号 -/

/-- 四相状态序列（逐字）。这就是「`init` 只驱动 3 个输入符号」的机检。 -/
theorem init_trace (b0 b1 b2 : Bool) (rest : List Bool) :
    (realTM13.init (b0 :: b1 :: b2 :: rest)).state
        = st13 (.p11 (.p10 .init)) .bl
    ∧ (realTM13.run 1 (realTM13.init (b0 :: b1 :: b2 :: rest))).state
        = st13 (.p11 (.p10 .eval1)) (sgOf (realTM13.inp b0))
    ∧ (realTM13.run 2 (realTM13.init (b0 :: b1 :: b2 :: rest))).state
        = st13 (.p11 (.p10 .eval2))
            (orSG (sgOf (realTM13.inp b0)) (sgOf (realTM13.inp b1)))
    ∧ (realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest))).state
        = st13 (.p11 (.p10 .halt))
            (andSG (orSG (sgOf (realTM13.inp b0)) (sgOf (realTM13.inp b1)))
              (sgOf (realTM13.inp b2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [init_cfg]
  · rw [run_init_one]
  · rw [run_init_two]
  · rw [run_init_three]

/-! ## §6 item 4：`init` 3 步后忽略尾巴（同前三符 → 同 `state/left/head`） -/

/-- 前 3 个输入符号相同、尾巴不同的两条输入，3 步后 `state`、`left`、`head`
    逐个相同（`right` 仍是各自未动的 `rest.map inp`，说明尾巴没被读过/写过）。 -/
theorem init_ignores_tail (b0 b1 b2 : Bool) (rest rest' : List Bool) :
    (realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest))).state
      = (realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest'))).state
    ∧ (realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest))).left
      = (realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest'))).left
    ∧ (realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest))).head
      = (realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest'))).head
    ∧ (realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest))).right
      = rest.map realTM13.inp := by
  rw [run_init_three, run_init_three]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## §7 item 3：3 步即 halted，`run 4 = run 3` -/

/-- 3 步后已 halted：`halt` 相 + 进位 ∈ `{z0, z1}` ⇒ 落在 accept/reject。 -/
theorem init_halted_by_three (b0 b1 b2 : Bool) (rest : List Bool) :
    realTM13.halted (realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest))) := by
  rw [run_init_three]
  rcases andSG_z (orSG (sgOf (realTM13.inp b0)) (sgOf (realTM13.inp b1)))
    (sgOf (realTM13.inp b2)) with h | h
  · left; simp only [TM.halted]; rw [h]; rfl
  · right; simp only [TM.halted]; rw [h]; rfl

/-- halted + `3 ≤ 4` ⇒ `run 4 = run 3`（停机态是定点）。 -/
theorem init_halts_by_three (b0 b1 b2 : Bool) (rest : List Bool) :
    realTM13.halted (realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest)))
    ∧ realTM13.run 4 (realTM13.init (b0 :: b1 :: b2 :: rest))
      = realTM13.run 3 (realTM13.init (b0 :: b1 :: b2 :: rest)) := by
  refine ⟨init_halted_by_three b0 b1 b2 rest, ?_⟩
  exact TM.run_stable realTM13 (init_halted_by_three b0 b1 b2 rest) (by decide)

/-! ## §8 item 5：`init_not_driver`（结论定理） -/

/-- **结论**：`init` 从任何输入起，**至多 3 步就 halted**——它不是完整 Savitch 驱动。
    （真驱动要从 `test` 相进 `pushRd/descend/pop*` 循环；`init` 3 步直接 `halt`，到不了 `test`。） -/
theorem init_not_driver (x : List Bool) (b0 b1 b2 : Bool) (rest : List Bool)
    (hx : x = b0 :: b1 :: b2 :: rest) :
    realTM13.halted (realTM13.run 3 (realTM13.init x)) := by
  subst hx
  exact init_halted_by_three b0 b1 b2 rest

/-! ## §9 具体值（≠ 证据：`z1 ≠ z0`） -/

/-- `[T,T,T]`：3 步进位 = `andSG (orSG z1 z1) z1 = z1` ⇒ **accept**。 -/
theorem init_ttt_accept :
    (realTM13.run 3 (realTM13.init [true, true, true])).state = realTM13.accept := by
  rw [run_init_three]
  simp [realTM13, sgOf_inp, sgOf_symOf, orSG, andSG]

/-- `[T,T,F]`：3 步进位 = `andSG (orSG z1 z1) z0 = z0` ⇒ **reject**（与上一行 `z1 ≠ z0`）。 -/
theorem init_ttf_reject :
    (realTM13.run 3 (realTM13.init [true, true, false])).state = realTM13.reject := by
  rw [run_init_three]
  simp [realTM13, sgOf_inp, sgOf_symOf, orSG, andSG]

theorem init_ttt_ne_ttf :
    realTM13.accept ≠ realTM13.reject := by
  intro h
  have := st13_inj (show st13 (.p11 (.p10 .halt)) .z1 = st13 (.p11 (.p10 .halt)) .z0 from h)
  exact SG.noConfusion this.2

/-! ## §10 `#eval` 机检：3 步停在 halt 相（状态字 = 36 + cid） -/

#eval (realTM13.run 3 (realTM13.init [true, true, true])).state.val   -- 39 = 9*4+3 (halt,z1)
#eval (realTM13.run 3 (realTM13.init [true, true, false])).state.val  -- 38 = 9*4+2 (halt,z0)
#eval (realTM13.run 3 (realTM13.init [true, true, true, false, false])).state.val -- 39 尾巴无关

/-! ## §11 公理自检 -/

#print axioms st13_p10
#print axioms delta13_init
#print axioms delta13_eval1
#print axioms delta13_eval2
#print axioms step_init13
#print axioms step_eval1_13
#print axioms step_eval2_13
#print axioms run_init_three
#print axioms init_trace
#print axioms init_ignores_tail
#print axioms init_halted_by_three
#print axioms init_halts_by_three
#print axioms init_not_driver
#print axioms init_ttt_accept
#print axioms init_ttf_reject

end SavitchInitAudit
end PvsNP
