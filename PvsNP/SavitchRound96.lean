/-
# L8b · 递归一轮真跑：`pushRd → … → merge → depthDec`（96 态本体）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 交付（逐条对应卡片）

1. **压相整段连续跑**（`pushLoop_run`）：从 `pushRd` 入口构型起，一路
   `pushRd → pushWr → pushRd → …` 把整段源帧搬上栈顶，**2·|L| 步**，
   出口构型逐字（状态 `pushRd`、进位 = 最后读的那格、栈面 = `L.reverse ++ stk`、
   头空白、右带空）。
2. **压相终止边**（`roundFromPush_run`）：再 1 步撞到空白 → `halt`，共 **2·|L|+1 步**。
3. **断点（这是本轮唯一验收的真结论）**：`pushRd` 读到空白转 `halt`，而 `halt`
   是**真死点**（`halt_run_stuck`：任意 `k` 步构型不变）。所以
   「压帧 → test → descend」这一段在本机器上**跑不通**：`test`/`descend` 两个相位
   在 `delta10` 里是恒等（`_` 支），且根本到不了——先被 `pushRd` 的空白支送进 `halt`。
   缺的正是「`pushRd` 终止 → `test`」这一条边（一个 `postPush` 转接相）。
4. **回溯/合并尾段整段连续跑**（`tail_run`，6 步）与**连跑两轮**（`tail_twice`，12 步）：
   `back → bkShift → bkJoin → mergeAll → postMerge → depthDec → back`，构型逐字；
   该尾段形状在出口复现（`back` 入口），所以能真迭代两轮。
5. 步数闭式：压帧 `2·frameWidth n + 1 = 6·W n + 3`（`roundFromPush_steps_closed`）；
   尾段 `6`、两轮 `12`。

## 诚实边界

整轮（含 `test`/`descend`/`popRd`/`base`）**没有**连续跑通，断点已用定理钉死
（不是「没做」，是「这台机器的 δ 里没这条边」）。尾段之所以能连跑，是因为它的
入口/出口形状相同（`back`，头在进位格），这是它可迭代的结构原因。
-/

import PvsNP.SavitchFinalLoop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchRound96

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2

/-! ## §1 压相的单步（`pushRd`/`pushWr` 在 `realTM10` 上逐字） -/

/-- `pushRd` 读到非空白：写回原符、`stay`，转 `pushWr`，进位 := 读到的格。 -/
theorem step_pushRd_cons10 (c : SG) (stk : List SG) (a : SG) (t : List SG) :
    realTM10.step (⟨st10 .pushRd c, stk.map symOf, symOf a, t.map symOf⟩
        : Cfg (Fin 96) Alph)
      = ⟨st10 .pushWr a, stk.map symOf, symOf a, t.map symOf⟩ := by
  have hlt := not_halted10 (p := .pushRd) (by decide) c (stk.map symOf) (symOf a) (t.map symOf)
  have hδ : delta10 (st10 .pushRd c) (symOf a)
      = (st10 .pushWr a, symOf a, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st, sgOf_symOf, symOf_ne_blank]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-- `pushWr`：写进位符、`right`，该格压进左带栈顶，转 `pushRd`（进位原样）。 -/
theorem step_pushWr10 (c : SG) (stk : List SG) (scr : List SG) :
    realTM10.step (⟨st10 .pushWr c, stk.map symOf, symOf c, scr.map symOf⟩
        : Cfg (Fin 96) Alph)
      = ⟨st10 .pushRd c, symOf c :: stk.map symOf, headSym scr, scr.tail.map symOf⟩ := by
  have hlt := not_halted10 (p := .pushWr) (by decide) c (stk.map symOf) (symOf c) (scr.map symOf)
  have hδ : delta10 (st10 .pushWr c) (symOf c)
      = (st10 .pushRd c, symOf c, Dir.right) := by
    simp [delta10, phOf10_st, carryOf10_st]
  simp only [TM.step, hlt, ite_false]
  cases scr with
  | nil => simp [TM.move, hδ, realTM10]
  | cons b t => simp [TM.move, hδ, realTM10, List.map_cons]

/-- `pushRd` 读到空白（源段搬空）：转 `halt`，带面一格不动。 -/
theorem step_pushRd_nil10 (c : SG) (stk : List SG) :
    realTM10.step (⟨st10 .pushRd c, stk.map symOf, blankA, []⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .halt c, stk.map symOf, blankA, []⟩ := by
  have hlt := not_halted10 (p := .pushRd) (by decide) c (stk.map symOf) blankA []
  have hδ : delta10 (st10 .pushRd c) blankA = (st10 .halt c, blankA, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-! ## §2 压相整段：`2·|L|` 步连续跑（归纳，不包装） -/

/-- 进位沿源段滚到最后读的那格（`L = []` 时就是入参 `c`）。 -/
def lastCarry (c : SG) (L : List SG) : SG := L.foldl (fun _ a => a) c

/-- **压相整段跑通**：从 `pushRd` 入口（头在 `L` 首格）起 `2·|L|` 个真步，
搬完整个源段，出口构型逐字：栈面 `L.reverse ++ stk`、进位 `lastCarry c L`、
头空白、右带空、状态回到 `pushRd`。 -/
theorem pushLoop_run (L : List SG) (stk : List SG) (c : SG) :
    realTM10.run (2 * L.length)
      (⟨st10 .pushRd c, stk.map symOf, headSym L, L.tail.map symOf⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .pushRd (lastCarry c L), (L.reverse ++ stk).map symOf, blankA, []⟩ := by
  induction L generalizing stk c with
  | nil => rfl
  | cons a t ih =>
      have hlen : 2 * (a :: t).length = 2 + 2 * t.length := by
        simp only [List.length_cons]; ring
      rw [hlen, TM.run_add realTM10 2 (2 * t.length)]
      show realTM10.run (2 * t.length)
        (realTM10.step (realTM10.step
          (⟨st10 .pushRd c, stk.map symOf, symOf a, t.map symOf⟩ : Cfg (Fin 96) Alph)))
        = ⟨st10 .pushRd (lastCarry c (a :: t)), ((a :: t).reverse ++ stk).map symOf,
           blankA, []⟩
      rw [step_pushRd_cons10, step_pushWr10, ← List.map_cons]
      rw [ih (a :: stk) a]
      simp [lastCarry, List.foldl_cons, List.reverse_cons, List.map_cons, List.append_assoc]

/-- **压相 + 终止边**：再 1 步撞空白 → `halt`，共 `2·|L| + 1` 步，出口逐字。 -/
theorem roundFromPush_run (L : List SG) (stk : List SG) (c : SG) :
    realTM10.run (2 * L.length + 1)
      (⟨st10 .pushRd c, stk.map symOf, headSym L, L.tail.map symOf⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .halt (lastCarry c L), (L.reverse ++ stk).map symOf, blankA, []⟩ := by
  rw [TM.run_add realTM10 (2 * L.length) 1, pushLoop_run L stk c]
  show realTM10.step ⟨st10 .pushRd (lastCarry c L), (L.reverse ++ stk).map symOf,
    blankA, []⟩ = _
  rw [step_pushRd_nil10]

/-- **带面逐字（验收）**：整段压相后带上恰好是 `L.reverse ++ stk`（左带）、
头空白、右带空——一格不多一格不少。 -/
theorem round_face (L : List SG) (stk : List SG) (c : SG) :
    (realTM10.run (2 * L.length + 1)
      (⟨st10 .pushRd c, stk.map symOf, headSym L, L.tail.map symOf⟩ : Cfg (Fin 96) Alph)).left
      = (L.reverse ++ stk).map symOf ∧
    (realTM10.run (2 * L.length + 1)
      (⟨st10 .pushRd c, stk.map symOf, headSym L, L.tail.map symOf⟩ : Cfg (Fin 96) Alph)).head
      = blankA ∧
    (realTM10.run (2 * L.length + 1)
      (⟨st10 .pushRd c, stk.map symOf, headSym L, L.tail.map symOf⟩ : Cfg (Fin 96) Alph)).right
      = [] := by
  rw [roundFromPush_run]; exact ⟨rfl, rfl, rfl⟩

/-! ## §3 断点：`pushRd` 终止送进 `halt`，而 `halt` 是真死点 -/

/-- `halt`（任意进位）上真机一步不动：`z1`/`z0` 是停机态，`bl`/`md` 走 `delta10` 的
`_` 恒等支。 -/
theorem step_halt_any (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM10.step (⟨st10 .halt c, l, g, r⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .halt c, l, g, r⟩ := by
  by_cases hh : realTM10.halted (⟨st10 .halt c, l, g, r⟩ : Cfg (Fin 96) Alph)
  · exact TM.step_of_halted realTM10 hh
  · have hδ : delta10 (st10 .halt c) g = (st10 .halt c, g, Dir.stay) := by
      unfold delta10
      rw [phOf10_st .halt c]
    simp only [TM.step, hh, ite_false]
    simp [TM.move, hδ, realTM10]

/-- **`halt` 死点**：进去以后任意 `k` 步构型不变。 -/
theorem halt_run_stuck (c : SG) (l : List Alph) (g : Alph) (r : List Alph) (k : ℕ) :
    realTM10.run k (⟨st10 .halt c, l, g, r⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .halt c, l, g, r⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [TM.run, step_halt_any, ih]

/-- **断点钉死**：压完一整段后，任何 `k` 步都还停在 `halt`——`test`/`descend`/
`popRd`/`base`/`merge*`/`depthDec` 一个也到不了。缺的就是
「`pushRd` 终止 → `test`」这条边。 -/
theorem round_stuck_at_push_end (L : List SG) (stk : List SG) (c : SG) (k : ℕ) :
    realTM10.run k (realTM10.run (2 * L.length + 1)
        (⟨st10 .pushRd c, stk.map symOf, headSym L, L.tail.map symOf⟩ : Cfg (Fin 96) Alph))
      = ⟨st10 .halt (lastCarry c L), (L.reverse ++ stk).map symOf, blankA, []⟩ := by
  rw [roundFromPush_run]
  exact halt_run_stuck (lastCarry c L) _ blankA [] k

/-- 出口状态逐字是 `halt`：`test` 相位（`st10 .test _`）**不可能**出现在压相之后。 -/
theorem round_never_test (L : List SG) (stk : List SG) (c : SG) (k : ℕ) (c' : SG) :
    (realTM10.run k (realTM10.run (2 * L.length + 1)
        (⟨st10 .pushRd c, stk.map symOf, headSym L, L.tail.map symOf⟩
          : Cfg (Fin 96) Alph))).state ≠ st10 .test c' := by
  rw [round_stuck_at_push_end]
  intro h
  exact absurd (st10_inj h).1 (by decide)

/-! ## §4 尾段：`back → merge → depthDec → back`（6 步连续跑，可迭代） -/

/-- `postMerge` → `depthDec`（转接相，带面一格不动）。 -/
theorem step_postMerge10 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM10.step (⟨st10 .postMerge c, l, g, r⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .depthDec c, l, g, r⟩ := by
  have hlt := not_halted10 (p := .postMerge) (by decide) c l g r
  have hδ : delta10 (st10 .postMerge c) g = (st10 .depthDec c, g, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-- `depthDec` 见 `z1`：写回 `z1`、`stay`，转 `back`（进位强制 `z1`）。 -/
theorem step_depthDec_z1 (c : SG) (l : List Alph) (r : List Alph) :
    realTM10.step (⟨st10 .depthDec c, l, symOf SG.z1, r⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .back SG.z1, l, symOf SG.z1, r⟩ := by
  have hlt := not_halted10 (p := .depthDec) (by decide) c l (symOf SG.z1) r
  have hδ : delta10 (st10 .depthDec c) (symOf SG.z1)
      = (st10 .back SG.z1, symOf SG.z1, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st, symOf_ne_blank]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM10]

/-- **尾段整段**：从 `back`（进位 `z1`，头在进位格）起 **6 个真步**：
`back` 3 步到 `mergeAll`、1 步合成、1 步 `postMerge` 转接、1 步 `depthDec` 收口回
`back`。出口构型逐字：栈顶多一格 `z1`、进位 `z1`、草稿少一格。中间构型是
`edge_back_mergeAll`/`step_mergeAll_compute` 的**逐字出口**，不是另起重证。 -/
theorem tail_run (stk t : List SG) :
    realTM10.run 6
      (⟨st10 .back SG.z1, stk.map symOf, symOf SG.z1, (SG.z1 :: t).map symOf⟩
        : Cfg (Fin 96) Alph)
      = ⟨st10 .back SG.z1, symOf SG.z1 :: stk.map symOf, symOf SG.z1, t.map symOf⟩ := by
  rw [show 6 = 3 + 1 + 1 + 1 from rfl,
    TM.run_add realTM10 3 (1 + 1 + 1), TM.run_add realTM10 1 (1 + 1),
    TM.run_add realTM10 1 1]
  rw [edge_back_mergeAll]
  show realTM10.step (realTM10.step (realTM10.step
    (⟨st10 .mergeAll SG.z1, List.map symOf (SG.z1 :: stk), symOf SG.z1, t.map symOf⟩
      : Cfg (Fin 96) Alph))) = _
  rw [step_mergeAll_compute SG.z1 SG.z1 (SG.z1 :: stk) t]
  show realTM10.step (realTM10.step
    (⟨st10 .postMerge (andSG SG.z1 SG.z1), (SG.z1 :: stk).map symOf,
      symOf (andSG SG.z1 SG.z1), t.map symOf⟩ : Cfg (Fin 96) Alph)) = _
  rw [show andSG SG.z1 SG.z1 = SG.z1 from rfl,
    step_postMerge10, step_depthDec_z1]
  rfl

/-- **连跑两轮（尾段迭代）**：形状在出口复现（`back`，头在进位格），所以
`run 12` = 两段 `run 6` 首尾逐字相接；出口栈顶多两格、草稿少两格。 -/
theorem tail_twice (stk t2 : List SG) :
    realTM10.run 12
      (⟨st10 .back SG.z1, stk.map symOf, symOf SG.z1,
        (SG.z1 :: SG.z1 :: t2).map symOf⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .back SG.z1, symOf SG.z1 :: symOf SG.z1 :: stk.map symOf, symOf SG.z1,
         t2.map symOf⟩ := by
  rw [show 12 = 6 + 6 from rfl, TM.run_add realTM10 6 6, tail_run stk (SG.z1 :: t2)]
  exact tail_run (SG.z1 :: stk) t2

/-! ## §5 步数闭式 -/

/-- 压一整帧（源段 = `frame n l r c` 的反序）：`2·frameWidth n + 1` 步。 -/
theorem roundFromPush_frame_run (n l r c' : ℕ) (stk : List SG) (c : SG) :
    realTM10.run (2 * (frame n l r c').length + 1)
      (⟨st10 .pushRd c, stk.map symOf, headSym (frame n l r c').reverse,
        (frame n l r c').reverse.tail.map symOf⟩ : Cfg (Fin 96) Alph)
      = ⟨st10 .halt (lastCarry c (frame n l r c').reverse),
         (frame n l r c' ++ stk).map symOf, blankA, []⟩ := by
  rw [show 2 * (frame n l r c').length + 1
        = 2 * ((frame n l r c').reverse).length + 1 from by simp,
    roundFromPush_run, List.reverse_reverse]

/-- **步数闭式**：`2·frameWidth n + 1 = 6·W n + 3`。 -/
theorem roundFromPush_steps_closed (n : ℕ) :
    2 * frameWidth n + 1 = 6 * W n + 3 := by
  unfold frameWidth; ring

/-- 尾段步数闭式（字面）：6 步一轮、12 步两轮。 -/
theorem tail_steps_closed : (6 : ℕ) = 3 + 1 + 1 + 1 ∧ (12 : ℕ) = 6 + 6 := ⟨rfl, rfl⟩

/-! ## §6 状态数（96 字面，不随 n 变） -/

theorem round_state_count (n : ℕ) : stateCount10 n = 96 := stateCount10_eq n

/-! ## §7 数值自检 -/

#eval (2 * frameWidth 4 + 1, 6 * W 4 + 3)
#eval (st10 .pushRd .bl).val
#eval (realTM10.run 1 (⟨st10 .pushRd SG.bl, [], symOf SG.z1, []⟩
        : Cfg (Fin 96) Alph)).state
example : 2 * frameWidth 1024 + 1 = 6 * W 1024 + 3 := by
  rw [roundFromPush_steps_closed]

/-! ## §8 公理自检 -/

#print axioms step_pushRd_cons10
#print axioms step_pushWr10
#print axioms step_pushRd_nil10
#print axioms pushLoop_run
#print axioms roundFromPush_run
#print axioms round_face
#print axioms step_halt_any
#print axioms halt_run_stuck
#print axioms round_stuck_at_push_end
#print axioms round_never_test
#print axioms step_postMerge10
#print axioms step_depthDec_z1
#print axioms tail_run
#print axioms tail_twice
#print axioms roundFromPush_frame_run
#print axioms roundFromPush_steps_closed

end SavitchRound96
end PvsNP
