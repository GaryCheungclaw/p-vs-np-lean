/-
# L10d · 第五条边：`backOpen → readParent`（`realTM13`，`Fin 108`）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 核对结论（先回答卡上第 1 条）

`Ph10` 的 `peekGo` **已经就是**「走 `parentAccOffset n` 格到父累加格」的走格器：
空白 → 原地右移一格（状态字不动），碰到记号 `md` → 原地转 `readParent`。
它不是三相循环，而是**单相自环 + 终点换相**，所以「相数」是 **1**，不是 `2W+3`。

`realTM13`（27 相 = `Ph13`，`Fin 108`）的 δ 经
`delta13 .p11 → delta11 .p10 → delta10` 逐字委托，`peekGo`/`backOpen`/`readParent`
三相**都已在真 δ 表里**（`peekGo` 状态字 `21*4+cid`）。因此这条边**不需要新相**，
只差两条转接在 `Fin 108` 层的定理：

* `backOpen → peekGo`（1 步，`stay`，状态字 `32+cid → 84+cid`）；
* `peekGo → readParent`（1 步，`stay`，状态字 `84+cid → 40+cid`，只在 `md` 上）。

两条都在本文件证成（`step_backOpen_peek13` / `step_peek_md13`）。

## 步数（闭式，写死）

`readParentSteps n = parentAccOffset n + 1 = 2 * W n + 3`。
从 `backOpen` 入口面（头空白，右侧 `parentAccOffset n - 2` 个空白后是 `md`）起，
`readParentSteps n` 个真步落到 `readParent` 入口面，三字段逐字见
`edge_backOpen_readParent13`。

## 诚实边界（卡第 4 条的正解）

`SavitchEdgePlan.plan_table` 里写的「`2W+3` 相」是**步数**，不是相数。
固定状态机（`Fin 108`，`stateCount13 = 108` 与 `n` 无关）完全可以走这条边：
**1 相自环**把 `2W+3` 步摊开。`steps_not_one` / `more_steps_than_phases` /
`state_count_indep_of_n` 把「步数随 n 变、状态数不变」钉死——这不是硬凑，
是「相 ≠ 步」这条账在真 δ 上的体现。

另：卡里写的第二条转接 `eval2 → readParent` 在 δ 表里**不存在**（`eval2 → halt`，
见 `delta10`）。走格器的真实转接是 `peekGo → readParent`。本文件按后者证。
-/

import PvsNP.SavitchBackMerge

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchBackOpenReadParent

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM
  SavitchRealTQBF2 SavitchFinalLoop SavitchPushExit SavitchBackMerge SavitchDepth2

/-! ## §1 `Fin 108` 上的相/状态字速记 -/

/-- `backOpen` 在 `Fin 108` 里的状态字（`Ph13.p11 (Ph11.p10 (Ph10.backOpen))`）。 -/
abbrev sbOpen (c : SG) : Fin 108 := st13 (.p11 (.p10 .backOpen)) c

/-- `peekGo` 在 `Fin 108` 里的状态字。 -/
abbrev sPeek (c : SG) : Fin 108 := st13 (.p11 (.p10 .peekGo)) c

/-- `readParent` 在 `Fin 108` 里的状态字。 -/
abbrev sRead (c : SG) : Fin 108 := st13 (.p11 (.p10 .readParent)) c

/-- 走格器的相位编号 = 21（`Ph10.peekGo`），`SavitchEdgePlan` 方案里的「新相」其实早在了。 -/
theorem peekGo_phIdx : phIdx10 Ph10.peekGo = 21 := rfl

/-- 三个入口状态字的具体数值（`z1` 进位）：`backOpen = 35`、`readParent = 43`、`peekGo = 87`。 -/
theorem entry_state_vals :
    (sbOpen SG.z1).val = 35 ∧ (sRead SG.z1).val = 43 ∧ (sPeek SG.z1).val = 87 := by
  decide

/-- 三个入口状态字两两不同（`≠` 证据用的原子）。 -/
theorem backOpen_ne_readParent_state {c c' : SG} : sbOpen c ≠ sRead c' := by
  intro h
  exact absurd (st13_inj h).1 (by decide)

/-! ## §2 δ 的三条单支（在 `Fin 108` 上逐字） -/

/-- `backOpen` 支：原地 `stay`，转 `peekGo`，状态字 `32+cid → 84+cid`。 -/
theorem delta13_backOpen (c : SG) (g : Alph) :
    delta13 (sbOpen c) g = (sPeek c, g, Dir.stay) := by
  rw [delta13_p11 (.p10 .backOpen) (by decide) c g]
  have h11 : delta11 (st11 (.p10 .backOpen) c) g
      = (st11 (.p10 .peekGo) c, g, Dir.stay) := by
    have hq : phOf11 (st11 (.p10 .backOpen) c) = .p10 .backOpen := phOf11_st _ c
    have hc : carryOf11 (st11 (.p10 .backOpen) c) = c := carryOf11_st _ c
    unfold delta11
    rw [hq, hc]
    unfold delta10
    simp only [phOf10_st, carryOf10_st, lift3, liftQ, st11_lift]
  rw [h11]
  simp [lift3_13, lift3, liftQ13, liftQ, st13_lift, st11_lift]

/-- `peekGo` 在空白上：原地右移一格，状态字不动（`84+cid → 84+cid`）。 -/
theorem delta13_peek_blank (c : SG) :
    delta13 (sPeek c) blankA = (sPeek c, blankA, Dir.right) := by
  rw [delta13_p11 (.p10 .peekGo) (by decide) c blankA]
  have h11 : delta11 (st11 (.p10 .peekGo) c) blankA
      = (st11 (.p10 .peekGo) c, blankA, Dir.right) := by
    have hq : phOf11 (st11 (.p10 .peekGo) c) = .p10 .peekGo := phOf11_st _ c
    have hc : carryOf11 (st11 (.p10 .peekGo) c) = c := carryOf11_st _ c
    unfold delta11
    rw [hq, hc]
    unfold delta10
    simp [phOf10_st, carryOf10_st, lift3, liftQ, st11_lift]
  rw [h11]
  simp [lift3_13, lift3, liftQ13, liftQ, st13_lift, st11_lift]

/-- `peekGo` 在 `md` 上：原地 `stay`，转 `readParent`（`84+cid → 40+cid`）。 -/
theorem delta13_peek_md (c : SG) :
    delta13 (sPeek c) (symOf SG.md) = (sRead c, symOf SG.md, Dir.stay) := by
  rw [delta13_p11 (.p10 .peekGo) (by decide) c (symOf SG.md)]
  have h11 : delta11 (st11 (.p10 .peekGo) c) (symOf SG.md)
      = (st11 (.p10 .readParent) c, symOf SG.md, Dir.stay) := by
    have hq : phOf11 (st11 (.p10 .peekGo) c) = .p10 .peekGo := phOf11_st _ c
    have hc : carryOf11 (st11 (.p10 .peekGo) c) = c := carryOf11_st _ c
    unfold delta11
    rw [hq, hc]
    unfold delta10
    simp [phOf10_st, carryOf10_st, symOf_ne_blank SG.md, lift3, liftQ, st11_lift]
  rw [h11]
  simp [lift3_13, lift3, liftQ13, liftQ, st13_lift, st11_lift]

/-! ## §3 三条真单步（`Cfg` 逐字段） -/

/-- 真 δ 单步 `backOpen → peekGo`：带面一格不动，只换状态字。哪里 ≠：状态字 `35 ≠ 87`。 -/
theorem step_backOpen_peek13 (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    realTM13.step (⟨sbOpen c, L, g, R⟩ : Cfg (Fin 108) Alph)
      = ⟨sPeek c, L, g, R⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .backOpen)) (by decide) c L g R
  have hδ : delta13 (sbOpen c) g = (sPeek c, g, Dir.stay) := delta13_backOpen c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-- 真 δ 单步：`peekGo` 读空白右移一格。哪里 ≠：左带多一格空白（`L` vs `blankA :: L`）。 -/
theorem step_peek_blank13 (c : SG) (L rest : List Alph) :
    realTM13.step (⟨sPeek c, L, blankA, blankA :: rest⟩ : Cfg (Fin 108) Alph)
      = ⟨sPeek c, blankA :: L, blankA, rest⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .peekGo)) (by decide) c L blankA (blankA :: rest)
  have hδ : delta13 (sPeek c) blankA = (sPeek c, blankA, Dir.right) := delta13_peek_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-- 真 δ 单步：`peekGo` 头空白、下一格是 `md`——右移一格踏到 `md` 上（头格子变 `md`）。 -/
theorem step_peek_at_md13 (c : SG) (L tail : List Alph) :
    realTM13.step (⟨sPeek c, L, blankA, symOf SG.md :: tail⟩ : Cfg (Fin 108) Alph)
      = ⟨sPeek c, blankA :: L, symOf SG.md, tail⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .peekGo)) (by decide) c L blankA
    (symOf SG.md :: tail)
  have hδ : delta13 (sPeek c) blankA = (sPeek c, blankA, Dir.right) := delta13_peek_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-- 真 δ 单步：`peekGo` 读 `md` 转 `readParent`。哪里 ≠：状态字 `87 ≠ 43`，带面不动。 -/
theorem step_peek_md13 (c : SG) (L tail : List Alph) :
    realTM13.step (⟨sPeek c, L, symOf SG.md, tail⟩ : Cfg (Fin 108) Alph)
      = ⟨sRead c, L, symOf SG.md, tail⟩ := by
  have hlt := not_halted13 (p := .p11 (.p10 .peekGo)) (by decide) c L (symOf SG.md) tail
  have hδ : delta13 (sPeek c) (symOf SG.md) = (sRead c, symOf SG.md, Dir.stay) :=
    delta13_peek_md c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM13]

/-! ## §4 走格器整段：`k` 个空白 + 1 格 `md` -/

/-- 右移 `k` 步穿过 `k` 个空白，状态字不动（`peekGo` 自环）。 -/
theorem run_blanks13 (k : ℕ) (c : SG) (L rest : List Alph) :
    realTM13.run k
      (⟨sPeek c, L, blankA, List.replicate k blankA ++ rest⟩ : Cfg (Fin 108) Alph)
      = ⟨sPeek c, List.replicate k blankA ++ L, blankA, rest⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
      show realTM13.run k (realTM13.step
        ⟨sPeek c, L, blankA, List.replicate (k + 1) blankA ++ rest⟩
          : Cfg (Fin 108) Alph) = _
      have hstep : realTM13.step (⟨sPeek c, L, blankA,
          List.replicate (k + 1) blankA ++ rest⟩ : Cfg (Fin 108) Alph)
          = ⟨sPeek c, blankA :: L, blankA, List.replicate k blankA ++ rest⟩ := by
        rw [List.replicate_succ, List.cons_append]
        exact step_peek_blank13 c L (List.replicate k blankA ++ rest)
      rw [hstep, ih (blankA :: L)]
      rw [show (blankA :: L) = [blankA] ++ L from rfl, ← List.append_assoc,
        ← rep_succ_append]

/-- 走格器全程：`backOpen` 1 步进 `peekGo`，右移 `k` 格空白，踏 `md`，转 `readParent`
——共 `k + 3` 步。 -/
theorem edge_backOpen_peek_gen13 (k : ℕ) (c : SG) (L tail : List Alph) :
    realTM13.run (k + 3)
      (⟨sbOpen c, L, blankA, List.replicate k blankA ++ symOf SG.md :: tail⟩
        : Cfg (Fin 108) Alph)
      = ⟨sRead c, List.replicate (k + 1) blankA ++ L, symOf SG.md, tail⟩ := by
  rw [show k + 3 = ((k + 1) + 1) + 1 from by omega,
    TM.run_add realTM13 ((k + 1) + 1) 1, TM.run_add realTM13 (k + 1) 1]
  conv_lhs => rw [show k + 1 = 1 + k from by omega, TM.run_add realTM13 1 k]
  rw [show realTM13.run 1 (⟨sbOpen c, L, blankA,
      List.replicate k blankA ++ symOf SG.md :: tail⟩ : Cfg (Fin 108) Alph)
      = ⟨sPeek c, L, blankA,
         List.replicate k blankA ++ (symOf SG.md :: tail)⟩ from step_backOpen_peek13 c L _ _]
  rw [run_blanks13 k c L (symOf SG.md :: tail)]
  show realTM13.step (realTM13.step (⟨sPeek c, List.replicate k blankA ++ L,
      blankA, symOf SG.md :: tail⟩ : Cfg (Fin 108) Alph))
    = ⟨sRead c, List.replicate (k + 1) blankA ++ L, symOf SG.md, tail⟩
  rw [step_peek_at_md13 c (List.replicate k blankA ++ L) tail,
    step_peek_md13, List.replicate_succ, List.cons_append]

/-! ## §5 验收：`edge_backOpen_readParent13` -/

/-- **唯一验收**：从 `backOpen` 入口面起，`readParentSteps n = 2W+3` 个真步落到
`readParent` 入口面，**三字段逐字**：
左 = `replicate (parentAccOffset n - 1) blankA ++ L`、头 = `symOf md`、
右 = `tail`。哪里 ≠：状态字 `35 ≠ 43`（`z1`），步数 `2W+3 ≠ 1`。 -/
theorem edge_backOpen_readParent13 (n : ℕ) (c : SG) (L tail : List Alph) :
    realTM13.run (readParentSteps n)
      (⟨sbOpen c, L, blankA,
        List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩
        : Cfg (Fin 108) Alph)
      = ⟨sRead c, List.replicate (parentAccOffset n - 1) blankA ++ L,
         symOf SG.md, tail⟩ := by
  have hN : 2 ≤ parentAccOffset n := by unfold parentAccOffset; omega
  have hcnt : parentAccOffset n - 2 + 3 = readParentSteps n := by
    unfold readParentSteps; omega
  rw [← hcnt]
  exact edge_backOpen_peek_gen13 (parentAccOffset n - 2) c L tail

/-- 步数闭式：`readParentSteps n = 2 * W n + 3`。 -/
theorem readParentSteps_closed13 (n : ℕ) : readParentSteps n = 2 * W n + 3 := by
  unfold readParentSteps parentAccOffset
  ring

/-! ## §6 `≠` 证据（字面数） -/

/-- **步数不是 1**：`2W+3 ≥ 3 > 1`。 -/
theorem readParentSteps_ne_one (n : ℕ) : readParentSteps n ≠ 1 := by
  unfold readParentSteps parentAccOffset
  omega

/-- **`run 1` 的状态字 ≠ `run k` 的状态字**：1 步是 `peekGo`（`87`），`k` 步是
`readParent`（`43`）。 -/
theorem one_step_state_ne_final_state (n : ℕ) (c : SG) (L tail : List Alph) :
    (realTM13.run 1
      (⟨sbOpen c, L, blankA,
        List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩
        : Cfg (Fin 108) Alph)).state ≠
    (realTM13.run (readParentSteps n)
      (⟨sbOpen c, L, blankA,
        List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩
        : Cfg (Fin 108) Alph)).state := by
  have h1 : realTM13.run 1
      (⟨sbOpen c, L, blankA,
        List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩
        : Cfg (Fin 108) Alph)
      = ⟨sPeek c, L, blankA,
         List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩ :=
    step_backOpen_peek13 c L blankA _
  rw [h1, edge_backOpen_readParent13]
  intro h
  exact absurd (st13_inj h).1 (by decide)

/-- **另一个 `≠`**：1 步时头是空白，`k` 步时头是 `md`（带面本身也变了）。 -/
theorem one_step_head_ne_final_head (n : ℕ) (c : SG) (L tail : List Alph) :
    (realTM13.run 1
      (⟨sbOpen c, L, blankA,
        List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩
        : Cfg (Fin 108) Alph)).head ≠
    (realTM13.run (readParentSteps n)
      (⟨sbOpen c, L, blankA,
        List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩
        : Cfg (Fin 108) Alph)).head := by
  have h1 : realTM13.run 1
      (⟨sbOpen c, L, blankA,
        List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩
        : Cfg (Fin 108) Alph)
      = ⟨sPeek c, L, blankA,
         List.replicate (parentAccOffset n - 2) blankA ++ symOf SG.md :: tail⟩ :=
    step_backOpen_peek13 c L blankA _
  rw [h1, edge_backOpen_readParent13]
  exact fun h => absurd h.symm (symOf_ne_blank SG.md)

/-! ## §7 相 ≠ 步（卡第 4 条的账） -/

/-- 走格器用 **1 个相位**（`peekGo` 自环），不是 `2W+3` 个。 -/
def backOpenToReadParentPhases13 : ℕ := 1

theorem phases13_eq : backOpenToReadParentPhases13 = 1 := rfl

/-- **步数严格多于相数**：`2W+3 > 1`，即一个相位扛了随 `n` 变长的路。 -/
theorem more_steps_than_phases (n : ℕ) : backOpenToReadParentPhases13 < readParentSteps n := by
  unfold backOpenToReadParentPhases13 readParentSteps parentAccOffset
  omega

/-- **状态数与 `n` 无关**：`108` 固定，步数变长也不加状态。 -/
theorem state_count_indep_of_n (n m : ℕ) : stateCount13 n = stateCount13 m := by
  simp [stateCount13]

/-- 具体证据：`n = 4` 走 11 步、`n = 8` 走 13 步，但状态数都是 `108`。 -/
theorem steps_differ_states_fixed :
    readParentSteps 4 = 11 ∧ readParentSteps 8 = 13 ∧
    stateCount13 4 = 108 ∧ stateCount13 8 = 108 := by
  refine ⟨by decide, by decide, rfl, rfl⟩

/-! ## §8 数值自检 -/

#eval (sbOpen SG.z1).val
#eval (sPeek SG.z1).val
#eval (sRead SG.z1).val
#eval readParentSteps 4
#eval readParentSteps 8
#eval (realTM13.run 1 (⟨sbOpen SG.z1, [], blankA,
        List.replicate (parentAccOffset 4 - 2) blankA ++ symOf SG.md :: []⟩
        : Cfg (Fin 108) Alph)).state.val
#eval (realTM13.run (readParentSteps 4) (⟨sbOpen SG.z1, [], blankA,
        List.replicate (parentAccOffset 4 - 2) blankA ++ symOf SG.md :: []⟩
        : Cfg (Fin 108) Alph)).state.val
#eval (realTM13.run (readParentSteps 4) (⟨sbOpen SG.z1, [], blankA,
        List.replicate (parentAccOffset 4 - 2) blankA ++ symOf SG.md :: []⟩
        : Cfg (Fin 108) Alph)).left.length

example : stateCount13 3 = 108 := rfl
example : phases13_eq = rfl := rfl
example : (realTM13.run 1 (⟨sbOpen SG.z1, [], blankA, symOf SG.md :: []⟩
    : Cfg (Fin 108) Alph)).state.val = 87 := rfl

/-! ## §9 公理自检 -/

#print axioms entry_state_vals
#print axioms backOpen_ne_readParent_state
#print axioms delta13_backOpen
#print axioms delta13_peek_blank
#print axioms delta13_peek_md
#print axioms step_backOpen_peek13
#print axioms step_peek_blank13
#print axioms step_peek_md13
#print axioms run_blanks13
#print axioms edge_backOpen_peek_gen13
#print axioms edge_backOpen_readParent13
#print axioms readParentSteps_closed13
#print axioms readParentSteps_ne_one
#print axioms one_step_state_ne_final_state
#print axioms one_step_head_ne_final_head
#print axioms more_steps_than_phases
#print axioms state_count_indep_of_n
#print axioms steps_differ_states_fixed

end SavitchBackOpenReadParent
end PvsNP
