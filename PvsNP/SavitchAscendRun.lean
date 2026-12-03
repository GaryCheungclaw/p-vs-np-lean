/-
# L12c · 上升段 run 定理：`backOpen → peekGo → (d 个空白格) → md → readParent → pushRd`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 依据（L11n，`SavitchAscendAlign` 的四条真单步）

- `step_backOpen_peek15`：`backOpen → peekGo`，头格不动、写回原符；
- `step_peek_blank_*15`：`peekGo` 读空白 → `Dir.right`，空白进**左带**；
- `step_peek_md15`：`peekGo` 读 `md` → `readParent`，`stay`；
- `step_readParent15`：`readParent` 写回原符、读数进进位 → `pushRd`。

## 卡面 vs 源码（以源码为准）

- 状态记号：卡写 `st13 (.p11 .peekGo) c`，源码是三层 `st13 (.p11 (.p10 .peekGo)) c`
  —— 即 `SavitchAscendAlign` 的 `sPeek` / `sRead` / `sPush`。
- 卡里的 `mdA` 不存在：记号是 `symOf SG.md`（值 `1`）；空白 `blankA`（值 `4`）。
- **步数**：走完 `d` 个空白格后读头**仍在空白格上**（第 `d` 步把最后一个空白
  写进左带、右带首格已是 `md`）。所以 `d+2` 步只到 `readParent` 入口
  （卡面把它当 `pushRd` 落点，少算 1 步）；到 `pushRd` 是 `d+3`。
  两条都证、都报：`ascend_to_read`（`d+2`）+ `ascend_run`（`d+3`）。
-/

import PvsNP.SavitchAscendAlign
import PvsNP.SavitchDriverBackFix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchAscendRun

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchEnc13Shapes SavitchDriverBackFix SavitchAscendAlign

/-! ## §1 走空白格：每次右移一格、空白进左带（验收 1 的单步版） -/

/-- `peekGo` 读空白、右带非空：右移一格、写空白进左带、新头 = 右带首格。
（L11n 只证了 `b = blankA` 的两案；这里放开 `b`，走 `md` 前的最后一步要用。） -/
theorem step_peek_blank_move (c : SG) (L : List Alph) (b : Alph) (R : List Alph) :
    realTM15.step (⟨sPeek c, L, blankA, b :: R⟩ : Cfg (Fin 108) Alph)
      = ⟨sPeek c, blankA :: L, b, R⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .peekGo)) (by decide) c L blankA (b :: R)
  have hδ : delta15 (sPeek c) blankA = (sPeek c, blankA, Dir.right) := delta15_peek_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- 左带累加 `d` 个空白的写法：`replicate d ++ (blankA :: L) = replicate (d+1) ++ L`。 -/
theorem rep_cons (d : ℕ) (L : List Alph) :
    List.replicate d blankA ++ (blankA :: L) = List.replicate (d + 1) blankA ++ L := by
  induction d with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, ih, List.cons_append]

/-- **走 `d` 个空白格**（验收 1）：`d` 步之后读头仍落在空白格上，`d` 个空白
逐个进左带；右带 `R`（其首格即 `md`）一格未动。 -/
theorem peek_walk (d : ℕ) (c : SG) (L R : List Alph) :
    realTM15.run d ⟨sPeek c, L, blankA, List.replicate d blankA ++ R⟩ =
      ⟨sPeek c, List.replicate d blankA ++ L, blankA, R⟩ := by
  induction d generalizing L with
  | zero => rfl
  | succ d ih =>
    show realTM15.run d
        (realTM15.step ⟨sPeek c, L, blankA, blankA :: (List.replicate d blankA ++ R)⟩)
      = ⟨sPeek c, List.replicate (d + 1) blankA ++ L, blankA, R⟩
    rw [step_peek_blank_move c L blankA (List.replicate d blankA ++ R)]
    rw [ih (L := blankA :: L)]
    exact congrArg (fun l => (⟨sPeek c, l, blankA, R⟩ : Cfg (Fin 108) Alph)) (rep_cons d L)

/-! ## §2 撞 `md` 转移（验收 2） -/

/-- **踏上 `md` 格**：头格是空白、右带首格是 `md`——右移一步后读头落在 `md` 上，
状态仍是 `peekGo`。 -/
theorem peek_step_md (c : SG) (L : List Alph) (R : List Alph) :
    realTM15.run 1 ⟨sPeek c, L, blankA, symOf SG.md :: R⟩
      = ⟨sPeek c, blankA :: L, symOf SG.md, R⟩ :=
  step_peek_blank_move c L (symOf SG.md) R

/-- **`md → readParent`**（验收 2）：读头在 `md` 上，一步、`stay`、带面全不动。 -/
theorem peek_hit (c : SG) (L R : List Alph) :
    realTM15.run 1 ⟨sPeek c, L, symOf SG.md, R⟩ = ⟨sRead c, L, symOf SG.md, R⟩ :=
  step_peek_md15 c L R

/-- **`readParent → pushRd`**：写回原符、读数 `md` 进进位、`stay`。 -/
theorem read_push (c : SG) (L R : List Alph) :
    realTM15.run 1 ⟨sRead c, L, symOf SG.md, R⟩ = ⟨sPush SG.md, L, symOf SG.md, R⟩ := by
  have h := step_readParent15 c L (symOf SG.md) R
  rwa [sgOf_symOf] at h

/-! ## §3 整段 run（三段合成） -/

/-- 两段合成：走上 `md` 格（1 步）+ `md → readParent`（1 步）。 -/
theorem peek_two (c : SG) (L R : List Alph) :
    realTM15.run 2 ⟨sPeek c, L, blankA, symOf SG.md :: R⟩
      = ⟨sRead c, blankA :: L, symOf SG.md, R⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from by omega, TM.run_add (m := 1) (n := 1),
    peek_step_md, peek_hit]

/-- 三段合成：踏上 `md` + `md → readParent` + `readParent → pushRd`。 -/
theorem peek_three (c : SG) (L R : List Alph) :
    realTM15.run 3 ⟨sPeek c, L, blankA, symOf SG.md :: R⟩
      = ⟨sPush SG.md, blankA :: L, symOf SG.md, R⟩ := by
  rw [show (3 : ℕ) = 1 + (1 + 1) from by omega,
    TM.run_add (m := 1) (n := 1 + 1), TM.run_add (m := 1) (n := 1),
    peek_step_md, peek_hit, read_push]

/-- `d` 步走空白 + 「踏上 `md`」+「`md → readParent`」= `d+2` 步，
落到 `readParent` 入口面（这就是卡面 `d+2` 的真实落点）。 -/
theorem ascend_to_read (d : ℕ) (c : SG) (L R : List Alph) :
    realTM15.run (d + 2)
        ⟨sPeek c, L, blankA, List.replicate d blankA ++ (symOf SG.md :: R)⟩
      = ⟨sRead c, List.replicate (d + 1) blankA ++ L, symOf SG.md, R⟩ := by
  rw [TM.run_add (m := d) (n := 2), peek_walk d c L (symOf SG.md :: R),
    peek_two c (List.replicate d blankA ++ L) R,
    show List.replicate (d + 1) blankA ++ L
        = blankA :: (List.replicate d blankA ++ L) from by
      rw [List.replicate_succ, List.cons_append]]

/-- **整段 run（验收 3）**：`d+3` 步从 `peekGo`（头=空白，右带 `d` 个空白后接
`md`）走到 `pushRd`（进位已读数 `md`，左带多出 `d+1` 个空白）。 -/
theorem ascend_run (d : ℕ) (c : SG) (L R : List Alph) :
    realTM15.run (d + 3)
        ⟨sPeek c, L, blankA, List.replicate d blankA ++ (symOf SG.md :: R)⟩
      = ⟨sPush SG.md, List.replicate (d + 1) blankA ++ L, symOf SG.md, R⟩ := by
  rw [TM.run_add (m := d) (n := 3), peek_walk d c L (symOf SG.md :: R),
    peek_three c (List.replicate d blankA ++ L) R,
    show List.replicate (d + 1) blankA ++ L
        = blankA :: (List.replicate d blankA ++ L) from by
      rw [List.replicate_succ, List.cons_append]]

/-- **从 `backOpen` 起**（卡题的面）：`backOpen` 1 步进 `peekGo`（头格不动），
再接上面 `d+3` 步的整段。 -/
theorem ascend_run_from_backOpen (d : ℕ) (c : SG) (L R : List Alph) :
    realTM15.run (d + 4)
        ⟨sbOpen c, L, blankA, List.replicate d blankA ++ (symOf SG.md :: R)⟩
      = ⟨sPush SG.md, List.replicate (d + 1) blankA ++ L, symOf SG.md, R⟩ := by
  rw [show d + 4 = 1 + (d + 3) from by omega, TM.run_add (m := 1)]
  rw [show realTM15.run 1
        ⟨sbOpen c, L, blankA, List.replicate d blankA ++ (symOf SG.md :: R)⟩
      = ⟨sPeek c, L, blankA, List.replicate d blankA ++ (symOf SG.md :: R)⟩ from
    step_backOpen_peek15 c L blankA (List.replicate d blankA ++ (symOf SG.md :: R))]
  rw [ascend_run d c L R]

/-! ## §4 数字（`#eval` + 定理 + `≠`） -/

#eval (sPeek SG.bl).val
#eval (sRead SG.bl).val
#eval (sPush SG.md).val
#eval (3 + 2 : ℕ)
#eval (realTM15.run 5
  ⟨sPeek SG.bl, [], blankA, List.replicate 3 blankA ++ [symOf SG.md]⟩).state.val
#eval (realTM15.run 6
  ⟨sPeek SG.bl, [], blankA, List.replicate 3 blankA ++ [symOf SG.md]⟩).state.val

/-- `d = 3` 到 `readParent` 入口是 5 步。 -/
theorem d3_steps_read : (3 + 2 : ℕ) = 5 := rfl

/-- **`84 ≠ 40`**：`peekGo` 与 `readParent` 永不是同一状态字。 -/
theorem peekGo_ne_readParent_num : (84 : ℕ) ≠ 40 := by decide

/-- **`d + 2 ≠ d`**（`2 ≠ 0` 的加法版）：多走那两步是真的。 -/
theorem ascend_steps_ne (d : ℕ) : d + 2 ≠ d := by omega

/-- 进位读数进状态字：`pushRd` 带 `md`（`9`）≠ `peekGo` 带 `bl`（`84`）。 -/
theorem pushRd_md_ne_peekGo_bl : (sPush SG.md).val ≠ (sPeek SG.bl).val := by decide

/-! ## §5 公理表 -/

#print axioms step_peek_blank_move
#print axioms rep_cons
#print axioms peek_walk
#print axioms peek_step_md
#print axioms peek_hit
#print axioms read_push
#print axioms peek_two
#print axioms peek_three
#print axioms ascend_to_read
#print axioms ascend_run
#print axioms ascend_run_from_backOpen
#print axioms d3_steps_read
#print axioms peekGo_ne_readParent_num
#print axioms ascend_steps_ne
#print axioms pushRd_md_ne_peekGo_bl

end SavitchAscendRun
end PvsNP
