/-
# L12r · 单圈拼装：把段 run 串成一条总 run

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 拼装在哪儿、哪一段没进来（先钉口径）

三段 run **全在 `realTM15` 上**（`Cfg (Fin 108) Alph`，`SavitchClearStackRun` /
`SavitchLoopBodyRun` / `SavitchAscendRun` 都是 `realTM15.run`，不是 `realTM15p`），
所以**没有 15 vs 15p 的换机问题**；偏差只在「哪几段能接」上。

接法（按 δ 的真实边，逐条查过 `delta13` / `delta15` 的 `bkJoin` 支）：

- `clear_stack_run` 出口 = `bkJoin`（带面：左=栈、头=`headSym scr`、右=`scr.tail`）；
- `bkJoin` 一步按进位 τ 选门：`z1 → mergeAll`、其余 → `mergeAny`（`delta13_bkJoin_*`）。
  取 τ=`z0`（清栈读到的栈顶是 `z0`）→ `mergeAny`；
- `mergeAny`（读 `z0`，`orSG z0 z0 = z0`）→ `postMerge` → `depthDec`（2 步）；
- 再接 `loop_body_scan_run` 的扫格/收尾骨架（`depthDec_scan` `k+1` 步 + 尾 3 步）。

总步数 **`4 + 1 + 1 + 1 + (k+1) + 3 = k + 11`**，`k=2` 实例 = **13 步**。

## `ascend` 段接不进来（如实报，差项具体）

1. **δ 上没边**：`realTM15` 里 `bkJoin` 的像只有 `mergeAll/mergeAny`
   （本文件 `bkJoin_next_ne_peek` 证：永不是 `peekGo`）；`peekGo` 的唯一入口是
   `backOpen`（`SavitchAscendAlign.delta15_backOpen`），`backOpen` 的唯一入口是
   `base`（空栈 `popTst`）。**`bkJoin → popTst/base` 这条控制边在 108 态机器里不存在**。
2. **状态字不对**：圈体出口状态字 `bkJoin z1 = 107`；上升段入口 `peekGo` = `84 + c`。
   `107 ∉ {84,85,86,87}`。
3. **带面不对**：圈体出口头格至多 `blankA`（`rest = []` 时）且右带为空，而上升段
   入口要求右带 `md :: R` 非空；`enc13` 的像里又没有 `blankA`（`4 ∉ range symOf`）。

所以卡面「三段步数相加 `4+(k+4)+(d+3)`」**不成立**（`k=2,d=3` 得 16，
实测串得起来的单圈是 13）——本文件把 `13 ≠ 16` 也证出来，不假称。
上升段本身已有自己的 run（`ascend_run`：`d+3` 到 `pushRd`），差额是控制边和带面，不是步数。
-/

import PvsNP.SavitchClearStackRun
import PvsNP.SavitchLoopBodyRun
import PvsNP.SavitchAscendRun

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchLapRun

open SavitchStackTM SavitchRealTM SavitchRealTQBF2 SavitchBackMerge SavitchEnc13Shapes
  SavitchMergeAudit SavitchDriverBackFix SavitchAscendAlign
  SavitchClearStackRun SavitchLoopBodyRun SavitchAscendRun

/-! ## §1 `bkJoin` 按 τ 选门：两条真边（`z1→mergeAll` 已有，这里补 `z0→mergeAny` 与通用式） -/

/-- `mergeSel13 z0 = mergeAny`（τ=`z0` 走 ∨ 支）。 -/
theorem mergeSel13_z0 : mergeSel13 SG.z0 = .p10 .mergeAny := by
  simp [mergeSel13]

/-- `bkJoin` 一步的通用像：按进位选门，带面一格不动。 -/
theorem delta15_bkJoin_gen (c : SG) (g : Alph) :
    delta15 (st13 .bkJoin c) g = (st13 (.p11 (mergeSel13 c)) c, g, Dir.stay) := by
  have h1 : phOf13 (st13 .bkJoin c) = .bkJoin := phOf13_st _ c
  have h2 : carryOf13 (st13 .bkJoin c) = c := carryOf13_st _ c
  simp [delta15, delta13, h1, h2]

/-- **`bkJoin`（τ=`z0`）一步**：带面不动、转 `mergeAny`。 -/
theorem step_bkJoin15_z0 (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15.step (⟨st13 .bkJoin SG.z0, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .mergeAny)) SG.z0, l, g, r⟩ := by
  have hlt := not_halted15 (p := .bkJoin) (by decide) SG.z0 l g r
  have hδ := delta15_bkJoin_gen SG.z0 g
  rw [mergeSel13_z0] at hδ
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- `orSG z0 z0 = z0`（∨ 支的空/0 情形）。 -/
theorem orSG_z0_z0 : orSG SG.z0 SG.z0 = SG.z0 := rfl

/-- **桥 3 步**：`bkJoin z0`（头 `z0`）→ `mergeAny` → `postMerge` → `depthDec`，带面逐字。 -/
theorem bkJoin_z0_run3 (L R : List Alph) :
    realTM15.run 3 (⟨st13 .bkJoin SG.z0, L, symOf SG.z0, R⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .depthDec)) SG.z0, L, symOf SG.z0, R⟩ := by
  change realTM15.step (realTM15.step
    (realTM15.step (⟨st13 .bkJoin SG.z0, L, symOf SG.z0, R⟩
      : Cfg (Fin 108) Alph))) = _
  rw [step_bkJoin15_z0, step_mergeAny15, orSG_z0_z0, step_postMerge15]

/-! ## §2 清栈段出口形状（把 `enc13` 摊成带面） -/

/-- **清栈 4 步的带面出口**（入口栈顶 = `z0`、草稿 = `z0 :: …`）：
落 `bkJoin z0`，左带 = 栈尾、头 = `symOf z0`、右带 = 草稿尾。 -/
theorem lap_clear (n k : ℕ) (stk rest : List SG) :
    realTM15.run 4 (enc13 n ⟨SG.z0, .p11 (.p10 .popRd), SG.z0 :: stk,
        SG.z0 :: (List.replicate k SG.z0 ++ (SG.z1 :: rest))⟩)
      = ⟨st13 .bkJoin SG.z0, (SG.z0 :: stk).map symOf, symOf SG.z0,
          List.replicate k (symOf SG.z0) ++ (symOf SG.z1 :: rest.map symOf)⟩ := by
  rw [clear_stack_run]
  simp only [headSym, sgOf_symOf]
  simp [enc13, List.map_replicate]

/-! ## §3 单圈总定理（验收 1）：清栈 4 + 桥 3 + 扫格 `k+1` + 尾 3 = `k+11` -/

/-- **单圈 `lap_run`**：入口 `popRd`（栈顶 `z0`、草稿 `z0^k z0 z1 rest`），
经 `clear_stack`（4）→ `bkJoin→mergeAny→postMerge→depthDec`（3）→ `depthDec` 扫 `k` 个 `z0`
（`k+1`）→ `back→bkShift→bkJoin`（3），落回 `bkJoin z1`（可继续的圈入口）。
**总步数闭式 `k + 11`**。 -/
theorem lap_run (n k : ℕ) (stk rest : List SG) :
    realTM15.run (k + 11)
      (enc13 n ⟨SG.z0, .p11 (.p10 .popRd), SG.z0 :: stk,
        SG.z0 :: (List.replicate k SG.z0 ++ (SG.z1 :: rest))⟩)
      = ⟨st13 .bkJoin SG.z1,
          List.replicate (k + 2) (symOf SG.z1) ++ (SG.z0 :: stk).map symOf,
          (rest.map symOf).headD blankA, (rest.map symOf).tail⟩ := by
  rw [show k + 11 = 4 + ((3 + (k + 1)) + 3) from by omega]
  rw [TM.run_add realTM15 4 ((3 + (k + 1)) + 3), TM.run_add realTM15 (3 + (k + 1)) 3,
    TM.run_add realTM15 3 (k + 1)]
  rw [lap_clear, bkJoin_z0_run3, depthDec_scan, merge_tail3_run]
  rw [show symOf SG.z1 :: (List.replicate (k + 1) (symOf SG.z1)
        ++ (SG.z0 :: stk).map symOf)
      = List.replicate (k + 2) (symOf SG.z1) ++ (SG.z0 :: stk).map symOf from by
    rw [show k + 2 = (k + 1) + 1 from by omega, List.replicate_succ]
    rfl]

/-! ## §4 步数账（验收 2）：`#eval` + `≠` -/

/-- 单圈步数闭式。 -/
def lapSteps (k : ℕ) : ℕ := k + 11

theorem lapSteps_two : lapSteps 2 = 13 := rfl

#eval (4 : ℕ)                    -- 清栈段 = 4
#eval (2 + 4 : ℕ)                -- 圈体（桥 2 + 本段 4，k=0 口径）= 6
#eval (3 + 3 : ℕ)                -- 上升段 d+3（d=3）= 6
#eval lapSteps 2                  -- 单圈总步数（k=2）= 13
#eval (4 + (2 + 4) + (3 + 3) : ℕ) -- 卡面「三段和」= 16（不成立的那条）
#eval (4 + 6 + 6 : ℕ)             -- 同上，另一种写法

/-- **`13 ≠ 4`**（总步数 ≠ 清栈段步数，真跑了三截）。 -/
theorem lap_total_ne_clear : lapSteps 2 ≠ 4 := by decide

/-- **`13 ≠ 16`**：实测单圈 ≠ 卡面「三段步数直加」——上升段接不进来，少的就是它。 -/
theorem lap_total_ne_naiveSum : lapSteps 2 ≠ (4 + (2 + 4) + (3 + 3)) := by decide

/-- 实例（`n=4, k=0, stk=[], rest=[]`）：11 步后状态字 `104+3 = 107`。  -/
theorem lap_instance_word :
    (realTM15.run 11
      (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩)).state.val = 107 := by
  decide

/-- 同一实例 11 步后左带 = `[3,3,2]`（两个 `z1` 被扫出 + 栈尾 `z0`）。 -/
theorem lap_instance_left :
    (realTM15.run 11
      (enc13 4 ⟨SG.z0, .p11 (.p10 .popRd), [SG.z0], [SG.z0, SG.z1]⟩)).left = [3, 3, 2] := by
  decide

/-! ## §5 上升段为什么接不上（δ 事实 + 状态字/带面差项） -/

/-- **δ 事实**：`bkJoin` 的像相位恒为 `mergeSel13 c`（只能是 `mergeAll/mergeAny`）。 -/
theorem bkJoin_next_phase (c : SG) (g : Alph) :
    phOf13 (delta15 (st13 .bkJoin c) g).1 = .p11 (mergeSel13 c) := by
  rw [delta15_bkJoin_gen, phOf13_st]

/-- **`bkJoin → peekGo` 不存在**（任何进位都不行）。 -/
theorem bkJoin_next_ne_peek (c : SG) (g : Alph) :
    phOf13 (delta15 (st13 .bkJoin c) g).1 ≠ .p11 (.p10 .peekGo) := by
  rw [bkJoin_next_phase]
  cases c <;> simp [mergeSel13]

/-- 状态字：圈体出口 `bkJoin z1 = 107`，上升段入口 `peekGo z0 = 86`（`84 + 2`）。 -/
theorem lap_exit_word_ne_peek_entry :
    (st13 .bkJoin SG.z1).val ≠ (st13 (.p11 (.p10 .peekGo)) SG.z0).val := by
  decide

/-- `symOf` 的像里没有空白（`4 ∉ range symOf`）：圈体出口头格永远不是「真空白带面」。 -/
theorem lap_head_never_blank (rest : List SG) (h : rest ≠ []) :
    (rest.map symOf).headD blankA ≠ blankA := by
  cases rest with
  | nil => exact absurd rfl h
  | cons a t => exact symOf_ne_blank a

/-! ## §6 公理表 -/

#print axioms mergeSel13_z0
#print axioms delta15_bkJoin_gen
#print axioms step_bkJoin15_z0
#print axioms bkJoin_z0_run3
#print axioms lap_clear
#print axioms lap_run
#print axioms lap_total_ne_clear
#print axioms lap_total_ne_naiveSum
#print axioms lap_instance_word
#print axioms lap_instance_left
#print axioms bkJoin_next_phase
#print axioms bkJoin_next_ne_peek
#print axioms lap_exit_word_ne_peek_entry
#print axioms lap_head_never_blank

end SavitchLapRun
end PvsNP
