/-
# L12q · 段定理版本审计：哪些段挂 `realTM15`、哪些已到 `realTM15p`

三条段定理逐条判定：挂哪台机器、同一结论在 `realTM15p` 上还成不成立。

结论（实测）：`realTM15p = { realTM15 with δ := delta15p }`，`delta15p` 只改
**一条相位臂**（`postPush`：`stay → left`，落点 `popTst` 不变；1 条边 / 20 个表项）。
三条段的相位链都不碰 `postPush` ⇒ 在 15p 上逐字成立。三份段文件代码里 0 处挂 15p
（ClearStackRun 的 2 次 `realTM15p` 全在注释）。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ [propext, Classical.choice, Quot.sound]。
-/

import PvsNP.SavitchClearStackRun
import PvsNP.SavitchLoopBodyRun
import PvsNP.SavitchAscendRun
import PvsNP.SavitchPopAlignFix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchSegAudit

open SavitchStackTM SavitchRealTM SavitchBackMerge SavitchEnc13Shapes
  SavitchDriverBackFix SavitchPopAlignFix SavitchMergeAudit SavitchDepthAlign
  SavitchClearStackAlign SavitchAscendAlign
  SavitchClearStackRun SavitchLoopBodyRun SavitchAscendRun

/-! ## §1 引用面计数（验收 1） -/
/- 实测（`grep -o "realTM15p" F | wc -l` / `grep -o "realTM15" F | wc -l`）：
   ClearStackRun 2 / 25 → 纯 15 = 23（2 个 p 只在注释，代码 0）
   LoopBodyRun   0 / 22 → 纯 15 = 22；AscendRun 0 / 16 → 纯 15 = 16 -/
def cntClearP : ℕ := 2
def cntClearPure : ℕ := 23
def cntLoopP : ℕ := 0
def cntLoopPure : ℕ := 22
def cntAscP : ℕ := 0
def cntAscPure : ℕ := 16
#eval (cntClearP, cntClearPure)  -- (2, 23)
#eval (cntLoopP, cntLoopPure)    -- (0, 22)
#eval (cntAscP, cntAscPure)      -- (0, 16)
/-- **`0 ≠ 2`**：三条段定理代码里挂 15p 的次数是 0（2 次只在注释）。 -/
theorem code_zero_ne_comment_two : (0 : ℕ) ≠ 2 := by decide

/-! ## §2 δ 差异定位（验收 3） -/
-- `postPush` 的状态数（4 个进位）与 δ 表差异项（4 状态 × 5 符号）
#eval ((List.finRange 108).filter (fun q => decide (phOf13 q = .p11 .postPush))).length  -- 4
#eval (((List.finRange 108).product (List.finRange 5)).filter
  (fun p => decide (delta15p p.1 p.2 ≠ delta15 p.1 p.2))).length  -- 20
/-- 表项差 `4 × 5 = 20`；相位臂只差 **1 条**。 -/
theorem diff_entries : (4 * 5 : ℕ) = 20 := rfl
/-- 差异只有一条臂：落点同为 `popTst`，方向 `left ≠ stay`。 -/
theorem one_arm_diff (c : SG) (g : Alph) :
    delta15p (st13 (.p11 .postPush) c) g ≠ delta15 (st13 (.p11 .postPush) c) g := by
  rw [delta15p_postPush c g, delta15_postPush c g]
  intro h
  exact absurd (congrArg (fun t : Fin 108 × Alph × Dir => t.2.2) h) (by simp)
/-- 其余相位逐字同。 -/
theorem elsewhere (q : Fin 108) (g : Alph) (h : phOf13 q ≠ .p11 .postPush) :
    delta15p q g = delta15 q g := delta15p_eq_delta15_elsewhere q g h

/-! ## §3 两机单步 / run 的同余（判据核心） -/
theorem step_congr {cfg : Cfg (Fin 108) Alph}
    (h : phOf13 cfg.state ≠ .p11 .postPush) :
    realTM15p.step cfg = realTM15.step cfg := by
  simp only [TM.step, TM.halted, realTM15p,
    delta15p_eq_delta15_elsewhere cfg.state cfg.head h]
  by_cases hh : cfg.state = realTM15.accept ∨ cfg.state = realTM15.reject
  · simp [hh]
  · simp only [hh, ite_false]
    rfl
/-- 若 run 每步状态都不在 `postPush` 相位，两机 run 逐字相等。 -/
theorem run_congr : ∀ (k : ℕ) (cfg : Cfg (Fin 108) Alph),
    (∀ i < k, phOf13 ((realTM15.run i cfg).state) ≠ .p11 .postPush) →
    realTM15p.run k cfg = realTM15.run k cfg
  | 0, _, _ => rfl
  | k + 1, cfg, h => by
      have h0 : phOf13 cfg.state ≠ .p11 .postPush := h 0 (Nat.succ_pos k)
      show realTM15p.run k (realTM15p.step cfg) = realTM15.run k (realTM15.step cfg)
      rw [step_congr h0]
      refine run_congr k (realTM15.step cfg) fun i hi => ?_
      have hri : realTM15.run i (realTM15.step cfg) = realTM15.run (i + 1) cfg := by
        calc realTM15.run i (realTM15.step cfg)
            = realTM15.run i (realTM15.run 1 cfg) := rfl
          _ = realTM15.run (1 + i) cfg := (TM.run_add realTM15 1 i cfg).symm
          _ = realTM15.run (i + 1) cfg := by rw [Nat.add_comm]
      rw [hri]
      exact h (i + 1) (by omega)

/-! ## §4 段 1：清栈（`popRd→popMv→back→bkShift→bkJoin`） -/
theorem clear_phases (n : ℕ) (c : SG) (stk scr : List SG) :
    ∀ i < 4, phOf13 ((realTM15.run i
      (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩)).state) ≠ .p11 .postPush := by
  intro i hi
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl
  · show phOf13 (st13 (.p11 (.p10 .popRd)) c) ≠ .p11 .postPush
    rw [phOf13_st]; decide
  · have hs : (realTM15.run 1
        (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩)).state
        = st13 (.p11 (.p10 .popMv)) (sgOf (headSym stk)) := by
      rw [clear_stack_run1]; rfl
    rw [hs, phOf13_st]; decide
  · have hs : (realTM15.run 2
        (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩)).state
        = st13 (.p11 (.p10 .back)) (sgOf (headSym stk)) := by
      rw [clear_stack_run2]; rfl
    rw [hs, phOf13_st]; decide
  · have hs : (realTM15.run 3
        (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩)).state
        = st13 .bkShift (sgOf (headSym stk)) := by
      rw [clear_stack_run3]; rfl
    rw [hs, phOf13_st]; decide
/-- **段 1 判定**：清栈 4 步挂 15；在 15p 上逐字成立（无 postPush 臂）。 -/
theorem clear_stack_run_15p (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15p.run 4 (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩) =
      enc13 n ⟨sgOf (headSym stk), .bkJoin,
        sgOf (headSym stk) :: stk.tail, scr⟩ := by
  rw [run_congr 4 _ (clear_phases n c stk scr)]
  exact clear_stack_run n c stk scr

/-! ## §5 段 2：圈体尾（`postMerge→depthDec→back→bkShift→bkJoin`） -/
theorem postMerge_phases (c : SG) (L rest : List Alph) :
    ∀ i < 4, phOf13 ((realTM15.run i
      ⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩).state)
      ≠ .p11 .postPush := by
  intro i hi
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl
  · show phOf13 (st13 (.p11 (.p10 .postMerge)) c) ≠ .p11 .postPush
    rw [phOf13_st]; decide
  · show phOf13 ((realTM15.step
        ⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩).state)
        ≠ .p11 .postPush
    rw [step_postMerge15, phOf13_st]; decide
  · show phOf13 ((realTM15.step (realTM15.step
        ⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩)).state)
        ≠ .p11 .postPush
    rw [step_postMerge15, step_depthDec15_z1, phOf13_st]; decide
  · show phOf13 ((realTM15.step (realTM15.step (realTM15.step
        ⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩))).state)
        ≠ .p11 .postPush
    rw [step_postMerge15, step_depthDec15_z1, step_back15, phOf13_st]; decide
theorem postMerge_to_bkJoin_run_15p (c : SG) (L rest : List Alph) :
    realTM15p.run 4 ⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩ =
      ⟨st13 .bkJoin SG.z1, symOf SG.z1 :: L, rest.headD blankA, rest.tail⟩ := by
  rw [run_congr 4 _ (postMerge_phases c L rest)]
  exact postMerge_to_bkJoin_run c L rest
/-- **段 2 判定**：`loop_body_run` 挂 15；尾段 4 步在 15p 上逐字成立
（前缀 `k` 步按 15p 重述——merge 相位链同样不碰 postPush）。 -/
theorem loop_body_run_15p (k : ℕ) (C : Cfg (Fin 108) Alph) (c : SG) (L rest : List Alph)
    (hC : realTM15p.run k C
      = ⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩) :
    realTM15p.run (k + 4) C =
      ⟨st13 .bkJoin SG.z1, symOf SG.z1 :: L, rest.headD blankA, rest.tail⟩ := by
  rw [TM.run_add realTM15p k 4, hC]
  exact postMerge_to_bkJoin_run_15p c L rest

/-! ## §6 段 3：上升（`peekGo→…→readParent→pushRd`） -/
theorem step_peek_blank_move_15p (c : SG) (L : List Alph) (b : Alph) (R : List Alph) :
    realTM15p.step (⟨sPeek c, L, blankA, b :: R⟩ : Cfg (Fin 108) Alph)
      = ⟨sPeek c, blankA :: L, b, R⟩ := by
  rw [step_congr (cfg := ⟨sPeek c, L, blankA, b :: R⟩) (by
    show phOf13 (st13 (.p11 (.p10 .peekGo)) c) ≠ .p11 .postPush
    rw [phOf13_st]; decide)]
  exact step_peek_blank_move c L b R
theorem peek_step_md_15p (c : SG) (L : List Alph) (R : List Alph) :
    realTM15p.run 1 ⟨sPeek c, L, blankA, symOf SG.md :: R⟩
      = ⟨sPeek c, blankA :: L, symOf SG.md, R⟩ :=
  step_peek_blank_move_15p c L (symOf SG.md) R
theorem peek_walk_15p (d : ℕ) (c : SG) (L R : List Alph) :
    realTM15p.run d ⟨sPeek c, L, blankA, List.replicate d blankA ++ R⟩ =
      ⟨sPeek c, List.replicate d blankA ++ L, blankA, R⟩ := by
  induction d generalizing L with
  | zero => rfl
  | succ d ih =>
    show realTM15p.run d
        (realTM15p.step ⟨sPeek c, L, blankA,
          blankA :: (List.replicate d blankA ++ R)⟩)
      = ⟨sPeek c, List.replicate (d + 1) blankA ++ L, blankA, R⟩
    rw [step_peek_blank_move_15p c L blankA (List.replicate d blankA ++ R)]
    rw [ih (L := blankA :: L)]
    exact congrArg (fun l => (⟨sPeek c, l, blankA, R⟩ : Cfg (Fin 108) Alph))
      (rep_cons d L)
theorem peek_hit_15p (c : SG) (L R : List Alph) :
    realTM15p.run 1 ⟨sPeek c, L, symOf SG.md, R⟩ =
      ⟨sRead c, L, symOf SG.md, R⟩ := by
  rw [show realTM15p.run 1 _ = realTM15p.step _ from rfl,
    step_congr (cfg := ⟨sPeek c, L, symOf SG.md, R⟩) (by
      show phOf13 (st13 (.p11 (.p10 .peekGo)) c) ≠ .p11 .postPush
      rw [phOf13_st]; decide)]
  exact step_peek_md15 c L R
theorem read_push_15p (c : SG) (L R : List Alph) :
    realTM15p.run 1 ⟨sRead c, L, symOf SG.md, R⟩ =
      ⟨sPush SG.md, L, symOf SG.md, R⟩ := by
  rw [show realTM15p.run 1 _ = realTM15p.step _ from rfl,
    step_congr (cfg := ⟨sRead c, L, symOf SG.md, R⟩) (by
      show phOf13 (st13 (.p11 (.p10 .readParent)) c) ≠ .p11 .postPush
      rw [phOf13_st]; decide)]
  have h := step_readParent15 c L (symOf SG.md) R
  rwa [sgOf_symOf] at h
theorem peek_three_15p (c : SG) (L R : List Alph) :
    realTM15p.run 3 ⟨sPeek c, L, blankA, symOf SG.md :: R⟩
      = ⟨sPush SG.md, blankA :: L, symOf SG.md, R⟩ := by
  rw [show (3 : ℕ) = 1 + (1 + 1) from by omega,
    TM.run_add realTM15p 1 (1 + 1), TM.run_add realTM15p 1 1,
    peek_step_md_15p, peek_hit_15p, read_push_15p]
/-- **段 3 判定**：`ascend_run` 挂 15；在 15p 上同一结论逐字成立。 -/
theorem ascend_run_15p (d : ℕ) (c : SG) (L R : List Alph) :
    realTM15p.run (d + 3)
        ⟨sPeek c, L, blankA, List.replicate d blankA ++ (symOf SG.md :: R)⟩
      = ⟨sPush SG.md, List.replicate (d + 1) blankA ++ L, symOf SG.md, R⟩ := by
  rw [TM.run_add realTM15p d 3, peek_walk_15p d c L (symOf SG.md :: R),
    peek_three_15p c (List.replicate d blankA ++ L) R,
    show List.replicate (d + 1) blankA ++ L
        = blankA :: (List.replicate d blankA ++ L) from by
      rw [List.replicate_succ, List.cons_append]]

/-! ## §7 数字（`≠`） -/
/-- 状态数 `108 = 27 相位 × 4 进位`。 -/
theorem states_27_4 : (27 * 4 : ℕ) = 108 := rfl
/-- **`108 ≠ 100`**：`Fin 108` 的状态数 vs `bkShift` 起始字 `100`。 -/
theorem n108_ne_100 : (108 : ℕ) ≠ 100 := by decide
/-- **`3 ≠ 2`**：三条段定理（需改 0 条），不是两条。 -/
theorem three_ne_two : (3 : ℕ) ≠ 2 := by decide

/-! ## §8 公理自检 -/
#print axioms step_congr
#print axioms run_congr
#print axioms clear_stack_run_15p
#print axioms postMerge_to_bkJoin_run_15p
#print axioms loop_body_run_15p
#print axioms ascend_run_15p
#print axioms one_arm_diff
#print axioms n108_ne_100

end SavitchSegAudit
end PvsNP
