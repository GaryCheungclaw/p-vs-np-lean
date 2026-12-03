/-
# L11j · `realTM15` 的 `eval1` / `eval2` 是死代码（入口链永不再进）

只新建，不改已有文件；零 `sorry` / `admit` / 新 `axiom`。

**卡面偏差（诚实标注）**：卡面「∀ q g，δ 不进 eval1/eval2」字面为假——`eval1`
相自己的 δ 仍经 `delta12` 落到 `eval2`（L11b 老边没删，见 §5 `#eval` 反例）。
本文件证真事实：`eval1` **无入边**；`eval2` 的入边**只来自 `eval1`**。由此
（入口相 ≠ eval1/eval2）得到全称 `run15_never_eval`。
同一台 108 状态机器，换一条 `init` 边（`init→eval1` 改成 `init→test`），
`eval1/eval2` 就从入口第一站变成入口不可达。
-/

import PvsNP.SavitchDriverBackFix
import PvsNP.SavitchInitAllLengths

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchEvalDead

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverEntry SavitchDriverBackFix SavitchInitAllLengths

/-! ## §1 δ：`eval1` 无入边，`eval2` 只从 `eval1` 进（540 格全枚举） -/

/-- `Fin 108 × Fin 5 = 540` 格里，δ 的落点相位没有 `eval1`。 -/
theorem delta15_no_edge_to_eval1 :
    ∀ (q : Fin 108) (g : Alph), phOf13 (delta15 q g).1 ≠ .p11 (.p10 .eval1) := by
  decide

/-- 源相位不是 `eval1` 时，δ 也落不到 `eval2`（`eval2` 的唯一入边来自 `eval1`）。 -/
theorem delta15_eval2_only_from_eval1 :
    ∀ (q : Fin 108) (g : Alph),
      phOf13 q ≠ .p11 (.p10 .eval1) → phOf13 (delta15 q g).1 ≠ .p11 (.p10 .eval2) := by
  decide

/-- 合取版：源相位在 `{eval1,eval2}` 之外 ⇒ 落点也在外面。 -/
theorem delta15_never_enters_eval {q : Fin 108} {g : Alph}
    (h1 : phOf13 q ≠ .p11 (.p10 .eval1))
    (h2 : phOf13 q ≠ .p11 (.p10 .eval2)) :
    phOf13 (delta15 q g).1 ≠ .p11 (.p10 .eval1) ∧
    phOf13 (delta15 q g).1 ≠ .p11 (.p10 .eval2) :=
  ⟨delta15_no_edge_to_eval1 q g, delta15_eval2_only_from_eval1 q g h1⟩

/-! ## §2 入口相：`init x` 的状态恒为 `realTM15.start`（`init` 相） -/

theorem init15_state (x : List Bool) :
    (realTM15.init x).state = realTM15.start := by
  cases x <;> rfl

theorem start15_phase : phOf13 realTM15.start = .p11 (.p10 .init) := by
  show phOf13 (st13 (.p11 (.p10 .init)) SG.bl) = _
  rw [phOf13_st]

theorem init15_never_eval (x : List Bool) :
    phOf13 (realTM15.init x).state ≠ .p11 (.p10 .eval1) ∧
    phOf13 (realTM15.init x).state ≠ .p11 (.p10 .eval2) := by
  rw [init15_state, start15_phase]
  exact ⟨by decide, by decide⟩

/-! ## §3 单步保持 -/

/-- `TM.move` 不改状态。 -/
theorem move_state15 (s : Fin 108) (l : List Alph) (a : Alph) (r : List Alph)
    (d : Dir) : (TM.move realTM15 s l a r d : Cfg (Fin 108) Alph).state = s := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-- 未停机时，一步后的状态就是 δ 的第一分量。 -/
theorem step15_state (c : Cfg (Fin 108) Alph) (h : ¬ realTM15.halted c) :
    phOf13 (realTM15.step c).state = phOf13 (delta15 c.state c.head).1 := by
  have hstate : (realTM15.step c).state = (delta15 c.state c.head).1 := by
    simp only [TM.step, h, ite_false]
    exact move_state15 _ _ _ _ _
  rw [hstate]

/-- `EvalFree`：相位不在 `eval1` / `eval2`。 -/
def EvalFree (c : Cfg (Fin 108) Alph) : Prop :=
  phOf13 c.state ≠ .p11 (.p10 .eval1) ∧ phOf13 c.state ≠ .p11 (.p10 .eval2)

/-- 一步保持（停机则原地不动）。 -/
theorem step15_evalFree {c : Cfg (Fin 108) Alph} (hc : EvalFree c) :
    EvalFree (realTM15.step c) := by
  obtain ⟨h1, h2⟩ := hc
  by_cases h : realTM15.halted c
  · rw [TM.step_of_halted realTM15 h]
    exact ⟨h1, h2⟩
  · unfold EvalFree
    rw [step15_state c h]
    exact delta15_never_enters_eval h1 h2

/-! ## §4 全称：任意步数都不进 `eval1` / `eval2`（验收 1） -/

theorem run15_evalFree (k : ℕ) : ∀ c : Cfg (Fin 108) Alph,
    EvalFree c → EvalFree (realTM15.run k c) := by
  induction k with
  | zero => intro c hc; exact hc
  | succ k ih =>
      intro c hc
      show EvalFree (realTM15.run k (realTM15.step c))
      exact ih (realTM15.step c) (step15_evalFree hc)

/-- **主验收**：从 `init x` 出发，任意 `k` 步都不在 `eval1` / `eval2` 相。 -/
theorem run15_never_eval (x : List Bool) :
    ∀ k : ℕ,
      phOf13 (realTM15.run k (realTM15.init x)).state ≠ .p11 (.p10 .eval1) ∧
      phOf13 (realTM15.run k (realTM15.init x)).state ≠ .p11 (.p10 .eval2) := by
  intro k
  exact run15_evalFree k (realTM15.init x) (init15_never_eval x)

/-! ## §5 对照旧机 `realTM13`：同一条 `init` 边之差（验收 2） -/

#check SavitchInitAllLengths.init_always_halts_by_three

/-- 旧机 `realTM13` 的 `init` **一步**落到 `eval1` 相（引用 L11g 的
`step_init_state`，不重证）。 -/
theorem old_init_one_step_eval1 (x : List Bool) :
    phOf13 (realTM13.run 1 (realTM13.init x)).state = .p11 (.p10 .eval1) := by
  show phOf13 (realTM13.step (realTM13.init x)).state = _
  cases x with
  | nil =>
      change phOf13 (realTM13.step
        (⟨st13 (.p11 (.p10 .init)) SG.bl, [], blankA, []⟩
          : Cfg (Fin 108) Alph)).state = _
      rw [SavitchInitAllLengths.step_init_state]
      exact phOf13_st _ _
  | cons b bs =>
      change phOf13 (realTM13.step
        (⟨st13 (.p11 (.p10 .init)) SG.bl, [], realTM13.inp b,
          bs.map realTM13.inp⟩ : Cfg (Fin 108) Alph)).state = _
      rw [SavitchInitAllLengths.step_init_state]
      exact phOf13_st _ _

/-! ## §6 数字（`88` / `92` / `0`，都带 `≠`） -/

/-- `eval1` 状态字：`88 + c`（相位号 22）。 -/
theorem eval1_val (c : SG) :
    (st13 (.p11 (.p10 .eval1)) c).val = 88 + carryIdx c := by
  rw [st13_val]; rfl

/-- `eval2` 状态字：`92 + c`（相位号 23）。 -/
theorem eval2_val (c : SG) :
    (st13 (.p11 (.p10 .eval2)) c).val = 92 + carryIdx c := by
  rw [st13_val]; rfl

/-- 入口状态字：`init` 相 + `bl` = `0`。 -/
theorem init15_val : realTM15.start.val = 0 := by decide

theorem val_88_ne_0 : 88 ≠ 0 := by decide
theorem val_92_ne_88 : 92 ≠ 88 := by decide

/-- `eval1` 的状态永不是入口状态（`88 + c ≥ 88 > 0`）。 -/
theorem eval1_state_ne_start (c : SG) :
    st13 (.p11 (.p10 .eval1)) c ≠ realTM15.start := by
  intro h
  have hv := congrArg Fin.val h
  rw [eval1_val, init15_val] at hv
  have := carryIdx_lt c
  omega

/-- `eval2` 的状态永不是 `eval1` 的状态（差 4，进位只有 `0..3`）。 -/
theorem eval2_state_ne_eval1 (c c' : SG) :
    st13 (.p11 (.p10 .eval2)) c ≠ st13 (.p11 (.p10 .eval1)) c' := by
  intro h
  have hv := congrArg Fin.val h
  rw [eval2_val, eval1_val] at hv
  have h1 := carryIdx_lt c
  have h2 := carryIdx_lt c'
  omega

#eval (st13 (.p11 (.p10 .eval1)) SG.bl).val   -- 88
#eval (st13 (.p11 (.p10 .eval2)) SG.bl).val   -- 92
#eval realTM15.start.val                       -- 0
-- 卡面字面定理为假的反例：`eval1` 相的 δ 仍落到 `eval2`
#eval phOf13 (delta15 (st13 (.p11 (.p10 .eval1)) SG.bl) blankA).1

/-! ## §7 公理自检 -/

#print axioms delta15_no_edge_to_eval1
#print axioms delta15_eval2_only_from_eval1
#print axioms run15_never_eval
#print axioms old_init_one_step_eval1
#print axioms eval1_state_ne_start
#print axioms eval2_state_ne_eval1

end SavitchEvalDead
end PvsNP
