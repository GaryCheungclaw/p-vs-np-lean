/-
# L11y · `realTM15` 的 `halt` 相：有入边，但从入口够不到

只新建，不改已有文件；零 `sorry` / `admit` / 新 `axiom`。

**卡面验收 1 为假（如实反转）**：`halt_no_entry`（"∀ q g，落点相位都不是 halt"）
**不成立**——`eval2` 相（状态字 `92+c`）的 δ 支 `eval2 → halt` 是活的：
`phOf13 (delta15 (st13 (.p11 (.p10 .eval2)) .z1) blankA).1 = .p11 (.p10 .halt)`。
540 = 108×5 格里落 halt 的恰 **40** 格：`eval2` 的 4×5 = 20 格（真入口）
+ `halt` 自己的 4×5 = 20 格（自环，δ 在 halt 上恒 `(q,g,stay)`）。

因此「接受语义在 δ 层根本不存在」是错的：**存在**（`eval2 → halt`），
但它**从入口不可达**——`eval1` 无入边（L11j），`eval2` 只从 `eval1` 进，
所以 `run15_never_halt` 仍然成立：机器从 `init x` 出发任意步都不在 halt 相。
换言之：接受面是**死的成器**（δ 级存在、入口级不可达）。

数字：`halt = 36`（`36 ≠ 0`、`36 ≠ 4`）；`eval2 = 92`（`92 ≠ 36`）。
-/

import PvsNP.SavitchDriverBackFix

set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchHaltReach

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverEntry SavitchDriverBackFix

/-! ## §1 `halt` 有入边（卡面验收 1 的反例，全枚举） -/

/-- 反例：源在 `eval2` 相、落点进入 `halt` 相（源 ≠ halt）。 -/
theorem halt_has_entry :
    ∃ (q : Fin 108) (g : Alph),
      phOf13 q ≠ .p11 (.p10 .halt) ∧ phOf13 (delta15 q g).1 = .p11 (.p10 .halt) :=
  ⟨st13 (.p11 (.p10 .eval2)) SG.z1, blankA, by decide, by decide⟩

/-- `halt_no_entry`（卡面字面定理）**为假**。 -/
theorem halt_no_entry_false :
    ¬ (∀ (q : Fin 108) (g : Alph),
        phOf13 q ≠ .p11 (.p10 .halt) → phOf13 (delta15 q g).1 ≠ .p11 (.p10 .halt)) := by
  intro h
  obtain ⟨q, g, hq, ht⟩ := halt_has_entry
  exact h q g hq ht

/-- 入边清单（540 格全枚举）：落 halt 的源相位只有 `eval2`（真入口）与 `halt`（自环）。 -/
theorem halt_entry_sources : ∀ (q : Fin 108) (g : Alph),
    phOf13 (delta15 q g).1 = .p11 (.p10 .halt) →
      phOf13 q = .p11 (.p10 .eval2) ∨ phOf13 q = .p11 (.p10 .halt) := by
  decide

/-- δ 在 `halt` 相上不动状态：落点仍为 halt（四个进位、五个字母全枚举）。 -/
theorem delta15_halt_phase : ∀ (q : Fin 108) (g : Alph),
    phOf13 q = .p11 (.p10 .halt) →
      phOf13 (delta15 q g).1 = .p11 (.p10 .halt) := by
  decide

/-! ## §2 停机后不动 -/

/-- 已停机的格局一步不动（`TM.step_of_halted`）。 -/
theorem step15_of_halted {c : Cfg (Fin 108) Alph} (h : realTM15.halted c) :
    realTM15.step c = c := TM.step_of_halted realTM15 h

/-- `TM.move` 不改状态。 -/
theorem move_state15 (s : Fin 108) (l : List Alph) (a : Alph) (r : List Alph)
    (d : Dir) : (TM.move realTM15 s l a r d : Cfg (Fin 108) Alph).state = s := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-- 未停机时，一步后的相位就是 δ 的第一分量之相位。 -/
theorem step15_state (c : Cfg (Fin 108) Alph) (h : ¬ realTM15.halted c) :
    phOf13 (realTM15.step c).state = phOf13 (delta15 c.state c.head).1 := by
  have hstate : (realTM15.step c).state = (delta15 c.state c.head).1 := by
    simp only [TM.step, h, ite_false]
    exact move_state15 _ _ _ _ _
  rw [hstate]

/-! ## §3 单步保持 `{eval1, eval2, halt}` 外（540 格三个 `decide`） -/

/-- δ 永不落 `eval1`。 -/
theorem delta15_no_eval1 : ∀ (q : Fin 108) (g : Alph),
    phOf13 (delta15 q g).1 ≠ .p11 (.p10 .eval1) := by
  decide

/-- 落 `eval2` 的唯一来源是 `eval1`。 -/
theorem delta15_eval2_only : ∀ (q : Fin 108) (g : Alph),
    phOf13 q ≠ .p11 (.p10 .eval1) → phOf13 (delta15 q g).1 ≠ .p11 (.p10 .eval2) := by
  decide

/-- 落 `halt` 的来源只有 `eval2`（或 halt 自环）——源不在 `{eval2, halt}` 就落不到。 -/
theorem delta15_halt_only : ∀ (q : Fin 108) (g : Alph),
    phOf13 q ≠ .p11 (.p10 .eval2) → phOf13 q ≠ .p11 (.p10 .halt) →
      phOf13 (delta15 q g).1 ≠ .p11 (.p10 .halt) := by
  decide

/-- `HaltFree`：相位不在 `eval1` / `eval2` / `halt`。 -/
def HaltFree (c : Cfg (Fin 108) Alph) : Prop :=
  phOf13 c.state ≠ .p11 (.p10 .eval1) ∧
  phOf13 c.state ≠ .p11 (.p10 .eval2) ∧
  phOf13 c.state ≠ .p11 (.p10 .halt)

theorem step15_haltFree {c : Cfg (Fin 108) Alph} (hc : HaltFree c) :
    HaltFree (realTM15.step c) := by
  obtain ⟨h1, h2, h3⟩ := hc
  by_cases h : realTM15.halted c
  · rw [step15_of_halted h]; exact ⟨h1, h2, h3⟩
  · unfold HaltFree
    rw [step15_state c h]
    exact ⟨delta15_no_eval1 _ _, delta15_eval2_only _ _ h1,
      delta15_halt_only _ _ h2 h3⟩

/-! ## §4 从入口出发永不 halt（主验收 2） -/

theorem init15_state (x : List Bool) : (realTM15.init x).state = realTM15.start := by
  cases x <;> rfl

theorem start15_phase : phOf13 realTM15.start = .p11 (.p10 .init) := by
  show phOf13 (st13 (.p11 (.p10 .init)) SG.bl) = _
  rw [phOf13_st]

theorem init15_haltFree (x : List Bool) : HaltFree (realTM15.init x) := by
  unfold HaltFree
  rw [init15_state, start15_phase]
  exact ⟨by decide, by decide, by decide⟩

theorem run15_haltFree (k : ℕ) : ∀ c : Cfg (Fin 108) Alph,
    HaltFree c → HaltFree (realTM15.run k c) := by
  induction k with
  | zero => intro c hc; exact hc
  | succ k ih =>
      intro c hc
      show HaltFree (realTM15.run k (realTM15.step c))
      exact ih (realTM15.step c) (step15_haltFree hc)

/-- **主验收**：从 `init x` 出发，任意 `k` 步都不在 `halt` 相。 -/
theorem run15_never_halt (x : List Bool) (k : ℕ) :
    phOf13 (realTM15.run k (realTM15.init x)).state ≠ .p11 (.p10 .halt) :=
  (run15_haltFree k (realTM15.init x) (init15_haltFree x)).2.2

/-! ## §5 数字（`36` / `92` / `0`，都带 `≠`） -/

/-- `halt` 状态字：`36`（相位号 9 × 4 + 进位）。 -/
theorem halt_val (c : SG) : (st13 (.p11 (.p10 .halt)) c).val = 36 + carryIdx c := by
  rw [st13_val]; rfl

/-- `eval2` 状态字：`92`（相位号 23 × 4 + 进位）。 -/
theorem eval2_val (c : SG) : (st13 (.p11 (.p10 .eval2)) c).val = 92 + carryIdx c := by
  rw [st13_val]; rfl

theorem halt_bl_val : (st13 (.p11 (.p10 .halt)) SG.bl).val = 36 := by decide
theorem halt_ne_zero : (st13 (.p11 (.p10 .halt)) SG.bl).val ≠ 0 := by decide
theorem halt_ne_four : (st13 (.p11 (.p10 .halt)) SG.bl).val ≠ 4 := by decide
theorem halt_ne_eval2 : (st13 (.p11 (.p10 .halt)) SG.bl).val ≠
    (st13 (.p11 (.p10 .eval2)) SG.bl).val := by decide

-- 落 halt 的格数：540（108×5）里 40 格（eval2 20 + halt 自环 20）。
#eval ((List.finRange 108).product (List.finRange 5)).filter
  (fun p => decide (phOf13 (delta15 p.1 p.2).1 = Ph13.p11 (Ph11.p10 Ph10.halt))) |>.length
#eval (st13 (.p11 (.p10 .halt)) SG.bl).val
#eval (st13 (.p11 (.p10 .eval2)) SG.bl).val
#eval phOf13 (delta15 (st13 (.p11 (.p10 .eval2)) SG.z1) blankA).1

/-! ## §6 公理自检 -/

#print axioms halt_has_entry
#print axioms halt_entry_sources
#print axioms halt_no_entry_false
#print axioms run15_never_halt
#print axioms halt_ne_zero
#print axioms halt_ne_four

end SavitchHaltReach
end PvsNP
