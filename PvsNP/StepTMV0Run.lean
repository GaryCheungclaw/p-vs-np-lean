import PvsNP.StepTMV0

/-!
# L7q · `stepV0_run`：结果是否定的（机器真实不可达 `acc`）

## 结论（先说）

**`stepV0_run`（「恰/至多 N 步后 accept」）不能成立，因为它为假。**
`StepTMV0.stepV0` 的相位机从 `rew1` 出发**永远到不了** `St0.acc`。

## 原因（一行）

`stepV0δ` 在 `.readH / .readS / .writeH / .writeS` 四个相位里，把原语的
**「接受」当作继续留在同一相位**：

```lean
relay .readH St0.bad (r.1 = M.accept) (r.1 = M.reject) r
-- relay q qb acc rej r = (if acc then q else if rej then qb else q, ...)
```

于是这四个相位的后继状态只可能落在 `{本相位, bad}`，**永不进 `rew2/rew3/rew4`**；
而进入 `acc` 的唯一通道是 `rew5`，`rew5` 只能由 `rew4` 抵达。故 `acc` 不可达。

另一个独立缺陷：每个相位都写成 `M.δ M.start a`（每步从原语**起始态**重来），
原语内部累积的状态被丢弃——`readH` 的取值累加、`writeH` 的扫描推进全部失效。
这两点叠加，使「9 段串接」不存在（不是缺桥，是桥的落点被写错）。

## 本文件的诚实产出

1. `relay` / `rwδ` 首分量的像（两个通用小引理）；
2. 四个相位 + `rew1` 的首分量像（`stepV0δ_*_fst`）；
3. 不变式 `Ok`（`⊆ {rew1, readH, bad}`）对 `step` 封闭 ⇒ `run` 任意步仍在 `Ok`；
4. 主定理 `stepV0_never_accept`：从 `Ok` 状态出发，任意 `n` 步都不是 `acc`；
5. `decide` 小测：`k=1` 上 `readH` 遇 `hd` 一步仍 `readH`、随后落 `bad`。

零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`。
-/

namespace PvsNP
namespace StepTMV0Run

open PvsNP.TapeV3 (V3Sym)
open StepTMV0

set_option autoImplicit false

/-! ## 1. `relay` / `rwδ` 首分量 -/

theorem relay_fst {α : Type} (q qb : St0) (acc rej : Bool)
    (r : α × Option V3Sym × PvsNP.Dir) :
    (relay q qb acc rej r).1 = q ∨ (relay q qb acc rej r).1 = qb := by
  unfold relay
  by_cases ha : acc
  · exact Or.inl (by simp [ha])
  · by_cases hr : rej
    · exact Or.inr (by simp [ha, hr])
    · exact Or.inl (by simp [ha, hr])

theorem rwδ_fst (q qok : St0) (a : Option V3Sym) :
    (rwδ q qok a).1 = q ∨ (rwδ q qok a).1 = qok ∨ (rwδ q qok a).1 = St0.bad := by
  unfold rwδ
  dsimp only
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

/-! ## 2. 各相位首分量的像 -/

theorem stepV0δ_rew1_fst (v s' : ℕ) (a : Option V3Sym) :
    (stepV0δ v s' St0.rew1 a).1 = St0.rew1 ∨
    (stepV0δ v s' St0.rew1 a).1 = St0.readH ∨
    (stepV0δ v s' St0.rew1 a).1 = St0.bad := by
  have h := rwδ_fst St0.rew1 St0.readH a
  simpa only [stepV0δ] using h

theorem stepV0δ_readH_fst (v s' : ℕ) (a : Option V3Sym) :
    (stepV0δ v s' St0.readH a).1 = St0.readH ∨
    (stepV0δ v s' St0.readH a).1 = St0.bad :=
  relay_fst St0.readH St0.bad _ _ _

theorem stepV0δ_readS_fst (v s' : ℕ) (a : Option V3Sym) :
    (stepV0δ v s' St0.readS a).1 = St0.readS ∨
    (stepV0δ v s' St0.readS a).1 = St0.bad :=
  relay_fst St0.readS St0.bad _ _ _

theorem stepV0δ_writeH_fst (v s' : ℕ) (a : Option V3Sym) :
    (stepV0δ v s' St0.writeH a).1 = St0.writeH ∨
    (stepV0δ v s' St0.writeH a).1 = St0.bad :=
  relay_fst St0.writeH St0.bad _ _ _

theorem stepV0δ_writeS_fst (v s' : ℕ) (a : Option V3Sym) :
    (stepV0δ v s' St0.writeS a).1 = St0.writeS ∨
    (stepV0δ v s' St0.writeS a).1 = St0.bad :=
  relay_fst St0.writeS St0.bad _ _ _

/-! ## 3. 不变式 `Ok`：`{rew1, readH, bad}` 对 `step` 封闭 -/

/-- 可达相位集合：`rew1`（回首页）、`readH`（读头值）、`bad`（拒绝）。 -/
def Ok (st : St0) : Prop := st = St0.rew1 ∨ st = St0.readH ∨ st = St0.bad

theorem ok_rew1 : Ok St0.rew1 := Or.inl rfl

/-- `move` 保留相位。 -/
theorem move_state {Q Γ : Type} [DecidableEq Q] (M : PvsNP.TM Q Γ) (s : Q)
    (l : List Γ) (a : Γ) (r : List Γ) (d : PvsNP.Dir) :
    (M.move s l a r d).state = s := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

theorem ok_step (v s' : ℕ) {c : PvsNP.Cfg St0 (Option V3Sym)} (h : Ok c.state) :
    Ok ((stepV0 v s').step c).state := by
  by_cases hh : (stepV0 v s').halted c
  · rw [PvsNP.TM.step_of_halted _ hh]; exact h
  · have hstep : (stepV0 v s').step c
        = PvsNP.TM.move (stepV0 v s') (stepV0δ v s' c.state c.head).1 c.left
            (stepV0δ v s' c.state c.head).2.1 c.right
            (stepV0δ v s' c.state c.head).2.2 := by
      unfold PvsNP.TM.step
      simp only [hh, ite_false]
      rfl
    rw [hstep, move_state]
    rcases h with h1 | h1 | h1
    · rw [h1]; exact stepV0δ_rew1_fst v s' c.head
    · rw [h1]
      rcases stepV0δ_readH_fst v s' c.head with h2 | h2 <;> rw [h2] <;> simp [Ok]
    · rw [h1]; simp [stepV0δ, Ok]

/-- 任意步后仍落在 `Ok`（从不离开 `{rew1, readH, bad}`）。 -/
theorem ok_run (v s' : ℕ) (c : PvsNP.Cfg St0 (Option V3Sym)) (h : Ok c.state) :
    ∀ n, Ok ((stepV0 v s').run n c).state := by
  intro n
  induction n generalizing c with
  | zero => exact h
  | succ n ih => exact ih ((stepV0 v s').step c) (ok_step v s' h)

theorem ok_ne_acc {st : St0} (h : Ok st) : st ≠ St0.acc := by
  rcases h with rfl | rfl | rfl <;> intro he <;> cases he

/-! ## 4. 主定理：`stepV0` 永不受理 -/

/-- **`stepV0` 从任何 `Ok` 相位出发，任意步都不是 `acc`。** -/
theorem stepV0_never_accept (v s' n : ℕ) (c : PvsNP.Cfg St0 (Option V3Sym))
    (h : Ok c.state) :
    ((stepV0 v s').run n c).state ≠ St0.acc :=
  ok_ne_acc (ok_run v s' c h n)

/-- 从初始相位 `rew1` 出发的整机版本：`stepV0` 在任意输入上都**不会接受**。 -/
theorem stepV0_never_accept_init (v s' n : ℕ) (x : List Bool) :
    ((stepV0 v s').run n ((stepV0 v s').init x)).state ≠ St0.acc := by
  apply stepV0_never_accept
  cases x with
  | nil => simp [PvsNP.TM.init, stepV0_start, ok_rew1]
  | cons b bs => simp [PvsNP.TM.init, stepV0_start, ok_rew1]

/-! ## 5. `decide` 小测（`k = 1`，非 `native_decide`） -/

/-- `readH` 遇 `hd`：一步后仍 `readH`（相位不推进）。 -/
example : ((stepV0 1 0).run 1 ⟨St0.readH, [], some V3Sym.hd, []⟩).state
    = St0.readH := by decide

/-- 紧接着读空白 ⇒ 落 `bad`；两段都不经过 `rew2`。 -/
example : ((stepV0 1 0).run 2 ⟨St0.readH, [], some V3Sym.hd, []⟩).state
    = St0.bad := by decide

/-- `rew1` 回首页见到 `start` ⇒ 进 `readH`（这一步是好的）。 -/
example : ((stepV0 1 0).run 1 ⟨St0.rew1, [], some V3Sym.start, []⟩).state
    = St0.readH := by decide

/-- 端到端：`rew1` 出发任意 20 步都不接受（与主定理的 `decide` 交叉验证）。 -/
example : ((stepV0 1 0).run 20 ⟨St0.rew1, [], some V3Sym.start, []⟩).state
    ≠ St0.acc := by decide

/-! ## 6. 公理表 -/

#print axioms stepV0_never_accept
#print axioms stepV0_never_accept_init
#print axioms ok_run

end StepTMV0Run
end PvsNP
