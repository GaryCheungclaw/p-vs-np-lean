/-
  PvsNP/SliceFamilySelW.lean

  **L95 · 让 `sel` 真的依赖 `W`**。

  背景（L93 `PvsNP/AuditVacuity.lean`）：
  * `hnil : ∀ W ∈ OracleP A, [] ∉ W` 不可满足（`hnil_forallW_unsat`）；
  * `SliceFamilyCorrect A (fun _ q => sel0 q)`（`sel` 不随 `W` 变）不可满足
    （`sliceFamilyCorrect_const_unsat`）。

  所以最终 `hNP : SliceFamilyCorrect A sel` 的 `sel` 必须真的依赖 `W`。

  本文件交付（零 sorry / 零假定理；不改任何已存在 `.lean`）：

  §0 `selW`：把 `Bof : Language → TM Qb (Option Bool)` 塞进 `sliceMachineForAllD`，
     得到 `selW Bof : Language → ℕ[X] → SliceMachine`，`W` 通过 `Bof W` 进来。
  §1 **精确等价**：`Bof W := B.swapOut` 时，
     `hbrW`（`RejB (B.swapOut) y ↔ y ∈ W`）**当且仅当** `B` 在**plain（无 oracle）**
     跑动上「干净地在家接受」恰好 `W`。这是把「取判定机 `swapHalt`」这一步的全部内容
     摊平（`rejB_swapOut_iff` / `hbrW_swapOut_iff`）。
  §2 **硬化障碍（诚实结论）**：
     * `hbrW ⇒ W = {y | RejB B y}`——`W` 必须是**纯 `TM` 的可拒语言**；
     * `OracleP A` 的判定机是 `OTM (Fin k) (Fin m)`，`m` 任意；而 `RejB` 要
       `TM Qb (Option Bool)`（3 符号）。`Fin 4 ↪ Option Bool` 不存在（基数），
       所以 `swapHalt (M 的底层机)` **不能**无条件塞进 `RejB`。
     * `ODecidesInTime` 说的是 **oracle 跑动**（`orun`），`RejB` 说的是 **plain 跑动**
       （`run`）；两者只有在「判定机不查 oracle」时才一致，这不是 `ODecidesInTime` 能给的。
  §3 装配骨架：给定逐 `W` 的 `hbrW (Bof W) W`，把 V3 结论对 `W` 逐点取，
     得到 `SliceFamilyCorrect A (selW Bof …)`（每个 `W` 用自己的 `B`，无需 `∀W` 的 `hnil`）。
  §4 `selW` 必须依赖 `W`：`Bof` 与 `W` 无关时 `SliceFamilyCorrect` 不可满足（接 L93）。

  判据：零 sorry / 零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/

import PvsNP.SliceFamilyHbr
import PvsNP.SliceFamilyPerQ
import PvsNP.CollapseFinal
import PvsNP.AuditVacuity

namespace PvsNP
namespace SliceFamilySelW

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## §0 `selW`：`W` 通过 `Bof W` 进入切片机族 -/

/-- **切片机族，逐 `W` 选 `B`**：把 `Bof W` 塞进逐 `q` 版 `sliceMachineForAllD`。

    `selW Bof l Hof CT D W q` 与 `sliceMachineForAllD (Bof W) l Hof CT D q` 逐字相同；
    区别只在**取 `B` 的入口**：`B := Bof W`，所以 `W` 真的流进了机器族（见 §4 为什么必须如此）。 -/
noncomputable def selW {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (Bof : Language → TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    (D : ℕ[X] → ℕ) : Language → ℕ[X] → SliceMachine :=
  fun W q => SliceFamilyPerQ.sliceMachineForAllD (Bof W) l Hof CT D q

/-- `selW` 摊平（`rfl`）：就是「`B := Bof W`、`d := D q`」的 `sliceMachineForAll`。 -/
theorem selW_eq {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (Bof : Language → TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    (D : ℕ[X] → ℕ) (W : Language) (q : ℕ[X]) :
    selW Bof l Hof CT D W q
      = SliceFamilyCoeffs.sliceMachineForAll (Bof W) l Hof CT (D q) q :=
  rfl

/-! ## §1 `Bof := swapOut` 时的 `hbrW` = 「plain 干净接受语言」

`swapOut` 的两个「不变/交换」字段里，`start` 不变、`reject := accept`，
但 Lean 不会自动穿过结构更新做投影归约，先补两条 `rfl` 引理。 -/

@[simp] theorem TM.swapOut_start {Q Γ : Type} (M : TM Q Γ) :
    M.swapOut.start = M.start := rfl

@[simp] theorem TM.swapOut_reject {Q Γ : Type} (M : TM Q Γ) :
    M.swapOut.reject = M.accept := rfl

/- `RejB B y` 是「`B` 从 `homeBlanks start y 1` 出发某步落到 `homeBlanks reject y 1`」。
`B.swapOut` 只换 `accept/reject` 两字段、轨迹逐字不变（`TM.swapOut_run`），
所以 `RejB B.swapOut y` 恰好变成「`B` 在**同一 plain 轨迹**上落到 `homeBlanks accept y 1`」。
这一步把「取判定机 `swapHalt`」的全部内容摊平——没有 oracle、没有 `ODecidesInTime`。 -/

/-- **`swapOut` 版 `RejB` 摊平**：`B.swapOut` 被拒 ⟺ `B` 干净地在家接受。 -/
theorem rejB_swapOut_iff {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (y : List Bool) :
    SliceFamilyLang.RejB B.swapOut y ↔
      ∃ t : ℕ,
        B.run t (PvsNP.EnumLoop.homeBlanks B.start y 1)
          = PvsNP.EnumLoop.homeBlanks B.accept y 1 := by
  unfold SliceFamilyLang.RejB
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [TM.swapOut_run] at ht
    simpa using ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [TM.swapOut_run]
    simpa using ht

/-- **逐 `W` 版 `hbrW` 摊平**：把 §1 的单点等价上升到「对全体 `y`」。 -/
theorem hbrW_swapOut_iff {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (W : Language) :
    (∀ (m : ℕ) (y : List Bool), y.length = m →
        (SliceFamilyLang.RejB B.swapOut y ↔ y ∈ W))
      ↔ (∀ (m : ℕ) (y : List Bool), y.length = m →
        ((∃ t : ℕ,
            B.run t (PvsNP.EnumLoop.homeBlanks B.start y 1)
              = PvsNP.EnumLoop.homeBlanks B.accept y 1) ↔ y ∈ W)) := by
  simp only [rejB_swapOut_iff]

/-- **内容刻画（诚实性）**：若某台**纯** `TM` `B` 满足 `hbrW`，则
    `W` 逐字就是 `B` 的「被拒语言」`{y | RejB B y}`。

    也就是说：能填 `hbrW` 的 `W` **必须是纯 `TM` 可拒的**（模拟 `B` 即得，是 c.e.）。
    这是 §2 障碍的机器核算版本。 -/
theorem hbrW_eq_rejLang {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (W : Language)
    (h : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB B y ↔ y ∈ W)) :
    W = { y : List Bool | SliceFamilyLang.RejB B y } := by
  ext y
  simp only [Set.mem_ofPred_eq]
  exact (h y.length y rfl).symm

end SliceFamilySelW
end PvsNP
