import PvsNP.PhaseLoop

/-!
# S2 阶段机（第二层）：出口可继续 · 不变量封闭

第一层（`PhaseLoop.lean`）给出一阶段的 run 引理与步数界。本文件补两件「阶段机」该有的东西：

* **不变量封闭**：出口副本区仍是全可穿越的（`PassThru`），所以阶段可以再进；
* **交接形态**：出口的带子正是 `RoundCtx.roundTM2` 的入口形态（读头贴第二道墙、
  计数器打平在左边），并直接给出下一台机器的 run 引理——「停机时停在可继续的形态」。

出口的带子（物理）：`hw^Q(打平成 ctxA^Q hz) | hs | hw^n | [读头 hs] | reg0 ++ (hw^n ctxB)^Q`，
所以 `roundTM2` 的 `A` 取 `Aof Q := (ctxA^Q ++ [hz]).reverse`。

判据：零 sorry、零 admit、无新 axiom。
-/

namespace PvsNP
namespace PhaseLoop

open PvsNP HeadTM3 HoldCfgH RoundCtx RoundCopy DecCtr LoopS1b

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-- `roundTM2` 入口里那段「左带前缀」（阶段出口打平的计数器）。 -/
def Aof (Q : ℕ) : List ΓH := (List.replicate Q ctxA ++ [hz]).reverse

/-- 一回合复制的成本（`RoundCtx.round_run_gen` 的闭式）。 -/
def roundCost (n L : ℕ) : ℕ :=
  (2 * n ^ 2 + 7 * n + 4 + (2 * n + 1) * L) + 1 + (1 + 1 + ((L + n) + 2))

/-! ## 1. 出口形态 = `roundTM2` 入口形态 -/

/-- **交接形态**：阶段出口的**带子**正是 `roundTM2` 的入口（`A := Aof Q`）。

两台机器的状态类型不同（`LoopQ` 与 `Fin 6 ⊕ (Fin 3 ⊕ Fin 3)`），所以这条只能是带子等式。 -/
theorem endR_round_entry (n Q : ℕ) (reg0 : List ΓH) :
    ((EndR n Q reg0).left, (EndR n Q reg0).head, (EndR n Q reg0).right)
      = ((Aof Q ++ hs :: List.replicate n hw).reverse, hs, reg0 ++ regOf n Q) := by
  simp [EndR, Aof, List.reverse_append, List.append_assoc]

/-! ## 2. 不变量封闭 -/

/-- **不变量封闭**：出口副本区仍全可穿越（`reg0` 可穿越 ⇒ 出口可穿越）。 -/
theorem phase_region_pass (n Q : ℕ) (reg0 : List ΓH) (hpass0 : ∀ x ∈ reg0, PassThru x) :
    ∀ x ∈ (EndR n Q reg0).right, PassThru x := fun x hx =>
  pass_append hpass0 (regOf_pass n Q) x hx

/-! ## 3. 可继续：出口接下一台机器 -/

/-- **可继续**：从阶段出口直接开 `roundTM2`，副本区再长一块 `hw^n ctxB`。 -/
theorem phase_then_round (n Q : ℕ) (hn : 1 ≤ n) (reg0 : List ΓH)
    (hpass0 : ∀ x ∈ reg0, PassThru x) :
    roundTM2.run (roundCost n (reg0 ++ regOf n Q).length)
        ⟨Sum.inl (3 : Fin 6), (Aof Q ++ hs :: List.replicate n hw).reverse, hs,
          reg0 ++ regOf n Q⟩
      = ⟨Sum.inr (Sum.inr (0 : Fin 3)), (Aof Q ++ hs :: List.replicate n hw).reverse, hs,
          reg0 ++ regOf n Q ++ List.replicate n hw ++ [ctxB]⟩ :=
  (round_run_gen (Aof Q) n hn (reg0 ++ regOf n Q)
    (pass_append hpass0 (regOf_pass n Q))).1

/-! ## 4. 总装 -/

/-- **S2 阶段机总装**：一阶段（`Q` 回合）三步并证——

1. run 引理：`T n Q 0 + Q·(2n+2)·|reg0|` 步到出口；
2. 不变量封闭：出口副本区仍全可穿越，阶段可再进；
3. 可继续：出口带子直接喂给 `roundTM2`，再长一块 `hw^n ctxB`。 -/
theorem phase_handoff (n Q : ℕ) (hn : 1 ≤ n) (hQ : 1 ≤ Q) (reg0 : List ΓH)
    (hpass0 : ∀ x ∈ reg0, PassThru x) :
    loopTM.run (TR n Q 0 reg0.length) (InvR n Q 0 reg0) = EndR n Q reg0
    ∧ (∀ x ∈ (EndR n Q reg0).right, PassThru x)
    ∧ roundTM2.run (roundCost n (reg0 ++ regOf n Q).length)
        ⟨Sum.inl (3 : Fin 6), (Aof Q ++ hs :: List.replicate n hw).reverse, hs,
          reg0 ++ regOf n Q⟩
      = ⟨Sum.inr (Sum.inr (0 : Fin 3)), (Aof Q ++ hs :: List.replicate n hw).reverse, hs,
          reg0 ++ regOf n Q ++ List.replicate n hw ++ [ctxB]⟩ :=
  ⟨phase_run n Q hn hQ reg0 hpass0, phase_region_pass n Q reg0 hpass0,
    phase_then_round n Q hn reg0 hpass0⟩

/-! ## 5. 实测（`n = 1, Q = 2`，已有副本 2 格） -/

/-- 阶段 89 步跑完（`73 + 2·4·2 = 89`）。 -/
example : loopTM.run 89 (InvR 1 2 0 [hw, ctxB]) = EndR 1 2 [hw, ctxB] := by decide

/-- 少一步到不了终态。 -/
example : loopTM.run 88 (InvR 1 2 0 [hw, ctxB]) ≠ EndR 1 2 [hw, ctxB] := by decide

end PhaseLoop
end PvsNP
