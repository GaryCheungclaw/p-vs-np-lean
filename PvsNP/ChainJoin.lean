import PvsNP.StepOneStep
import PvsNP.StepChain12

/-!
# T3 · 接缝：第 7 步 `oneStep` ▸ 链式模拟 `phase12`

## 两边的现状

* `StepOneStep.oneStep : TM Qone ΓL`（`Qone = QstepA ⊕ Qrest`，6 层嵌套和）已经整趟证完：
  出口的**带子**逐字是 `StepChain12.phase12_run_cfg` 的入口形状（`L := s :: L'`、状态槽回第 0 格、
  头压第 0 格第一个 `o`），出口**状态**是 `toSlot0.accept`（`Sum.inr` 嵌 5 层后的 `Fin 4` 的 `1`）。
* `StepChain12.phase12 : TM (Fin 4 ⊕ (Fin 3 ⊕ Fin 3)) ΓL` 从自己的 `start`（`Sum.inl 0`）起步。

两边的**状态类型不同**（`Qone` vs `Fin 4 ⊕ (Fin 3 ⊕ Fin 3)`），所以不能直接
「把 `oneStep` 的出口配置当 `phase12` 的入口配置」。本文件把它补严：

1. `inject`：把 `oneStep` 一侧的配置**注入**接缝机的类型（状态进左边 `inl`，带子三格原样）；
2. `handoff` / `handoff_step`：**逐字段**等式（状态 / 左文 / 头 / 右文四样），并给出
   `TM.seq` 的那一步交接（`oneStep.accept` → `phase12.start`，带子不动、不停机）。

判据：零 sorry、零新 axiom（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace ChainJoin

open PvsNP Lookup Lookup.CfgCodec StepPhase StepBack
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1600000

/-! ## 0. 两边的状态类型、注入函数 -/

/-- `phase12` 的状态类型：`readState : Fin 4`，`phaseFindHead` / `backToSep` 各 `Fin 3`。 -/
abbrev Q12 : Type := Fin 4 ⊕ (Fin 3 ⊕ Fin 3)

/-- 接缝机的状态类型：左半边 `oneStep` 的 6 层嵌套和，右半边 `phase12`。 -/
abbrev Qjoin : Type := StepB.Qone ⊕ Q12

/-- 接缝机：`oneStep ▸ phase12`。`TM.seq` 在 `oneStep.accept` 那一步把同一条带子交给
`phase12.start`（头、左右文都不动）。 -/
abbrev joinTM : TM Qjoin ΓL := StepB.oneStep.seq StepChain12.phase12

/-- **注入**：把 `oneStep` 一侧的配置搬进接缝机的类型。状态包一层 `Sum.inl`，
带子三格（左文、头、右文）**原样**不动。 -/
abbrev inject (c : Cfg StepB.Qone ΓL) : Cfg Qjoin ΓL :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

theorem inject_state (c : Cfg StepB.Qone ΓL) : (inject c).state = Sum.inl c.state := rfl

theorem inject_left (c : Cfg StepB.Qone ΓL) : (inject c).left = c.left := rfl

theorem inject_head (c : Cfg StepB.Qone ΓL) : (inject c).head = c.head := rfl

theorem inject_right (c : Cfg StepB.Qone ΓL) : (inject c).right = c.right := rfl

/-! ## 1. 四条状态常量 -/

/-- `oneStep` 的接受态 = `toSlot0.accept` 逐层 `Sum.inr` 包 5 层。 -/
theorem oneStep_accept_eq : StepB.oneStep.accept
    = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (1 : Fin 4))))) := rfl

/-- `oneStep` 的起始态（`stepA.start` 再包一层）。 -/
theorem oneStep_start_eq : StepB.oneStep.start
    = Sum.inl (Sum.inl (0 : Fin 4)) := rfl

/-- `phase12` 的起始态 = `readState.start`（`Sum.inl 0`）。 -/
theorem phase12_start_eq : StepChain12.phase12.start = Sum.inl (0 : Fin 4) := rfl

/-- `phase12` 的接受态 = `backToSep.accept` 包两层。 -/
theorem phase12_accept_eq : StepChain12.phase12.accept
    = Sum.inr (Sum.inr (1 : Fin 3)) := rfl

/-- `phase12` 的拒绝态 = `backToSep.reject` 包两层。 -/
theorem phase12_reject_eq : StepChain12.phase12.reject
    = Sum.inr (Sum.inr (2 : Fin 3)) := rfl

/-- 两边空白符号都是 `z`（`TM.seq` 的交接前提）。 -/
theorem blank_eq : StepB.oneStep.blank = StepChain12.phase12.blank := rfl

/-! ## 2. 交接定理（逐字段） -/

/-- `oneStep` 出口的右文，改写成「`A ++ (v,true) :: B`」形状（`phase12_run_cfg` 的入口口径）：
`A := (m,false) :: (A ++ [(a,false)])`、`v := k`、`B := []`。 -/
theorem oneStepOut_right_eq (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (StepB.oneStepOut W q m k a v A L R6).right
      = (encCfgW W m (((m, false) :: (A ++ [(a, false)])) ++ (k, true) :: [])).tail
          ++ (s :: List.replicate (k + 1) o ++ z :: R6) := by
  simp only [StepB.oneStepOut, List.append_assoc, List.cons_append, List.nil_append]

/-- 接缝处 `phase12` 一侧的入口格子串（`oneStep` 出口的头格数据 + 新状态 `m`）。 -/
def phase12Cells (m a : ℕ) (A : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (m, false) :: (A ++ [(a, false)])

/-- **`phase12` 的入口配置**：起始态 `Sum.inl 0`，带子逐字取 `oneStep` 的出口。 -/
abbrev phase12InCfg (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg Q12 ΓL :=
  ⟨Sum.inl (0 : Fin 4), s :: L, o,
    (encCfgW W m ((m, false) :: (A ++ (a, false) :: (k, true) :: []))).tail
      ++ (s :: List.replicate (k + 1) o ++ z :: R6)⟩

theorem phase12InCfg_state (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (phase12InCfg W m k a A L R6).state = StepChain12.phase12.start := rfl

/-- **交接定理（逐字段）**：`oneStep` 的出口配置与 `phase12` 的入口配置，
四样（状态 / 左文 / 头 / 右文）逐字对上：

* 左文、头、右文：**完全相同**（`oneStepOut` 的带子就是 `phase12InCfg` 的带子）；
* 状态：`oneStepOut.state = oneStep.accept`，而 `phase12InCfg.state = phase12.start`；
  前者在 `Qone` 里、后者在 `Q12` 里，靠 `inject`（`Sum.inl`）与 `TM.seq` 的那一步交接对上。 -/
theorem handoff (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (StepB.oneStepOut W q m k a v A L R6).left = (phase12InCfg W m k a A L R6).left
  ∧ (StepB.oneStepOut W q m k a v A L R6).head = (phase12InCfg W m k a A L R6).head
  ∧ (StepB.oneStepOut W q m k a v A L R6).right = (phase12InCfg W m k a A L R6).right
  ∧ (phase12InCfg W m k a A L R6).state = StepChain12.phase12.start
  ∧ (StepB.oneStepOut W q m k a v A L R6).state = StepB.oneStep.accept :=
  ⟨rfl, rfl, rfl, rfl, oneStep_accept_eq.symm⟩

/-- **交接的那一步**（`TM.seq` 的口径）：`oneStep` 停在接受态时，接缝机下一步
把同一条带子交给 `phase12.start` —— 状态进右半边、**头/左文/右文一个字都不动**。 -/
theorem handoff_step (l : List ΓL) (a : ΓL) (r : List ΓL) :
    joinTM.step ⟨Sum.inl StepB.oneStep.accept, l, a, r⟩
      = ⟨Sum.inr StepChain12.phase12.start, l, a, r⟩ :=
  TM.seq_step_accept StepB.oneStep StepChain12.phase12 l a r

/-- **交接的那一步（出口/入口形状版）**：把 `handoff` 的字段接起来。 -/
theorem handoff_step_apply (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    joinTM.step ⟨Sum.inl (StepB.oneStepOut W q m k a v A L R6).state,
        (StepB.oneStepOut W q m k a v A L R6).left,
        (StepB.oneStepOut W q m k a v A L R6).head,
        (StepB.oneStepOut W q m k a v A L R6).right⟩
      = ⟨Sum.inr (phase12InCfg W m k a A L R6).state,
          (phase12InCfg W m k a A L R6).left,
          (phase12InCfg W m k a A L R6).head,
          (phase12InCfg W m k a A L R6).right⟩ := by
  have h := handoff_step (StepB.oneStepOut W q m k a v A L R6).left
    (StepB.oneStepOut W q m k a v A L R6).head
    (StepB.oneStepOut W q m k a v A L R6).right
  simpa only [StepB.oneStepOut, oneStep_accept_eq, phase12InCfg, phase12_start_eq] using h

end ChainJoin
end PvsNP

#print axioms PvsNP.ChainJoin.inject_left
#print axioms PvsNP.ChainJoin.oneStep_accept_eq
#print axioms PvsNP.ChainJoin.blank_eq
#print axioms PvsNP.ChainJoin.handoff
#print axioms PvsNP.ChainJoin.handoff_step
#print axioms PvsNP.ChainJoin.handoff_step_apply
