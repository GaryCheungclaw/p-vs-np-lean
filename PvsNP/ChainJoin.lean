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
   `TM.seq` 的那一步交接（`oneStep.accept` → `phase12.start`，带子不动、不停机）；
3. `phase12_run_cfg_safe`：`phase12` 的整趟 **run + 全程不停机**（`StepChain12.phase12_run_cfg`
   只给了 run，`TM.seq` 要用到不停机）；
4. `oneStepThenPhase12`：串起来的 run 定理 + 步数账 `oneStepSteps + 1 + phase12Steps`，中间不停机；
5. 端到端 `#eval`：真跑一趟 `oneStep ▸ phase12`，打印出口形状与步数。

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

/-! ## 3. `phase12` 的整趟：run + 全程不停机

`StepChain12.phase12_run_cfg` 只给了 run（`seq_round` 的 `.1`）；`TM.seq` 的交接要用到
`N` 在自己 `s` 步里**没停**（`seq_round` 的 `hN`）。这里把同一份证明补齐成一对。 -/

theorem phase12_run_cfg_safe (W q v : ℕ) (hq : q + 2 ≤ W) (_hv : v + 2 ≤ W)
    (A B : List (ℕ × Bool)) (hA : ∀ p ∈ A, p.2 = false)
    (hAW : ∀ p ∈ A, p.1 + 2 ≤ W) (_hBW : ∀ p ∈ B, p.1 + 2 ≤ W)
    (L R : List ΓL) :
    (StepChain12.phase12).run
        ((W + 1) + 1 + (A.length * W + v + 3) + 1 + (A.length * W + v + 3))
        ⟨Sum.inl (0 : Fin 4), L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 3)),
          s :: (List.replicate (W - (q + 2)) w ++ z :: (List.replicate (q + 1) x ++ L)), o,
          (encCellsW W A ++ List.replicate (v + 1) o).tail
            ++ x :: (List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R)⟩
    ∧ ∀ i < (W + 1) + 1 + (A.length * W + v + 3) + 1 + (A.length * W + v + 3),
        ((StepChain12.phase12).run i
          ⟨Sum.inl (0 : Fin 4), L, o,
            (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩).state
            ≠ Sum.inr (Sum.inr (1 : Fin 3))
        ∧ ((StepChain12.phase12).run i
          ⟨Sum.inl (0 : Fin 4), L, o,
            (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩).state
            ≠ Sum.inr (Sum.inr (2 : Fin 3)) := by
  set L' : List ΓL := List.replicate (W - (q + 2)) w ++ z :: (List.replicate (q + 1) x ++ L)
    with hL'
  set pre : List ΓL := encCellsW W A ++ List.replicate (v + 1) o with hpre
  set rest : List ΓL := List.replicate (W - (v + 2)) w ++ encCellsW W B with hrest
  have hvs : encCellsW W (A ++ (v, true) :: B) = pre ++ x :: rest := by
    rw [hpre, hrest]
    exact StepChain12.encCellsW_split W v A B
  -- 阶段 1：读状态，停在 `s` 上
  have h1 : StepPhase.readState.run (W + 1)
      ⟨0, L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩
      = ⟨2, L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩ := by
    simpa only [hL'] using
      StepPhase.readState_run_cfg W q hq (A ++ (v, true) :: B) L R
  have h1s : ∀ i < W + 1,
      (StepPhase.readState.run i
        ⟨0, L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩).state ≠ (2 : Fin 4) ∧
      (StepPhase.readState.run i
        ⟨0, L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩).state ≠ (3 : Fin 4) := by
    intro i hi
    have h := PhaseSafe.readState_run_state W q hq L
      (encCellsW W (A ++ (v, true) :: B) ++ R) i (by omega)
    simpa only [StepChain12.encCfgW_tail_eq, List.append_assoc, List.cons_append] using h
  -- 阶段 2：从 `s` 扫到头格子的 `x`
  have hx : x ∉ pre := by
    rw [hpre]
    exact StepChain12.not_mem_x_pre W v A hA
  have h2in : encCellsW W (A ++ (v, true) :: B) ++ R = pre ++ x :: (rest ++ R) := by
    rw [hvs, List.append_assoc]
    rfl
  have h2 : StepPhase.phaseFindHead.run (pre.length + 2)
      ⟨0, L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩
      = ⟨1, pre.reverse ++ s :: L', x, rest ++ R⟩ := by
    rw [h2in]
    exact StepPhase.phaseFindHead_run_generic pre (rest ++ R) L' s (by decide) hx
  have h2s : ∀ i < pre.length + 2,
      (StepPhase.phaseFindHead.run i
        ⟨0, L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩).state ≠ (1 : Fin 3) ∧
      (StepPhase.phaseFindHead.run i
        ⟨0, L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩).state ≠ (2 : Fin 3) := by
    intro i hi
    rw [h2in]
    exact PhaseSafe.phaseFindHead_run_state pre (rest ++ R) L' s i (by decide) hx (by omega)
  -- 阶段 4c：回锚点
  have hpre_cons : pre = o :: pre.tail := by
    rw [hpre]
    exact FindAndBack.encCellsW_head_o W A v hA
  have hshape : pre.reverse ++ s :: L' = pre.tail.reverse ++ o :: s :: L' := by
    rw [hpre_cons, List.reverse_cons]
    simp [List.append_assoc]
  have hsA : ∀ c ∈ pre.tail.reverse, c ≠ s := by
    rw [hpre]
    exact FindAndBack.s_not_mem_tail_reverse W A v
  have h3 : StepBack.backToSep.run (pre.tail.reverse.length + 3)
      ⟨0, pre.reverse ++ s :: L', x, rest ++ R⟩
      = ⟨1, s :: L', o, pre.tail.reverse.reverse ++ x :: (rest ++ R)⟩ := by
    rw [hshape]
    exact StepBack.backToSep_run pre.tail.reverse o L' (rest ++ R) x hsA (by decide) (by decide)
  have h3s : ∀ i < pre.tail.reverse.length + 3,
      (StepBack.backToSep.run i ⟨0, pre.reverse ++ s :: L', x, rest ++ R⟩).state ≠ 1 ∧
      (StepBack.backToSep.run i ⟨0, pre.reverse ++ s :: L', x, rest ++ R⟩).state ≠ 2 := by
    intro i hi
    rw [hshape]
    exact BackSafe.backToSep_run_state pre.tail.reverse o L' (rest ++ R) x hsA (by decide)
      (by decide) i (by omega)
  -- 阶段 2 ▸ 4c（一台 `phaseFindHead.seq backToSep`）
  obtain ⟨hNrun, hNsafe⟩ :=
    seq_round StepPhase.phaseFindHead StepBack.backToSep rfl
      ⟨(0 : Fin 3), L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩ (pre.length + 2)
      ⟨(1 : Fin 3), pre.reverse ++ s :: L', x, rest ++ R⟩ h2 h2s rfl
      (pre.tail.reverse.length + 3)
      ⟨(1 : Fin 3), s :: L', o, pre.tail.reverse.reverse ++ x :: (rest ++ R)⟩
      h3 h3s
  -- 阶段 1 ▸ 上述整台
  have hfin :=
    seq_round StepPhase.readState (StepPhase.phaseFindHead.seq StepBack.backToSep) rfl
      ⟨(0 : Fin 4), L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩ (W + 1)
      ⟨(2 : Fin 4), L', s, encCellsW W (A ++ (v, true) :: B) ++ R⟩ h1 h1s rfl
      ((pre.length + 2) + 1 + (pre.tail.reverse.length + 3))
      ⟨Sum.inr (1 : Fin 3), s :: L', o, pre.tail.reverse.reverse ++ x :: (rest ++ R)⟩
      hNrun hNsafe
  have hstep : (W + 1) + 1 + (A.length * W + v + 3) + 1 + (A.length * W + v + 3)
      = (W + 1) + 1 + ((pre.length + 2) + 1 + (pre.tail.reverse.length + 3)) := by
    rw [hpre, StepChain12.len_pre W v A hAW, StepChain12.len_tail_rev W v A hAW]
    ring
  have hr : pre.tail.reverse.reverse = pre.tail := List.reverse_reverse pre.tail
  rw [hr] at hfin
  refine ⟨?_, ?_⟩
  · rw [hstep]
    exact hfin.1
  · intro i hi
    rw [hstep] at hi
    exact hfin.2 i hi

/-! ## 4. 串起来：`oneStepThenPhase12` -/

/-- `phase12` 一段的步数：`(W+1) + 1 + (|A|·W+k+3) + 1 + (|A|·W+k+3)`，
其中 `|A|` 是 `phase12Cells m a A` 的长度 = `A.length + 2`。 -/
def phase12Steps (W k : ℕ) (A : List (ℕ × Bool)) : ℕ :=
  (W + 1) + 1 + ((A.length + 2) * W + k + 3) + 1 + ((A.length + 2) * W + k + 3)

/-- `phase12Steps` 与 `phase12_run_cfg_safe` 里的步数表达式对齐（`|phase12Cells m a A| = |A|+2`）。 -/
theorem phase12Steps_eq (W k a m : ℕ) (A : List (ℕ × Bool)) :
    phase12Steps W k A
      = (W + 1) + 1 + ((phase12Cells m a A).length * W + k + 3)
          + 1 + ((phase12Cells m a A).length * W + k + 3) := by
  simp only [phase12Steps, phase12Cells, List.length_cons, List.length_append, List.length_nil]

/-- **`phase12` 的出口配置**（`phase12` 一侧的类型）：
`phase12_run_cfg` 的出口，`（相位 4c 接受态 `backToSep.accept`）。 -/
def phase12Out (W _q m k a _v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg Q12 ΓL :=
  ⟨Sum.inr (Sum.inr (1 : Fin 3)),
    s :: (List.replicate (W - (m + 2)) w ++ z :: (List.replicate (m + 1) x ++ (s :: L))), o,
    (encCellsW W (phase12Cells m a A) ++ List.replicate (k + 1) o).tail
      ++ x :: (List.replicate (W - (k + 2)) w
        ++ (s :: List.replicate (k + 1) o ++ z :: R6))⟩

/-- **接缝机的出口配置**：把 `phase12Out` 的状态包一层 `Sum.inr`（进接缝机的右半边）。 -/
abbrev oneStepThenPhase12Out (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg Qjoin ΓL :=
  ⟨Sum.inr (phase12Out W q m k a v A L R6).state,
    (phase12Out W q m k a v A L R6).left, (phase12Out W q m k a v A L R6).head,
    (phase12Out W q m k a v A L R6).right⟩

/-- **`oneStep ▸ phase12` 串机**：`oneStepSteps + 1 + phase12Steps` 步，
中间那 `+1` 就是 `TM.seq` 的交接步（`oneStep.accept` → `phase12.start`），全程不停机。 -/
theorem oneStepThenPhase12 (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    joinTM.run (StepB.oneStepSteps W q m k a v A + 1 + phase12Steps W k A)
        (inject (StepB.oneStepIn W q m k a v A L R6))
      = oneStepThenPhase12Out W q m k a v A L R6
    ∧ ∀ i < StepB.oneStepSteps W q m k a v A + 1 + phase12Steps W k A,
        (joinTM.run i (inject (StepB.oneStepIn W q m k a v A L R6))).state
            ≠ Sum.inr (Sum.inr (Sum.inr (1 : Fin 3)))
        ∧ (joinTM.run i (inject (StepB.oneStepIn W q m k a v A L R6))).state
            ≠ Sum.inr (Sum.inr (Sum.inr (2 : Fin 3))) := by
  -- `phase12` 入口那一串的前提
  have hA0 : ∀ p ∈ phase12Cells m a A, p.2 = false := by
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]
    · rcases List.mem_append.mp h with h1 | h1
      · exact (hA p h1).1
      · rw [List.mem_singleton.mp h1]
  have hA0W : ∀ p ∈ phase12Cells m a A, p.1 + 2 ≤ W := by
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]; omega
    · rcases List.mem_append.mp h with h1 | h1
      · exact (hA p h1).2
      · rw [List.mem_singleton.mp h1]; omega
  -- `phase12` 整趟（run + 不停机）
  obtain ⟨h12run, h12safe⟩ :=
    phase12_run_cfg_safe W m k (by omega) (by omega) (phase12Cells m a A) [] hA0 hA0W
      (fun p hp => (List.not_mem_nil hp).elim) (s :: L)
      (s :: List.replicate (k + 1) o ++ z :: R6)
  -- 入口右文对齐（`phase12Cells m a A ++ (k,true) :: []` ↔ `oneStepOut` 的右文）
  have hright : (encCfgW W m (phase12Cells m a A ++ (k, true) :: [])).tail
        ++ (s :: List.replicate (k + 1) o ++ z :: R6)
      = (encCfgW W m ((m, false) :: (A ++ (a, false) :: (k, true) :: []))).tail
        ++ (s :: List.replicate (k + 1) o ++ z :: R6) := by
    simp only [phase12Cells, List.append_assoc, List.cons_append, List.nil_append]
  -- `encCellsW W [] = []`（`phase12_run_cfg_safe` 的出口里还留着它）
  have hnil : (encCellsW W [] : List ΓL) = [] := by simp [encCellsW]
  simp only [hnil, List.append_nil] at h12run
  -- `N` 的 run：接到 `oneStepOut` 的带子上
  have hrunN : StepChain12.phase12.run (phase12Steps W k A)
      ⟨Sum.inl (0 : Fin 4), s :: L, o,
        (encCfgW W m ((m, false) :: (A ++ (a, false) :: (k, true) :: []))).tail
          ++ (s :: List.replicate (k + 1) o ++ z :: R6)⟩
      = phase12Out W q m k a v A L R6 := by
    rw [phase12Steps_eq W k a m A, ← hright]
    exact h12run
  -- `N` 的不停机
  have hsafeN : ∀ i < phase12Steps W k A,
      (StepChain12.phase12.run i
        ⟨Sum.inl (0 : Fin 4), s :: L, o,
          (encCfgW W m ((m, false) :: (A ++ (a, false) :: (k, true) :: []))).tail
            ++ (s :: List.replicate (k + 1) o ++ z :: R6)⟩).state
          ≠ Sum.inr (Sum.inr (1 : Fin 3))
      ∧ (StepChain12.phase12.run i
        ⟨Sum.inl (0 : Fin 4), s :: L, o,
          (encCfgW W m ((m, false) :: (A ++ (a, false) :: (k, true) :: []))).tail
            ++ (s :: List.replicate (k + 1) o ++ z :: R6)⟩).state
          ≠ Sum.inr (Sum.inr (2 : Fin 3)) := by
    intro i hi
    rw [phase12Steps_eq W k a m A] at hi
    rw [← hright]
    exact h12safe i hi
  -- `M` 的不停机
  have hM : ∀ i < StepB.oneStepSteps W q m k a v A,
      (StepB.oneStep.run i (StepB.oneStepIn W q m k a v A L R6)).state ≠ StepB.oneStep.accept
      ∧ (StepB.oneStep.run i (StepB.oneStepIn W q m k a v A L R6)).state
          ≠ StepB.oneStep.reject :=
    StepB.oneStep_run_state W q m k a v A L R6 hq haW hv hk hm hA
  have hacc : (StepB.oneStepOut W q m k a v A L R6).state = StepB.oneStep.accept :=
    oneStep_accept_eq.symm
  exact seq_round StepB.oneStep StepChain12.phase12 blank_eq
    (StepB.oneStepIn W q m k a v A L R6) (StepB.oneStepSteps W q m k a v A)
    (StepB.oneStepOut W q m k a v A L R6)
    (StepB.oneStep_run W q m k a v A L R6 hq haW hv hk hm hA) hM hacc
    (phase12Steps W k A) (phase12Out W q m k a v A L R6) hrunN hsafeN

/-! ## 5. 端到端验算

`W=5, q=1, m=2, k=1, a=3, v=2, A=[]`：
`oneStepSteps = 226`、`phase12Steps = 6+1+14+1+14 = 36`，合计 `226 + 1 + 36 = 263` 步。 -/

/-- 状态名（只为 `#eval` 打印好看）。 -/
def joinStateName : Qjoin → String
  | Sum.inl _ => "oneStep-side"
  | Sum.inr (Sum.inl q) => s!"phase12.readState[{q.val}]"
  | Sum.inr (Sum.inr (Sum.inl q)) => s!"phase12.phaseFindHead[{q.val}]"
  | Sum.inr (Sum.inr (Sum.inr q)) => s!"phase12.backToSep[{q.val}]"

/-- 符号名（只为 `#eval` 打印好看：`z=0 o=1 s=2 x=3 w=4 y=5 t=6`）。 -/
def symName : ΓL → String
  | 0 => "z" | 1 => "o" | 2 => "s" | 3 => "x" | 4 => "w" | 5 => "y" | _ => "t"

def tapeStr (l : List ΓL) : String :=
  String.intercalate " " (l.map symName)

#eval do
  let c := joinTM.run (StepB.oneStepSteps 5 1 2 1 3 2 [] + 1 + phase12Steps 5 1 [])
    (inject (StepB.oneStepIn 5 1 2 1 3 2 [] [] []))
  IO.println s!"steps         = {StepB.oneStepSteps 5 1 2 1 3 2 []} + 1 + {phase12Steps 5 1 []} \
= {StepB.oneStepSteps 5 1 2 1 3 2 [] + 1 + phase12Steps 5 1 []}"
  IO.println s!"state         = {joinStateName c.state}"
  IO.println s!"tape (L→R)    = {tapeStr (c.left.reverse)} ⟨{tapeStr [c.head]}⟩ {tapeStr c.right}"
  IO.println s!"left          = {tapeStr c.left.reverse}"

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- `#eval` 复核（`W=5,q=1,m=2,k=1,a=3,v=2,A=[]`，实测 **263** 步）。 -/
example : joinTM.run (StepB.oneStepSteps 5 1 2 1 3 2 [] + 1 + phase12Steps 5 1 [])
      (inject (StepB.oneStepIn 5 1 2 1 3 2 [] [] []))
    = oneStepThenPhase12Out 5 1 2 1 3 2 [] [] [] := by decide

end ChainJoin
end PvsNP

#print axioms PvsNP.ChainJoin.inject_left
#print axioms PvsNP.ChainJoin.oneStep_accept_eq
#print axioms PvsNP.ChainJoin.blank_eq
#print axioms PvsNP.ChainJoin.handoff
#print axioms PvsNP.ChainJoin.handoff_step
#print axioms PvsNP.ChainJoin.handoff_step_apply
#print axioms PvsNP.ChainJoin.phase12_run_cfg_safe
#print axioms PvsNP.ChainJoin.phase12Steps_eq
#print axioms PvsNP.ChainJoin.oneStepThenPhase12
