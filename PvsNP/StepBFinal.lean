import PvsNP.ChainJoin
import PvsNP.StepNavDir

/-!
# T3 · 收尾：固定槽主链的方向账（`dir = 1` 全覆盖 / `dir = 0` 的缺口精确化）

口径（`HANDOFF_20261126.md` §〇、`NOTES_T3_final.md`）：

* **主链 = 固定槽那套**：`StepB.oneStep ▸ StepChain12.phase12`（`ChainJoin.oneStepThenPhase12` 已证整趟）。
* **`sB3` 那套 = 备选**（`StepBAssemble.stepB2` / `stepTM`），不混接。

本文件回答三件事（全部机器级，零 sorry）：

1. **固定槽链只覆盖 `dir = 1`（已证）**：`markerIdx`（格子表里头格子的序号）在 `oneStep` 的
   入口是 `|A| + 1`、出口是 `|A| + 2` —— **每趟严格右移一格**（`oneStep_marker_advances`）。
   这台链没有方向参数，行为是单调右移，所以「左方向」不可能由它兼任。
2. **`dir = 0` 的入口形状 = `dir = 1` 的入口形状**（不用造前缀机）：阶段 1（`readState`）
   与阶段 2（`phaseFindHead`）都与方向无关，方向第一次出场是阶段 3。
   本文件把「阶段 1 ▸ 2 ▸ 3L」串成 `navL = readState ▸ phaseFindHead ▸ moveLeft` 整趟证完
   （`navL_run` + `navL_run_state`），入口 `navLIn` 与 `StepB.oneStepIn` 的带子逐字相同（`navLIn_tape`）。
3. **缺口不是「入口形状」，是写机（已证）**：左移之后目标格的 pad 右边紧跟的是**旧头格的
   `o`-串**（`leftDest_ne_copyRunIn`，全参数全称），而 `Carry.copyRun` 的入口要求那里是 `s`。
   ⇒ 左向写不能复用 `eraseCell ▸ pushx ▸ copyRun`，需要一台「把 `g'` 源段左移进目标格」的机器
   （等价于 `copyRun` 的镜像；**本文件没造**，见 `NOTES_T3_final.md`）。

判据：零 sorry、零 admit；`#print axioms` 只 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace StepBFinal

open PvsNP Lookup Lookup.CfgCodec StepPhase
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 2000000

/-! ## 1. 头格子序号：`oneStep` 每趟严格右移一格

「头格子」= 格子表里 `Bool = true` 的那一格（`encCfgW` 把它的终止符写成 `x`）。
`markerIdx` 把它在**格子表里的序号**读出来（没有就是 `none`）。 -/

/-- 格子表里头格子的序号（`0` 起算；没有头格子 = `none`）。 -/
def markerIdx : List (ℕ × Bool) → Option ℕ
  | [] => none
  | (_, h) :: t => if h then some 0 else Option.map (· + 1) (markerIdx t)

theorem markerIdx_nil : markerIdx [] = none := rfl

theorem markerIdx_false (v : ℕ) (t : List (ℕ × Bool)) :
    markerIdx ((v, false) :: t) = Option.map (· + 1) (markerIdx t) := rfl

theorem markerIdx_true (v : ℕ) (t : List (ℕ × Bool)) :
    markerIdx ((v, true) :: t) = some 0 := rfl

/-- **全 `false` 的前缀 + 一个头格子**：序号就是前缀长度。 -/
theorem markerIdx_allFalse_append : ∀ (l : List (ℕ × Bool)) (v : ℕ) (t : List (ℕ × Bool)),
    (∀ p ∈ l, p.2 = false) → markerIdx (l ++ (v, true) :: t) = some l.length
  | [], v, t, _ => rfl
  | (w0, b) :: l, v, t, h => by
    have hb : b = false := h (w0, b) (List.mem_cons_self ..)
    subst hb
    have h' : ∀ p ∈ l, p.2 = false := fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [List.cons_append, markerIdx_false, markerIdx_allFalse_append l v t h', List.length_cons]
    rfl

/-- **固定槽链的头格子序号（`oneStep` 的两个格子表）**：

* 入口 `((m,false) :: A) ++ (a,true) :: (v,false) :: []`：序号 `|A| + 1`（头格子后面还留一格）；
* 出口 `(m,false) :: (A ++ (a,false) :: (k,true) :: [])`：序号 `|A| + 2`（新头格子、在最右）。 -/
theorem oneStep_marker_advances (m k a v : ℕ) (A : List (ℕ × Bool))
    (hA : ∀ p ∈ A, p.2 = false) :
    markerIdx (((m, false) :: A) ++ (a, true) :: (v, false) :: []) = some (A.length + 1)
  ∧ markerIdx ((m, false) :: (A ++ (a, false) :: (k, true) :: [])) = some (A.length + 2) := by
  have h1 : ∀ p ∈ (m, false) :: A, p.2 = false := by
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]
    · exact hA p h
  have h2 : ∀ p ∈ (m, false) :: (A ++ [(a, false)]), p.2 = false := by
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]
    · rcases List.mem_append.mp h with h1 | h1
      · exact hA p h1
      · rw [List.mem_singleton.mp h1]
  refine ⟨?_, ?_⟩
  · have h := markerIdx_allFalse_append ((m, false) :: A) a ((v, false) :: []) h1
    simpa using h
  · have h := markerIdx_allFalse_append ((m, false) :: (A ++ [(a, false)])) k [] h2
    simpa [List.length_append] using h

/-- **头格子序号严格 +1**：`oneStep` 的出口格子表 = 入口格子表的序号 + 1。
（左移要求 −1 ⇒ 固定槽链不覆盖 `dir = 0`。） -/
theorem oneStep_marker_succ (m k a v : ℕ) (A : List (ℕ × Bool))
    (hA : ∀ p ∈ A, p.2 = false) :
    markerIdx ((m, false) :: (A ++ (a, false) :: (k, true) :: []))
      = (markerIdx (((m, false) :: A) ++ (a, true) :: (v, false) :: [])).map (· + 1) := by
  obtain ⟨h1, h2⟩ := oneStep_marker_advances m k a v A hA
  rw [h1, h2]
  rfl

/-! ## 2. `dir = 0` 的头三个阶段：`navL = readState ▸ phaseFindHead ▸ moveLeft`

入口与 `dir = 1` **逐字相同**：`vs = ((m,false) :: A) ++ (a,true) :: (v,false) :: []`，
其中 `A = A' ++ [(z0,false)]`，`(z0,false)` = 左移那一趟的**目标格**（头格子左边紧邻那格）。

方向第一次出场是阶段 3：`dir = 1` 用 `StepMove.moveRight`，`dir = 0` 用 `StepMove.moveLeft`。 -/

/-- `navL` 的状态类型：`readState : Fin 4`、`phaseFindHead : Fin 3`、`moveLeft : Fin 4`。 -/
abbrev QnavL : Type := Fin 4 ⊕ (Fin 3 ⊕ Fin 4)

/-- 左向头三阶段：`readState ▸ phaseFindHead ▸ moveLeft`。 -/
abbrev navL : TM QnavL ΓL :=
  StepPhase.readState.seq (StepPhase.phaseFindHead.seq StepMove.moveLeft)

/-- `navL` 的入口（与 `StepB.oneStepIn` 同一条带子，只差状态）。 -/
def navLIn (W q m k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QnavL ΓL :=
  ⟨Sum.inl (0 : Fin 4), s :: L, o,
    (encCfgW W q (((m, false) :: (A' ++ [(z0, false)]))
        ++ (a, true) :: (v, false) :: [])).tail
      ++ (s :: List.replicate (k + 1) o ++ z :: R6)⟩

/-- `navLIn` 与 `StepB.oneStepIn` 的带子**逐字相同**（状态裹一层是 `TM.seq` 的交接形状）。 -/
theorem navLIn_tape (W q m k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL) :
    (navLIn W q m k a v z0 A' L R6).left
        = (StepB.oneStepIn W q m k a v (A' ++ [(z0, false)]) L R6).left
  ∧ (navLIn W q m k a v z0 A' L R6).head
        = (StepB.oneStepIn W q m k a v (A' ++ [(z0, false)]) L R6).head
  ∧ (navLIn W q m k a v z0 A' L R6).right
        = (StepB.oneStepIn W q m k a v (A' ++ [(z0, false)]) L R6).right := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [navLIn, StepB.oneStepIn]

/-- `navL` 的出口：目标格（值 `z0`）被打上标记、旧头格（值 `a`）降级为普通格，
**其余一切原样**（旧头格的 pad、下一格、`g'` 源段都还在右边）。 -/
def navLOut (W q m a v z0 k : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QnavL ΓL :=
  ⟨Sum.inr (Sum.inr (2 : Fin 4)),
    List.replicate (z0 + 1) o ++ ((encCellsW W A').reverse ++ ((encCellW W m).reverse
      ++ s :: (List.replicate (W - (q + 2)) w ++ z :: (List.replicate (q + 1) x ++ s :: L)))),
    x,
    List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o
      ++ z :: (List.replicate (W - (a + 2)) w ++ (encCellW W v
        ++ s :: (List.replicate (k + 1) o ++ z :: R6))))⟩

/-- `navL` 的步数：`(W+1) + 1 + (|pre|+2) + 1 + (a + npad + 3)`，
`|pre| = W·(|A'|+2) + (a+1)`、`npad = W - (z0+2)`。 -/
def navLsteps (W a z0 : ℕ) (A' : List (ℕ × Bool)) : ℕ :=
  (W + 1) + 1 + ((W * (A'.length + 2) + (a + 1)) + 2) + 1 + (a + (W - (z0 + 2)) + 3)

/-- `o^n ++ c :: X = o^(n+1) ++ X`。 -/
theorem rep_succ_cons (n : ℕ) (c : ΓL) (X : List ΓL) :
    List.replicate n c ++ c :: X = List.replicate (n + 1) c ++ X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append]
    rw [ih]

/-- `moveLeft` 出口右文的规范化：`(o^a ++ w^npad).reverse ++ o :: z :: X = w^npad ++ o^(a+1) ++ z :: X`。 -/
theorem moveLeft_out_eq (a np : ℕ) (X : List ΓL) :
    (List.replicate a o ++ List.replicate np w).reverse ++ o :: z :: X
      = List.replicate np w ++ (List.replicate (a + 1) o ++ z :: X) := by
  rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate, List.append_assoc]
  exact congrArg (fun t => List.replicate np w ++ t) (rep_succ_cons a o (z :: X))

/-! ### 2.1 整趟主定理 -/

theorem navL_run_aux (W q m k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (_ha : a + 2 ≤ W) (_hv : v + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) (hAW : ∀ p ∈ A', p.1 + 2 ≤ W) :
    navL.run (navLsteps W a z0 A') (navLIn W q m k a v z0 A' L R6)
        = navLOut W q m a v z0 k A' L R6
      ∧ ∀ i < navLsteps W a z0 A',
          (navL.run i (navLIn W q m k a v z0 A' L R6)).state ≠ navL.accept
          ∧ (navL.run i (navLIn W q m k a v z0 A' L R6)).state ≠ navL.reject := by
  set cells : List (ℕ × Bool) := (m, false) :: (A' ++ [(z0, false)]) with hcells
  set vs : List (ℕ × Bool) := cells ++ (a, true) :: (v, false) :: [] with hvsq
  set Rsrc : List ΓL := s :: List.replicate (k + 1) o ++ z :: R6 with hRsrc
  set L' : List ΓL := List.replicate (W - (q + 2)) w
    ++ z :: (List.replicate (q + 1) x ++ s :: L) with hL'
  set pre : List ΓL := encCellsW W cells ++ List.replicate (a + 1) o with hpre
  set rest : List ΓL := List.replicate (W - (a + 2)) w ++ encCellW W v with hrest
  set pre_left : List ΓL := List.replicate (z0 + 1) o
    ++ ((encCellsW W A').reverse ++ ((encCellW W m).reverse ++ s :: L')) with hpl
  have hcellsF : ∀ p ∈ cells, p.2 = false := by
    intro p hp
    rw [hcells] at hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]
    · rcases List.mem_append.mp h with h1 | h1
      · exact hA p h1
      · rw [List.mem_singleton.mp h1]
  have hcellsW : ∀ p ∈ cells, p.1 + 2 ≤ W := by
    intro p hp
    rw [hcells] at hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]; exact hm
    · rcases List.mem_append.mp h with h1 | h1
      · exact hAW p h1
      · rw [List.mem_singleton.mp h1]; exact hz0
  -- 阶段 1：读状态
  have h1 : StepPhase.readState.run (W + 1)
      ⟨0, s :: L, o, (encCfgW W q vs).tail ++ Rsrc⟩
      = ⟨2, L', s, encCellsW W vs ++ Rsrc⟩ := by
    simpa only [hL'] using StepPhase.readState_run_cfg W q hq vs (s :: L) Rsrc
  have h1s : ∀ i < W + 1,
      (StepPhase.readState.run i ⟨0, s :: L, o, (encCfgW W q vs).tail ++ Rsrc⟩).state
          ≠ (2 : Fin 4)
      ∧ (StepPhase.readState.run i ⟨0, s :: L, o, (encCfgW W q vs).tail ++ Rsrc⟩).state
          ≠ (3 : Fin 4) := by
    intro i hi
    have h := PhaseSafe.readState_run_state W q hq (s :: L)
      (encCellsW W vs ++ Rsrc) i (by omega)
    simpa only [StepChain12.encCfgW_tail_eq, List.append_assoc, List.cons_append] using h
  -- 阶段 2：找头格子
  have hsplit : encCellsW W vs ++ Rsrc = pre ++ x :: (rest ++ Rsrc) := by
    rw [hvsq, hpre, hrest, StepChain12.encCellsW_split W a cells [(v, false)]]
    simp [encCellsW, List.append_assoc]
  have hx : x ∉ pre := by
    rw [hpre]
    exact StepChain12.not_mem_x_pre W a cells hcellsF
  have h2 : StepPhase.phaseFindHead.run (pre.length + 2)
      ⟨0, L', s, encCellsW W vs ++ Rsrc⟩
      = ⟨1, pre.reverse ++ s :: L', x, rest ++ Rsrc⟩ := by
    rw [hsplit]
    exact StepPhase.phaseFindHead_run_generic pre (rest ++ Rsrc) L' s (by decide) hx
  have h2s : ∀ i < pre.length + 2,
      (StepPhase.phaseFindHead.run i ⟨0, L', s, encCellsW W vs ++ Rsrc⟩).state
          ≠ (1 : Fin 3)
      ∧ (StepPhase.phaseFindHead.run i ⟨0, L', s, encCellsW W vs ++ Rsrc⟩).state
          ≠ (2 : Fin 3) := by
    intro i hi
    rw [hsplit]
    exact PhaseSafe.phaseFindHead_run_state pre (rest ++ Rsrc) L' s i (by decide) hx (by omega)
  -- 阶段 3 的关键形状
  have hpre_eq : pre = (encCellW W m ++ (encCellsW W A' ++ List.replicate (z0 + 1) o))
      ++ z :: (List.replicate (W - (z0 + 2)) w ++ List.replicate (a + 1) o) := by
    rw [hpre, hcells]
    simp only [encCellsW, List.cons_append, List.nil_append, Bool.false_eq_true, ite_false]
    rw [StepPhase.encCellsW_append]
    simp only [encCellsW, encCellW, List.cons_append, List.nil_append, List.append_assoc,
      Bool.false_eq_true, ite_false]
  have hshape : pre.reverse ++ s :: L'
      = List.replicate (a + 1) o
        ++ (List.replicate (W - (z0 + 2)) w ++ z :: pre_left) := by
    rw [hpre_eq, hpl]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.cons_append, List.nil_append]
  have h3 : StepMove.moveLeft.run (a + (W - (z0 + 2)) + 3)
      ⟨0, pre.reverse ++ s :: L', x, rest ++ Rsrc⟩
      = ⟨2, pre_left, x,
          List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o ++ z :: (rest ++ Rsrc))⟩ := by
    rw [hshape]
    rw [StepMove.moveLeft_run (W - (z0 + 2)) a pre_left (rest ++ Rsrc)]
    rw [moveLeft_out_eq a (W - (z0 + 2)) (rest ++ Rsrc)]
  have h3s : ∀ i < a + (W - (z0 + 2)) + 3,
      (StepMove.moveLeft.run i ⟨0, pre.reverse ++ s :: L', x, rest ++ Rsrc⟩).state ≠ (2 : Fin 4)
      ∧ (StepMove.moveLeft.run i ⟨0, pre.reverse ++ s :: L', x, rest ++ Rsrc⟩).state
          ≠ (3 : Fin 4) := by
    intro i hi
    rw [hshape]
    exact StepBSafe.moveLeft_run_state (W - (z0 + 2)) a pre_left (rest ++ Rsrc) i (by omega)
  -- 阶段 2 ▸ 3
  have inner := seq_round StepPhase.phaseFindHead StepMove.moveLeft rfl
    ⟨(0 : Fin 3), L', s, encCellsW W vs ++ Rsrc⟩ (pre.length + 2)
    ⟨(1 : Fin 3), pre.reverse ++ s :: L', x, rest ++ Rsrc⟩ h2 h2s rfl
    (a + (W - (z0 + 2)) + 3)
    ⟨(2 : Fin 4), pre_left, x,
      List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o ++ z :: (rest ++ Rsrc))⟩
    h3 h3s
  -- 阶段 1 ▸ 上述整台
  have outer := seq_round StepPhase.readState (StepPhase.phaseFindHead.seq StepMove.moveLeft) rfl
    ⟨(0 : Fin 4), s :: L, o, (encCfgW W q vs).tail ++ Rsrc⟩ (W + 1)
    ⟨(2 : Fin 4), L', s, encCellsW W vs ++ Rsrc⟩ h1 h1s rfl
    ((pre.length + 2) + 1 + (a + (W - (z0 + 2)) + 3))
    ⟨Sum.inr (2 : Fin 4), pre_left, x,
      List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o ++ z :: (rest ++ Rsrc))⟩
    inner.1 inner.2
  -- 步数对齐 + 收尾
  have hlen : pre.length = W * (A'.length + 2) + (a + 1) := by
    rw [hpre, List.length_append, StepPhase.encCellsW_length W cells hcellsW,
      List.length_replicate, hcells]
    simp [List.length_append]
    ring
  have hsteps : navLsteps W a z0 A'
      = (W + 1) + 1 + ((pre.length + 2) + 1 + (a + (W - (z0 + 2)) + 3)) := by
    rw [navLsteps, hlen]
    omega
  have hin : navLIn W q m k a v z0 A' L R6
      = ⟨Sum.inl (0 : Fin 4), s :: L, o, (encCfgW W q vs).tail ++ Rsrc⟩ := by
    simp only [navLIn, hvsq, hcells, hRsrc]
  refine ⟨?_, ?_⟩
  · rw [hsteps, hin, outer.1]
    simp only [navLOut, hpl, hrest, hRsrc, hL', List.append_assoc, List.cons_append]
  · intro i hi
    rw [hin]
    rw [hsteps] at hi
    exact outer.2 i hi

/-- **`navL` 整趟**（`dir = 0` 的头三阶段）。 -/
theorem navL_run (W q m k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (ha : a + 2 ≤ W) (hv : v + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) (hAW : ∀ p ∈ A', p.1 + 2 ≤ W) :
    navL.run (navLsteps W a z0 A') (navLIn W q m k a v z0 A' L R6)
      = navLOut W q m a v z0 k A' L R6 :=
  (navL_run_aux W q m k a v z0 A' L R6 hq hm ha hv hz0 hA hAW).1

/-- **`navL` 全程不停机**（`TM.seq` 要的两半一起给）。 -/
theorem navL_run_state (W q m k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (ha : a + 2 ≤ W) (hv : v + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) (hAW : ∀ p ∈ A', p.1 + 2 ≤ W) :
    ∀ i < navLsteps W a z0 A',
      (navL.run i (navLIn W q m k a v z0 A' L R6)).state ≠ navL.accept
      ∧ (navL.run i (navLIn W q m k a v z0 A' L R6)).state ≠ navL.reject :=
  (navL_run_aux W q m k a v z0 A' L R6 hq hm ha hv hz0 hA hAW).2

/-! ## 3. 缺口定理：现有写机接不上左向目标格 -/

/-- `w^n ++ c :: X ≠ w^pad ++ d :: Y`（`c`、`d` 都不是 `w` 且 `c ≠ d`）。 -/
theorem rep_w_cons_ne : ∀ (n pad : ℕ) (X Y : List ΓL) {c d : ΓL},
    c ≠ w → d ≠ w → c ≠ d →
    List.replicate n w ++ c :: X ≠ List.replicate pad w ++ d :: Y
  | 0, 0, X, Y, c, d, _, _, hcd => by
    intro h
    injection h with h1 _
    exact hcd h1
  | 0, pad + 1, X, Y, c, d, hcw, _, _ => by
    rw [List.replicate_succ]
    intro h
    injection h with h1 _
    exact hcw h1
  | n + 1, 0, X, Y, c, d, _, hdw, _ => by
    rw [List.replicate_succ]
    intro h
    injection h with h1 _
    exact hdw h1.symm
  | n + 1, pad + 1, X, Y, c, d, hcw, hdw, hcd => by
    intro h
    rw [List.replicate_succ, List.replicate_succ] at h
    injection h with _ h2
    exact rep_w_cons_ne n pad X Y hcw hdw hcd h2

/-- **`dir = 0` 的缺口（全参数全称，不是参数没选好）**：左移之后，目标格的 pad 右边
紧跟的是**旧头格的 `o`-串**（`o^(a+1)`），而 `Carry.copyRun` 的入口要求那里是 `s`
（`w^pad ++ s :: encU k ++ Src`）。⇒ 左向写不能复用 `eraseCell ▸ pushx ▸ copyRun`。 -/
theorem leftDest_ne_copyRunIn (a : ℕ) (W z0 : ℕ) (T : List ΓL) :
    ∀ (pad k : ℕ) (Src : List ΓL),
      List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o ++ z :: T)
        ≠ List.replicate pad w ++ s :: Lookup.encU k ++ Src := by
  intro pad k Src
  have hne : List.replicate (W - (z0 + 2)) w ++ o :: (List.replicate a o ++ z :: T)
      ≠ List.replicate pad w ++ s :: (Lookup.encU k ++ Src) :=
    rep_w_cons_ne (W - (z0 + 2)) pad (List.replicate a o ++ z :: T) (Lookup.encU k ++ Src)
      (by decide) (by decide) (by decide)
  intro hbad
  apply hne
  have h1 : List.replicate (a + 1) o ++ z :: T = o :: (List.replicate a o ++ z :: T) := by
    rw [List.replicate_succ]
    rw [List.cons_append]
  rw [h1] at hbad
  simpa only [List.cons_append, List.append_assoc] using hbad

end StepBFinal
end PvsNP

#print axioms PvsNP.StepBFinal.oneStep_marker_advances
#print axioms PvsNP.StepBFinal.navL_run
#print axioms PvsNP.StepBFinal.leftDest_ne_copyRunIn
