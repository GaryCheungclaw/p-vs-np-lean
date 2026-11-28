import PvsNP.SetupTMRun
import PvsNP.StepAccRun
import PvsNP.Seq

/-!
# E4 `decTM`：摊开机 + 回合机接成一台判定器

状态空间直接用 `StS k K = StCtx ⊕ StA`（`SetupTM.StS`）：左半是 `setupTM` 的控制态
（`Sum.inl`），右半是 `stepAccTM` 的状态（`Sum.inr`）。转移表：

* `Sum.inl q` ⇒ 逐字用 `sδ`（与 `setupTM` 在同一处**同一个函数**）；
* `Sum.inr q` ⇒ `stepAccδ` 的结果包一层 `Sum.inr`。

于是左半段与 `setupTM` 逐步相同（`decTM_run_setup`），右半段与 `stepAccTM` 逐步相同
（`decTM_run_sim`，`Sum.inr` 嵌入），两条接起来就是 `decTM_run_split`
（`setupSteps + t` 步）。应用面是 `dec_acc` / `dec_rej`：把 `sim_acc` / `sim_rej`
的结论搬到本机的 `accept = Sum.inr (Sum.inr 0)` / `reject = Sum.inr (Sum.inr 1)`。

左半段能搬，靠一条「还没到交棒点」的小事实：`setupTM` 的右半态是**自环**，
所以一旦提前落进右半，整条运行就冻结了；而 `setup_run_pre_fin` 给出倒数第一步
停在 `Sum.inl (.fin v₀)`（左半），两者矛盾 ⇒ 前 `setupSteps − 1` 步都在左半。

零 sorry、零 admit。
-/

namespace PvsNP
namespace DecTM

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.ShiftTM
open PvsNP.RoundDyn
open PvsNP.StepAcc
open PvsNP.SetupTM
open PvsNP.SimRel
open PvsNP.SimIterate
open PvsNP.SimBound

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {k K : ℕ}

/-! ## 1. 合并机 -/

/-- 转移表：左半逐字用 `sδ`（不重包，和 `setupTM` 是同一个函数值），右半把
`stepAccδ` 的结果包进 `Sum.inr`。 -/
def decδ (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) :
    StS k K → ΓH → StS k K × ΓH × Dir
  | Sum.inl q, g => sδ M dflt W m (Sum.inl q) g
  | Sum.inr q, g =>
      let r := stepAccδ M dflt W q g
      (Sum.inr r.1, r.2.1, r.2.2)

/-- **判定器**：摊开机（左半）+ 回合机（右半）。`accept`/`reject` 是 `StA` 的两个出口
再包一层 `Sum.inr`。 -/
def decTM (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) : TM (StS k K) ΓH where
  start := Sum.inl .goL
  accept := Sum.inr (Sum.inr 0)
  reject := Sum.inr (Sum.inr 1)
  blank := hz
  inp := inpB
  δ := decδ M dflt W m

theorem decTM_blank (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) :
    (decTM M dflt W m).blank = hz := rfl

theorem decTM_accept (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) :
    (decTM M dflt W m).accept = Sum.inr (Sum.inr 0) := rfl

theorem decTM_reject (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) :
    (decTM M dflt W m).reject = Sum.inr (Sum.inr 1) := rfl

/-- 初始配置与 `setupTM` 逐字相同。 -/
theorem decTM_init (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (x : List Bool) :
    (decTM M dflt W m).init x = (setupTM M dflt W m).init x := by
  cases x <;> rfl

/-- 左半的转移表就是 `setupTM` 的。 -/
theorem decTM_δ_left (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (q : StCtx k K) (g : ΓH) :
    (decTM M dflt W m).δ (Sum.inl q) g = (setupTM M dflt W m).δ (Sum.inl q) g := rfl

/-- 右半的转移表是 `stepAccδ` 外面包一层 `Sum.inr`。 -/
theorem decTM_δ_right (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (q : StA k K) (g : ΓH) :
    (decTM M dflt W m).δ (Sum.inr q) g
      = (Sum.inr (stepAccδ M dflt W q g).1, (stepAccδ M dflt W q g).2.1,
          (stepAccδ M dflt W q g).2.2) := rfl

/-! ## 2. 右半段搬运（`stepAccTM` → `decTM`） -/

/-- `stepAccTM` 的配置嵌进 `decTM`：状态套一层 `Sum.inr`。 -/
def up (c : Cfg (StA k K) ΓH) : Cfg (StS k K) ΓH :=
  ⟨Sum.inr c.state, c.left, c.head, c.right⟩

theorem up_state (c : Cfg (StA k K) ΓH) :
    (up c).state = Sum.inr c.state := rfl

/-- 停机判定在嵌入下不变。 -/
theorem up_halted (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m n' : ℕ)
    (c : Cfg (StA k K) ΓH) :
    (decTM M dflt W m).halted (up c) ↔ (stepAccTM M dflt W n').halted c := by
  obtain ⟨s, l, a, r⟩ := c
  cases s with
  | inl s' => simp [TM.halted, up, decTM, stepAccTM]
  | inr i =>
      fin_cases i <;> simp [TM.halted, up, decTM, stepAccTM]

/-- `move` 在嵌入下逐格一致。 -/
theorem up_move (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m n' : ℕ)
    (s : StA k K) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (decTM M dflt W m).move (Sum.inr s) l a r d
      = up ((stepAccTM M dflt W n').move s l a r d) := by
  cases d <;> cases l <;> cases r <;> rfl

/-- 非停机时一步一致。 -/
theorem up_step (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m n' : ℕ)
    (c : Cfg (StA k K) ΓH) (h : ¬ (stepAccTM M dflt W n').halted c) :
    (decTM M dflt W m).step (up c) = up ((stepAccTM M dflt W n').step c) := by
  obtain ⟨s, l, a, r⟩ := c
  have h' : ¬ (decTM M dflt W m).halted (up (⟨s, l, a, r⟩ : Cfg (StA k K) ΓH)) := by
    rw [up_halted]; exact h
  unfold TM.step
  rw [if_neg h', if_neg h]
  show (decTM M dflt W m).move (Sum.inr (stepAccδ M dflt W s a).1) l
      (stepAccδ M dflt W s a).2.1 r (stepAccδ M dflt W s a).2.2
    = up ((stepAccTM M dflt W n').move (stepAccδ M dflt W s a).1 l
      (stepAccδ M dflt W s a).2.1 r (stepAccδ M dflt W s a).2.2)
  exact up_move M dflt W m n' (stepAccδ M dflt W s a).1 l (stepAccδ M dflt W s a).2.1 r
    (stepAccδ M dflt W s a).2.2

/-- **右半段搬运**：`decTM` 从 `up c` 跑 `t` 步 = `stepAccTM` 从 `c` 跑 `t` 步再嵌进来。 -/
theorem up_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m n' : ℕ) :
    ∀ (t : ℕ) (c : Cfg (StA k K) ΓH),
      (decTM M dflt W m).run t (up c) = up ((stepAccTM M dflt W n').run t c)
  | 0, c => rfl
  | t + 1, c => by
      rw [TM.run_succ, TM.run_succ, up_run M dflt W m n' t c]
      by_cases h : (stepAccTM M dflt W n').halted ((stepAccTM M dflt W n').run t c)
      · rw [TM.step_of_halted _ h,
          TM.step_of_halted (decTM M dflt W m) (by rwa [up_halted])]
      · exact up_step M dflt W m n' _ h

/-- `decTM_run_sim`（一般形）：从 `StA` 的任意配置出发，右半段跑 `t` 步与 `stepAccTM` 相同。 -/
theorem decTM_run_sim (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m n' : ℕ)
    (t : ℕ) (s₀ : StR k K) (L1 T : List ΓH) :
    (decTM M dflt W m).run t ⟨Sum.inr (Sum.inl s₀), L1, hs, T⟩
      = ⟨Sum.inr ((stepAccTM M dflt W n').run t ⟨Sum.inl s₀, L1, hs, T⟩).state,
          ((stepAccTM M dflt W n').run t ⟨Sum.inl s₀, L1, hs, T⟩).left,
          ((stepAccTM M dflt W n').run t ⟨Sum.inl s₀, L1, hs, T⟩).head,
          ((stepAccTM M dflt W n').run t ⟨Sum.inl s₀, L1, hs, T⟩).right⟩ :=
  up_run M dflt W m n' t ⟨Sum.inl s₀, L1, hs, T⟩

/-! ## 3. 左半段搬运（`setupTM` → `decTM`）

关键事实：`setupTM` 的右半态是自环（`sδ` 对 `Sum.inr` 原样返回 `Dir.stay`），
所以「提前落进右半」= 整条运行冻结。而 `setup_run_pre_fin` 说倒数第一步停在左半
（`Sum.inl (.fin v₀)`）—— 于是前 `setupSteps − 1` 步都还在左半。 -/

/-- `sδ` 给 `Sum.inr` 是自环 ⇒ 一步不动。 -/
theorem setup_step_right (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {c : Cfg (StS k K) ΓH} {s : StA k K} (h : c.state = Sum.inr s) :
    (setupTM M dflt W m).step c = c := by
  obtain ⟨q, l, a, r⟩ := c
  simp only at h
  subst h
  have hh : ¬ (setupTM M dflt W m).halted ⟨Sum.inr s, l, a, r⟩ := by
    simp [TM.halted, setupTM]
  unfold TM.step
  rw [if_neg hh]
  rfl

/-- 停机态或右半态 ⇒ 整条运行冻结。 -/
theorem setup_run_frozen (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (c : Cfg (StS k K) ΓH)
    (h : (setupTM M dflt W m).halted c ∨ ∃ s : StA k K, c.state = Sum.inr s) (t : ℕ) :
    (setupTM M dflt W m).run t c = c := by
  have hstep : (setupTM M dflt W m).step c = c := by
    rcases h with hh | ⟨s, hs⟩
    · exact TM.step_of_halted _ hh
    · exact setup_step_right M dflt W m hs
  induction t with
  | zero => rfl
  | succ t ih => rw [TM.run_succ, ih, hstep]

/-- **倒数第一步的配置**：`setupSteps − 1` 步后停在 `Sum.inl (.fin v₀)`、带子上已经是 `TOut`。
证明是 `setupTM_run_syms` 的分相链走到 `phaseE`，再把 `phaseF` 的第一步（`lk_run_cf`）摘出来。 -/
theorem setup_run_pre_fin (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (h₀ : ΓH) (ss : List ΓH) (hmlen : (h₀ :: ss).length = m)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hS : hs ∉ h₀ :: ss) :
    (setupTM M dflt W m).run (setupSteps M dflt W m - 1)
        (Cf (Sum.inl .goL) [] h₀ ss)
      = Cf (Sum.inl (.fin (vOf M h₀))) [] hs (TOut M W (vOf M h₀) (ss.map (vOf M))) := by
  have hv : ∀ x ∈ h₀ :: ss, vOf M x + 2 ≤ W := by
    intro x _
    have hx := vOf_lt M x
    omega
  set C : List ΓH := cellP M W ++ (cellP M W ++
    (headcell W (vOf M h₀) ++ cellsOf W (ss.map (vOf M)))) with hCdef
  have hClen : C.length = W * (m + 2) := by
    have hm : m = ss.length + 1 := by have := hmlen; simp at this; omega
    have h1 : (cellP M W).length = W := cellP_length M hK
    have h2 : (headcell W (vOf M h₀)).length = W := headcellLen (hv h₀ (by simp))
    have h3 : (cellsOf W (ss.map (vOf M))).length = W * ss.length := by
      rw [cellsOfLen W (ss.map (vOf M)) (fun v hv' => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv'
        exact hv x (by simp [hx])), List.length_map]
    simp only [hCdef, hm, List.length_append, h1, h2, h3]
    ring
  have hCnotmem : hs ∉ C := by
    rw [hCdef]
    simp only [List.mem_append, not_or]
    refine ⟨cellP_notMem M W, cellP_notMem M W, ?_, hs_notMem_cellsOf W _⟩
    exact hs_notMem_headcell W (vOf M h₀)
  -- 各相
  have pA := phaseA M dflt W m h₀ ss hmlen
  have pB := margin_run M dflt W m hW hK (preP M) h₀ ss hS hmlen
  have pC : (setupTM M dflt W m).run (2 * W + 2)
      (Cf (Sum.inl (.rk (2 * W + 1) (.exH m))) (preP M) hs
        ((cellP M W ++ (cellP M W ++ (h₀ :: ss))) ++ [hs]))
      = Cf (Sum.inl (.exH m)) (preP M ++ hs :: (cellP M W ++ cellP M W)) h₀ (ss ++ [hs]) := by
    have h := phaseC M dflt W m hW hK (preP M) h₀ (ss ++ [hs])
    simpa only [List.cons_append, List.append_assoc] using h
  have pD : (setupTM M dflt W m).run (expandSteps W m)
      (Cf (Sum.inl (.exH m)) (preP M ++ hs :: (cellP M W ++ cellP M W)) h₀ (ss ++ [hs]))
      = Cf (Sum.inl (.ex (vOf M h₀) 0)) (preP M ++ hs :: C) hs [] := by
    have h := phaseD M dflt W m hW ss h₀ (fun x hx => hv x (by simp [hx]))
      (fun hh => hS (by simp [hh])) (preP M ++ hs :: (cellP M W ++ cellP M W))
    rw [show ss.length + 1 = m from by have := hmlen; simp at this ⊢; omega] at h
    rw [hCdef]
    simpa only [List.cons_append, List.append_assoc] using h
  have pE := phaseE M dflt W m (vOf M h₀) C hCnotmem hClen
  -- `phaseF` 的第一段：左行 `2k+4` 停在 `Sum.inl (.fin v₀)`
  have pF1 : (setupTM M dflt W m).run ((2 * k + 4) + 1)
      (Cf (Sum.inl (.lk (2 * k + 4) (StCtx.fin (vOf M h₀)))) (preP M) hs (C ++ [hm]))
      = Cf (Sum.inl (.fin (vOf M h₀))) [] hs (preCell M ++ (hs :: (C ++ [hm]))) := by
    have h := lk_run_cf M dflt W m (.fin (vOf M h₀)) (by simp) (2 * k + 4) (by omega)
      (preCell M).reverse (by rw [List.length_reverse, preCell_length]; omega) hs [] hs (C ++ [hm])
    rw [show ((preCell M).reverse ++ [hs]).reverse = preP M from by
        rw [preP_eq]; simp [List.reverse_append]] at h
    simpa only [List.reverse_reverse, List.reverse_nil] using h
  -- 步数
  have htot : setupSteps M dflt W m
      = (4 * k + 16 + 2 * m) + (marginSteps W m + ((2 * W + 2) +
          (expandSteps W m + ((C.length + 4) + (2 * k + 4 + 1 + 1))))) := by
    rw [setupSteps, hClen]
    try ring
  have hpred : setupSteps M dflt W m - 1
      = (4 * k + 16 + 2 * m) + (marginSteps W m + ((2 * W + 2) +
          (expandSteps W m + ((C.length + 4) + ((2 * k + 4) + 1))))) := by
    rw [htot]; omega
  rw [hpred, TM.run_add, pA, TM.run_add, pB, TM.run_add, pC, TM.run_add, pD,
    TM.run_add, pE, pF1]
  rw [show preCell M ++ (hs :: (C ++ [hm])) = TOut M W (vOf M h₀) (ss.map (vOf M)) from by
    rw [TOut_eq, hCdef]
    simp only [List.cons_append, List.append_assoc]]

/-- 摊开机步数至少 1（要减的时候用）。 -/
theorem setupSteps_pos (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) :
    0 < setupSteps M dflt W m := by
  rw [show setupSteps M dflt W m
      = (4 * k + 16 + 2 * m) + (marginSteps W m + ((2 * W + 2) +
          (expandSteps W m + (W * (m + 2) + 4 + (2 * k + 6))))) from by
    rw [setupSteps]; try ring]
  omega

/-- **没到交棒点就还在左半**：`j < setupSteps` 时 `setupTM` 的状态是某个非 `dead` 的
`Sum.inl q`。（右半或 `dead` 都会让运行冻结，与 `setup_run_pre_fin` 的 `.fin` 矛盾。） -/
theorem setup_run_left (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (h₀ : ΓH) (ss : List ΓH) (hmlen : (h₀ :: ss).length = m)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (hS : hs ∉ h₀ :: ss) :
    ∀ j < setupSteps M dflt W m,
      ∃ q : StCtx k K,
        ((setupTM M dflt W m).run j (Cf (Sum.inl .goL) [] h₀ ss)).state = Sum.inl q ∧
        q ≠ StCtx.dead := by
  intro j hj
  by_contra hcon
  have hlast := setup_run_pre_fin M dflt W m h₀ ss hmlen hW hK hS
  have hfr : (setupTM M dflt W m).step
      ((setupTM M dflt W m).run j (Cf (Sum.inl .goL) [] h₀ ss))
      = (setupTM M dflt W m).run j (Cf (Sum.inl .goL) [] h₀ ss) := by
    cases hst : ((setupTM M dflt W m).run j (Cf (Sum.inl .goL) [] h₀ ss)).state with
    | inl q =>
        have hq : q = StCtx.dead := by
          by_contra hq
          exact hcon ⟨q, hst, hq⟩
        subst hq
        exact TM.step_of_halted _ (Or.inl (by rw [hst]; rfl))
    | inr s => exact setup_step_right M dflt W m hst
  have hfix : ∀ t, (setupTM M dflt W m).run t
      ((setupTM M dflt W m).run j (Cf (Sum.inl .goL) [] h₀ ss))
      = (setupTM M dflt W m).run j (Cf (Sum.inl .goL) [] h₀ ss) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [TM.run_succ, ih, hfr]
  have hpos := setupSteps_pos M dflt W m
  have hN1 : (setupTM M dflt W m).run (setupSteps M dflt W m - 1)
      (Cf (Sum.inl .goL) [] h₀ ss)
      = (setupTM M dflt W m).run j (Cf (Sum.inl .goL) [] h₀ ss) := by
    rw [show setupSteps M dflt W m - 1 = j + (setupSteps M dflt W m - 1 - j) from by omega]
    rw [TM.run_add]
    exact hfix _
  rw [hlast] at hN1
  have hfin : ((setupTM M dflt W m).run j (Cf (Sum.inl .goL) [] h₀ ss)).state
      = Sum.inl (StCtx.fin (vOf M h₀)) := by
    rw [← hN1]
    rfl
  exact hcon ⟨StCtx.fin (vOf M h₀), hfin, by simp⟩

/-- 左半（非 `dead`）时两台机一步相同。 -/
theorem dec_step_eq_left (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {c : Cfg (StS k K) ΓH} {q : StCtx k K} (hst : c.state = Sum.inl q)
    (hq : q ≠ StCtx.dead) :
    (decTM M dflt W m).step c = (setupTM M dflt W m).step c := by
  obtain ⟨q', l, a, r⟩ := c
  simp only at hst
  subst hst
  have hD : ¬ (decTM M dflt W m).halted ⟨Sum.inl q, l, a, r⟩ := by
    simp [TM.halted, decTM]
  have hS : ¬ (setupTM M dflt W m).halted ⟨Sum.inl q, l, a, r⟩ := by
    simp [TM.halted, setupTM, hq]
  unfold TM.step
  rw [if_neg hD, if_neg hS]
  rfl

/-- 左半段：只要前 `t` 步都在左半（且非 `dead`），两台机跑得一模一样。 -/
theorem dec_run_eq_left (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) :
    ∀ (t : ℕ) (c : Cfg (StS k K) ΓH),
      (∀ j < t, ∃ q : StCtx k K,
        ((setupTM M dflt W m).run j c).state = Sum.inl q ∧ q ≠ StCtx.dead) →
      (decTM M dflt W m).run t c = (setupTM M dflt W m).run t c
  | 0, c, _ => rfl
  | t + 1, c, h => by
      rw [TM.run_succ, TM.run_succ, dec_run_eq_left M dflt W m t c (fun j hj => h j (by omega))]
      obtain ⟨q, hq, hqd⟩ := h t (by omega)
      exact dec_step_eq_left M dflt W m hq hqd

/-! ## 4. 衔接主定理 -/

/-- **`decTM_run_setup`**：`decTM` 跑 `setupSteps` 步 = `setupTM_run` 的出口（逐字相同）。 -/
theorem decTM_run_setup (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) :
    (decTM M dflt W m).run (setupSteps M dflt W m) ((decTM M dflt W m).init (b :: bs))
      = ⟨Sum.inr (Sum.inl (StR.entry M.start (finOf dflt (M.inp b).val))), [], hs,
          TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)⟩ := by
  have hS : hs ∉ (inpB b :: bs.map inpB) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · cases b
      · exact hs_ne_hz h
      · exact hs_ne_ho h
    · obtain ⟨d, _, hd⟩ := List.mem_map.mp h
      cases d
      · exact hs_ne_hz hd.symm
      · exact hs_ne_ho hd.symm
  have hleft := setup_run_left M dflt W m (inpB b) (bs.map inpB)
    (by simpa using hlen) hW hK hS
  have hinit : (decTM M dflt W m).init (b :: bs)
      = Cf (Sum.inl .goL) [] (inpB b) (bs.map inpB) := rfl
  rw [hinit, dec_run_eq_left M dflt W m (setupSteps M dflt W m)
    (Cf (Sum.inl .goL) [] (inpB b) (bs.map inpB)) hleft]
  exact setupTM_run M dflt W m b bs hlen hW hK

/-- **`decTM_run_split`**：先摊开 `setupSteps` 步，再当回合机跑 `t` 步。
右结合括号：`setupSteps + t`。 -/
theorem decTM_run_split (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m P : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) (t : ℕ) :
    (decTM M dflt W m).run (setupSteps M dflt W m + t) ((decTM M dflt W m).init (b :: bs))
      = ⟨Sum.inr ((stepAccTM M dflt W (P - M.start.val)).run t
            ⟨Sum.inl (StR.entry M.start (finOf dflt (M.inp b).val)), [], hs,
              TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)⟩).state,
          ((stepAccTM M dflt W (P - M.start.val)).run t
            ⟨Sum.inl (StR.entry M.start (finOf dflt (M.inp b).val)), [], hs,
              TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)⟩).left,
          ((stepAccTM M dflt W (P - M.start.val)).run t
            ⟨Sum.inl (StR.entry M.start (finOf dflt (M.inp b).val)), [], hs,
              TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)⟩).head,
          ((stepAccTM M dflt W (P - M.start.val)).run t
            ⟨Sum.inl (StR.entry M.start (finOf dflt (M.inp b).val)), [], hs,
              TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)⟩).right⟩ := by
  rw [TM.run_add, decTM_run_setup M dflt W m b bs hlen hW hK]
  exact decTM_run_sim M dflt W m (P - M.start.val) t _ [] _

/-! ## 5. 应用：接受 / 拒绝出口 -/

/-- **接受**：`setupSteps + (ΣcostOf + 1)` 步进 `accept`。前提与 `sim_acc` 逐条相同
（`Rep` 原样保留，另加「`c` 就是 `M` 的入口态」两条：`state`/`head` 对上了才能接）。 -/
theorem dec_acc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m P : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W)
    (c : Cfg (Fin k) (Fin K)) (n : ℕ)
    (hst : c.state = M.start)
    (hhd : c.head = finOf dflt (M.inp b).val)
    (hrep : Rep W (P - c.state.val) c [] (TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)))
    (hok : ∀ i < n, StepOk M W P (M.run i c))
    (hstop : (M.run n c).state = M.accept) :
    ∃ T_final : List ΓH,
      (decTM M dflt W m).run (setupSteps M dflt W m +
          ((∑ i ∈ Finset.range n, costOf W P M (M.run i c)) + 1))
        ((decTM M dflt W m).init (b :: bs))
      = ⟨Sum.inr (Sum.inr 0), [], hs, T_final⟩ := by
  obtain ⟨T_final, hrun⟩ :=
    sim_acc M dflt W P c [] (TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)) n
      hrep hW hok hstop
  refine ⟨T_final, ?_⟩
  rw [decTM_run_split M dflt W m P b bs hlen hW hK]
  rw [hst, hhd] at hrun
  rw [hrun]

/-- **拒绝**：同 `dec_acc`，进 `reject`（多一条 `M.accept ≠ M.reject`，与 `sim_rej` 相同）。 -/
theorem dec_rej (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m P : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W)
    (c : Cfg (Fin k) (Fin K)) (n : ℕ)
    (hst : c.state = M.start)
    (hhd : c.head = finOf dflt (M.inp b).val)
    (hrep : Rep W (P - c.state.val) c [] (TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)))
    (hok : ∀ i < n, StepOk M W P (M.run i c))
    (hacc : M.accept ≠ M.reject)
    (hstop : (M.run n c).state = M.reject) :
    ∃ T_final : List ΓH,
      (decTM M dflt W m).run (setupSteps M dflt W m +
          ((∑ i ∈ Finset.range n, costOf W P M (M.run i c)) + 1))
        ((decTM M dflt W m).init (b :: bs))
      = ⟨Sum.inr (Sum.inr 1), [], hs, T_final⟩ := by
  obtain ⟨T_final, hrun⟩ :=
    sim_rej M dflt W P c [] (TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)) n
      hrep hW hok hacc hstop
  refine ⟨T_final, ?_⟩
  rw [decTM_run_split M dflt W m P b bs hlen hW hK]
  rw [hst, hhd] at hrun
  rw [hrun]

/-! ## 6. 实测对账（`decide`：合并机跑真表 vs 主定理） -/

/-- `W=5, m=1`（见证机 `M1b`，与 `SetupTMRun` §11.5 同一台）：`decTM` 跑满 `setupSteps = 223` 步
落点与 `decTM_run_setup` 的右端逐字相同。 -/
example :
    (decTM M1b 0 5 1).run (setupSteps M1b 0 5 1) ((decTM M1b 0 5 1).init [true])
      = ⟨Sum.inr (Sum.inl (StR.entry M1b.start (finOf 0 (M1b.inp true).val))), [], hs,
          TOut M1b 5 (M1b.inp true).val (([] : List Bool).map fun c => (M1b.inp c).val)⟩ := by
  decide

end DecTM
end PvsNP
