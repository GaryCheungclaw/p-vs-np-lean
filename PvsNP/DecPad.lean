import PvsNP.DecTM
import PvsNP.PadGrow

/-!
# E6 四合一判定器 `decPTM`：摊开机 + 左插垫 + 右插垫 + 回合机

本文件把 E3/E4/E5 的部件接成一台机器 `decPTM`：

```
setup（`setupTM` 左半）→ padL（`padLTM`）→ padR（`padRTM`）→ sim（`stepAccTM` 右半）
```

## 交付 ①：纯列表恒等式

`TOutPadLR` 是「`TOut` 左补 `j` 格、再右补 `j` 格」的复合带（= `padLTM` 输出再让 `padRTM`
在 `hm` 前插 `j` 格）。`TOutPadLR_eq_initEncR` 说它与 `SimBound.initEncR`（`sim_acc`/`sim_rej`
的入口编码）**逐字相同**（取 `P := 2k+1`）。

## 交付 ②：`Rep` 在任意垫数 `j` 上成立

`SimBound.initEncR_rep` 只对 `pad = n+1` 成立；`initEncR_rep_j` 是把 `n+1` 换成任意 `j` 的
参数化版（证明逐行照抄）。`rep_after_pad` 把它与 ① 拼起来：复合插垫带满足 `Rep`。

零 sorry、零 admit。
-/

namespace PvsNP
namespace DecPad

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.SetupTM
open PvsNP.PadGrow
open PvsNP.SimRel
open PvsNP.SimBound
open PvsNP.SimInit
open PvsNP.RoundDyn
open PvsNP.StepAcc
open PvsNP.DecTM
open PvsNP.ShiftTM
open PvsNP.SimIterate

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {k K : ℕ}

/-! ## ① 复合插垫带与 `initEncR` 逐字相同 -/

/-- `TOut` 先左补 `j` 格空白（`padLTM`），再在 `hm` 前右补 `j` 格空白（`padRTM`）。
即 `TOutPadL` 的 `cellsOf vs ++ [hm]` 换成 `cellsOf vs ++ cellsBlank j ++ [hm]`。 -/
def TOutPadLR (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) : List ΓH :=
  preCell M ++ (hs :: (cellsBlank M W j ++ (headcell W v₀ ++
    (cellsOf W vs ++ (cellsBlank M W j ++ [hm])))))

/-- **① 主恒等式**：复合插垫带 = `initEncR M W (2k+1 − q₀) j x`（逐字相同）。 -/
theorem TOutPadLR_eq_initEncR (M : TM (Fin k) (Fin K)) (W j : ℕ) (x : List Bool) :
    TOutPadLR M W j (M.init x).head.val ((M.init x).right.map Fin.val)
      = initEncR M W (2 * k + 1 - M.start.val) j x := by
  simp only [TOutPadLR, initEncR, EncTape, preCell_eq, cellsBlank, cellsOf_append,
    List.append_assoc, List.cons_append]

/-! ## ② `Rep` 参数化（任意垫数 `j`） -/

/-- **② 参数化 `Rep`**：`initPadR M j x` 的编码是 `initEncR M W (P − start) j x`
（`SimBound.initEncR_rep` 的 `n+1 ↦ j` 版）。 -/
theorem initEncR_rep_j (M : TM (Fin k) (Fin K)) (W P j : ℕ) (x : List Bool) :
    PvsNP.SimRel.Rep W (P - (initPadR M j x).state.val) (initPadR M j x) []
      (initEncR M W (P - M.start.val) j x) := by
  refine ⟨List.replicate j M.blank.val,
    (M.init x).right.map Fin.val ++ List.replicate j M.blank.val, [], ?_, ?_, ?_⟩
  · cases x <;> simp [initPadR, initPad, lc, List.map_replicate, List.reverse_replicate]
  · cases x <;> simp [initPadR, initPad, rc, List.map_append, List.map_replicate]
  · cases x <;> simp [initEncR, EncTape, initPadR, initPad, TM.init]

/-- **①②拼装**：复合插垫带满足 `sim` 的 `Rep` 入口条件（`P := 2k+1`）。 -/
theorem rep_after_pad (M : TM (Fin k) (Fin K)) (W j : ℕ) (x : List Bool) :
    PvsNP.SimRel.Rep W ((2 * k + 1) - (initPadR M j x).state.val) (initPadR M j x) []
      (TOutPadLR M W j (M.init x).head.val ((M.init x).right.map Fin.val)) := by
  rw [TOutPadLR_eq_initEncR]
  exact initEncR_rep_j M W (2 * k + 1) j x


/-! # ③ 三合一机器 `decPTM`

状态 `StT k K = StS k K ⊕ ((Fin K × StQ k) ⊕ (Fin K × StP k))`：

* `Sum.inl (Sum.inl q)`（`q : StCtx`）：摊开机左半（逐字用 `sδ`）；唯一例外是
  `q = .fin v` —— 此处**直接跳到**左插垫机的 `walk`，并把头格值 `finOf dflt v` 带在状态里
  （`padLTM`/`padRTM` 的状态不带值，而 sim 的入口 `StR.entry M.start v` 需要它）。
* `Sum.inl (Sum.inr s)`（`s : StA`）：回合机（逐字用 `stepAccδ`）。
* `Sum.inr (Sum.inl (v, qL))`：左插垫机（`padLδ`），`qL = .lk 0` 时**交棒**给右插垫机。
* `Sum.inr (Sum.inr (v, qR))`：右插垫机（`padRδ`），`qR = .lk 0` 时交棒给 sim 的
  `StR.entry M.start v`。

选「`.lk 0` 交棒」而不是「`.done` 交棒」的理由：`padLTM`/`padRTM` 的最后一步恰好是
`.lk 0 → .done`（`Dir.stay`，带子不变），所以在 `.lk 0` 处改道**正好省掉那一步**，
`padLSteps`/`padRGSteps` 用满即到；同时 `.lk 0` 只在最后出现一次（`padL_ndone` / `padR_ndone`，待建），不会误触。
-/

/-- 三合一状态空间。 -/
abbrev StT (k K : ℕ) := StS k K ⊕ ((Fin K × StQ k) ⊕ (Fin K × StP k))

/-- 把 `StS` 的配置嵌进 `StT` 的左半。 -/
def upS (c : Cfg (StS k K) ΓH) : Cfg (StT k K) ΓH :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

/-- 转移表。 -/
noncomputable def decPδ (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) :
    StT k K → ΓH → StT k K × ΓH × Dir
  | Sum.inl (Sum.inl (.fin v)), g =>
      (Sum.inr (Sum.inl (finOf dflt v, PadGrow.StQ.walk)), g, Dir.stay)
  | Sum.inl (Sum.inl q), g =>
      let r := sδ M dflt W m (Sum.inl q) g
      (Sum.inl r.1, r.2.1, r.2.2)
  | Sum.inl (Sum.inr s), g =>
      let r := stepAccδ M dflt W s g
      (Sum.inl (Sum.inr r.1), r.2.1, r.2.2)
  | Sum.inr (Sum.inl (v, PadGrow.StQ.lk 0)), g =>
      (Sum.inr (Sum.inr (v, PadGrow.StP.start)), g, Dir.stay)
  | Sum.inr (Sum.inl (v, qL)), g =>
      let r := padLδ M W j qL g
      (Sum.inr (Sum.inl (v, r.1)), r.2.1, r.2.2)
  | Sum.inr (Sum.inr (v, PadGrow.StP.lk 0)), g =>
      (Sum.inl (Sum.inr (Sum.inl (StR.entry M.start v))), g, Dir.stay)
  | Sum.inr (Sum.inr (v, qR)), g =>
      let r := padRδ M W j qR g
      (Sum.inr (Sum.inr (v, r.1)), r.2.1, r.2.2)

/-- **四合一判定器**：setup → padL → padR → sim。 -/
noncomputable def decPTM (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) : TM (StT k K) ΓH where
  start := Sum.inl (Sum.inl .goL)
  accept := Sum.inl (Sum.inr (Sum.inr 0))
  reject := Sum.inl (Sum.inr (Sum.inr 1))
  blank := hz
  inp := inpB
  δ := decPδ M dflt W m j

theorem decPTM_accept (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) :
    (decPTM M dflt W m j).accept = Sum.inl (Sum.inr (Sum.inr 0)) := rfl

theorem decPTM_reject (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) :
    (decPTM M dflt W m j).reject = Sum.inl (Sum.inr (Sum.inr 1)) := rfl

theorem decPTM_blank (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) :
    (decPTM M dflt W m j).blank = hz := rfl

theorem decPTM_init (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (x : List Bool) :
    (decPTM M dflt W m j).init x = upS ((setupTM M dflt W m).init x) := by
  cases x <;> rfl

/-! ## ③.1 转移表逐条 -/

theorem dP_fin (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : ℕ) (g : ΓH) :
    decPδ M dflt W m j (Sum.inl (Sum.inl (.fin v))) g
      = (Sum.inr (Sum.inl (finOf dflt v, PadGrow.StQ.walk)), g, Dir.stay) := rfl

theorem dP_ctx (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ)
    (q : StCtx k K) (h : ∀ v, q ≠ StCtx.fin v) (g : ΓH) :
    decPδ M dflt W m j (Sum.inl (Sum.inl q)) g
      = (Sum.inl (sδ M dflt W m (Sum.inl q) g).1, (sδ M dflt W m (Sum.inl q) g).2.1,
          (sδ M dflt W m (Sum.inl q) g).2.2) := by
  cases q with
  | fin v => exact absurd rfl (h v)
  | goL => rfl
  | mkWall => rfl
  | rk c next => rfl
  | mkTrail => rfl
  | lk c next => rfl
  | mg c => rfl
  | sh w s next => rfl
  | bR pat next => rfl
  | wr pat next => rfl
  | exH c => rfl
  | ex v c => rfl
  | hmw v => rfl
  | home v => rfl
  | pw pat v => rfl
  | dead => rfl

theorem dP_acc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ)
    (s : StA k K) (g : ΓH) :
    decPδ M dflt W m j (Sum.inl (Sum.inr s)) g
      = (Sum.inl (Sum.inr (stepAccδ M dflt W s g).1), (stepAccδ M dflt W s g).2.1,
          (stepAccδ M dflt W s g).2.2) := rfl

theorem dP_lk0L (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K) (g : ΓH) :
    decPδ M dflt W m j (Sum.inr (Sum.inl (v, PadGrow.StQ.lk 0))) g
      = (Sum.inr (Sum.inr (v, PadGrow.StP.start)), g, Dir.stay) := rfl

theorem dP_lk0R (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K) (g : ΓH) :
    decPδ M dflt W m j (Sum.inr (Sum.inr (v, PadGrow.StP.lk 0))) g
      = (Sum.inl (Sum.inr (Sum.inl (StR.entry M.start v))), g, Dir.stay) := rfl

/-- `decPTM` 的转移表就是 `decPδ`。 -/
theorem decPTM_δ (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) :
    (decPTM M dflt W m j).δ = decPδ M dflt W m j := rfl

/-- 左插垫半：`.lk 0` 以外的状态逐字用 `padLδ`。 -/
theorem dP_padL (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K)
    (qL : StQ k) (h : qL ≠ PadGrow.StQ.lk 0) (g : ΓH) :
    decPδ M dflt W m j (Sum.inr (Sum.inl (v, qL))) g
      = (Sum.inr (Sum.inl (v, (padLδ M W j qL g).1)), (padLδ M W j qL g).2.1,
          (padLδ M W j qL g).2.2) := by
  cases qL with
  | walk => rfl
  | homeSh => rfl
  | sh s => rfl
  | bw => rfl
  | wr pat => rfl
  | wrhhd => rfl
  | findTail => rfl
  | homeLk => rfl
  | lk c => cases c with
    | zero => exact absurd rfl h
    | succ c' => rfl
  | done => rfl

/-- 右插垫半：`.lk 0` 以外的状态逐字用 `padRδ`。 -/
theorem dP_padR (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K)
    (qR : StP k) (h : qR ≠ PadGrow.StP.lk 0) (g : ΓH) :
    decPδ M dflt W m j (Sum.inr (Sum.inr (v, qR))) g
      = (Sum.inr (Sum.inr (v, (padRδ M W j qR g).1)), (padRδ M W j qR g).2.1,
          (padRδ M W j qR g).2.2) := by
  cases qR with
  | start => rfl
  | wr pat => rfl
  | wrhm => rfl
  | back => rfl
  | lk c => cases c with
    | zero => exact absurd rfl h
    | succ c' => rfl
  | done => rfl


/-! ## ③.2 setup 段（搬 `setupTM`） -/

/-- `move` 在 `upS` 下逐格一致。 -/
theorem upS_move (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ)
    (s : StS k K) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (decPTM M dflt W m j).move (Sum.inl s) l a r d
      = upS ((setupTM M dflt W m).move s l a r d) := by
  cases d <;> cases l <;> cases r <;> rfl

/-- 左半（非 `dead`、非 `.fin`）一步一致。 -/
theorem upS_step (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ)
    (c : Cfg (StS k K) ΓH) (q : StCtx k K) (hq : c.state = Sum.inl q)
    (hdead : q ≠ StCtx.dead) (hfin : ∀ v, q ≠ StCtx.fin v) :
    (decPTM M dflt W m j).step (upS c) = upS ((setupTM M dflt W m).step c) := by
  obtain ⟨s, l, a, r⟩ := c
  simp only at hq
  subst hq
  have hD : ¬ (decPTM M dflt W m j).halted (upS (⟨Sum.inl q, l, a, r⟩ : Cfg (StS k K) ΓH)) := by
    simp [TM.halted, upS, decPTM]
  have hS : ¬ (setupTM M dflt W m).halted (⟨Sum.inl q, l, a, r⟩ : Cfg (StS k K) ΓH) := by
    simp [TM.halted, setupTM, hdead]
  unfold TM.step
  rw [if_neg hD, if_neg hS]
  simp only [upS, decPTM]
  rw [dP_ctx M dflt W m j q hfin a]
  exact upS_move M dflt W m j (sδ M dflt W m (Sum.inl q) a).1 l (sδ M dflt W m (Sum.inl q) a).2.1
    r (sδ M dflt W m (Sum.inl q) a).2.2

/-- 左半段搬运：只要 `t` 步都不落进右半、不停在 `dead`、不碰 `.fin`，两台机跑得一样。 -/
theorem upS_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) :
    ∀ (t : ℕ) (c : Cfg (StS k K) ΓH),
      (∀ i < t, ∃ q : StCtx k K,
        ((setupTM M dflt W m).run i c).state = Sum.inl q ∧ q ≠ StCtx.dead ∧
          (∀ v, q ≠ StCtx.fin v)) →
      (decPTM M dflt W m j).run t (upS c) = upS ((setupTM M dflt W m).run t c)
  | 0, c, _ => rfl
  | t + 1, c, h => by
      rw [TM.run_succ, TM.run_succ,
        upS_run M dflt W m j t c (fun i hi => h i (by omega))]
      obtain ⟨q, hq, hd, hf⟩ := h t (by omega)
      exact upS_step M dflt W m j _ q hq hd hf

/-- 停在 `.fin v` 时，下一步必进右半。 -/
theorem setup_fin_step (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    {c : Cfg (StS k K) ΓH} {v : ℕ} (h : c.state = Sum.inl (StCtx.fin v)) :
    ∃ s : StA k K, ((setupTM M dflt W m).step c).state = Sum.inr s := by
  obtain ⟨q, l, a, r⟩ := c
  simp only at h
  subst h
  refine ⟨Sum.inl (StR.entry M.start (finOf dflt v)), ?_⟩
  rw [stepAt (setupTM M dflt W m) (Sum.inl (StCtx.fin v)) _
    a hs Dir.stay (by simp [setupTM]) (by simp [setupTM]) (dFin M dflt W m v a) l r]
  rfl

/-- **`decP_run_setup`**：`setupSteps` 步后停在左插垫机 `walk`、带 `TOut`、头格值带在状态里。 -/
theorem decP_run_setup (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) :
    (decPTM M dflt W m j).run (setupSteps M dflt W m)
        ((decPTM M dflt W m j).init (b :: bs))
      = ⟨Sum.inr (Sum.inl (finOf dflt (M.inp b).val, PadGrow.StQ.walk)), [], hs,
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
  have hmlen : (inpB b :: bs.map inpB).length = m := by simpa using hlen
  have hleft := setup_run_left M dflt W m (inpB b) (bs.map inpB) hmlen hW hK hS
  have hpre := setup_run_pre_fin M dflt W m (inpB b) (bs.map inpB) hmlen hW hK hS
  have hpos := setupSteps_pos M dflt W m
  have hstep : ∀ i < setupSteps M dflt W m - 1, ∃ q : StCtx k K,
      ((setupTM M dflt W m).run i ((setupTM M dflt W m).init (b :: bs))).state = Sum.inl q ∧
        q ≠ StCtx.dead ∧ (∀ v, q ≠ StCtx.fin v) := by
    intro i hi
    obtain ⟨q, hqi, hqd⟩ := hleft i (by omega)
    refine ⟨q, hqi, hqd, ?_⟩
    rintro v rfl
    obtain ⟨s, hs⟩ := setup_fin_step M dflt W m (v := v) hqi
    have h2 : ((setupTM M dflt W m).run (i + 1)
        (Cf (Sum.inl StCtx.goL) [] (inpB b) (bs.map inpB))).state = Sum.inr s := by
      rw [TM.run_succ]; exact hs
    have h3 : (setupTM M dflt W m).run (setupSteps M dflt W m - 1)
        (Cf (Sum.inl StCtx.goL) [] (inpB b) (bs.map inpB))
        = (setupTM M dflt W m).run (i + 1) (Cf (Sum.inl StCtx.goL) [] (inpB b) (bs.map inpB)) := by
      rw [show setupSteps M dflt W m - 1 = (i + 1) + (setupSteps M dflt W m - 1 - (i + 1))
        from by omega, TM.run_add]
      exact setup_run_frozen M dflt W m _ (Or.inr ⟨s, h2⟩) _
    have h2'' := h2
    have hpre' := hpre
    rw [h3] at hpre'
    rw [hpre'] at h2''
    exact Sum.inl_ne_inr h2''
  have hc₀ : (decPTM M dflt W m j).init (b :: bs)
      = upS (Cf (Sum.inl StCtx.goL) [] (inpB b) (bs.map inpB)) := by
    rw [decPTM_init]; rfl
  have key : (decPTM M dflt W m j).run (setupSteps M dflt W m - 1)
      ((decPTM M dflt W m j).init (b :: bs))
      = upS (⟨Sum.inl (StCtx.fin (M.inp b).val), [], hs,
          TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)⟩ : Cfg (StS k K) ΓH) := by
    rw [hc₀]
    rw [upS_run M dflt W m j (setupSteps M dflt W m - 1)
      (Cf (Sum.inl StCtx.goL) [] (inpB b) (bs.map inpB)) hstep]
    rw [hpre]
    rw [vOf_inpB M b]
    simp only [List.map_map, Function.comp_def, vOf_inpB]
    rfl
  rw [show setupSteps M dflt W m = (setupSteps M dflt W m - 1) + 1 from by omega,
    TM.run_add, key]
  show (decPTM M dflt W m j).step
      (⟨Sum.inl (Sum.inl (StCtx.fin (M.inp b).val)), [], hs,
        TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val)⟩ : Cfg (StT k K) ΓH) = _
  rw [stepAt (decPTM M dflt W m j) (Sum.inl (Sum.inl (StCtx.fin (M.inp b).val)))
      (Sum.inr (Sum.inl (finOf dflt (M.inp b).val, PadGrow.StQ.walk)))
      hs hs Dir.stay (by simp [decPTM]) (by simp [decPTM])
      (by rw [decPTM_δ]; exact dP_fin M dflt W m j (M.inp b).val hs) []
      (TOut M W (M.inp b).val (bs.map fun c => (M.inp c).val))]
  rfl

/-! ## ③.3 左插垫段（搬 `padLTM`） -/

/-- 左插垫机走完 `lk` 相的前 `2k+4` 步（停在 `.lk 0`，带子已是 `TOutPadL`）。
照 `PadGrow.lk_home_q` 摘掉最后一步（`.lk 0 → .done`）。 -/
theorem padL_lk_to_lk0 (M : TM (Fin k) (Fin K)) (W j : ℕ) (R : List ΓH) :
    (padLTM M W j).run (2 * k + 4) ⟨.lk (2 * k + 4), wallLeft M, hs, R⟩
      = ⟨.lk 0, [], hs, preCell M ++ (hs :: R)⟩ := by
  have hne : ∀ c, 1 ≤ c → ((.lk c : PadGrow.StQ k) ≠ (padLTM M W j).accept) := by
    intro c _ h; rw [padLTM_accept] at h; cases h
  have hne' : ∀ c, 1 ≤ c → ((.lk c : PadGrow.StQ k) ≠ (padLTM M W j).reject) := by
    intro c _ h; rw [padLTM_reject] at h; cases h
  have hδ : ∀ (c : ℕ) (g : ΓH), 1 ≤ c →
      (padLTM M W j).δ (.lk c) g = (.lk (c - 1), g, Dir.left) := by
    intro c g hc
    rw [show c = (c - 1) + 1 from by omega]
    exact dqLkSucc M W j (c - 1) g
  rw [show wallLeft M = (preCell M).reverse ++ (hs :: ([] : List ΓH)) from by
      simp [wallLeft],
    writeL (padLTM M W j) (fun c => (.lk c : PadGrow.StQ k)) hne hne' hδ (2 * k + 4)
      (by omega) (preCell M).reverse
      (by rw [List.length_reverse, preCell_length]; omega) hs [] R hs]
  simp only [List.reverse_reverse]

/-- **左插垫段的「差一步」配置**：`padLSteps − 1` 步后停在 `.lk 0`、带子已是 `TOutPadL`。 -/
theorem padL_to_lk0 (M : TM (Fin k) (Fin K)) (W j : ℕ) (v₀ : ℕ) (vs : List ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W)
    (hvs : ∀ v ∈ vs, v + 2 ≤ W) (hj : 3 ≤ j) :
    (padLTM M W j).run (padLSteps M W j v₀ vs - 1) ⟨.walk, [], hs, TOut M W v₀ vs⟩
      = ⟨.lk 0, [], hs, TOutPadL M W j v₀ vs⟩ := by
  set S := cellRegion M W v₀ vs with hSdef
  set pat := cellsBlank M W j with hpatdef
  set A2 := cbody W v₀ ++ cellsOf W vs with hA2def
  have hSne : S ≠ [] := cellRegion_ne_nil M W v₀ vs
  have hS_nm : hs ∉ S := hs_notMem_cellRegion M W v₀ vs
  have hSlen : S.length = 3 * W + W * vs.length := cellRegion_length M W v₀ vs hK hv₀ hvs
  have hpatlen : pat.length = j * W := cellsBlank_length M W j hK
  have hpat_nm : hs ∉ pat := hs_notMem_cellsBlank M W j
  have hA2_nm : hs ∉ A2 := by
    rw [hA2def]; simp only [List.mem_append, not_or]
    exact ⟨hs_notMem_cbody W v₀, hs_notMem_cellsOf W vs⟩
  have hcblen : (cbody W v₀).length = W - 1 := cbody_length W v₀ (by omega)
  have hA2len : A2.length = W - 1 + W * vs.length := by
    rw [hA2def, List.length_append, hcblen, cellsOfLen W vs hvs]
  have hlw1 : 1 ≤ lw W j := by
    show 1 ≤ (j - 2) * W
    have h1 : 1 ≤ j - 2 := by omega
    calc 1 = 1 * 1 := by ring
      _ ≤ (j - 2) * W := Nat.mul_le_mul h1 (by omega)
  have hHead : S = cellP M W ++ cellP M W ++ hhd :: A2 := by
    rw [hSdef, hA2def]; simp [cellRegion, headcell, List.append_assoc]
  have hsteps : padLSteps M W j v₀ vs - 1
      = ((preCell M ++ hs :: S).length + 2) + ((S.length + 1)
        + ((shiftSteps (lw W j) S + 1) + (1 + ((pat.length + 2)
        + ((A2.length + 2) + ((pat.length + (A2.length + 1) + 2) + (2 * k + 4))))))) := by
    simp only [padLSteps, shiftSteps, List.length_append, List.length_cons,
      preCell_length, hSlen, hpatlen, hA2len]
    ring_nf
    omega
  have s1 : (padLTM M W j).run ((preCell M ++ hs :: S).length + 2)
      ⟨.walk, [], hs, preCell M ++ hs :: S ++ [hm]⟩
      = ⟨.homeSh, S.dropLast.reverse ++ (hs :: ((preCell M).reverse ++ [hs])),
          S.getLast hSne, [hs]⟩ := by
    have h := walk_hm_gen M W j (preCell M ++ [hs]) S hSne
      (by
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨hm_notMem_preCell M, fun h => hs_ne_hm h.symm⟩)
      (hm_notMem_cellRegion M W v₀ vs)
    have hind : preCell M ++ hs :: S = (preCell M ++ [hs]) ++ S := by simp
    have hout : ((preCell M ++ [hs]) ++ S.dropLast).reverse ++ [hs]
        = S.dropLast.reverse ++ (hs :: ((preCell M).reverse ++ [hs])) := by simp
    rw [hind, h, hout]
  have s2 := homeSh_run M W j S (wallLeft M) hS_nm hSne
  have s3 := qShPhase M W j hlw1 (wallLeft M) S hS_nm
  have s4a : (padLTM M W j).run 1
      ⟨.bw, wallLeft M, hs, List.replicate (lw W j) hz ++ S ++ [hs]⟩
      = ⟨.wr pat, hs :: wallLeft M, hz,
          List.replicate (lw W j - 1) hz ++ cellP M W ++ cellP M W ++ hhd :: (A2 ++ [hs])⟩ := by
    have hne : (.bw : PadGrow.StQ k) ≠ (padLTM M W j).accept := by
      rw [padLTM_accept]; intro h; cases h
    have hne' : (.bw : PadGrow.StQ k) ≠ (padLTM M W j).reject := by
      rw [padLTM_reject]; intro h; cases h
    have hrep : List.replicate (lw W j) hz = hz :: List.replicate (lw W j - 1) hz :=
      repW hlw1
    have hsplit : S = cellP M W ++ cellP M W ++ hhd :: A2 := hHead
    have hin : (⟨.bw, wallLeft M, hs, List.replicate (lw W j) hz ++ S ++ [hs]⟩
        : Cfg (PadGrow.StQ k) ΓH)
        = ⟨.bw, wallLeft M, hs,
            hz :: (List.replicate (lw W j - 1) hz ++ (cellP M W ++ cellP M W ++ hhd :: A2)
              ++ [hs])⟩ := by
      rw [hrep, hsplit]
      simp only [List.cons_append, List.append_assoc]
    rw [hin]
    rw [qStepR M W j (a := hs) (a' := hs) (b := hz)
      (S := List.replicate (lw W j - 1) hz ++ (cellP M W ++ cellP M W ++ hhd :: A2) ++ [hs])
      hne hne' (dqBw M W j hs) (wallLeft M)]
    simp only [List.cons_append, List.append_assoc, hpatdef]
  have s4b : (padLTM M W j).run (pat.length + 2)
      ⟨.wr pat, hs :: wallLeft M, hz,
        List.replicate (lw W j - 1) hz ++ (cellP M W ++ cellP M W ++ hhd :: A2) ++ [hs]⟩
      = ⟨.findTail, pat.reverse ++ (hs :: wallLeft M), hhd, A2 ++ [hs]⟩ := by
    have hB : (List.replicate (lw W j - 1) hz ++ cellP M W ++ cellP M W).length + 1
        = pat.length := by
      simp only [List.length_append, List.length_replicate, cellP_length M hK, hpatlen]
      have := lw_add W j hj
      omega
    have h := qWr_run M W j pat (by
        intro hcon
        have : pat.length = 0 := by rw [hcon]; rfl
        rw [hpatlen] at this; omega)
      (List.replicate (lw W j - 1) hz ++ cellP M W ++ cellP M W) hB
      (hs :: wallLeft M) hz hhd (A2 ++ [hs])
    simpa only [List.append_assoc, List.cons_append] using h
  have s4b' : (padLTM M W j).run (pat.length + 2)
      ⟨.wr pat, hs :: wallLeft M, hz,
        List.replicate (lw W j - 1) hz ++ cellP M W ++ cellP M W ++ hhd :: (A2 ++ [hs])⟩
      = ⟨.findTail, pat.reverse ++ hs :: wallLeft M, hhd, A2 ++ [hs]⟩ := by
    simpa only [List.append_assoc, List.cons_append] using s4b
  have s5 := findTail_run M W j (pat.reverse ++ (hs :: wallLeft M)) A2 hA2_nm
  have s6 := homeLk_run M W j (wallLeft M) (pat ++ (hhd :: A2))
    (by
      simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hpat_nm, hs_ne_hhd, hA2_nm⟩)
  have s6' : (padLTM M W j).run (pat.length + (A2.length + 1) + 2)
      ⟨.homeLk, A2.reverse ++ hhd :: (pat.reverse ++ hs :: wallLeft M), hm, []⟩
      = ⟨.lk (2 * k + 4), wallLeft M, hs, pat ++ hhd :: A2 ++ [hm]⟩ := by
    have h := s6
    rw [show (pat ++ (hhd :: A2)).length = pat.length + (A2.length + 1) from by
      simp only [List.length_append, List.length_cons]] at h
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.cons_append, List.append_assoc] using h
  have s7 := padL_lk_to_lk0 M W j (pat ++ hhd :: A2 ++ [hm])
  have hin : TOut M W v₀ vs = preCell M ++ hs :: S ++ [hm] := by
    rw [TOut_eq_region_hm, hSdef]
  rw [hin, hsteps]
  conv_lhs => rw [TM.run_add]
  rw [s1]
  rw [show (preCell M).reverse ++ [hs] = wallLeft M from rfl]
  conv_lhs => rw [TM.run_add]
  rw [s2]
  conv_lhs => rw [TM.run_add]
  rw [s3]
  conv_lhs => rw [TM.run_add]
  rw [s4a]
  conv_lhs => rw [TM.run_add]
  rw [s4b']
  conv_lhs => rw [TM.run_add]
  rw [s5]
  conv_lhs => rw [TM.run_add]
  rw [s6']
  rw [s7]
  rw [TOutPadL_eq_region, hpatdef, hA2def]
  simp only [headcell, List.cons_append, List.append_assoc]


/-- `padLTM` 停在 `.done` 后冻结（`accept = reject = .done`）。 -/
theorem padL_freeze (M : TM (Fin k) (Fin K)) (W j : ℕ) (c : Cfg (PadGrow.StQ k) ΓH)
    (h : c.state = .done) (t : ℕ) : (padLTM M W j).run t c = c := by
  have hh : (padLTM M W j).halted c := by simp [TM.halted, padLTM, h]
  induction t with
  | zero => rfl
  | succ t ih => rw [TM.run_succ, ih, TM.step_of_halted _ hh]

/-- **左插垫段没有提前停机**：`padLSteps − 1` 步内既不到 `.done`、也不到 `.lk 0`。 -/
theorem padL_ndone (M : TM (Fin k) (Fin K)) (W j : ℕ) (v₀ : ℕ) (vs : List ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W)
    (hvs : ∀ v ∈ vs, v + 2 ≤ W) (hj : 3 ≤ j) :
    ∀ i < padLSteps M W j v₀ vs - 1,
      ((padLTM M W j).run i ⟨.walk, [], hs, TOut M W v₀ vs⟩).state ≠ .done ∧
      ((padLTM M W j).run i ⟨.walk, [], hs, TOut M W v₀ vs⟩).state ≠ .lk 0 := by
  intro i hi
  set c₀ : Cfg (PadGrow.StQ k) ΓH := ⟨.walk, [], hs, TOut M W v₀ vs⟩ with hc₀
  have hlk := padL_to_lk0 M W j v₀ vs hW hK hv₀ hvs hj
  have hN : 0 < padLSteps M W j v₀ vs - 1 := by simp only [padLSteps]; omega
  -- 到 `.lk 0` 之后一步就是 `.done`，再冻结
  -- `.lk 0` 一步就进 `.done`
  have hlk0_done : ∀ (c : Cfg (PadGrow.StQ k) ΓH), c.state = .lk 0 →
      ((padLTM M W j).step c).state = .done := by
    intro c hc
    obtain ⟨q, l, a, r⟩ := c
    simp only at hc
    subst hc
    rw [stepAt (padLTM M W j) (.lk 0) .done a a Dir.stay (by simp [padLTM])
      (by simp [padLTM]) (dqLkZero M W j a) l r]
    rfl
  refine ⟨?_, ?_⟩
  · intro hcon
    have hfix : ∀ t, (padLTM M W j).run t ((padLTM M W j).run i c₀)
        = (padLTM M W j).run i c₀ := fun t => padL_freeze M W j _ hcon t
    have hs : i + (padLSteps M W j v₀ vs - 1 - i) = padLSteps M W j v₀ vs - 1 := by omega
    have h1 : (padLTM M W j).run (padLSteps M W j v₀ vs - 1) c₀
        = (padLTM M W j).run i c₀ := by
      rw [← hs, TM.run_add]; exact hfix _
    rw [hlk] at h1
    have hst := congrArg Cfg.state h1
    rw [hcon] at hst
    cases hst
  · intro hcon
    have hstep : ((padLTM M W j).step ((padLTM M W j).run i c₀)).state = .done :=
      hlk0_done _ hcon
    have hfix : ∀ t, (padLTM M W j).run t ((padLTM M W j).step ((padLTM M W j).run i c₀))
        = (padLTM M W j).step ((padLTM M W j).run i c₀) :=
      fun t => padL_freeze M W j _ hstep t
    have hs : (i + 1) + (padLSteps M W j v₀ vs - 1 - (i + 1)) = padLSteps M W j v₀ vs - 1 := by
      omega
    have h1 : (padLTM M W j).run (padLSteps M W j v₀ vs - 1) c₀
        = (padLTM M W j).step ((padLTM M W j).run i c₀) := by
      rw [show padLSteps M W j v₀ vs - 1
          = (i + 1) + (padLSteps M W j v₀ vs - 1 - (i + 1)) from hs.symm,
        TM.run_add, TM.run_succ]
      exact hfix _
    rw [hlk] at h1
    have hst := congrArg Cfg.state h1
    rw [hstep] at hst
    cases hst

/-! ## ③.4 左插垫段的搬运（`padLTM` → `decPTM`） -/

/-- 把 `PadGrow.StQ` 的配置贴上「头格值 `v`」的标签，嵌进 `decPTM` 的左插垫半。 -/
def tagL (v : Fin K) (c : Cfg (PadGrow.StQ k) ΓH) : Cfg (StT k K) ΓH :=
  ⟨Sum.inr (Sum.inl (v, c.state)), c.left, c.head, c.right⟩

theorem tagL_move (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K)
    (q : PadGrow.StQ k) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (decPTM M dflt W m j).move (Sum.inr (Sum.inl (v, q))) l a r d
      = tagL v ((padLTM M W j).move q l a r d) := by
  cases d <;> cases l <;> cases r <;> rfl

theorem tagL_step (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K)
    (c : Cfg (PadGrow.StQ k) ΓH) (hq : c.state ≠ .done) (hlk : c.state ≠ .lk 0) :
    (decPTM M dflt W m j).step (tagL v c) = tagL v ((padLTM M W j).step c) := by
  obtain ⟨q, l, a, r⟩ := c
  have hD : ¬ (decPTM M dflt W m j).halted (tagL v ⟨q, l, a, r⟩) := by
    simp [TM.halted, tagL, decPTM]
  have hS : ¬ (padLTM M W j).halted (⟨q, l, a, r⟩ : Cfg (PadGrow.StQ k) ΓH) := by
    simp [TM.halted, padLTM, hq]
  show (decPTM M dflt W m j).step (tagL v ⟨q, l, a, r⟩)
    = tagL v ((padLTM M W j).step ⟨q, l, a, r⟩)
  rw [show tagL v (⟨q, l, a, r⟩ : Cfg (PadGrow.StQ k) ΓH)
      = (⟨Sum.inr (Sum.inl (v, q)), l, a, r⟩ : Cfg (StT k K) ΓH) from rfl]
  rw [stepAt (decPTM M dflt W m j) (Sum.inr (Sum.inl (v, q)))
      (Sum.inr (Sum.inl (v, (padLδ M W j q a).1))) a (padLδ M W j q a).2.1 (padLδ M W j q a).2.2
      (by simp [decPTM]) (by simp [decPTM])
      (by rw [decPTM_δ]; exact dP_padL M dflt W m j v q hlk a) l r]
  rw [stepAt (padLTM M W j) q (padLδ M W j q a).1 a (padLδ M W j q a).2.1 (padLδ M W j q a).2.2
      (by simp [padLTM, hq]) (by simp [padLTM, hq]) rfl l r]
  exact tagL_move M dflt W m j v (padLδ M W j q a).1 l (padLδ M W j q a).2.1 r
    (padLδ M W j q a).2.2

/-- 左插垫段的搬运：`decPTM` 从 `tagL` 出发跑 `t` 步 = `padLTM` 跑 `t` 步再贴标签。 -/
theorem tagL_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K) :
    ∀ (t : ℕ) (c : Cfg (PadGrow.StQ k) ΓH),
      (∀ i < t, ((padLTM M W j).run i c).state ≠ .done ∧
        ((padLTM M W j).run i c).state ≠ .lk 0) →
      (decPTM M dflt W m j).run t (tagL v c) = tagL v ((padLTM M W j).run t c)
  | 0, c, _ => rfl
  | t + 1, c, h => by
      rw [TM.run_succ, TM.run_succ,
        tagL_run M dflt W m j v t c (fun i hi => h i (by omega))]
      obtain ⟨h1, h2⟩ := h t (by omega)
      exact tagL_step M dflt W m j v _ h1 h2

/-- **`decP_run_padL`**：左插垫段 `padLSteps` 步，`TOut → TOutPadL`，并交棒给右插垫机。 -/
theorem decP_run_padL (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K)
    (v₀ : ℕ) (vs : List ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W)
    (hvs : ∀ v ∈ vs, v + 2 ≤ W) (hj : 3 ≤ j) :
    (decPTM M dflt W m j).run (padLSteps M W j v₀ vs)
        (⟨Sum.inr (Sum.inl (v, PadGrow.StQ.walk)), [], hs, TOut M W v₀ vs⟩
          : Cfg (StT k K) ΓH)
      = ⟨Sum.inr (Sum.inr (v, PadGrow.StP.start)), [], hs, TOutPadL M W j v₀ vs⟩ := by
  have hpos : 0 < padLSteps M W j v₀ vs - 1 := by simp only [padLSteps]; omega
  have hnd := padL_ndone M W j v₀ vs hW hK hv₀ hvs hj
  rw [show (⟨Sum.inr (Sum.inl (v, PadGrow.StQ.walk)), [], hs, TOut M W v₀ vs⟩
      : Cfg (StT k K) ΓH) = tagL v ⟨PadGrow.StQ.walk, [], hs, TOut M W v₀ vs⟩ from rfl]
  rw [show padLSteps M W j v₀ vs = (padLSteps M W j v₀ vs - 1) + 1 from by omega,
    TM.run_add, tagL_run M dflt W m j v (padLSteps M W j v₀ vs - 1) _ hnd,
    padL_to_lk0 M W j v₀ vs hW hK hv₀ hvs hj]
  show (decPTM M dflt W m j).step
      (⟨Sum.inr (Sum.inl (v, PadGrow.StQ.lk 0)), [], hs, TOutPadL M W j v₀ vs⟩
        : Cfg (StT k K) ΓH) = _
  rw [stepAt (decPTM M dflt W m j) (Sum.inr (Sum.inl (v, PadGrow.StQ.lk 0)))
      (Sum.inr (Sum.inr (v, PadGrow.StP.start))) hs hs Dir.stay
      (by simp [decPTM]) (by simp [decPTM])
      (by rw [decPTM_δ]; exact dP_lk0L M dflt W m j v hs) [] (TOutPadL M W j v₀ vs)]
  rfl


/-! ## ③.5 右插垫段（`padRTM` 推广到任意格区 `C`） -/

/-- 右插垫机的通用步数：格区 `C` 有 `n` 格时 `4k+15+2jW+2n`。 -/
def padRGSteps (k : ℕ) (W j n : ℕ) : ℕ :=
  (2 * k + 4 + n + 2) + (((j * W) + 2) + (((j * W) + n + 2) + (2 * k + 4 + 1)))

theorem padRGSteps_closed (k W j n : ℕ) :
    padRGSteps k W j n = 4 * k + 15 + 2 * j * W + 2 * n := by
  simp only [padRGSteps]; ring

/-- `padRGSteps` 取 `C = cellRegion`（即 `padRTM` 直接吃 `TOut` 的几何）时正好是 `padRSteps`。 -/
theorem padRGSteps_cellRegion (M : TM (Fin k) (Fin K)) (W j : ℕ) (v₀ : ℕ) (vs : List ℕ)
    (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W) (hvs : ∀ v ∈ vs, v + 2 ≤ W) :
    padRGSteps k W j (cellRegion M W v₀ vs).length = padRSteps M W j v₀ vs := by
  rw [padRSteps_eq M W j v₀ vs hK hv₀ hvs, TOutPre_length M W v₀ vs hK hv₀ hvs]
  simp only [padRGSteps, cellRegion_length M W v₀ vs hK hv₀ hvs, cellsBlank_length M W j hK]
  ring

/-- 右行到 `hm`（通用格区 `C`）。 -/
theorem walk_to_hm_gen (M : TM (Fin k) (Fin K)) (W j : ℕ) (C : List ΓH)
    (hC : hm ∉ C) :
    (padRTM M W j).run ((preCell M ++ hs :: C).length + 2)
      (CfP .start [] hs (preCell M ++ hs :: (C ++ [hm])))
      = CfP (.wr (cellsBlank M W j)) (hs :: (preCell M ++ hs :: C)) hm [] := by
  have hne : (.start : PadGrow.StP k) ≠ (padRTM M W j).accept := by
    rw [padRTM_accept]; intro h; cases h
  have hne' : (.start : PadGrow.StP k) ≠ (padRTM M W j).reject := by
    rw [padRTM_reject]; intro h; cases h
  have hnot : hm ∉ preCell M ++ hs :: C := by
    intro h
    rcases List.mem_append.mp h with h1 | h1
    · exact hm_notMem_preCell M h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact hs_ne_hm h2.symm
      · exact hC h2
  have hsh : preCell M ++ hs :: (C ++ [hm]) = (preCell M ++ hs :: C) ++ [hm] := by
    simp [List.append_assoc]
  rw [hsh]
  show (padRTM M W j).run ((preCell M ++ hs :: C).length + 2)
      (⟨.start, [], hs, (preCell M ++ hs :: C) ++ [hm]⟩ : Cfg (PadGrow.StP k) ΓH)
    = CfP (.wr (cellsBlank M W j)) (hs :: (preCell M ++ hs :: C)) hm []
  rw [walkHit (padRTM M W j) hm .start (.wr (cellsBlank M W j)) hm Dir.stay hne hne'
    (fun g hg => dStartOther M W j g hg) (dStartHm M W j) (preCell M ++ hs :: C) hnot hs
    hs_ne_hm [] []]
  simpa [CfP] using mvStay (padRTM M W j) (.wr (cellsBlank M W j))
    ((preCell M ++ hs :: C).reverse ++ [hs]) [] hm

/-- **右插垫段主定理（通用）**：`preCell · 内墙 · C · hm` 补 `j` 格右空白。 -/
theorem padR_gen_run (M : TM (Fin k) (Fin K)) (W j : ℕ) (C : List ΓH)
    (hC : hs ∉ C) (hmC : hm ∉ C) (hW : 3 ≤ W) (hK : K + 3 ≤ W) :
    (padRTM M W j).run (padRGSteps k W j C.length)
      (CfP .start [] hs (preCell M ++ hs :: (C ++ [hm])))
      = CfP .done [] hs (preCell M ++ hs :: (C ++ cellsBlank M W j ++ [hm])) := by
  set A := cellsBlank M W j with hAdef
  have hA_nm : hs ∉ A := by rw [hAdef]; exact hs_notMem_cellsBlank M W j
  have s1 := walk_to_hm_gen M W j C hmC
  have s2 : (padRTM M W j).run (A.length + 2)
      (CfP (.wr A) (hs :: (preCell M ++ hs :: C)) hm [])
      = CfP .back (hs :: (preCell M ++ hs :: (C ++ A))) hm [] := by
    have h := wr_void_run M W j A (hs :: (preCell M ++ hs :: C)) hm
    simpa only [List.cons_append, List.append_assoc] using h
  have s3 := back_to_wall M W j A C hA_nm hC
  have s4 := lk_home M W j ((C ++ A) ++ [hm])
  have hsteps : padRGSteps k W j C.length
      = ((preCell M ++ hs :: C).length + 2) + ((A.length + 2) +
          ((A.length + C.length + 2) + (2 * k + 4 + 1))) := by
    simp only [padRGSteps, List.length_append, List.length_cons, preCell_length,
      hAdef, cellsBlank_length M W j hK]
    ring_nf
  rw [hsteps]
  conv_lhs => rw [TM.run_add]
  rw [s1]
  conv_lhs => rw [TM.run_add]
  rw [s2]
  conv_lhs => rw [TM.run_add]
  rw [s3]
  rw [s4]

/-- 右插垫机走完 `lk` 相的前 `2k+4` 步（停在 `.lk 0`，`left` 是标准形）。 -/
theorem padR_lk_to_lk0 (M : TM (Fin k) (Fin K)) (W j : ℕ) (R : List ΓH) :
    (padRTM M W j).run (2 * k + 4) ⟨.lk (2 * k + 4), (hs :: preCell M).reverse, hs, R⟩
      = ⟨.lk 0, [], hs, preCell M ++ (hs :: R)⟩ := by
  have hne : ∀ c, 1 ≤ c → ((.lk c : PadGrow.StP k) ≠ (padRTM M W j).accept) := by
    intro c _ h; rw [padRTM_accept] at h; cases h
  have hne' : ∀ c, 1 ≤ c → ((.lk c : PadGrow.StP k) ≠ (padRTM M W j).reject) := by
    intro c _ h; rw [padRTM_reject] at h; cases h
  have hδ : ∀ (c : ℕ) (g : ΓH), 1 ≤ c →
      (padRTM M W j).δ (.lk c) g = (.lk (c - 1), g, Dir.left) := by
    intro c g hc
    rw [show c = (c - 1) + 1 from by omega]
    exact dLkSucc M W j (c - 1) g
  rw [show (hs :: preCell M).reverse = (preCell M).reverse ++ (hs :: ([] : List ΓH)) from by simp,
    writeL (padRTM M W j) (fun c => (.lk c : PadGrow.StP k)) hne hne' hδ (2 * k + 4)
      (by omega) (preCell M).reverse
      (by rw [List.length_reverse, preCell_length]; omega) hs [] R hs]
  simp only [List.reverse_reverse]

/-- **右插垫段的「差一步」配置**。 -/
theorem padR_gen_to_lk0 (M : TM (Fin k) (Fin K)) (W j : ℕ) (C : List ΓH)
    (hC : hs ∉ C) (hmC : hm ∉ C) (hW : 3 ≤ W) (hK : K + 3 ≤ W) :
    (padRTM M W j).run (padRGSteps k W j C.length - 1)
      (CfP .start [] hs (preCell M ++ hs :: (C ++ [hm])))
      = CfP (.lk 0) [] hs (preCell M ++ hs :: (C ++ cellsBlank M W j ++ [hm])) := by
  set A := cellsBlank M W j with hAdef
  have hA_nm : hs ∉ A := by rw [hAdef]; exact hs_notMem_cellsBlank M W j
  have s1 := walk_to_hm_gen M W j C hmC
  have s2 : (padRTM M W j).run (A.length + 2)
      (CfP (.wr A) (hs :: (preCell M ++ hs :: C)) hm [])
      = CfP .back (hs :: (preCell M ++ hs :: (C ++ A))) hm [] := by
    have h := wr_void_run M W j A (hs :: (preCell M ++ hs :: C)) hm
    simpa only [List.cons_append, List.append_assoc] using h
  have s3 := back_to_wall M W j A C hA_nm hC
  have s4 : (padRTM M W j).run (2 * k + 4)
      (CfP (.lk (2 * k + 4)) (hs :: preCell M) hs ((C ++ A) ++ [hm]))
      = CfP (.lk 0) [] hs (preCell M ++ hs :: ((C ++ A) ++ [hm])) :=
    padR_lk_to_lk0 M W j ((C ++ A) ++ [hm])
  have hsteps1 : padRGSteps k W j C.length
      = ((preCell M ++ hs :: C).length + 2) + ((A.length + 2) +
          ((A.length + C.length + 2) + (2 * k + 4))) + 1 := by
    simp only [padRGSteps, List.length_append, List.length_cons, preCell_length,
      hAdef, cellsBlank_length M W j hK]
    ring
  have hsteps : padRGSteps k W j C.length - 1
      = ((preCell M ++ hs :: C).length + 2) + ((A.length + 2) +
          ((A.length + C.length + 2) + (2 * k + 4))) := by omega
  rw [hsteps]
  conv_lhs => rw [TM.run_add]
  rw [s1]
  conv_lhs => rw [TM.run_add]
  rw [s2]
  conv_lhs => rw [TM.run_add]
  rw [s3]
  rw [s4]

/-! ## ③.6 右插垫段并入：`TOutPadL → TOutPadLR` 并交棒给 sim -/

/-- `TOutPadL` 内墙右边那段（= `cellsBlank j · 头格 · 格区`）。 -/
def cellRegionL (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) : List ΓH :=
  cellsBlank M W j ++ (headcell W v₀ ++ cellsOf W vs)

theorem TOutPadL_eq_L (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) :
    TOutPadL M W j v₀ vs = preCell M ++ hs :: (cellRegionL M W j v₀ vs ++ [hm]) := by
  simp only [TOutPadL_eq_region, cellRegionL, List.append_assoc]

theorem TOutPadLR_eq_L (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) :
    TOutPadLR M W j v₀ vs
      = preCell M ++ hs :: (cellRegionL M W j v₀ vs ++ cellsBlank M W j ++ [hm]) := by
  simp only [TOutPadLR, cellRegionL, List.append_assoc]

theorem hs_notMem_cellRegionL (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) :
    hs ∉ cellRegionL M W j v₀ vs := by
  simp only [cellRegionL, List.mem_append, not_or]
  exact ⟨hs_notMem_cellsBlank M W j, hs_notMem_headcell W v₀, hs_notMem_cellsOf W vs⟩

theorem hm_notMem_cellRegionL (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) :
    hm ∉ cellRegionL M W j v₀ vs := by
  simp only [cellRegionL, List.mem_append, not_or]
  exact ⟨hm_notMem_cellsOf W _, hm_notMem_headcell W v₀, hm_notMem_cellsOf W vs⟩

theorem cellRegionL_length (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ)
    (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W) (hvs : ∀ v ∈ vs, v + 2 ≤ W) :
    (cellRegionL M W j v₀ vs).length = j * W + W + W * vs.length := by
  simp only [cellRegionL, List.length_append, cellsBlank_length M W j hK,
    headcellLen hv₀, cellsOfLen W vs hvs]
  ring

/-- **右插垫段的「差一步」配置**（复合带）。 -/
theorem padR_to_lk0 (M : TM (Fin k) (Fin K)) (W j : ℕ) (v₀ : ℕ) (vs : List ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W)
    (hvs : ∀ v ∈ vs, v + 2 ≤ W) :
    (padRTM M W j).run (padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1)
      ⟨.start, [], hs, TOutPadL M W j v₀ vs⟩
      = ⟨.lk 0, [], hs, TOutPadLR M W j v₀ vs⟩ := by
  have h := padR_gen_to_lk0 M W j (cellRegionL M W j v₀ vs)
    (hs_notMem_cellRegionL M W j v₀ vs) (hm_notMem_cellRegionL M W j v₀ vs) hW hK
  rw [show (⟨.start, [], hs, TOutPadL M W j v₀ vs⟩ : Cfg (PadGrow.StP k) ΓH)
      = CfP .start [] hs (preCell M ++ hs :: (cellRegionL M W j v₀ vs ++ [hm])) from by
    rw [TOutPadL_eq_L M W j v₀ vs]; rfl]
  rw [show (⟨.lk 0, [], hs, TOutPadLR M W j v₀ vs⟩ : Cfg (PadGrow.StP k) ΓH)
      = CfP (.lk 0) [] hs
          (preCell M ++ hs :: (cellRegionL M W j v₀ vs ++ cellsBlank M W j ++ [hm])) from by
    rw [TOutPadLR_eq_L M W j v₀ vs]; rfl]
  exact h

/-- `padRTM` 停在 `.done` 后冻结。 -/
theorem padR_freeze (M : TM (Fin k) (Fin K)) (W j : ℕ) (c : Cfg (PadGrow.StP k) ΓH)
    (h : c.state = .done) (t : ℕ) : (padRTM M W j).run t c = c := by
  have hh : (padRTM M W j).halted c := by simp [TM.halted, padRTM, h]
  induction t with
  | zero => rfl
  | succ t ih => rw [TM.run_succ, ih, TM.step_of_halted _ hh]

/-- **右插垫段没有提前停机**。 -/
theorem padR_ndone (M : TM (Fin k) (Fin K)) (W j : ℕ) (v₀ : ℕ) (vs : List ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W)
    (hvs : ∀ v ∈ vs, v + 2 ≤ W) :
    ∀ i < padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1,
      ((padRTM M W j).run i ⟨.start, [], hs, TOutPadL M W j v₀ vs⟩).state ≠ .done ∧
      ((padRTM M W j).run i ⟨.start, [], hs, TOutPadL M W j v₀ vs⟩).state ≠ .lk 0 := by
  intro i hi
  set c₀ : Cfg (PadGrow.StP k) ΓH := ⟨.start, [], hs, TOutPadL M W j v₀ vs⟩ with hc₀
  have hlk := padR_to_lk0 M W j v₀ vs hW hK hv₀ hvs
  have hlk0_done : ∀ (c : Cfg (PadGrow.StP k) ΓH), c.state = .lk 0 →
      ((padRTM M W j).step c).state = .done := by
    intro c hc
    obtain ⟨q, l, a, r⟩ := c
    simp only at hc
    subst hc
    rw [stepAt (padRTM M W j) (.lk 0) .done a a Dir.stay (by simp [padRTM])
      (by simp [padRTM]) (dLkZero M W j a) l r]
    rfl
  refine ⟨?_, ?_⟩
  · intro hcon
    have hfix : ∀ t, (padRTM M W j).run t ((padRTM M W j).run i c₀)
        = (padRTM M W j).run i c₀ := fun t => padR_freeze M W j _ hcon t
    have hs : i + (padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1 - i)
        = padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1 := by omega
    have h1 : (padRTM M W j).run (padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1) c₀
        = (padRTM M W j).run i c₀ := by
      rw [← hs, TM.run_add]; exact hfix _
    rw [hlk] at h1
    have hst := congrArg Cfg.state h1
    rw [hcon] at hst
    cases hst
  · intro hcon
    have hstep : ((padRTM M W j).step ((padRTM M W j).run i c₀)).state = .done :=
      hlk0_done _ hcon
    have hfix : ∀ t, (padRTM M W j).run t ((padRTM M W j).step ((padRTM M W j).run i c₀))
        = (padRTM M W j).step ((padRTM M W j).run i c₀) :=
      fun t => padR_freeze M W j _ hstep t
    have hs : (i + 1) + (padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1 - (i + 1))
        = padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1 := by omega
    have h1 : (padRTM M W j).run (padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1) c₀
        = (padRTM M W j).step ((padRTM M W j).run i c₀) := by
      rw [show padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1
          = (i + 1) + (padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1 - (i + 1))
          from hs.symm, TM.run_add, TM.run_succ]
      exact hfix _
    rw [hlk] at h1
    have hst := congrArg Cfg.state h1
    rw [hstep] at hst
    cases hst

/-- 把 `PadGrow.StP` 的配置贴上「头格值 `v`」的标签，嵌进右插垫半。 -/
def tagR (v : Fin K) (c : Cfg (PadGrow.StP k) ΓH) : Cfg (StT k K) ΓH :=
  ⟨Sum.inr (Sum.inr (v, c.state)), c.left, c.head, c.right⟩

theorem tagR_move (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K)
    (q : PadGrow.StP k) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (decPTM M dflt W m j).move (Sum.inr (Sum.inr (v, q))) l a r d
      = tagR v ((padRTM M W j).move q l a r d) := by
  cases d <;> cases l <;> cases r <;> rfl

theorem tagR_step (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K)
    (c : Cfg (PadGrow.StP k) ΓH) (hq : c.state ≠ .done) (hlk : c.state ≠ .lk 0) :
    (decPTM M dflt W m j).step (tagR v c) = tagR v ((padRTM M W j).step c) := by
  obtain ⟨q, l, a, r⟩ := c
  have hD : ¬ (decPTM M dflt W m j).halted (tagR v ⟨q, l, a, r⟩) := by
    simp [TM.halted, tagR, decPTM]
  have hS : ¬ (padRTM M W j).halted (⟨q, l, a, r⟩ : Cfg (PadGrow.StP k) ΓH) := by
    simp [TM.halted, padRTM, hq]
  show (decPTM M dflt W m j).step (tagR v ⟨q, l, a, r⟩)
    = tagR v ((padRTM M W j).step ⟨q, l, a, r⟩)
  rw [show tagR v (⟨q, l, a, r⟩ : Cfg (PadGrow.StP k) ΓH)
      = (⟨Sum.inr (Sum.inr (v, q)), l, a, r⟩ : Cfg (StT k K) ΓH) from rfl]
  rw [stepAt (decPTM M dflt W m j) (Sum.inr (Sum.inr (v, q)))
      (Sum.inr (Sum.inr (v, (padRδ M W j q a).1))) a (padRδ M W j q a).2.1 (padRδ M W j q a).2.2
      (by simp [decPTM]) (by simp [decPTM])
      (by rw [decPTM_δ]; exact dP_padR M dflt W m j v q hlk a) l r]
  rw [stepAt (padRTM M W j) q (padRδ M W j q a).1 a (padRδ M W j q a).2.1 (padRδ M W j q a).2.2
      (by simp [padRTM, hq]) (by simp [padRTM, hq]) rfl l r]
  exact tagR_move M dflt W m j v (padRδ M W j q a).1 l (padRδ M W j q a).2.1 r
    (padRδ M W j q a).2.2

theorem tagR_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K) :
    ∀ (t : ℕ) (c : Cfg (PadGrow.StP k) ΓH),
      (∀ i < t, ((padRTM M W j).run i c).state ≠ .done ∧
        ((padRTM M W j).run i c).state ≠ .lk 0) →
      (decPTM M dflt W m j).run t (tagR v c) = tagR v ((padRTM M W j).run t c)
  | 0, c, _ => rfl
  | t + 1, c, h => by
      rw [TM.run_succ, TM.run_succ,
        tagR_run M dflt W m j v t c (fun i hi => h i (by omega))]
      obtain ⟨h1, h2⟩ := h t (by omega)
      exact tagR_step M dflt W m j v _ h1 h2

/-- **`decP_run_padR`**：右插垫段 `padRGSteps` 步，`TOutPadL → TOutPadLR`，交棒给 sim。 -/
theorem decP_run_padR (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K)
    (v₀ : ℕ) (vs : List ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hv₀ : v₀ + 2 ≤ W)
    (hvs : ∀ v ∈ vs, v + 2 ≤ W) :
    (decPTM M dflt W m j).run (padRGSteps k W j (cellRegionL M W j v₀ vs).length)
        (⟨Sum.inr (Sum.inr (v, PadGrow.StP.start)), [], hs, TOutPadL M W j v₀ vs⟩
          : Cfg (StT k K) ΓH)
      = ⟨Sum.inl (Sum.inr (Sum.inl (StR.entry M.start v))), [], hs,
          TOutPadLR M W j v₀ vs⟩ := by
  have hnd := padR_ndone M W j v₀ vs hW hK hv₀ hvs
  have hpos : 0 < padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1 := by
    simp only [padRGSteps]; omega
  rw [show (⟨Sum.inr (Sum.inr (v, PadGrow.StP.start)), [], hs, TOutPadL M W j v₀ vs⟩
      : Cfg (StT k K) ΓH) = tagR v ⟨PadGrow.StP.start, [], hs, TOutPadL M W j v₀ vs⟩ from rfl]
  rw [show padRGSteps k W j (cellRegionL M W j v₀ vs).length
      = (padRGSteps k W j (cellRegionL M W j v₀ vs).length - 1) + 1 from by omega,
    TM.run_add, tagR_run M dflt W m j v _ _ hnd,
    padR_to_lk0 M W j v₀ vs hW hK hv₀ hvs]
  show (decPTM M dflt W m j).step
      (⟨Sum.inr (Sum.inr (v, PadGrow.StP.lk 0)), [], hs, TOutPadLR M W j v₀ vs⟩
        : Cfg (StT k K) ΓH) = _
  rw [stepAt (decPTM M dflt W m j) (Sum.inr (Sum.inr (v, PadGrow.StP.lk 0)))
      (Sum.inl (Sum.inr (Sum.inl (StR.entry M.start v)))) hs hs Dir.stay
      (by simp [decPTM]) (by simp [decPTM])
      (by rw [decPTM_δ]; exact dP_lk0R M dflt W m j v hs) [] (TOutPadLR M W j v₀ vs)]
  rfl


/-! ## ③.7 sim 段（搬 `stepAccTM`）与应用面 -/

/-- 把 `StA` 的配置嵌进 `StT` 的右半（`Sum.inl ∘ Sum.inr`）。 -/
def upA (c : Cfg (StA k K) ΓH) : Cfg (StT k K) ΓH :=
  ⟨Sum.inl (Sum.inr c.state), c.left, c.head, c.right⟩

theorem upA_halted (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n' : ℕ)
    (c : Cfg (StA k K) ΓH) :
    (decPTM M dflt W m j).halted (upA c) ↔ (stepAccTM M dflt W n').halted c := by
  obtain ⟨s, l, a, r⟩ := c
  cases s with
  | inl s' => cases s' <;> simp [TM.halted, upA, decPTM, stepAccTM, StepAcc.stepAccTM]
  | inr i =>
      fin_cases i <;> simp [TM.halted, upA, decPTM, stepAccTM, StepAcc.stepAccTM]

theorem upA_move (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n' : ℕ)
    (s : StA k K) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (decPTM M dflt W m j).move (Sum.inl (Sum.inr s)) l a r d
      = upA ((stepAccTM M dflt W n').move s l a r d) := by
  cases d <;> cases l <;> cases r <;> rfl

theorem upA_step (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n' : ℕ)
    (c : Cfg (StA k K) ΓH) (h : ¬ (stepAccTM M dflt W n').halted c) :
    (decPTM M dflt W m j).step (upA c) = upA ((stepAccTM M dflt W n').step c) := by
  obtain ⟨s, l, a, r⟩ := c
  have h' : ¬ (decPTM M dflt W m j).halted (upA (⟨s, l, a, r⟩ : Cfg (StA k K) ΓH)) := by
    rw [upA_halted]; exact h
  unfold TM.step
  rw [if_neg h', if_neg h]
  show (decPTM M dflt W m j).move (Sum.inl (Sum.inr (stepAccδ M dflt W s a).1)) l
      (stepAccδ M dflt W s a).2.1 r (stepAccδ M dflt W s a).2.2
    = upA ((stepAccTM M dflt W n').move (stepAccδ M dflt W s a).1 l
      (stepAccδ M dflt W s a).2.1 r (stepAccδ M dflt W s a).2.2)
  exact upA_move M dflt W m j n' (stepAccδ M dflt W s a).1 l (stepAccδ M dflt W s a).2.1 r
    (stepAccδ M dflt W s a).2.2

/-- sim 段搬运（无条件：两机的停机型一致）。 -/
theorem upA_run (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n' : ℕ) :
    ∀ (t : ℕ) (c : Cfg (StA k K) ΓH),
      (decPTM M dflt W m j).run t (upA c) = upA ((stepAccTM M dflt W n').run t c)
  | 0, c => rfl
  | t + 1, c => by
      rw [TM.run_succ, TM.run_succ, upA_run M dflt W m j n' t c]
      by_cases h : (stepAccTM M dflt W n').halted ((stepAccTM M dflt W n').run t c)
      · rw [TM.step_of_halted _ ((upA_halted M dflt W m j n' _).mpr h), TM.step_of_halted _ h]
      · exact upA_step M dflt W m j n' _ h

/-- **`decP_run_sim`**：从补好垫的配置起，`decPTM` 与 `stepAccTM` 同步。 -/
theorem decP_run_sim (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n' : ℕ)
    (t : ℕ) (c : Cfg (StA k K) ΓH) :
    (decPTM M dflt W m j).run t (upA c) = upA ((stepAccTM M dflt W n').run t c) :=
  upA_run M dflt W m j n' t c

/-- `finOf dflt` 作用在 `M.inp b` 的值上回到 `M.inp b` 本身。 -/
theorem finOf_inp (M : TM (Fin k) (Fin K)) (dflt : Fin K) (b : Bool) :
    finOf dflt (M.inp b).val = M.inp b := by
  rw [finOf_lt dflt (M.inp b).val (M.inp b).isLt]

/-- `M.inp b` 的值放得进 `W`（`K + 3 ≤ W`）。 -/
theorem inp_val_fit (M : TM (Fin k) (Fin K)) (b : Bool) {W : ℕ} (hK : K + 3 ≤ W) :
    (M.inp b).val + 2 ≤ W := by
  have := (M.inp b).isLt; omega

theorem inp_vals_fit (M : TM (Fin k) (Fin K)) (bs : List Bool) {W : ℕ} (hK : K + 3 ≤ W) :
    ∀ v ∈ bs.map (fun c => (M.inp c).val), v + 2 ≤ W := by
  intro v hv
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
  exact inp_val_fit M c hK

/-- **`decP_run_split`**：`setup → padL → padR → sim` 的整段分解（右结合括号）。 -/
theorem decP_run_split (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n' : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j) (t : ℕ) :
    (decPTM M dflt W m j).run
        (setupSteps M dflt W m
          + (padLSteps M W j (M.inp b).val (bs.map fun c => (M.inp c).val)
            + (padRGSteps k W j
                (cellRegionL M W j (M.inp b).val (bs.map fun c => (M.inp c).val)).length + t)))
        ((decPTM M dflt W m j).init (b :: bs))
      = upA ((stepAccTM M dflt W n').run t
          ⟨Sum.inl (StR.entry M.start (M.inp b)), [], hs,
            TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)⟩) := by
  have h1 := decP_run_setup M dflt W m j b bs hlen (by omega) hK
  have h2 := decP_run_padL M dflt W m j (finOf dflt (M.inp b).val) (M.inp b).val
    (bs.map fun c => (M.inp c).val) hW hK (inp_val_fit M b hK) (inp_vals_fit M bs hK) hj
  have h3 := decP_run_padR M dflt W m j (finOf dflt (M.inp b).val) (M.inp b).val
    (bs.map fun c => (M.inp c).val) hW hK (inp_val_fit M b hK) (inp_vals_fit M bs hK)
  conv_lhs => rw [TM.run_add]
  rw [h1]
  conv_lhs => rw [TM.run_add]
  rw [h2]
  conv_lhs => rw [TM.run_add]
  rw [h3]
  rw [show (⟨Sum.inl (Sum.inr (Sum.inl (StR.entry M.start (finOf dflt (M.inp b).val)))), [], hs,
        TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)⟩ : Cfg (StT k K) ΓH)
      = upA (⟨Sum.inl (StR.entry M.start (M.inp b)), [], hs,
          TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)⟩
            : Cfg (StA k K) ΓH) from by
    rw [finOf_inp]; rfl]
  rw [decP_run_sim M dflt W m j n' t]

/-- **`decP_acc`**：接受面（`j` 任意，② 的参数化 `Rep` 让 `j = n+1` 不再是前提）。 -/
theorem decP_acc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j)
    (hok : ∀ i < n, StepOk M W (2 * k + 1) (M.run i (initPadR M j (b :: bs))))
    (hstop : (M.run n (initPadR M j (b :: bs))).state = M.accept) :
    ∃ T_final : List ΓH,
      (decPTM M dflt W m j).run
        (setupSteps M dflt W m
          + (padLSteps M W j (M.inp b).val (bs.map fun c => (M.inp c).val)
            + (padRGSteps k W j
                (cellRegionL M W j (M.inp b).val (bs.map fun c => (M.inp c).val)).length
              + ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
                  (M.run i (initPadR M j (b :: bs)))) + 1))))
        ((decPTM M dflt W m j).init (b :: bs))
      = ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩ := by
  have hright : (M.init (b :: bs)).right.map Fin.val = bs.map (fun c => (M.inp c).val) := by
    show (List.map M.inp bs).map Fin.val = bs.map (fun c => (M.inp c).val)
    rw [List.map_map]
    rfl
  have hrep : Rep W (2 * k + 1 - (initPadR M j (b :: bs)).state.val) (initPadR M j (b :: bs)) []
      (TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)) := by
    have h := rep_after_pad M W j (b :: bs)
    rw [hright, show (M.init (b :: bs)).head.val = (M.inp b).val from rfl] at h
    exact h
  obtain ⟨T_final, hrun⟩ := sim_acc M dflt W (2 * k + 1) (initPadR M j (b :: bs)) []
    (TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)) n hrep (by omega) hok hstop
  refine ⟨T_final, ?_⟩
  rw [decP_run_split M dflt W m j (2 * k + 1 - (initPadR M j (b :: bs)).state.val) b bs hlen hW hK hj
    ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M (M.run i (initPadR M j (b :: bs)))) + 1)]
  rw [show (⟨Sum.inl (StR.entry M.start (M.inp b)), [], hs,
        TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)⟩ : Cfg (StA k K) ΓH)
      = ⟨Sum.inl (StR.entry (initPadR M j (b :: bs)).state (initPadR M j (b :: bs)).head), [], hs,
          TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)⟩ from rfl]
  rw [hrun]
  rfl

/-- **`decP_rej`**：拒绝面。 -/
theorem decP_rej (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j n : ℕ)
    (b : Bool) (bs : List Bool) (hlen : (b :: bs).length = m)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j) (hacc : M.accept ≠ M.reject)
    (hok : ∀ i < n, StepOk M W (2 * k + 1) (M.run i (initPadR M j (b :: bs))))
    (hstop : (M.run n (initPadR M j (b :: bs))).state = M.reject) :
    ∃ T_final : List ΓH,
      (decPTM M dflt W m j).run
        (setupSteps M dflt W m
          + (padLSteps M W j (M.inp b).val (bs.map fun c => (M.inp c).val)
            + (padRGSteps k W j
                (cellRegionL M W j (M.inp b).val (bs.map fun c => (M.inp c).val)).length
              + ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
                  (M.run i (initPadR M j (b :: bs)))) + 1))))
        ((decPTM M dflt W m j).init (b :: bs))
      = ⟨Sum.inl (Sum.inr (Sum.inr 1)), [], hs, T_final⟩ := by
  have hright : (M.init (b :: bs)).right.map Fin.val = bs.map (fun c => (M.inp c).val) := by
    show (List.map M.inp bs).map Fin.val = bs.map (fun c => (M.inp c).val)
    rw [List.map_map]
    rfl
  have hrep : Rep W (2 * k + 1 - (initPadR M j (b :: bs)).state.val) (initPadR M j (b :: bs)) []
      (TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)) := by
    have h := rep_after_pad M W j (b :: bs)
    rw [hright, show (M.init (b :: bs)).head.val = (M.inp b).val from rfl] at h
    exact h
  obtain ⟨T_final, hrun⟩ := sim_rej M dflt W (2 * k + 1) (initPadR M j (b :: bs)) []
    (TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)) n hrep (by omega) hok hacc hstop
  refine ⟨T_final, ?_⟩
  rw [decP_run_split M dflt W m j (2 * k + 1 - (initPadR M j (b :: bs)).state.val) b bs hlen hW hK hj
    ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M (M.run i (initPadR M j (b :: bs)))) + 1)]
  rw [show (⟨Sum.inl (StR.entry M.start (M.inp b)), [], hs,
        TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)⟩ : Cfg (StA k K) ΓH)
      = ⟨Sum.inl (StR.entry (initPadR M j (b :: bs)).state (initPadR M j (b :: bs)).head), [], hs,
          TOutPadLR M W j (M.inp b).val (bs.map fun c => (M.inp c).val)⟩ from rfl]
  rw [hrun]
  rfl


end DecPad
end PvsNP
