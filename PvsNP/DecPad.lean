import PvsNP.DecTM
import PvsNP.PadGrow

/-!
# E6 四合一判定器（组合机 `decPTM` 待建）：摊开机 + 左插垫 + 右插垫 + 回合机

本文件把 E3/E4/E5 的部件接成一台机器（组合机 `decPTM` 待建）：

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
    (qL : StQ k) (h : ∀ c, qL ≠ PadGrow.StQ.lk c) (g : ΓH) :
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
  | lk c => exact absurd rfl (h c)
  | done => rfl

/-- 右插垫半：`.lk 0` 以外的状态逐字用 `padRδ`。 -/
theorem dP_padR (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m j : ℕ) (v : Fin K)
    (qR : StP k) (h : ∀ c, qR ≠ PadGrow.StP.lk c) (g : ΓH) :
    decPδ M dflt W m j (Sum.inr (Sum.inr (v, qR))) g
      = (Sum.inr (Sum.inr (v, (padRδ M W j qR g).1)), (padRδ M W j qR g).2.1,
          (padRδ M W j qR g).2.2) := by
  cases qR with
  | start => rfl
  | wr pat => rfl
  | wrhm => rfl
  | back => rfl
  | lk c => exact absurd rfl (h c)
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

end DecPad
end PvsNP
