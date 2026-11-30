import PvsNP.MulVarHorner
import PvsNP.MulVarRoundHalt

/-!
# L177 · 把 Horner 循环做成「一台机器」：`hornerTM`

L172 的 `iterCfg` 是「每轮两次真 `TM.run` + 一次态归零」的**带子级协议**：`mulRound`
的态类型是 `ℕ ⊕ (SepSt ⊕ ℕ)`，出口态 `Sum.inr (Sum.inr 9)` 回不到入口态 `Sum.inl 0`
（`TM.seq` 的态轨迹不可逆），所以不能直接自我串联。本文件把「阶段」直接编进状态空间，
造一台**单机** `hornerTM b c K`：

```
state := running r inner        (r = 还剩几轮；inner = 乘法相 或 复制相)
inner := (ℕ ⊕ (SepSt ⊕ ℕ)) ⊕ ℕ  (Sum.inl = mulRound 相；Sum.inr = dup 相)
```

`δ` 按相派发：

* 乘法相：`running r (Sum.inl ms)`，若 `ms ≠ mulRound.accept` 则**照搬 `mulRound` 一步**；
  若 `ms = mulRound.accept`（= `Sum.inr (Sum.inr 9)`）则**一步切换**到复制相起点 `running r (Sum.inr 9)`
  （`dup` 的起点是 `9`，`Dir.stay`，不动带子）。
* 复制相：`running r (Sum.inr q)`，若 `q ≠ 0` 则照搬 `dupT` 一步；若 `q = 0`（复制完成）
  则**一步切换**：`r = 1` 时进终态（`running 0 (Sum.inr 0)` = accept），否则 `running (r-1) (Sum.inl (Sum.inl 0))`
  （回到下一轮 `mulRound` 起点）。

于是**每轮** = `mulRoundSteps + 1`（切换）+ `dupTSteps`（复制）+ 1（回下一轮切换），全部是诚实
`TM.step`；`K` 轮就是把这条链走完，末轮 `q = 0` 那一步直接落到 accept。

## 本文件交付（分层）

| 定理 | 内容 |
|---|---|
| `hstep_mul` / `hstep_dup` / `hstep_bridge` / `hstep_reset` | 四类状态的**单步派发**（与子机 `step` 逐字对齐） |
| `mulRound_noHalt` | `mulRound` 在 `mulRoundSteps` 步内**不停机**（`≠ accept` 由它给出） |

判据：零 sorry / 零 admit。
-/

namespace PvsNP
namespace MulVarHornerTM

open PvsNP.HeadTM3
open PvsNP.MulVarRound

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 0. 状态空间：把阶段编进去 -/

/-- `hornerTM` 的状态：`running` 带着「还剩几轮」+「当前相 + 子机内部态」，外加一个 `bad`。 -/
inductive HSt where
  /-- `r` 轮剩余；内层 `(ℕ ⊕ (SepSt ⊕ ℕ)) ⊕ ℕ`：`Sum.inl` = 乘法相（`mulRound` 态），
      `Sum.inr` = 复制相（`dup` 态）。 -/
  | running : ℕ → ((ℕ ⊕ (SepSt ⊕ ℕ)) ⊕ ℕ) → HSt
  | bad : HSt
  deriving DecidableEq

/-- `mulRound` 入口：`Sum.inl 0`（`mulU.start = 0`）。 -/
abbrev mulEntry : (ℕ ⊕ (SepSt ⊕ ℕ)) ⊕ ℕ := Sum.inl (Sum.inl 0)

/-- `mulRound` 出口（accept）：`Sum.inr (Sum.inr 9)`（`addU.accept = 9`）。 -/
abbrev mulAccept : ℕ ⊕ (SepSt ⊕ ℕ) := Sum.inr (Sum.inr 9)

/-! ## 1. 机器 -/

/-- **`hornerTM b c K`**：`b` = 基数（模板宽），`c` = 本轮加数，`K` = 跑几轮。
`start = running K mulEntry`（`K` 轮、乘法相入口），`accept = running 0 (Sum.inr 0)`（复制相终态）。 -/
def hornerTM (b c K : ℕ) : TM HSt ΓH where
  start := HSt.running K mulEntry
  accept := HSt.running 0 (Sum.inr 0)
  reject := HSt.bad
  blank := hz
  inp := fun x => PvsNP.TranscodeU.c2h (some x)
  δ := fun s g =>
    match s with
    | HSt.running r inner =>
        match inner with
        | Sum.inl ms =>
            if ms = (mulRound c).accept then
              (HSt.running r (Sum.inr 9), g, Dir.stay)
            else
              let t := (mulRound c).δ ms g
              (HSt.running r (Sum.inl t.1), t.2.1, t.2.2)
        | Sum.inr q =>
            if q = 0 then
              (if r ≤ 1 then HSt.running 0 (Sum.inr 0)
               else HSt.running (r - 1) mulEntry, g, Dir.stay)
            else
              let t := (PvsNP.MulVarHorner.dupT b).δ q g
              (HSt.running r (Sum.inr t.1), t.2.1, t.2.2)
    | HSt.bad => (HSt.bad, g, Dir.stay)

/-! ## 2. `cfS` 形的单步骨架 -/

/-- `cfS s L (g :: R) = ⟨s, L, g, R⟩`（本地包装）。 -/
theorem step_cfS_H (b c K : ℕ) (s : HSt)
    (hs1 : s ≠ (hornerTM b c K).accept) (hs2 : s ≠ (hornerTM b c K).reject)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerTM b c K).step (cfS s L (g :: R)) =
      (let t := (hornerTM b c K).δ s g;
        (hornerTM b c K).move t.1 L t.2.1 R t.2.2) := by
  have hh : ¬ (hornerTM b c K).halted (cfS s L (g :: R)) := by
    simp only [TM.halted, cfS]
    exact fun h => h.elim hs1 hs2
  rw [TM.step, if_neg hh]
  rfl

/-! ## 3. 乘法相：与 `mulRound.step` 逐字对齐 -/

theorem run_inl_ne_accept (b c K r : ℕ) (ms2 : ℕ ⊕ (SepSt ⊕ ℕ)) :
    HSt.running r (Sum.inl ms2) ≠ (hornerTM b c K).accept := by
  intro h
  simp only [hornerTM] at h
  injection h with _ h2
  exact Sum.inl_ne_inr h2

theorem running_ne_bad (b c K r inner) :
    (HSt.running r inner : HSt) ≠ (hornerTM b c K).reject := by
  intro h; simp only [hornerTM] at h; cases h

/-- `mulRound` 的空白符是 `hz`（`move` 撞边时要用）。 -/
theorem mulRound_blank (c : ℕ) : (mulRound c).blank = hz := rfl

theorem dupT_blank (b : ℕ) : (PvsNP.MulVarHorner.dupT b).blank = hz := rfl

theorem dupT_accept (b : ℕ) : (PvsNP.MulVarHorner.dupT b).accept = 1 := rfl

theorem dupT_reject (b : ℕ) : (PvsNP.MulVarHorner.dupT b).reject = 2 := rfl

/-- `dupT b` 从 `9 ≤ q` 出发，一步后要么落在 `0`（终态），要么仍 `≥ 9`（绝不落进 `1,2`）。
这是「复制相内不会误触停机号」的局部事实。 -/
theorem dup_delta_ge9 (b : ℕ) (q : ℕ) (g : ΓH) (hq : 9 ≤ q) :
    let s := (PvsNP.MulVarHorner.dupT b).δ q g
    s.1 = 0 ∨ 9 ≤ s.1 := by
  simp only [PvsNP.MulVarHorner.dupT, PvsNP.TmplReemit.tmplReemit,
    PvsNP.RoundMove.roundMove, PvsNP.RoundMove.rmδ]
  repeat (first | split | omega)

/-- `mulRound` 起点 `Sum.inl 0` 的相是 `Sum.inl (Sum.inl 0)`：`mulRound` 态 `Sum.inl 0`。 -/
theorem mulRound_start_eq : (mulRound 0).start = (Sum.inl 0 : ℕ ⊕ (SepSt ⊕ ℕ)) := rfl

/-- **乘法相单步**：`ms ≠ mulRound.accept` 时，`hornerTM` 的 `step` 与 `mulRound` 的 `step` 逐字一致
（状态包成 `running r (Sum.inl ·)`，带子完全相同）。 -/
theorem hstep_mul (b c K r : ℕ) (ms : ℕ ⊕ (SepSt ⊕ ℕ))
    (hacc : ms ≠ (mulRound c).accept) (hrej : ms ≠ (mulRound c).reject)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerTM b c K).step (cfS (HSt.running r (Sum.inl ms)) L (g :: R)) =
      ⟨HSt.running r (Sum.inl ((mulRound c).step ⟨ms, L, g, R⟩).state),
        ((mulRound c).step ⟨ms, L, g, R⟩).left,
        ((mulRound c).step ⟨ms, L, g, R⟩).head,
        ((mulRound c).step ⟨ms, L, g, R⟩).right⟩ := by
  -- lhs：走 δ 派发
  have hs1 := run_inl_ne_accept b c K r ms
  have hs2 := running_ne_bad b c K r (Sum.inl ms)
  rw [step_cfS_H b c K _ hs1 hs2]
  -- mulRound.step 也走 δ（ms 未停机）
  have hmr : (mulRound c).step ⟨ms, L, g, R⟩ =
      (let t := (mulRound c).δ ms g; (mulRound c).move t.1 L t.2.1 R t.2.2) := by
    have hnh : ¬ (mulRound c).halted ⟨ms, L, g, R⟩ := by
      simp only [TM.halted]
      exact fun h => h.elim hacc hrej
    rw [TM.step, if_neg hnh]
  rw [hmr]
  -- 现在两边都是 move + 同一 δ
  simp only [hornerTM]
  rw [if_neg (fun hh => hacc hh)]
  -- δ 一致：都是 (mulRound c).δ ms g
  rcases h : (mulRound c).δ ms g with ⟨ms', a', d'⟩
  simp only [h]
  cases d' <;> cases L <;> cases R <;> simp [TM.move, cfS, mulRound_blank]

/-! ## 4. 乘法相出口：一步切到复制相 -/

/-- **`hstep_bridge`**：乘法相在 `mulRound.accept = Sum.inr (Sum.inr 9)` 处，
一步（`Dir.stay`，不动带子）切到复制相起点 `running r (Sum.inr 9)`。 -/
theorem hstep_bridge (b c K r : ℕ) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerTM b c K).step (cfS (HSt.running r (Sum.inl ((mulRound c).accept))) L (g :: R)) =
      cfS (HSt.running r (Sum.inr 9)) L (g :: R) := by
  have hs1 := run_inl_ne_accept b c K r ((mulRound c).accept)
  have hs2 := running_ne_bad b c K r (Sum.inl mulAccept)
  rw [step_cfS_H b c K _ hs1 hs2]
  simp [hornerTM, TM.move, cfS]

/-! ## 5. 复制相：与 `dupT.step` 逐字对齐 -/

theorem run_inr_ne_accept (b c K r q : ℕ) :
    HSt.running r (Sum.inr (q + 1)) ≠ (hornerTM b c K).accept := by
  intro h
  simp only [hornerTM] at h
  injection h with _ h3
  -- h3 : Sum.inr (q+1) = Sum.inr 0  ⇒  q+1 = 0
  injection h3 with h4
  omega

/-- **复制相单步**：`q ≠ 0` 时与 `dupT` 逐字一致。 -/
theorem hstep_dup (b c K r : ℕ) (q : ℕ) (hq : q ≠ 0) (hq9 : 9 ≤ q)
    (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerTM b c K).step (cfS (HSt.running r (Sum.inr q)) L (g :: R)) =
      ⟨HSt.running r (Sum.inr ((PvsNP.MulVarHorner.dupT b).step ⟨q, L, g, R⟩).state),
        ((PvsNP.MulVarHorner.dupT b).step ⟨q, L, g, R⟩).left,
        ((PvsNP.MulVarHorner.dupT b).step ⟨q, L, g, R⟩).head,
        ((PvsNP.MulVarHorner.dupT b).step ⟨q, L, g, R⟩).right⟩ := by
  -- accept 判据：q ≠ 0 时 running r (Sum.inr q) ≠ running 0 (Sum.inr 0)
  have hs1 : HSt.running r (Sum.inr q) ≠ (hornerTM b c K).accept := by
    intro h; simp only [hornerTM] at h; injection h with _ h3
    injection h3 with h4; omega
  have hs2 := running_ne_bad b c K r (Sum.inr q)
  rw [step_cfS_H b c K _ hs1 hs2]
  have hmr : (PvsNP.MulVarHorner.dupT b).step ⟨q, L, g, R⟩ =
      (let t := (PvsNP.MulVarHorner.dupT b).δ q g;
        (PvsNP.MulVarHorner.dupT b).move t.1 L t.2.1 R t.2.2) := by
    have hnh : ¬ (PvsNP.MulVarHorner.dupT b).halted ⟨q, L, g, R⟩ := by
      have he : (PvsNP.MulVarHorner.dupT b) = PvsNP.RoundMove.roundMove b := rfl
      rw [he]; simp only [TM.halted, PvsNP.RoundMove.roundMove]
      rintro (h | h) <;> omega
    rw [TM.step, if_neg hnh]
  rw [hmr]
  simp only [hornerTM]
  rw [if_neg hq]
  rcases h : (PvsNP.MulVarHorner.dupT b).δ q g with ⟨q', a', d'⟩
  simp only [h]
  cases d' <;> cases L <;> cases R <;> simp [TM.move, cfS, dupT_blank]

/-! ## 6. 复制相出口：一步切下一轮（或终态） -/

/-- **`hstep_reset`**：复制相在 `q = 0`（复制完成）处，一步（`Dir.stay`）切到
`r = 1` 则终态 `running 0 (Sum.inr 0)`（= accept），否则 `running (r-1) mulEntry`。 -/
theorem hstep_reset (b c K r : ℕ) (hr : 1 ≤ r) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerTM b c K).step (cfS (HSt.running r (Sum.inr 0)) L (g :: R)) =
      (if r ≤ 1 then cfS (HSt.running 0 (Sum.inr 0)) L (g :: R)
       else cfS (HSt.running (r - 1) mulEntry) L (g :: R)) := by
  have hs2 := running_ne_bad b c K r (Sum.inr 0)
  -- accept 判据：r ≥ 1 时 running r (Sum.inr 0) ≠ running 0 (Sum.inr 0)
  have hs1 : HSt.running r (Sum.inr 0) ≠ (hornerTM b c K).accept := by
    intro h; simp only [hornerTM] at h; injection h with h4 _; omega
  rw [step_cfS_H b c K _ hs1 hs2]
  by_cases h1 : r ≤ 1
  · simp [hornerTM, TM.move, cfS, h1]
  · simp [hornerTM, TM.move, cfS, h1]

/-! ## 7. `mulRound` 在其整段步数内不停机（供乘法相镜像用） -/

/-- **`mulRound_noHalt`**：`mulRound` 从入口跑 `mulRoundSteps` 步，期间**绝不停机**
（于是乘法相里每个中间态都 `≠ accept`，镜像引理可用）。由 `seq_no_halt` +
`mulU_hhalt` + `sepAdd_no_halt_uncond` 得到。 -/
theorem mulRound_noHalt (a b c : ℕ) (L : List ΓH) :
    ∀ i, i < mulRoundSteps a b c →
      ¬ (mulRound c).halted
        ((mulRound c).run i (cfS (Sum.inl 0) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))) := by
  have hbl : PvsNP.MulU.mulU.blank = (sepAdd c).blank := rfl
  have hrun : PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps a b)
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = cfH 9 (List.replicate (a + b + 1) hz ++ L) (List.replicate (a * b) hw ++ [hz]) :=
    PvsNP.MulU.mulU_run a b L
  have hM : ∀ i, i < PvsNP.MulU.mulSteps a b →
      ¬ PvsNP.MulU.mulU.halted (PvsNP.MulU.mulU.run i (cfH 0 L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))) := by
    intro i hi
    exact PvsNP.MulVarHalt.mulU_hhalt a b L i hi
  have hacc : (cfH 9 (List.replicate (a + b + 1) hz ++ L)
      (List.replicate (a * b) hw ++ [hz])).state = PvsNP.MulU.mulU.accept := by
    rw [cfH_mk]; simp [PvsNP.MulU.mulU]
  have hN : ∀ i, i < sepAddSteps c (a * b) →
      ¬ (sepAdd c).halted ((sepAdd c).run i ⟨(sepAdd c).start,
        (cfH 9 (List.replicate (a + b + 1) hz ++ L) (List.replicate (a * b) hw ++ [hz])).left,
        (cfH 9 (List.replicate (a + b + 1) hz ++ L) (List.replicate (a * b) hw ++ [hz])).head,
        (cfH 9 (List.replicate (a + b + 1) hz ++ L) (List.replicate (a * b) hw ++ [hz])).right⟩) := by
    intro i hi
    have h := PvsNP.MulVarRoundHalt.sepAdd_no_halt_uncond c (a * b) (List.replicate (a + b) hz ++ L) i hi
    have hst : (sepAdd c).start = Sum.inl SepSt.scan := rfl
    have hentry : (⟨(sepAdd c).start,
        (cfH 9 (List.replicate (a + b + 1) hz ++ L) (List.replicate (a * b) hw ++ [hz])).left,
        (cfH 9 (List.replicate (a + b + 1) hz ++ L) (List.replicate (a * b) hw ++ [hz])).head,
        (cfH 9 (List.replicate (a + b + 1) hz ++ L) (List.replicate (a * b) hw ++ [hz])).right⟩ : Cfg (SepSt ⊕ ℕ) ΓH)
        = ⟨Sum.inl SepSt.scan, hz :: (List.replicate (a + b) hz ++ L),
            hdOf (List.replicate (a * b) hw ++ [hz]), tlOf (List.replicate (a * b) hw ++ [hz])⟩ := by
      simp [hst, cfH_mk, List.replicate_succ, List.cons_append]
    rw [hentry]; exact h
  have hmain := seq_no_halt (M := PvsNP.MulU.mulU) (N := sepAdd c) hbl
    (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
    (cfH 9 (List.replicate (a + b + 1) hz ++ L) (List.replicate (a * b) hw ++ [hz]))
    (PvsNP.MulU.mulSteps a b) (sepAddSteps c (a * b)) hrun hacc hM hN
  intro i hi
  have hi2 : i < PvsNP.MulU.mulSteps a b + 1 + sepAddSteps c (a * b) := by
    have hmm : mulRoundSteps a b c = PvsNP.MulU.mulSteps a b + 1 + sepAddSteps c (a * b) := rfl
    rw [hmm] at hi; exact hi
  have h := hmain i hi2
  -- 转成 `cfS` 入口
  have hentry : (⟨Sum.inl (cfH 0 L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))).state,
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))).left,
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))).head,
      (cfH 0 L (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))).right⟩ :
        Cfg (ℕ ⊕ (SepSt ⊕ ℕ)) ΓH)
      = cfS (Sum.inl 0) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))) := by
    rw [cfH_mk]; exact (cfS_hdTl (Sum.inl 0) L _).symm
  rw [hentry] at h
  simpa only [mulRound] using h

/-! ## 8. 乘法相：整段跑完 = `mulRound` 的 `run`（状态包成 `running r (Sum.inl ·)`） -/

/-- **`run_mul`**：`hornerTM` 的乘法相从前 `t ≤ mulRoundSteps` 步与 `mulRound` 逐字同步。 -/
theorem run_mul (b c K r a : ℕ) (L : List ΓH) :
    ∀ (t : ℕ), t ≤ mulRoundSteps a b c →
      (hornerTM b c K).run t (cfS (HSt.running r mulEntry) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))) =
        ⟨HSt.running r (Sum.inl ((mulRound c).run t
            (cfS (Sum.inl 0) L
              (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state),
          ((mulRound c).run t (cfS (Sum.inl 0) L
            (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).left,
          ((mulRound c).run t (cfS (Sum.inl 0) L
            (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).head,
          ((mulRound c).run t (cfS (Sum.inl 0) L
            (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).right⟩
  | 0, _ => by
    simp only [TM.run, cfS_state', cfS_left, cfS_head', cfS_right', cfS_hdTl, mulEntry]
  | (t + 1), ht => by
    rw [TM.run_succ (M := hornerTM b c K) t, run_mul b c K r a L t (by omega)]
    -- 当前配置 = ⟨running r (Sum.inl ms_t), l_t, h_t, r_t⟩，转成 cfS 形
    rw [← cfS_cons]
    obtain ⟨hacc, hrej⟩ :=
      not_halted_pair (mulRound c) ((mulRound c).run t (cfS (Sum.inl 0) L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))))
        (mulRound_noHalt a b c L t (by omega))
    rw [hstep_mul b c K r _ hacc hrej]
    rw [← TM.run_succ (M := mulRound c) t]

/-- **`run_dup`**：`hornerTM` 的复制相从前 `t ≤ dupTSteps` 步与 `dupT` 逐字同步
（前提：前 `t` 步 `dupT` 内态均 `≥ 9`，于是绝不误触 `0/1/2`）。 -/
theorem run_dup (b c K r : ℕ) (q0 m₁ : ℕ) (Lo Ro : List ΓH) :
    ∀ (t : ℕ), t ≤ PvsNP.MulVarHorner.dupTSteps m₁ b →
      (∀ i, i < t → 9 ≤ ((PvsNP.MulVarHorner.dupT b).run i
        (cfS q0 Lo Ro)).state) →
      (hornerTM b c K).run t (cfS (HSt.running r (Sum.inr q0)) Lo Ro) =
        ⟨HSt.running r (Sum.inr ((PvsNP.MulVarHorner.dupT b).run t
            (cfS q0 Lo Ro)).state),
          ((PvsNP.MulVarHorner.dupT b).run t (cfS q0 Lo Ro)).left,
          ((PvsNP.MulVarHorner.dupT b).run t (cfS q0 Lo Ro)).head,
          ((PvsNP.MulVarHorner.dupT b).run t (cfS q0 Lo Ro)).right⟩
  | 0, _, _ => by
    simp only [TM.run, cfS_state', cfS_left, cfS_head', cfS_right', cfS_hdTl]
  | (t + 1), ht, hge => by
    rw [TM.run_succ (M := hornerTM b c K) t,
      run_dup b c K r q0 m₁ Lo Ro t (by omega) (fun i hi => hge i (by omega))]
    rw [← cfS_cons]
    have hq9 := hge t (by omega)
    have hq0 : ((PvsNP.MulVarHorner.dupT b).run t (cfS q0 Lo Ro)).state ≠ 0 :=
      fun hc => by rw [hc] at hq9; omega
    rw [hstep_dup b c K r _ hq0 hq9]
    rw [← TM.run_succ (M := PvsNP.MulVarHorner.dupT b) t]

/-- `dupT_spec` 的 `cfS` 形（端点是 `cfS` 而非 `cfH`，便于与 `run_dup` 对接）。 -/
theorem dupT_spec_cfS (m b : ℕ) (P' : List ΓH) :
    (PvsNP.MulVarHorner.dupT b).run (PvsNP.MulVarHorner.dupTSteps m b)
        (cfS 9 (hz :: P') (List.replicate m hw ++ [hz]))
      = cfS 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))) :=
  PvsNP.MulVarHorner.dupT_spec m b P'

/-! ## 9. 全列表形式的切换步（`Dir.stay` ⇒ 不必拆 `head :: tail`） -/

theorem hstep_bridge_list (b c K r : ℕ) (L R : List ΓH) :
    (hornerTM b c K).step (cfS (HSt.running r (Sum.inl (Sum.inr (Sum.inr 9)))) L R) =
      cfS (HSt.running r (Sum.inr 9)) L R := by
  cases R with
  | nil =>
    rw [show cfS (HSt.running r (Sum.inl (Sum.inr (Sum.inr 9)))) L ([] : List ΓH)
        = cfS (HSt.running r (Sum.inl (Sum.inr (Sum.inr 9)))) L [hz] from rfl]
    exact hstep_bridge b c K r L hz []
  | cons g R' => exact hstep_bridge b c K r L g R'

theorem hstep_reset_list (b c K r : ℕ) (hr : 1 ≤ r) (L R : List ΓH) :
    (hornerTM b c K).step (cfS (HSt.running r (Sum.inr 0)) L R) =
      (if r ≤ 1 then cfS (HSt.running 0 (Sum.inr 0)) L R
       else cfS (HSt.running (r - 1) mulEntry) L R) := by
  cases R with
  | nil =>
    rw [show cfS (HSt.running r (Sum.inr 0)) L ([] : List ΓH)
        = cfS (HSt.running r (Sum.inr 0)) L [hz] from rfl]
    rw [hstep_reset b c K r hr]
    rfl
  | cons g R' => exact hstep_reset b c K r hr L g R'

/-! ## 10. 一轮：`mulRound ▸ 切换 ▸ dup ▸ 切换` -/

/-- **`round_run`**：`hornerTM` 跑完一轮（`mulRoundSteps + 1 + dupTSteps + 1` 步）。
前提 `hge`：复制段前 `dupTSteps` 步 `dupT` 内态均 `≥ 9`（真实成立，见 NOTES 缺口）。 -/
theorem round_run (b c K r a : ℕ) (hr : 1 ≤ r) (L : List ΓH)
    (hge : ∀ i, i < PvsNP.MulVarHorner.dupTSteps (a * b + c) b →
      9 ≤ ((PvsNP.MulVarHorner.dupT b).run i
        (cfH 9 (hz :: (List.replicate (a + b + 1) hz ++ L))
          (List.replicate (a * b + c) hw ++ [hz]))).state) :
    (hornerTM b c K).run
        (mulRoundSteps a b c + 1 + PvsNP.MulVarHorner.dupTSteps (a * b + c) b + 1)
        (cfS (HSt.running r mulEntry) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = (if r ≤ 1 then
          cfS (HSt.running 0 (Sum.inr 0))
            (hz :: (List.replicate (a + b + 1) hz ++ L))
            (List.replicate (a * b + c) hw ++ (hx :: (List.replicate b hw ++ [hz])))
         else
          cfS (HSt.running (r - 1) mulEntry)
            (hz :: (List.replicate (a + b + 1) hz ++ L))
            (List.replicate (a * b + c) hw ++ (hx :: (List.replicate b hw ++ [hz])))) := by
  have hsplit : mulRoundSteps a b c + 1 + PvsNP.MulVarHorner.dupTSteps (a * b + c) b + 1
      = mulRoundSteps a b c + (1 + (PvsNP.MulVarHorner.dupTSteps (a * b + c) b + 1)) := by omega
  rw [hsplit, TM.run_add (m := mulRoundSteps a b c),
    run_mul b c K r a L (mulRoundSteps a b c) le_rfl,
    PvsNP.MulVarRoundHalt.mulRound_run_uncond]
  rw [cfS_state', cfS_left, cfS_head', cfS_right', ← cfS_hdTl]
  rw [TM.run_add (m := 1), run_one', hstep_bridge_list]
  rw [TM.run_add (m := PvsNP.MulVarHorner.dupTSteps (a * b + c) b),
    run_dup b c K r 9 (a * b + c)
      (hz :: (List.replicate (a + b + 1) hz ++ L))
      (List.replicate (a * b + c) hw ++ [hz])
      (PvsNP.MulVarHorner.dupTSteps (a * b + c) b) le_rfl hge,
    dupT_spec_cfS (a * b + c) b (List.replicate (a + b + 1) hz ++ L)]
  rw [cfS_state', cfS_left, cfS_head', cfS_right', ← cfS_hdTl]
  rw [run_one', hstep_reset_list b c K r hr]

/-- `hornerTM b c K` 与 `K` 无关地共用同一 `δ/accept/reject/blank`（只有 `start` 不同），
所以 `step` 逐字相同。 -/
theorem hornerTM_step_K (b c K₁ K₂ : ℕ) (cfg : Cfg HSt ΓH) :
    (hornerTM b c K₁).step cfg = (hornerTM b c K₂).step cfg := rfl

/-- 同上，对任意步数 `run` 也逐字相同（`start` 从不被 `run` 用到）。 -/
theorem hornerTM_run_K_eq (b c K₁ K₂ : ℕ) :
    ∀ (t : ℕ) (cfg : Cfg HSt ΓH),
      (hornerTM b c K₁).run t cfg = (hornerTM b c K₂).run t cfg
  | 0, _ => rfl
  | (t + 1), cfg => by
    rw [TM.run_succ, TM.run_succ, hornerTM_run_K_eq b c K₁ K₂ t,
      hornerTM_step_K b c K₁ K₂]

/-! ## 11. `K` 轮：反复跑 `n ↦ n*b + c`（本机 `c` 固定，逐轮 `round_run` 串起） -/

/-- 累加器：`a ↦ a*b + c` 迭代 `K` 次。 -/
def accC (b c : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | (K + 1), a => accC b c K (a * b + c)

/-- 左带空白前缀累计宽度（每轮加 `a_k + b + 2`）。 -/
def blankC (b c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | (K + 1), a => (a + b + 2) + blankC b c K (a * b + c)

/-- 总步数（每轮 `mulRoundSteps + 1 + dupTSteps + 1`）。 -/
def runLenC (b c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | (K + 1), a =>
      (mulRoundSteps a b c + 1 + PvsNP.MulVarHorner.dupTSteps (a * b + c) b + 1)
        + runLenC b c K (a * b + c)

/-- 逐轮前提：每轮复制段内态均 `≥ 9`（真实成立；见 NOTES）。 -/
def COk (b c : ℕ) : ℕ → ℕ → List ΓH → Prop
  | 0, _, _ => True
  | (K + 1), a, L =>
      (∀ i, i < PvsNP.MulVarHorner.dupTSteps (a * b + c) b →
        9 ≤ ((PvsNP.MulVarHorner.dupT b).run i
          (cfH 9 (hz :: (List.replicate (a + b + 1) hz ++ L))
            (List.replicate (a * b + c) hw ++ [hz]))).state)
      ∧ COk b c K (a * b + c) (hz :: (List.replicate (a + b + 1) hz ++ L))

/-- 左带空白前缀补齐：`hz :: hz^{a+b+1} ++ L = hz^{a+b+2} ++ L`。 -/
theorem left_shift (a b : ℕ) (L : List ΓH) :
    hz :: (List.replicate (a + b + 1) hz ++ L) = List.replicate (a + b + 2) hz ++ L := by
  rw [show a + b + 2 = (a + b + 1) + 1 from by omega]
  nth_rewrite 2 [List.replicate_succ]
  rw [List.cons_append]

/-- **`hornerTM_runK`**：`hornerTM b c (K+1)` 跑 `K+1` 轮 `n ↦ n*b+c`，`runLenC` 步后
落到接受态 `running 0 (Sum.inr 0)`，累加器 `accC b c (K+1) a`、空白前缀 `blankC b c (K+1) a`。
前提 `hok : COk`（真实成立；见 NOTES）。 -/
theorem hornerTM_runK (b c : ℕ) (K : ℕ) :
    ∀ (a : ℕ) (L : List ΓH), COk b c (K + 1) a L →
      (hornerTM b c (K + 1)).run (runLenC b c (K + 1) a)
          (cfS (HSt.running (K + 1) mulEntry) L
            (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
        = cfS (HSt.running 0 (Sum.inr 0))
            (List.replicate (blankC b c (K + 1) a) hz ++ L)
            (List.replicate (accC b c (K + 1) a) hw
              ++ (hx :: (List.replicate b hw ++ [hz]))) := by
  induction K with
  | zero =>
    intro a L hok
    obtain ⟨h1, _⟩ := hok
    rw [show runLenC b c 1 a
        = (mulRoundSteps a b c + 1 + PvsNP.MulVarHorner.dupTSteps (a * b + c) b + 1) from rfl,
      round_run b c 1 1 a (le_refl 1) L h1, if_pos (le_refl 1)]
    rw [left_shift a b L]
    rw [show blankC b c 1 a = a + b + 2 from rfl,
      show accC b c 1 a = a * b + c from rfl]
  | succ K ih =>
    intro a L hok
    obtain ⟨h1, h2⟩ := hok
    rw [show runLenC b c (K + 2) a
        = (mulRoundSteps a b c + 1 + PvsNP.MulVarHorner.dupTSteps (a * b + c) b + 1)
          + runLenC b c (K + 1) (a * b + c) from rfl,
      TM.run_add (m := mulRoundSteps a b c + 1
        + PvsNP.MulVarHorner.dupTSteps (a * b + c) b + 1)]
    rw [round_run b c (K + 2) (K + 2) a (by omega) L h1, if_neg (by omega)]
    rw [show K + 2 - 1 = K + 1 from by omega, left_shift a b L]
    rw [show blankC b c (K + 2) a = (a + b + 2) + blankC b c (K + 1) (a * b + c) from rfl,
      show accC b c (K + 2) a = accC b c (K + 1) (a * b + c) from rfl]
    rw [hornerTM_run_K_eq b c (K + 2) (K + 1)]
    rw [ih (a * b + c) (List.replicate (a + b + 2) hz ++ L) h2]
    rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]

end MulVarHornerTM
end PvsNP
