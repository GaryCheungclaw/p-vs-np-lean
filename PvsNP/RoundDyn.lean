import PvsNP.SetSegTMRun
import PvsNP.ApplyDynTM
import PvsNP.DecodeSymW
import PvsNP.RoundTM2

/-!
# D3 回合机（动态版）：控制态记着被仿真机的 `(q, v)`

`roundTM2` 的五段里，改状态段的目标长度 `q'` 和写符号的目标值 `g'`/方向 `d` 都是
**机器参数**，所以一台机器只处理一轮的一个目标。这里把 `(q, v)`（被仿真机的状态和
当前头格符号）搬进**控制状态** `entry q v`，`δ` 在 `entry` 上现算 `M.δ q v = (q', g', d)`
派发到 `setSegTM`，五段跑完后控制态变成 `entry q' v'`（`v'` 由解码机从带子上读出来）。

## 五段（带子布局与 `roundTM2` 同构）

```
entry q v  --(1 步 stay)-->  sg p (s0 q')   -- setSegTM（写状态段，目标 c = q'）
   --(1 步)--> wR p go      -- walkRTM（右行到分隔墙）
   --(1 步)--> ap p (scanR g)  -- applyDynTM（写符号 + 挪头标，目标 g、方向 d）
   --(1 步)--> wL p go      -- walkLTM（左行回墙）
   --(1 步)--> dc p s0      -- 解码机（读新头格符号 v'）
   ----------> entry q' v'
```

计划 `p = ⟨q', g, d⟩` 跟着状态走（后面几段的交接要它）。

## 解码段的出口

`decSymWTM` 的出口态是 `symsel v`，它在该机器里是**自环**（`δ` 不变），所以不能直接当
「跳出去」的扳机。这里造一台 `decOutTM W`（状态 `StW ⊕ ℕ`）：把 `dwδ` 的结果里凡是
`symsel v` 的都换成 `inr v`，于是整台机器的状态轨迹就是 `trackf` 作用于 `decSymWTM` 的
轨迹（`decOut_run_track`），跑完 `decSymW_run` 的步数后正好落在 `inr v`——不需要
「`symsel` 之前不会提前到达」这类时间敏感的事实。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace RoundDyn

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.Round2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-! ## 1. 计划、状态空间、转移表 -/

/-- 一轮的计划：新状态 `q'`（同时是状态段的目标长度）、要写的新符号 `g`、方向 `d`。 -/
structure Plan (k : ℕ) where
  q' : Fin k
  g : ℕ
  d : Dir
  deriving DecidableEq

/-- 回合机的状态空间：外层控制态 `entry q v`、整机停机 `halt`，五段各带计划 `p`。 -/
inductive StR (k K : ℕ) : Type where
  | entry (q : Fin k) (v : Fin K)
  | halt
  | sg (p : Plan k) (s : PvsNP.SetSeg.StSeg)
  | wR (p : Plan k) (s : PvsNP.Round2.WR)
  | ap (p : Plan k) (s : PvsNP.ApplyDyn.StD)
  | wL (p : Plan k) (s : PvsNP.Round2.WL)
  | dc (p : Plan k) (s : PvsNP.DecodeSymW.StW ⊕ ℕ)
  deriving DecidableEq

/-- 越界的符号值落到的哑元（规格里 `v' < K`，所以永远用不上）。 -/
def finOf {K : ℕ} (dflt : Fin K) (v : ℕ) : Fin K := if h : v < K then ⟨v, h⟩ else dflt

theorem finOf_lt {K : ℕ} (dflt : Fin K) (v : ℕ) (h : v < K) : finOf dflt v = ⟨v, h⟩ := by
  simp [finOf, h]

/-- `applyDynTM` 的入口态：方向选 `scan*`，目标符号是 `g`。 -/
def entryOf {k : ℕ} (p : Plan k) : PvsNP.ApplyDyn.StD :=
  match p.d with
  | Dir.right => PvsNP.ApplyDyn.StD.scanR p.g
  | Dir.stay => PvsNP.ApplyDyn.StD.scanS p.g
  | Dir.left => PvsNP.ApplyDyn.StD.scanL p.g

/-! ## 2. 解码段的出口机 `decOutTM` -/

/-- 状态轨迹的像：`symsel v ↦ inr v`，其余 `↦ inl`。 -/
def trackf : PvsNP.DecodeSymW.StW → PvsNP.DecodeSymW.StW ⊕ ℕ
  | .symsel v => Sum.inr v
  | s => Sum.inl s

theorem trackf_s0 : trackf PvsNP.DecodeSymW.StW.s0 = Sum.inl PvsNP.DecodeSymW.StW.s0 := rfl

theorem trackf_symsel (v : ℕ) : trackf (PvsNP.DecodeSymW.StW.symsel v) = Sum.inr v := rfl

theorem trackf_inl (s : PvsNP.DecodeSymW.StW)
    (h : ∀ v, s ≠ PvsNP.DecodeSymW.StW.symsel v) : trackf s = Sum.inl s := by
  cases s with
  | halt => rfl
  | s0 => rfl
  | go2 => rfl
  | cnt c => rfl
  | back i => rfl
  | goW i => rfl
  | symsel v => exact absurd rfl (h v)
  | fail => rfl

theorem trackf_inl_inj {s t : PvsNP.DecodeSymW.StW} (h : trackf s = Sum.inl t) : s = t := by
  cases s with
  | symsel v => rw [trackf_symsel] at h; exact absurd h (by simp)
  | halt => rw [show trackf PvsNP.DecodeSymW.StW.halt = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)] at h; exact Sum.inl.inj h
  | s0 => rw [show trackf PvsNP.DecodeSymW.StW.s0 = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)] at h; exact Sum.inl.inj h
  | go2 => rw [show trackf PvsNP.DecodeSymW.StW.go2 = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)] at h; exact Sum.inl.inj h
  | cnt c => rw [show trackf (PvsNP.DecodeSymW.StW.cnt c) = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)] at h; exact Sum.inl.inj h
  | back i => rw [show trackf (PvsNP.DecodeSymW.StW.back i) = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)] at h; exact Sum.inl.inj h
  | goW i => rw [show trackf (PvsNP.DecodeSymW.StW.goW i) = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)] at h; exact Sum.inl.inj h
  | fail => rw [show trackf PvsNP.DecodeSymW.StW.fail = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)] at h; exact Sum.inl.inj h

/-- 解码出口机的转移表：`dwδ` 的结果若是 `symsel v` 就换成 `inr v`；`inr v` 是自环。 -/
def doδ (W : ℕ) : (PvsNP.DecodeSymW.StW ⊕ ℕ) → ΓH → (PvsNP.DecodeSymW.StW ⊕ ℕ) × ΓH × Dir
  | Sum.inl s, γ =>
      match PvsNP.DecodeSymW.dwδ s γ with
      | (.symsel v, γ', m) => (Sum.inr v, γ', m)
      | (s', γ', m) => (Sum.inl s', γ', m)
  | Sum.inr v, γ => (Sum.inr v, γ, Dir.stay)

/-- 解码出口机：一台固定机器，跑到 `inr v` 表示「新头格符号是 `v`」。 -/
def decOutTM (W : ℕ) : TM (PvsNP.DecodeSymW.StW ⊕ ℕ) ΓH where
  start := Sum.inl PvsNP.DecodeSymW.StW.s0
  accept := Sum.inl PvsNP.DecodeSymW.StW.halt
  reject := Sum.inl PvsNP.DecodeSymW.StW.halt
  blank := hz
  inp := inpB
  δ := doδ W

theorem decOutTM_blank (W : ℕ) : (decOutTM W).blank = hz := rfl

/-- `doδ` 在 `inl` 上就是 `trackf ∘ dwδ`。 -/
theorem doδ_inl (W : ℕ) (s : PvsNP.DecodeSymW.StW) (γ : ΓH) :
    (decOutTM W).δ (Sum.inl s) γ
      = (trackf (PvsNP.DecodeSymW.dwδ s γ).1, (PvsNP.DecodeSymW.dwδ s γ).2.1,
          (PvsNP.DecodeSymW.dwδ s γ).2.2) := by
  rcases h : PvsNP.DecodeSymW.dwδ s γ with ⟨s', γ', m⟩
  cases s' with
  | symsel v => simp [decOutTM, doδ, trackf, h]
  | halt => simp [decOutTM, doδ, trackf, h]
  | s0 => simp [decOutTM, doδ, trackf, h]
  | go2 => simp [decOutTM, doδ, trackf, h]
  | cnt c => simp [decOutTM, doδ, trackf, h]
  | back i => simp [decOutTM, doδ, trackf, h]
  | goW i => simp [decOutTM, doδ, trackf, h]
  | fail => simp [decOutTM, doδ, trackf, h]

/-- 状态在 `trackf` 下对齐。 -/
theorem doδ_track (W : ℕ) (s : PvsNP.DecodeSymW.StW) (a : ΓH) :
    (decOutTM W).δ (trackf s) a
      = (trackf (PvsNP.DecodeSymW.dwδ s a).1, (PvsNP.DecodeSymW.dwδ s a).2.1,
          (PvsNP.DecodeSymW.dwδ s a).2.2) := by
  cases s with
  | symsel v => simp [decOutTM, doδ, trackf, PvsNP.DecodeSymW.dwδ]
  | halt => simp [decOutTM, doδ, trackf, PvsNP.DecodeSymW.dwδ]
  | s0 => rw [show trackf PvsNP.DecodeSymW.StW.s0 = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)]; exact doδ_inl W _ a
  | go2 => rw [show trackf PvsNP.DecodeSymW.StW.go2 = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)]; exact doδ_inl W _ a
  | cnt c => rw [show trackf (PvsNP.DecodeSymW.StW.cnt c) = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)]; exact doδ_inl W _ a
  | back i => rw [show trackf (PvsNP.DecodeSymW.StW.back i) = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)]; exact doδ_inl W _ a
  | goW i => rw [show trackf (PvsNP.DecodeSymW.StW.goW i) = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)]; exact doδ_inl W _ a
  | fail => rw [show trackf PvsNP.DecodeSymW.StW.fail = Sum.inl _ from trackf_inl _ (by intro v hv; exact PvsNP.DecodeSymW.StW.noConfusion hv)]; exact doδ_inl W _ a

/-- `move` 对齐（两台机器的空白都是 `hz`）。 -/
theorem move_track (W : ℕ) (s : PvsNP.DecodeSymW.StW) (l : List ΓH) (a : ΓH)
    (r : List ΓH) (m : Dir) :
    (decOutTM W).move (trackf s) l a r m
      = ⟨trackf ((PvsNP.DecodeSymW.decSymWTM W).move s l a r m).state,
          ((PvsNP.DecodeSymW.decSymWTM W).move s l a r m).left,
          ((PvsNP.DecodeSymW.decSymWTM W).move s l a r m).head,
          ((PvsNP.DecodeSymW.decSymWTM W).move s l a r m).right⟩ := by
  cases m <;> cases l <;> cases r <;> rfl

/-- **单步对齐**：`decOutTM` 的一步 = `decSymWTM` 的一步经 `trackf` 嵌入。 -/
theorem decOut_step_track (W : ℕ) (c : Cfg PvsNP.DecodeSymW.StW ΓH) :
    (decOutTM W).step ⟨trackf c.state, c.left, c.head, c.right⟩
      = ⟨trackf ((PvsNP.DecodeSymW.decSymWTM W).step c).state,
          ((PvsNP.DecodeSymW.decSymWTM W).step c).left,
          ((PvsNP.DecodeSymW.decSymWTM W).step c).head,
          ((PvsNP.DecodeSymW.decSymWTM W).step c).right⟩ := by
  obtain ⟨s, l, a, r⟩ := c
  by_cases hs : s = PvsNP.DecodeSymW.StW.halt
  · subst hs
    simp [TM.step, TM.halted, decOutTM, PvsNP.DecodeSymW.decSymWTM, trackf]
  · have hnh : ¬ (PvsNP.DecodeSymW.decSymWTM W).halted ⟨s, l, a, r⟩ := by
      unfold TM.halted
      rintro (h | h) <;> exact hs h
    have hbnh : ¬ (decOutTM W).halted ⟨trackf s, l, a, r⟩ := by
      unfold TM.halted
      rintro (h | h)
      · exact hs (trackf_inl_inj h)
      · exact hs (trackf_inl_inj h)
    have hL : (decOutTM W).step ⟨trackf s, l, a, r⟩
        = (decOutTM W).move (trackf (PvsNP.DecodeSymW.dwδ s a).1) l
            (PvsNP.DecodeSymW.dwδ s a).2.1 r (PvsNP.DecodeSymW.dwδ s a).2.2 := by
      unfold TM.step
      rw [if_neg hbnh, doδ_track]
    have hR : (PvsNP.DecodeSymW.decSymWTM W).step ⟨s, l, a, r⟩
        = (PvsNP.DecodeSymW.decSymWTM W).move (PvsNP.DecodeSymW.dwδ s a).1 l
            (PvsNP.DecodeSymW.dwδ s a).2.1 r (PvsNP.DecodeSymW.dwδ s a).2.2 := by
      unfold TM.step
      rw [if_neg hnh]
      rcases hh : PvsNP.DecodeSymW.dwδ s a with ⟨s1, a1, d⟩
      simp only [PvsNP.DecodeSymW.decSymWTM, hh]
    rw [hL, hR]
    exact move_track W (PvsNP.DecodeSymW.dwδ s a).1 l (PvsNP.DecodeSymW.dwδ s a).2.1 r
      (PvsNP.DecodeSymW.dwδ s a).2.2

/-- **运行对齐**：`decOutTM` 的 `n` 步 = `decSymWTM` 的 `n` 步经 `trackf` 嵌入。 -/
theorem decOut_run_track (W : ℕ) (n : ℕ) (c : Cfg PvsNP.DecodeSymW.StW ΓH) :
    (decOutTM W).run n ⟨trackf c.state, c.left, c.head, c.right⟩
      = ⟨trackf ((PvsNP.DecodeSymW.decSymWTM W).run n c).state,
          ((PvsNP.DecodeSymW.decSymWTM W).run n c).left,
          ((PvsNP.DecodeSymW.decSymWTM W).run n c).head,
          ((PvsNP.DecodeSymW.decSymWTM W).run n c).right⟩ := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show (decOutTM W).run n ((decOutTM W).step ⟨trackf c.state, c.left, c.head, c.right⟩)
      = ⟨trackf ((PvsNP.DecodeSymW.decSymWTM W).run n
          ((PvsNP.DecodeSymW.decSymWTM W).step c)).state,
          ((PvsNP.DecodeSymW.decSymWTM W).run n ((PvsNP.DecodeSymW.decSymWTM W).step c)).left,
          ((PvsNP.DecodeSymW.decSymWTM W).run n ((PvsNP.DecodeSymW.decSymWTM W).step c)).head,
          ((PvsNP.DecodeSymW.decSymWTM W).run n ((PvsNP.DecodeSymW.decSymWTM W).step c)).right⟩
    rw [decOut_step_track]
    exact ih ((PvsNP.DecodeSymW.decSymWTM W).step c)

/-! ## 3. 回合机的转移表 -/

/-- 解码段的像（恒等嵌入）：子机状态 `s` 就摆在 `dc p s`。 -/
def φDc {k K : ℕ} (_dflt : Fin K) (p : Plan k) (s : PvsNP.DecodeSymW.StW ⊕ ℕ) : StR k K :=
  .dc p s

/-- 回合机的转移表：`entry` 上现算 `M.δ q v` 派发到 `setSegTM`；段间交接都是 `stay`。 -/
def rdδ {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ) :
    StR k K → ΓH → StR k K × ΓH × Dir
  | .entry q v, γ =>
      let p : Plan k := ⟨(M.δ q v).1, (M.δ q v).2.1.val, (M.δ q v).2.2⟩
      (.sg p (PvsNP.SetSeg.StSeg.s0 p.q'.val), γ, Dir.stay)
  | .halt, γ => (.halt, γ, Dir.stay)
  | .sg p s, γ =>
      if s = PvsNP.SetSeg.StSeg.halt then (.wR p WR.go, γ, Dir.stay)
      else
        let t := PvsNP.SetSeg.setSegTM.δ s γ
        (.sg p t.1, t.2.1, t.2.2)
  | .wR p s, γ =>
      if s = WR.halt then (.ap p (entryOf p), γ, Dir.stay)
      else
        let t := walkRTM.δ s γ
        (.wR p t.1, t.2.1, t.2.2)
  | .ap p s, γ =>
      if s = PvsNP.ApplyDyn.StD.halt then (.wL p WL.go, γ, Dir.stay)
      else
        let t := (PvsNP.ApplyDyn.applyDynTM W).δ s γ
        (.ap p t.1, t.2.1, t.2.2)
  | .wL p s, γ =>
      if s = WL.halt then (.dc p (Sum.inl PvsNP.DecodeSymW.StW.s0), γ, Dir.stay)
      else
        let t := walkLTM.δ s γ
        (.wL p t.1, t.2.1, t.2.2)
  | .dc p s, γ =>
      match s with
      | Sum.inr v => (.entry p.q' (finOf dflt v), γ, Dir.stay)
      | Sum.inl s' =>
          match doδ W (Sum.inl s') γ with
          | (s'', γ', m) => (.dc p s'', γ', m)

/-- **回合机（动态版）**：控制态 `entry q v` 记着被仿真机的状态与当前头格符号。 -/
def roundDynTM {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W _n' : ℕ) :
    TM (StR k K) ΓH where
  start := .halt
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := rdδ M dflt W

theorem roundDynTM_blank {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ) :
    (roundDynTM M dflt W n').blank = hz := rfl

/-! ## 4. 转移表引理 -/

theorem dEntry {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (q : Fin k) (v : Fin K) (γ : ΓH) :
    (roundDynTM M dflt W n').δ (.entry q v) γ
      = (.sg ⟨(M.δ q v).1, (M.δ q v).2.1.val, (M.δ q v).2.2⟩
          (PvsNP.SetSeg.StSeg.s0 (M.δ q v).1.val), γ, Dir.stay) := rfl

theorem dSg {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (p : Plan k) (s : PvsNP.SetSeg.StSeg) (γ : ΓH) (h : s ≠ PvsNP.SetSeg.StSeg.halt) :
    (roundDynTM M dflt W n').δ (.sg p s) γ
      = (.sg p (PvsNP.SetSeg.setSegTM.δ s γ).1,
          (PvsNP.SetSeg.setSegTM.δ s γ).2.1, (PvsNP.SetSeg.setSegTM.δ s γ).2.2) := by
  simp only [roundDynTM, rdδ]
  rw [if_neg h]

theorem dSgHalt {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (p : Plan k) (γ : ΓH) :
    (roundDynTM M dflt W n').δ (.sg p PvsNP.SetSeg.StSeg.halt) γ
      = (.wR p WR.go, γ, Dir.stay) := by
  simp [roundDynTM, rdδ]

theorem dWR {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (p : Plan k) (s : WR) (γ : ΓH) (h : s ≠ WR.halt) :
    (roundDynTM M dflt W n').δ (.wR p s) γ
      = (.wR p (walkRTM.δ s γ).1, (walkRTM.δ s γ).2.1, (walkRTM.δ s γ).2.2) := by
  simp only [roundDynTM, rdδ]
  rw [if_neg h]

theorem dWRHalt {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (p : Plan k) (γ : ΓH) :
    (roundDynTM M dflt W n').δ (.wR p WR.halt) γ = (.ap p (entryOf p), γ, Dir.stay) := by
  simp [roundDynTM, rdδ]

theorem dAp {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (p : Plan k) (s : PvsNP.ApplyDyn.StD) (γ : ΓH) (h : s ≠ PvsNP.ApplyDyn.StD.halt) :
    (roundDynTM M dflt W n').δ (.ap p s) γ
      = (.ap p ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).1,
          ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).2.1,
          ((PvsNP.ApplyDyn.applyDynTM W).δ s γ).2.2) := by
  simp only [roundDynTM, rdδ]
  rw [if_neg h]

theorem dApHalt {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (p : Plan k) (γ : ΓH) :
    (roundDynTM M dflt W n').δ (.ap p PvsNP.ApplyDyn.StD.halt) γ
      = (.wL p WL.go, γ, Dir.stay) := by
  simp [roundDynTM, rdδ]

theorem dWL {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (p : Plan k) (s : WL) (γ : ΓH) (h : s ≠ WL.halt) :
    (roundDynTM M dflt W n').δ (.wL p s) γ
      = (.wL p (walkLTM.δ s γ).1, (walkLTM.δ s γ).2.1, (walkLTM.δ s γ).2.2) := by
  simp only [roundDynTM, rdδ]
  rw [if_neg h]

theorem dWLHalt {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (p : Plan k) (γ : ΓH) :
    (roundDynTM M dflt W n').δ (.wL p WL.halt) γ
      = (.dc p (Sum.inl PvsNP.DecodeSymW.StW.s0), γ, Dir.stay) := by
  simp [roundDynTM, rdδ]

theorem dDcInl {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (p : Plan k) (s : PvsNP.DecodeSymW.StW) (γ : ΓH) :
    (roundDynTM M dflt W n').δ (.dc p (Sum.inl s)) γ
      = (φDc dflt p ((decOutTM W).δ (Sum.inl s) γ).1,
          ((decOutTM W).δ (Sum.inl s) γ).2.1, ((decOutTM W).δ (Sum.inl s) γ).2.2) := rfl

theorem dDcInr {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (p : Plan k) (v : ℕ) (γ : ΓH) :
    (roundDynTM M dflt W n').δ (.dc p (Sum.inr v)) γ
      = (.entry p.q' (finOf dflt v), γ, Dir.stay) := rfl

/-! ## 5. 整机永不停机（安全几乎是白送的） -/

/-- `φDc` 的结果永远不是 `halt`。 -/
theorem φDc_ne_halt {k K : ℕ} (dflt : Fin K) (p : Plan k)
    (s : PvsNP.DecodeSymW.StW ⊕ ℕ) : φDc dflt p s ≠ StR.halt := by
  cases s with
  | inl s => simp [φDc]
  | inr v => simp [φDc]

/-- `halt` 永远不会被 `δ` 产生出来。 -/
theorem rdδ_ne_halt {k K : ℕ} (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (s : StR k K) (h : s ≠ StR.halt) (γ : ΓH) : (rdδ M dflt W s γ).1 ≠ StR.halt := by
  cases s with
  | entry q v => simp [rdδ]
  | halt => exact h
  | sg p s =>
    simp only [rdδ]
    split
    · simp
    · simp
  | wR p s =>
    simp only [rdδ]
    split
    · simp
    · simp
  | ap p s =>
    simp only [rdδ]
    split
    · simp
    · simp
  | wL p s =>
    simp only [rdδ]
    split
    · simp
    · simp
  | dc p s =>
    cases s with
    | inl s' =>
      simp only [rdδ]
      rcases hh : doδ W (Sum.inl s') γ with ⟨s'', γ', m⟩
      cases s'' <;> simp
    | inr v => simp only [rdδ]; simp

/-- `decOut_run_track` 的显式格局版。 -/
theorem decOut_run_track_cfg (W n : ℕ) (s : PvsNP.DecodeSymW.StW) (l : List ΓH)
    (a : ΓH) (r : List ΓH) :
    (decOutTM W).run n ⟨trackf s, l, a, r⟩
      = ⟨trackf ((PvsNP.DecodeSymW.decSymWTM W).run n ⟨s, l, a, r⟩).state,
          ((PvsNP.DecodeSymW.decSymWTM W).run n ⟨s, l, a, r⟩).left,
          ((PvsNP.DecodeSymW.decSymWTM W).run n ⟨s, l, a, r⟩).head,
          ((PvsNP.DecodeSymW.decSymWTM W).run n ⟨s, l, a, r⟩).right⟩ :=
  decOut_run_track W n ⟨s, l, a, r⟩

/-! ## 6. 阶段搬运：子机的一步 = 大机的一步 -/

/-- `move` 对齐：两台机器的空白都是 `hz`，`move` 只换状态。 -/
theorem move_transfer {Q : Type} [DecidableEq Q] {k K : ℕ}
    (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (Ms : TM Q ΓH) (φ : Q → StR k K) (hbl : Ms.blank = hz)
    (s : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) (m : Dir) :
    (roundDynTM M dflt W n').move (φ s) l a r m
      = ⟨φ (Ms.move s l a r m).state, (Ms.move s l a r m).left, (Ms.move s l a r m).head,
          (Ms.move s l a r m).right⟩ := by
  cases m <;> cases l <;> cases r <;>
    simp [TM.move, roundDynTM_blank, hbl]

/-- **单步搬运**：`φ` 把子机状态映到大机状态、`δ` 逐点一致 ⇒ 一步也一致。 -/
theorem step_transfer {Q : Type} [DecidableEq Q] {k K : ℕ}
    (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (Ms : TM Q ΓH) (φ : Q → StR k K) (P : Q → Prop) (hbl : Ms.blank = hz)
    (hne : ∀ s, φ s ≠ StR.halt)
    (hδ : ∀ (s : Q) (γ : ΓH), P s → s ≠ Ms.accept → s ≠ Ms.reject →
        (roundDynTM M dflt W n').δ (φ s) γ = (φ (Ms.δ s γ).1, (Ms.δ s γ).2.1, (Ms.δ s γ).2.2))
    (s : Q) (hP : P s) (hs1 : s ≠ Ms.accept) (hs2 : s ≠ Ms.reject)
    (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (roundDynTM M dflt W n').step ⟨φ s, l, a, r⟩
      = ⟨φ (Ms.step ⟨s, l, a, r⟩).state, (Ms.step ⟨s, l, a, r⟩).left,
          (Ms.step ⟨s, l, a, r⟩).head, (Ms.step ⟨s, l, a, r⟩).right⟩ := by
  have hbnh : ¬ (roundDynTM M dflt W n').halted ⟨φ s, l, a, r⟩ := by
    unfold TM.halted
    rintro (h | h)
    · exact hne s (by rwa [show (roundDynTM M dflt W n').accept = StR.halt from rfl] at h)
    · exact hne s (by rwa [show (roundDynTM M dflt W n').reject = StR.halt from rfl] at h)
  have hnh : ¬ Ms.halted ⟨s, l, a, r⟩ := by
    unfold TM.halted
    rintro (h | h)
    · exact hs1 h
    · exact hs2 h
  have hL : (roundDynTM M dflt W n').step ⟨φ s, l, a, r⟩
      = (roundDynTM M dflt W n').move (φ (Ms.δ s a).1) l (Ms.δ s a).2.1 r (Ms.δ s a).2.2 := by
    unfold TM.step
    rw [if_neg hbnh, hδ s a hP hs1 hs2]
  have hR : Ms.step ⟨s, l, a, r⟩
      = Ms.move (Ms.δ s a).1 l (Ms.δ s a).2.1 r (Ms.δ s a).2.2 := by
    unfold TM.step
    rw [if_neg hnh]
  rw [hL, hR]
  exact move_transfer M dflt W n' Ms φ hbl (Ms.δ s a).1 l (Ms.δ s a).2.1 r (Ms.δ s a).2.2

/-- **运行搬运**：子机跑 `t` 步（期间不进接受/拒绝态）= 大机跑 `t` 步。 -/
theorem transferP {Q : Type} [DecidableEq Q] {k K : ℕ}
    (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (Ms : TM Q ΓH) (φ : Q → StR k K) (P : Q → Prop) (hbl : Ms.blank = hz)
    (hne : ∀ s, φ s ≠ StR.halt)
    (hδ : ∀ (s : Q) (γ : ΓH), P s → s ≠ Ms.accept → s ≠ Ms.reject →
        (roundDynTM M dflt W n').δ (φ s) γ = (φ (Ms.δ s γ).1, (Ms.δ s γ).2.1, (Ms.δ s γ).2.2)) :
    ∀ (t : ℕ) (c : Cfg Q ΓH),
      (∀ i < t, P (Ms.run i c).state ∧ (Ms.run i c).state ≠ Ms.accept
        ∧ (Ms.run i c).state ≠ Ms.reject) →
      (roundDynTM M dflt W n').run t ⟨φ c.state, c.left, c.head, c.right⟩
        = ⟨φ (Ms.run t c).state, (Ms.run t c).left, (Ms.run t c).head, (Ms.run t c).right⟩
  | 0, c, _ => rfl
  | t + 1, c, h => by
    have hprev := transferP M dflt W n' Ms φ P hbl hne hδ t c (fun i hi => h i (by omega))
    have ht := h t (by omega)
    rw [TM.run_succ (M := roundDynTM M dflt W n') t, hprev,
      step_transfer M dflt W n' Ms φ P hbl hne hδ (Ms.run t c).state ht.1 ht.2.1 ht.2.2]
    rw [TM.run_succ Ms t]

/-- 运行搬运（无谓词版）。 -/
theorem transfer {Q : Type} [DecidableEq Q] {k K : ℕ}
    (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W n' : ℕ)
    (Ms : TM Q ΓH) (φ : Q → StR k K) (hbl : Ms.blank = hz)
    (hne : ∀ s, φ s ≠ StR.halt)
    (hδ : ∀ (s : Q) (γ : ΓH), s ≠ Ms.accept → s ≠ Ms.reject →
        (roundDynTM M dflt W n').δ (φ s) γ = (φ (Ms.δ s γ).1, (Ms.δ s γ).2.1, (Ms.δ s γ).2.2)) :
    ∀ (t : ℕ) (c : Cfg Q ΓH),
      (∀ i < t, (Ms.run i c).state ≠ Ms.accept ∧ (Ms.run i c).state ≠ Ms.reject) →
      (roundDynTM M dflt W n').run t ⟨φ c.state, c.left, c.head, c.right⟩
        = ⟨φ (Ms.run t c).state, (Ms.run t c).left, (Ms.run t c).head, (Ms.run t c).right⟩ :=
  fun t c h => transferP M dflt W n' Ms φ (fun _ => True) hbl hne
    (fun s γ _ h1 h2 => hδ s γ h1 h2) t c
    (fun i hi => ⟨trivial, h i hi⟩)

end RoundDyn
end PvsNP

#print axioms PvsNP.RoundDyn.decOut_run_track
#print axioms PvsNP.RoundDyn.rdδ
