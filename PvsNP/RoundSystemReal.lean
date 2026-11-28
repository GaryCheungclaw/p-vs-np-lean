import PvsNP.RoundMachine
import PvsNP.RearmLoopFull
import PvsNP.MarkPreH

/-!
# P30 第十四棒 B：真回合 × `RoundSystem`（`RoundSystemReal`）

起点 `c884280`。本文件只**新增**，不动任何已绿件。

## 本轮做了什么（②出口边 + ③区域复原，机器级）

* `Q := RQ ⊕ (CS ⊕ RS)`，`RQ = (PS ⊕ SSt) ⊕ RSt` 是 `roundFull3TM` 的状态空间；
  `qLift := Sum.inr` 把 `cntRearmTM` 的格局抬进「交接半边」。
* **`realT`**：δ 与 `cntRearmTM hz` **逐字相同**，只多一格——`Sum.inr RS.halt ↦ Sum.inl R.start`
  （原地、零移动）。停机态放在 `Sum.inl` 半边（正常带上永不进入）⇒ `realT` 在交接半边
  **永不停机**，`clock_mid` / `hand_noHalt` 靠 `Sum` 标签**结构性**成立（`realT_not_halted_inr`）。
* `realT_step` / `realT_run_eq`：把 `cntRearmTM hz` 的 `run` 抬成 `realT` 的 `run`（逐步 δ 同步）。
* `exitHand_run`：`RearmLoopFull.rearmLoop_exit` 那趟 + **那一格出口边**，一条 `run` 落点
  `⟨Sum.inl R.start, stateIn (n+q-q'') q' q'', hs, …⟩` = `RoundSystem.entry (k+1)` 要的格子。
* `exitHand_run_pRegion`：③ 的机器级版本——出口带的 `pRegionC W g' 0 q'' d` 经
  `cntLoop_region_restored` **就是** `pRegion W g' q'' d`（下一圈入口的形状），首尾逐字。
* `realR` + `realR_run_lift`：回合机抬进 `inl`（接受态正好是 `roundFull3_run` 的出口
  `Sum.inr RSt.done`，所以 `halted` 与 `roundFull3TM` 逐字一致），`N` 步 `run` 抬一层的通用引理。

## 如实报告：三条缺口逐条对账

1. **①（`h1nh` / `h2nh`）没补上**。这两条要 `patchSymFrom` / `setStateFrom` 的**逐相位不停机**，
   仓库里没有这两台机的任何 `NoHaltG` / 分段 `noHalt`（`bwWalk`、`convRun`、`tail_run`、
   `walkHit` 等只有 `run`，没有「第 i 步停在哪个相位」的版本）。这不是接线，是给两台机各补
   一套相位账：`setStateFrom` 侧较近（八相位只差 `cv→fin→done` 三处），`patchSymFrom` 侧多一个
   真坑——`home` 读到 `hs` 就落 `halt`，所以「除 `halt` 外全体」这个好集**对 δ 不封闭**，
   得单独证「`home` 相位的读头在收尾前不在 `hs` 上」（要 `hs ∉ cells` 那条走位引理）。
   ⇒ **差一整台机的相位账，不是一格 δ。** `realR_round` 如实把这两条原样收成前提。
2. **② 的「`q''` 圈那半」单台机做不到**。`RearmLoopFull` 的圈里写 `hw`（推计数）、收尾那程写
   `hz`（`stateIn` 的形状要求），两台机**只差 δ 里写的那个符号**，控制状态序列完全一样
   （都是 `RS.arm` 起、`walkH/walkO/back` 走），所以没有一台固定 δ 的 TM 能同时干这两件事。
   带上唯一能分的信号是「块里还有没有 `hj`」，而 `RearmH.rδ` **不读 `hj`**。
   ⇒ **差的正是那一格 δ：`rδ` 在 `hj` 上的分支**（读到 `hj` ⇒ 写 `hw` 那条支；读到全 `hw` ⇒
   写 `hz` 那条支）。本文件交付**收尾那半**（`hz` 机 + 出口边），圈里那半仍按
   `RearmLoopFull` 的两台机串（`rearmLoop_run` + `rearmLoop_exit`）。
3. **`realT_run_eq` 的前提**「`cntRearmTM hz` 那趟沿途不停机、也不踩 `RS.halt`」没有现成的整体
   引理：`RearmLoopFull` 里分段都在（`cntTrip_empty_nh`、`rearmTM_nh`），但**整趟的合取**是
   `rearmLoop_exit` 证明里的局部 `nhE/nhZ`，没导出。⇒ 差「把已证分段拼成整趟」的一步，不是新数学。

零 sorry、零 admit。
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace PvsNP
namespace RoundSystemReal

open PvsNP.HeadTM3
open PvsNP.UniformStep (PS patchSymFrom pRegion)
open PvsNP.ApplyTM (cellsOf headcell cell)
open PvsNP.UniformState.SetStateFrom (SSt setStateFrom)
open PvsNP.RoundDrv (RSt stateIn stateOut)
open PvsNP.RoundMachine (roundFull3TM roundFull3_run)
open PvsNP.RearmCount (rearmTape)
open PvsNP.RearmH (RS)
open PvsNP.RearmCountLoop (CS cntRearmTM pRegionC cntLoop_region_restored)
open PvsNP.RearmLoopFull (cLift rLift rearmLoop_exit)

/-! ## 0. 状态空间与抬层 -/

/-- 回合机的状态空间（`roundFull3TM` 的）。 -/
abbrev RQ := Sum (Sum PS SSt) RSt

/-- 交接机的状态空间（`cntRearmTM` 的）。 -/
abbrev SQ := Sum CS RS

/-- 闭环机的状态空间：`inl` = 回合那半边，`inr` = 交接那半边。 -/
abbrev Q := Sum RQ SQ

/-- 交接侧格局抬进 `Q`（只换外层标签，带子/读头逐字）。 -/
def qLift (c : Cfg SQ ΓH) : Cfg Q ΓH := ⟨Sum.inr c.state, c.left, c.head, c.right⟩

theorem qLift_state (c : Cfg SQ ΓH) : (qLift c).state = Sum.inr c.state := rfl

/-! ## 1. `realT`：`cntRearmTM hz` + 一格出口边（`RS.halt ↦ R.start`） -/

/-- 交接机的转移表：与 `cntRearmTM hz` 逐字相同，只有一格不同——
`Sum.inr RS.halt ↦ Sum.inl R.start`（原地、零移动）。 -/
def realTδ : Q → ΓH → Q × ΓH × Dir
  | Sum.inl x, g => (Sum.inl x, g, Dir.stay)
  | Sum.inr y, g =>
    if y = (Sum.inr RS.halt : SQ) then
      (Sum.inl (RoundMachine.roundFull3TM.start), g, Dir.stay)
    else
      let t := (cntRearmTM hz).δ y g
      (Sum.inr t.1, t.2.1, t.2.2)

/-- **交接机（带出口边）**：δ = `realTδ`；停机态放在 `Sum.inl` 半边
（正常带上永不进入），所以在交接半边**永不停机**。 -/
def realT : TM Q ΓH where
  start := Sum.inr (Sum.inl CS.arm)
  accept := Sum.inl (Sum.inl (Sum.inl PS.halt))
  reject := Sum.inl (Sum.inl (Sum.inl PS.halt))
  blank := hz
  inp := inpB
  δ := realTδ

theorem realT_start : realT.start = (Sum.inr (Sum.inl CS.arm) : Q) := rfl
theorem realT_blank : realT.blank = hz := rfl

/-- 交接半边（`y ≠ Sum.inr RS.halt`）的 δ：就是 `cntRearmTM hz` 的 δ 抬一层。 -/
theorem realT_δ_inr (y : SQ) (g : ΓH) (hy : y ≠ (Sum.inr RS.halt : SQ)) :
    realT.δ (Sum.inr y) g
      = (Sum.inr ((cntRearmTM hz).δ y g).1, ((cntRearmTM hz).δ y g).2.1,
          ((cntRearmTM hz).δ y g).2.2) := by
  show realTδ (Sum.inr y) g = _
  simp only [realTδ, if_neg hy]

/-- 出口边那一格：`RS.halt` 一步走到 `R.start`（原地）。 -/
theorem realT_δ_exit (g : ΓH) :
    realT.δ (Sum.inr (Sum.inr RS.halt)) g
      = ((Sum.inl (RoundMachine.roundFull3TM.start) : Q), g, Dir.stay) := by
  show realTδ (Sum.inr (Sum.inr RS.halt)) g = _
  simp [realTδ]

/-- `realT` 在交接半边永不停机（停机态在 `inl` 半边）。 -/
theorem realT_not_halted_inr (c : Cfg SQ ΓH) : ¬ realT.halted (qLift c) := by
  obtain ⟨s, l, g, r⟩ := c
  rintro (h | h)
  · exact Sum.inr_ne_inl h
  · exact Sum.inr_ne_inl h

/-- **单步同步**：`cntRearmTM hz` 在该格不停机、且状态不是 `RS.halt` 时，
`realT` 的一步就是 `cntRearmTM hz` 的一步抬一层。 -/
theorem realT_step (c : Cfg SQ ΓH) (hst : c.state ≠ (Sum.inr RS.halt : SQ))
    (hnh : ¬ (cntRearmTM hz).halted c) :
    realT.step (qLift c) = qLift ((cntRearmTM hz).step c) := by
  obtain ⟨s, l, g, r⟩ := c
  have hnhT : ¬ realT.halted (qLift ⟨s, l, g, r⟩) := realT_not_halted_inr _
  have hδ := realT_δ_inr s g hst
  unfold TM.step
  rw [if_neg hnhT, if_neg hnh]
  rcases hd : (cntRearmTM hz).δ s g with ⟨s', a', d'⟩
  simp only [qLift, hδ, hd]
  cases d' <;> cases l <;> cases r <;> rfl

/-- **整趟同步**：`N` 步内 `cntRearmTM hz` 既不踩 `RS.halt`、也不停机 ⇒ 两台机轨迹相同。 -/
theorem realT_run_eq (c : Cfg SQ ΓH) :
    ∀ N, (∀ i < N, ((cntRearmTM hz).run i c).state ≠ (Sum.inr RS.halt : SQ))
      → (∀ i < N, ¬ (cntRearmTM hz).halted ((cntRearmTM hz).run i c))
      → realT.run N (qLift c) = qLift ((cntRearmTM hz).run N c) := by
  intro N
  induction N generalizing c with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro hst hnh
    have hst' : ∀ i < n, ((cntRearmTM hz).run i ((cntRearmTM hz).step c)).state
        ≠ (Sum.inr RS.halt : SQ) := by
      intro i hi
      exact hst (i + 1) (by omega)
    have hnh' : ∀ i < n, ¬ (cntRearmTM hz).halted
        ((cntRearmTM hz).run i ((cntRearmTM hz).step c)) := by
      intro i hi
      exact hnh (i + 1) (by omega)
    have hstep := realT_step c (hst 0 (by omega)) (hnh 0 (by omega))
    show realT.run n (realT.step (qLift c))
      = qLift ((cntRearmTM hz).run n ((cntRearmTM hz).step c))
    rw [hstep, ih ((cntRearmTM hz).step c) hst' hnh']

/-! ## 2. 出口那一步：`RS.halt` 落到 `R.start` -/

/-- 出口边一步（带形）：状态换成 `R.start`，带子/读头逐字不动。 -/
theorem realT_step_exit (L : List ΓH) (g : ΓH) (Rt : List ΓH) :
    realT.step ⟨Sum.inr (Sum.inr RS.halt), L, g, Rt⟩
      = ⟨Sum.inl (RoundMachine.roundFull3TM.start), L, g, Rt⟩ := by
  have hnh : ¬ realT.halted ⟨Sum.inr (Sum.inr RS.halt), L, g, Rt⟩ :=
    realT_not_halted_inr ⟨Sum.inr RS.halt, L, g, Rt⟩
  unfold TM.step
  rw [if_neg hnh, realT_δ_exit]
  rfl

/-! ## 3. 交接整趟（机器级）：收尾那趟 + 出口边 ⇒ 下一圈入口 -/

/-- **交接整趟**（`N₂ + 1` 步，机器级、一条 `run`）：

```
qLift ⟨inl CS.arm, rearmTape q'' q' (n+q-q''), hs, cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩
  --rearmLoop_exit 那趟（N₂ 步）-->  ⟨inr (inr RS.halt), stateIn (n+q-q'') q' q'', …⟩
  --出口边一格-->                 ⟨inl R.start,        stateIn (n+q-q'') q' q'', …⟩
```

落点状态 `Sum.inl roundFull3TM.start` **就是** `R.start`，正是 `RoundSystem.entry (k+1)`
要求的那一格。两条 `hst`/`hnh` 是文件头第 3 条那个整趟 `noHalt`（分段已在
`RearmLoopFull`，合取没导出）。 -/
theorem exitHand_run (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1q : 1 ≤ q'') (hc : q'' ≤ n + q)
    (hst : ∀ i < (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9)),
      ((cntRearmTM hz).run i (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
          cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)).state
        ≠ (Sum.inr RS.halt : SQ))
    (hnh : ∀ i < (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9)),
      ¬ (cntRearmTM hz).halted ((cntRearmTM hz).run i (cLift
          ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
            cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩))) :
    realT.run (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9) + 1)
      (qLift (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩))
    = ⟨Sum.inl (RoundMachine.roundFull3TM.start), stateIn (n + q - q'') q' q'', hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ := by
  have hex := rearmLoop_exit n q q' W g' q'' d cells rest hmc hsc h1q hc
  have hlift := realT_run_eq (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
      cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)
    (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9)) hst hnh
  rw [hex] at hlift
  rw [show 2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9) + 1
      = (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9)) + 1 from rfl,
    TM.run_add (m := 2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9)) (n := 1),
    hlift]
  show realT.run 1 (qLift (rLift ⟨RS.halt, stateIn (n + q - q'') q' q'', hs,
      cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩))
    = ⟨Sum.inl (RoundMachine.roundFull3TM.start), stateIn (n + q - q'') q' q'', hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩
  exact realT_step_exit _ _ _

/-! ## 4. ③ 参数区首尾逐字（机器级出口带 = 下一圈入口带） -/

/-- **出口带的区域就是 `pRegion`**：`pRegionC W g' 0 q'' d = pRegion W g' q'' d`。 -/
theorem exit_tape_pRegion (W g' q'' : ℕ) (d : Dir) :
    pRegionC W g' 0 q'' d = PvsNP.UniformStep.pRegion W g' q'' d :=
  cntLoop_region_restored W g' q'' d

/-- **交接整趟的「下一圈入口带」版**：出口带子写成 `pRegion`（下一圈入口的形状），
区域与回合入口**逐字相同**——③ 的机器级兑现。 -/
theorem exitHand_run_pRegion (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1q : 1 ≤ q'') (hc : q'' ≤ n + q)
    (hst : ∀ i < (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9)),
      ((cntRearmTM hz).run i (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
          cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩)).state
        ≠ (Sum.inr RS.halt : SQ))
    (hnh : ∀ i < (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9)),
      ¬ (cntRearmTM hz).halted ((cntRearmTM hz).run i (cLift
          ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
            cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩))) :
    realT.run (2*(cells.length + W + g') + 9 + 1 + (2*q'' + 2*q' + 9) + 1)
      (qLift (cLift ⟨CS.arm, rearmTape q'' q' (n + q - q''), hs,
        cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩))
    = ⟨Sum.inl (RoundMachine.roundFull3TM.start), stateIn (n + q - q'') q' q'', hs,
        cells ++ hm :: (PvsNP.UniformStep.pRegion W g' q'' d ++ hz :: rest)⟩ := by
  rw [exitHand_run n q q' W g' q'' d cells rest hmc hsc h1q hc hst hnh, exit_tape_pRegion]

/-! ## 5. 回合那半边：`realR`（`roundFull3TM` 抬进 `inl`，接受态 = 出口） -/

/-- **回合机**：`roundFull3TM` 抬进 `inl`；接受态设成它的出口 `Sum.inr RSt.done`
（RoundSystem 的 round_accept 字段要的就是这一格；它**正好**是 `roundFull3TM.accept`，
所以 `halted` 与 `roundFull3TM` 逐字一致）。`inr` 半边 δ 原地。 -/
def realR : TM Q ΓH where
  start := Sum.inl RoundMachine.roundFull3TM.start
  accept := Sum.inl (Sum.inr RSt.done)
  reject := Sum.inl (Sum.inr RSt.done)
  blank := hz
  inp := inpB
  δ := fun s g =>
    match s with
    | Sum.inl x =>
      let t := RoundMachine.roundFull3TM.δ x g
      (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr y => (Sum.inr y, g, Dir.stay)

theorem realR_start : realR.start = Sum.inl RoundMachine.roundFull3TM.start := rfl
theorem realR_blank : realR.blank = hz := rfl
theorem realR_accept : realR.accept = Sum.inl (Sum.inr RSt.done) := rfl

/-- 回合侧格局抬进 `Q`（只换外层标签）。 -/
def rCfg (c : Cfg RQ ΓH) : Cfg Q ΓH := ⟨Sum.inl c.state, c.left, c.head, c.right⟩

/-- `roundFull3TM` 的接受态就是 `Sum.inr RSt.done`（`seq` 的接受态取后段）。 -/
theorem roundFull3TM_accept : RoundMachine.roundFull3TM.accept = (Sum.inr RSt.done : RQ) := rfl

theorem realR_acc : realR.accept = Sum.inl RoundMachine.roundFull3TM.accept := rfl
theorem realR_rej : realR.reject = Sum.inl RoundMachine.roundFull3TM.reject := rfl

/-- `realR` 在回合半边的停机 ⟺ `roundFull3TM` 停机。 -/
theorem realR_halted_iff (x : RQ) (l : List ΓH) (g : ΓH) (r : List ΓH) :
    realR.halted ⟨Sum.inl x, l, g, r⟩ ↔ RoundMachine.roundFull3TM.halted ⟨x, l, g, r⟩ := by
  unfold TM.halted
  rw [realR_acc, realR_rej]
  constructor
  · rintro (h | h) <;> [left; right] <;> exact Sum.inl.inj h
  · rintro (h | h) <;> [left; right] <;> exact congrArg Sum.inl h

/-- 回合侧的走位抬一层：`realR.move` 与 `roundFull3TM.move` 逐字（空白都是 `hz`）。 -/
theorem realR_move_lift (s : RQ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ∀ d, realR.move (Sum.inl s) l a r d = rCfg (RoundMachine.roundFull3TM.move s l a r d)
  | Dir.stay => rfl
  | Dir.left => by cases l <;> rfl
  | Dir.right => by cases r <;> rfl

/-- 回合侧单步同步（`roundFull3TM` 在该格不停机）。 -/
theorem realR_step (x : RQ) (l : List ΓH) (g : ΓH) (r : List ΓH)
    (hnh : ¬ RoundMachine.roundFull3TM.halted ⟨x, l, g, r⟩) :
    realR.step ⟨Sum.inl x, l, g, r⟩ = rCfg (RoundMachine.roundFull3TM.step ⟨x, l, g, r⟩) := by
  have hnhR : ¬ realR.halted ⟨Sum.inl x, l, g, r⟩ :=
    fun h => hnh ((realR_halted_iff x l g r).1 h)
  have hδ : realR.δ (Sum.inl x) g
      = (Sum.inl (RoundMachine.roundFull3TM.δ x g).1,
          (RoundMachine.roundFull3TM.δ x g).2.1,
          (RoundMachine.roundFull3TM.δ x g).2.2) := rfl
  unfold TM.step
  rw [if_neg hnhR, if_neg hnh, hδ]
  rcases hd : RoundMachine.roundFull3TM.δ x g with ⟨x', a', d'⟩
  simp only [hd]
  exact realR_move_lift x' l a' r d'

/-- **回合 `N` 步抬一层**（通用引理）：`roundFull3TM` 前 `N` 步不停机 ⇒ `realR` 的 `N` 步
就是它的 `N` 步，带子逐字。 -/
theorem realR_run_lift (N : ℕ) (c : Cfg RQ ΓH)
    (hnh : ∀ i < N, ¬ RoundMachine.roundFull3TM.halted (RoundMachine.roundFull3TM.run i c)) :
    realR.run N (rCfg c) = rCfg (RoundMachine.roundFull3TM.run N c) := by
  induction N generalizing c with
  | zero => rfl
  | succ n ih =>
    have hstep : realR.step (rCfg c) = rCfg (RoundMachine.roundFull3TM.step c) :=
      realR_step c.state c.left c.head c.right (hnh 0 (by omega))
    have hnh' : ∀ i < n, ¬ RoundMachine.roundFull3TM.halted
        (RoundMachine.roundFull3TM.run i (RoundMachine.roundFull3TM.step c)) := by
      intro i hi
      exact hnh (i + 1) (by omega)
    show realR.run n (realR.step (rCfg c))
      = rCfg (RoundMachine.roundFull3TM.run n (RoundMachine.roundFull3TM.step c))
    rw [hstep, ih _ hnh']

/-- **回合整趟（`roundFull3_run` 的逐字版）**：入口 `realR.start`、`t3` 步、
出口 **`realR.accept`**（带子 = `roundFull3_run` 的出口）。两条 `noHalt` 原样收成前提
（①未证的内容）。 -/
theorem realR_round (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (n : ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q')
    (hn : 1 ≤ n) (hc : q' ≤ n + q)
    (h1nh : ∀ i < (2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10),
        (patchSymFrom.run i
          ⟨PS.pre, stateIn n q q', hs,
            cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).state ≠ PS.halt)
    (h2nh : ∀ i < (2*q' + 2*q + 12),
        (setStateFrom.run i
          ⟨SSt.s0, stateIn n q q', hs,
            cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).state ≠ SSt.done) :
    realR.run ((2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
          + 1 + (2*q' + 2*q + 12) + 1 + 1)
      ⟨realR.start, stateIn n q q', hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
    = ⟨realR.accept, stateOut n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩ := by
  have h3 := (roundFull3_run W g' q q' v u vsL vsR n rest hW hWg hv hg1 hq1 hn hc h1nh h2nh)
  have hnh : ∀ i < ((2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
          + 1 + (2*q' + 2*q + 12) + 1 + 1),
      ¬ RoundMachine.roundFull3TM.halted
        (RoundMachine.roundFull3TM.run i
          ⟨RoundMachine.roundFull3TM.start, stateIn n q q', hs,
            cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩) := by
    intro i hi
    exact h3.2 i hi
  have hmain : realR.run ((2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
          + 1 + (2*q' + 2*q + 12) + 1 + 1)
      (rCfg ⟨RoundMachine.roundFull3TM.start, stateIn n q q', hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩)
      = rCfg ⟨Sum.inr RSt.done, stateOut n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩ := by
    rw [realR_run_lift _ _ hnh]
    exact congrArg rCfg h3.1
  have hgoal : realR.run ((2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
          + 1 + (2*q' + 2*q + 12) + 1 + 1)
      ⟨realR.start, stateIn n q q', hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = rCfg ⟨Sum.inr RSt.done, stateOut n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩ := by
    rw [show realR.start = (Sum.inl RoundMachine.roundFull3TM.start : Q) from rfl]
    exact hmain
  rw [show realR.accept = (Sum.inl (Sum.inr RSt.done) : Q) from rfl]
  exact hgoal

/-! ## 6. 审计 -/

#print axioms PvsNP.RoundSystemReal.realT_step
#print axioms PvsNP.RoundSystemReal.realT_run_eq
#print axioms PvsNP.RoundSystemReal.realT_step_exit
#print axioms PvsNP.RoundSystemReal.exitHand_run
#print axioms PvsNP.RoundSystemReal.exitHand_run_pRegion
#print axioms PvsNP.RoundSystemReal.realR_step
#print axioms PvsNP.RoundSystemReal.realR_run_lift
#print axioms PvsNP.RoundSystemReal.realR_round

end RoundSystemReal
end PvsNP
