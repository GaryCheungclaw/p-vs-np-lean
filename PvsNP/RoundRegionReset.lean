import PvsNP.RoundLoopFull

/-!
# P33 A4 —— `RoundRegionReset`：区域复位机 `rstTM`（一回合出口区 → 下一圈入口区）

## 缺口（`NOTES_P31_ROUNDITERATE.md` 末尾 A3 节的**唯一**剩余缺口）

搬标记回合 `RoundLoopFull.loopRound_swap` 把模拟区

```
cell W a ++ headcell W b      ↦      headcell W a ++ cell W b
```

（标记 `hhd` 从第一块搬到第二块）。下一圈的入口又要求 `cell _ ++ headcell _`，
所以「k 圈真正连跑」还缺一台**把区域复位**的机器：

```
headcell W a ++ cell W b      ↦      cell W a ++ headcell W b
```

即把标记从第二块搬回第一块（与 `mswapTM` 反向）。本文件把它造成一台真机器。

## 为什么反向比正向难（一句硬话）

`mswapTM` 可以「打标记 → 右扫找 `hhd` → 抹掉 → 左扫找 `hhd`」：正向的**目标位**
（第二块块首）本来就是 `hhd`，天然可寻。反向不行：目标位（第二块块首）**现在是 `hz`**，
和第一块块体尾部的 `hz` 填充**同符号**，按符号扫根本分不开。

出路是把格体的**规范形**当路标：`cbody W v = ho^(v+1) ++ hz^(W-v-2)`，于是

```
块首 hhd │ ho^(a+1) │ hz^(W-a-2) │ hz(第二块块首) │ ho^(b+1) │ ...
                                   ↑ hz 串在这里接上 `ho`
```

即：**跨过 `ho` 串、再跨过 `hz` 串，撞到的第一个 `ho` 就是第二块块体的首格**，
它左边一格正是第二块块首。全程只认「`ho` / `hz` 串」，`W`/`a`/`b` 一个都不进状态。

## 机器（9 态，一个 `δ`）

```
scan: 右行撞 hhd → h1        （从墙走到第一块块首）
h1  : ho → 右；hz → h2 右    （跨第一块块体的 ho 串）
h2  : hz → 右；ho → h3 左    （跨 hz 串，撞第二块块体的首个 ho，退一格）
h3  : hz → 写 hhd、原地 → h4 （第二块块首打标记）
h4  : hhd → 左 → h5          （离开新标记）
h5  : ho/hz → 左；hhd → 写 hz、原地 → bk（跨第一块块体，撞旧标记，抹掉）
bk  : 左行撞 hs → fin        （回墙）
```

出口：头回墙 `hs`、左带逐字不变（`L`）、模拟区 `headcell a ++ cell b ↦ cell a ++ headcell b`。
**空间中性**（一个字不多不少），步数闭式 `2·nL + 2W + 8`（`rstSteps`）。

## 交付（零 sorry、零 admit）

| 内容 | 定理 |
|---|---|
| 机器 + δ 查表 + 单步形态 | `rstTM`、`rstδ_*`、`step_S`/`step_R`/`step_L` |
| 走段工具（`ho` 串 / `hz` 串 / 混合左扫 / 回墙） | `rst_h1_ho`、`rst_h2_hz`、`rst_h5_left`、`rst_bk_left` |
| ① 主定理（墙上 → 墙上，逐字） | `reset_run`、`reset_out_shape`、`reset_noWrite` |
| ② 全程不停机 | `rst_noHalt` |
| ③ 空间界 | `reset_space` |
| ④ `decide` 小实例（`W = 2`） | `reset_demo`、`reset_demo_raw` |
| ⑤ `TM.seq` 直连（`swapRigTM ▸ rstTM`） | `seqTripTM`、`seqTripSteps`、`seqTrip_run` |
| ⑥ 单台接缝机（两处接缝改活边，可自己连跑） | `l2δ`、`loop2TM`、`trip2Steps`、`l2_*_step`、`l2_seam_*`、`l2_transport_*`、`trip2_run` |
| ⑦ `k` 圈族（右带逐圈给 `reg : ℕ → List ΓH`） | `loopK_family_run`、`loopK_trip2_run`、`loopK_trip2_family` |
| ⑧ 自带副本（本 checkout 的 `RoundLoopFull.olean` 旧） | `seq_noHalt_gen`、`msRet_nh`、`swapRig_nh` |

步数账：复位机 `rstSteps W nL = 2·nL + (2·W + 8)`；一圈（回合 + 复位 + 两处接缝）
`trip2Steps W nL = rigSteps W nL + 1 + rstSteps W nL + 1 = 4·nL + 6·W + 19`
（`rigSteps = 2·nL + 4W + 9`，`rstSteps = 2·nL + 2W + 8`）。
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

namespace PvsNP
namespace RoundRegionReset

open PvsNP.HeadTM3
open PvsNP.ApplyTM (hhd cell headcell cbody cellsOf)

/-! ## 0. 符号区分 -/

theorem rs_hhd_ne_hz : hhd ≠ hz := PvsNP.MarkerSwapH.hhd_ne_hz
theorem rs_hhd_ne_ho : hhd ≠ ho := PvsNP.MarkerSwapH.hhd_ne_ho
theorem rs_hhd_ne_hs : hhd ≠ hs := PvsNP.MarkerSwapH.hhd_ne_hs
theorem rs_hs_ne_hhd : hs ≠ hhd := rs_hhd_ne_hs.symm
theorem rs_ho_ne_hhd : ho ≠ hhd := rs_hhd_ne_ho.symm
theorem rs_hz_ne_hhd : hz ≠ hhd := rs_hhd_ne_hz.symm

/-! ## 1. 机器 -/

/-- 复位机状态：`scan` 找第一块块首；`h1`–`h5` 搬标记；`bk` 回墙；`fin` accept；`bad` reject。 -/
inductive RS : Type
  | scan | h1 | h2 | h3 | h4 | h5 | bk | fin | bad
  deriving DecidableEq, Repr

open RS

/-- 转移。 -/
def rstδ (s : RS) (g : ΓH) : RS × ΓH × Dir :=
  match s with
  | RS.scan => if g = hhd then (RS.h1, g, Dir.right) else (RS.scan, g, Dir.right)
  | RS.h1 => if g = ho then (RS.h1, ho, Dir.right)
             else if g = hz then (RS.h2, hz, Dir.stay) else (RS.bad, g, Dir.stay)
  | RS.h2 => if g = hz then (RS.h2, hz, Dir.right)
             else if g = ho then (RS.h3, ho, Dir.left) else (RS.bad, g, Dir.stay)
  | RS.h3 => if g = hz then (RS.h4, hhd, Dir.stay) else (RS.bad, g, Dir.stay)
  | RS.h4 => if g = hhd then (RS.h5, hhd, Dir.left) else (RS.bad, g, Dir.stay)
  | RS.h5 => if g = ho then (RS.h5, ho, Dir.left)
             else if g = hz then (RS.h5, hz, Dir.left)
             else if g = hhd then (RS.bk, hz, Dir.stay) else (RS.bad, g, Dir.stay)
  | RS.bk => if g = hs then (RS.fin, hs, Dir.stay) else (RS.bk, g, Dir.left)
  | RS.fin => (RS.fin, g, Dir.stay)
  | RS.bad => (RS.bad, g, Dir.stay)

/-- 区域复位机。`W`、`a`、`b`、`nL` 都不进状态。 -/
def rstTM : TM RS ΓH where
  start := RS.scan
  accept := RS.fin
  reject := RS.bad
  blank := hz
  inp := inpB
  δ := rstδ

/-- 步数闭式：`2·nL + 2W + 7`（`nL = |cellsOf W vsL|`）。 -/
def rstSteps (W nL : ℕ) : ℕ := 2 * nL + 2 * W + 8

theorem rst_blank : rstTM.blank = hz := rfl

theorem rst_not_halted (s : RS) (h0 : s ≠ RS.fin) (h4 : s ≠ RS.bad) (L : List ΓH) (a : ΓH)
    (R : List ΓH) : ¬ rstTM.halted (⟨s, L, a, R⟩ : Cfg RS ΓH) := by
  simp [TM.halted, rstTM, h0, h4]

/-! ## 2. 转移查表 -/

theorem rstδ_scan_hhd : rstδ RS.scan hhd = (RS.h1, hhd, Dir.right) := by decide
theorem rstδ_scan_other (g : ΓH) (h : g ≠ hhd) :
    rstδ RS.scan g = (RS.scan, g, Dir.right) := by simp [rstδ, h]

theorem rstδ_h1_ho : rstδ RS.h1 ho = (RS.h1, ho, Dir.right) := by decide
theorem rstδ_h1_hz : rstδ RS.h1 hz = (RS.h2, hz, Dir.stay) := by decide

theorem rstδ_h2_hz : rstδ RS.h2 hz = (RS.h2, hz, Dir.right) := by decide
theorem rstδ_h2_ho : rstδ RS.h2 ho = (RS.h3, ho, Dir.left) := by decide

theorem rstδ_h3_hz : rstδ RS.h3 hz = (RS.h4, hhd, Dir.stay) := by decide
theorem rstδ_h4_hhd : rstδ RS.h4 hhd = (RS.h5, hhd, Dir.left) := by decide
theorem rstδ_h5_ho : rstδ RS.h5 ho = (RS.h5, ho, Dir.left) := by decide
theorem rstδ_h5_hz : rstδ RS.h5 hz = (RS.h5, hz, Dir.left) := by decide
theorem rstδ_h5_hhd : rstδ RS.h5 hhd = (RS.bk, hz, Dir.stay) := by decide
theorem rstδ_bk_hs : rstδ RS.bk hs = (RS.fin, hs, Dir.stay) := by decide
theorem rstδ_bk_other (g : ΓH) (h : g ≠ hs) : rstδ RS.bk g = (RS.bk, g, Dir.left) := by
  simp [rstδ, h]

/-! ## 3. 单步形态（照 `MarkerSwapH` 的骨架） -/

theorem step_go (q q' : RS) (h0 : q ≠ RS.fin) (h4 : q ≠ RS.bad) (x x' : ΓH) (d : Dir)
    (L R : List ΓH) (hδ : rstδ q x = (q', x', d)) :
    rstTM.step (⟨q, L, x, R⟩ : Cfg RS ΓH) = TM.move (M := rstTM) q' L x' R d := by
  have h : ¬ rstTM.halted (⟨q, L, x, R⟩ : Cfg RS ΓH) := rst_not_halted q h0 h4 L x R
  unfold TM.step
  rw [if_neg h]
  show (let t := rstTM.δ q x; TM.move (M := rstTM) t.1 L t.2.1 R t.2.2)
      = TM.move (M := rstTM) q' L x' R d
  rw [show rstTM.δ q x = (q', x', d) from hδ]

theorem step_S (q q' : RS) (h0 : q ≠ RS.fin) (h4 : q ≠ RS.bad) (x x' : ΓH)
    (L R : List ΓH) (hδ : rstδ q x = (q', x', Dir.stay)) :
    rstTM.step (⟨q, L, x, R⟩ : Cfg RS ΓH) = ⟨q', L, x', R⟩ := by
  rw [step_go q q' h0 h4 x x' Dir.stay L R hδ]; rfl

theorem step_R (q q' : RS) (h0 : q ≠ RS.fin) (h4 : q ≠ RS.bad) (x x' : ΓH)
    (L : List ΓH) (a : ΓH) (R' : List ΓH) (hδ : rstδ q x = (q', x', Dir.right)) :
    rstTM.step (⟨q, L, x, a :: R'⟩ : Cfg RS ΓH) = ⟨q', x' :: L, a, R'⟩ := by
  rw [step_go q q' h0 h4 x x' Dir.right L (a :: R') hδ]
  simp [TM.move]

theorem step_L (q q' : RS) (h0 : q ≠ RS.fin) (h4 : q ≠ RS.bad) (x x' : ΓH)
    (a : ΓH) (L : List ΓH) (R : List ΓH) (hδ : rstδ q x = (q', x', Dir.left)) :
    rstTM.step (⟨q, a :: L, x, R⟩ : Cfg RS ΓH) = ⟨q', L, a, x' :: R⟩ := by
  rw [step_go q q' h0 h4 x x' Dir.left (a :: L) R hδ]
  simp [TM.move]

theorem rst_run_one (c : Cfg RS ΓH) : rstTM.run 1 c = rstTM.step c := rfl

/-! ## 4. 走段工具 -/

/-- **右扫 `ho` 串**（状态 `h1`）：头压 `ho`，右方 `Z` 全 `ho`，再往前 `x`。
`|Z| + 1` 步后头压 `x`（状态不变、符号一个不改）。 -/
theorem rst_h1_ho (Z : List ΓH) (hZ : ∀ z ∈ Z, z = ho) (L : List ΓH) (x : ΓH)
    (post : List ΓH) :
    rstTM.run (Z.length + 1) (⟨RS.h1, L, ho, Z ++ x :: post⟩ : Cfg RS ΓH)
      = ⟨RS.h1, (ho :: Z).reverse ++ L, x, post⟩ := by
  induction Z generalizing L with
  | nil =>
    have hstep : rstTM.step (⟨RS.h1, L, ho, x :: post⟩ : Cfg RS ΓH)
        = ⟨RS.h1, ho :: L, x, post⟩ :=
      step_R RS.h1 RS.h1 (by decide) (by decide) ho ho L x post rstδ_h1_ho
    show rstTM.run 1 (⟨RS.h1, L, ho, x :: post⟩ : Cfg RS ΓH) = _
    rw [rst_run_one, hstep]; simp
  | cons z Z' ih =>
    have hz_mem : z = ho := hZ z (by simp)
    have hZ' : ∀ y ∈ Z', y = ho := fun y hy => hZ y (by simp [hy])
    subst hz_mem
    have hstep : rstTM.step (⟨RS.h1, L, ho, ho :: (Z' ++ x :: post)⟩ : Cfg RS ΓH)
        = ⟨RS.h1, ho :: L, ho, Z' ++ x :: post⟩ :=
      step_R RS.h1 RS.h1 (by decide) (by decide) ho ho L ho (Z' ++ x :: post) rstδ_h1_ho
    rw [show (ho :: Z').length + 1 = 1 + (Z'.length + 1) from by
      rw [List.length_cons]; omega]
    rw [TM.run_add, rst_run_one, List.cons_append, hstep]
    rw [ih hZ' (ho :: L)]
    simp [List.reverse_cons, List.append_assoc]

/-- **右扫 `hz` 串**（状态 `h2`）：同 `rst_h1_ho`，符号换 `hz`。 -/
theorem rst_h2_hz (Z : List ΓH) (hZ : ∀ z ∈ Z, z = hz) (L : List ΓH) (x : ΓH)
    (post : List ΓH) :
    rstTM.run (Z.length + 1) (⟨RS.h2, L, hz, Z ++ x :: post⟩ : Cfg RS ΓH)
      = ⟨RS.h2, (hz :: Z).reverse ++ L, x, post⟩ := by
  induction Z generalizing L with
  | nil =>
    have hstep : rstTM.step (⟨RS.h2, L, hz, x :: post⟩ : Cfg RS ΓH)
        = ⟨RS.h2, hz :: L, x, post⟩ :=
      step_R RS.h2 RS.h2 (by decide) (by decide) hz hz L x post rstδ_h2_hz
    show rstTM.run 1 (⟨RS.h2, L, hz, x :: post⟩ : Cfg RS ΓH) = _
    rw [rst_run_one, hstep]; simp
  | cons z Z' ih =>
    have hz_mem : z = hz := hZ z (by simp)
    have hZ' : ∀ y ∈ Z', y = hz := fun y hy => hZ y (by simp [hy])
    subst hz_mem
    have hstep : rstTM.step (⟨RS.h2, L, hz, hz :: (Z' ++ x :: post)⟩ : Cfg RS ΓH)
        = ⟨RS.h2, hz :: L, hz, Z' ++ x :: post⟩ :=
      step_R RS.h2 RS.h2 (by decide) (by decide) hz hz L hz (Z' ++ x :: post) rstδ_h2_hz
    rw [show (hz :: Z').length + 1 = 1 + (Z'.length + 1) from by
      rw [List.length_cons]; omega]
    rw [TM.run_add, rst_run_one, List.cons_append, hstep]
    rw [ih hZ' (hz :: L)]
    simp [List.reverse_cons, List.append_assoc]

/-- **左扫混合块体**（状态 `h5`）：头压 `s0`（`ho`/`hz`），左带 `V ++ x :: L`（`V` 全 `ho`/`hz`）。
`|V| + 1` 步后头压 `x`、左带回到 `L`、右带攒成 `V.reverse ++ (s0 :: R)`（符号一个不改）。 -/
theorem rst_h5_left (V : List ΓH) (hV : ∀ z ∈ V, z = ho ∨ z = hz)
    (s0 : ΓH) (hs0 : s0 = ho ∨ s0 = hz) (x : ΓH) (L R : List ΓH) :
    rstTM.run (V.length + 1) (⟨RS.h5, V ++ (x :: L), s0, R⟩ : Cfg RS ΓH)
      = ⟨RS.h5, L, x, V.reverse ++ (s0 :: R)⟩ := by
  induction V generalizing s0 R with
  | nil =>
    have hstep : rstTM.step (⟨RS.h5, x :: L, s0, R⟩ : Cfg RS ΓH) = ⟨RS.h5, L, x, s0 :: R⟩ := by
      rcases hs0 with h | h
      · subst h; exact step_L RS.h5 RS.h5 (by decide) (by decide) ho ho x L R rstδ_h5_ho
      · subst h; exact step_L RS.h5 RS.h5 (by decide) (by decide) hz hz x L R rstδ_h5_hz
    show rstTM.run 1 (⟨RS.h5, x :: L, s0, R⟩ : Cfg RS ΓH) = _
    rw [rst_run_one, hstep]; simp
  | cons z V' ih =>
    have hz_mem : z = ho ∨ z = hz := hV z (by simp)
    have hV' : ∀ y ∈ V', y = ho ∨ y = hz := fun y hy => hV y (by simp [hy])
    have hstep : rstTM.step (⟨RS.h5, z :: (V' ++ (x :: L)), s0, R⟩ : Cfg RS ΓH)
        = ⟨RS.h5, V' ++ (x :: L), z, s0 :: R⟩ := by
      rcases hs0 with h | h
      · subst h; exact step_L RS.h5 RS.h5 (by decide) (by decide) ho ho z (V' ++ (x :: L)) R rstδ_h5_ho
      · subst h; exact step_L RS.h5 RS.h5 (by decide) (by decide) hz hz z (V' ++ (x :: L)) R rstδ_h5_hz
    rw [show (z :: V').length + 1 = 1 + (V'.length + 1) from by
      rw [List.length_cons]; omega]
    rw [TM.run_add, rst_run_one, List.cons_append, hstep]
    rw [ih hV' z hz_mem (s0 :: R)]
    simp [List.reverse_cons, List.append_assoc]

/-- **左行回墙**（状态 `bk`）：左带 `A ++ hs :: L`（`hs ∉ A`），`|A| + 2` 步后头压 `hs`
、左带回到 `L`、右带 `A.reverse ++ a0 :: t`（一字不改；注意左带是倒存的，攒回右带是 `A.reverse`）。 -/
theorem rst_bk_left (A : List ΓH) (hA : hs ∉ A) (a0 : ΓH) (ha0 : a0 ≠ hs)
    (L t : List ΓH) :
    rstTM.run (A.length + 2) (⟨RS.bk, A ++ hs :: L, a0, t⟩ : Cfg RS ΓH)
      = ⟨RS.fin, L, hs, A.reverse ++ a0 :: t⟩ := by
  induction A generalizing a0 t with
  | nil =>
    have hstep : rstTM.step (⟨RS.bk, hs :: L, a0, t⟩ : Cfg RS ΓH) = ⟨RS.bk, L, hs, a0 :: t⟩ :=
      step_L RS.bk RS.bk (by decide) (by decide) a0 a0 hs L t (rstδ_bk_other a0 ha0)
    have hstep2 : rstTM.step (⟨RS.bk, L, hs, a0 :: t⟩ : Cfg RS ΓH) = ⟨RS.fin, L, hs, a0 :: t⟩ :=
      step_S RS.bk RS.fin (by decide) (by decide) hs hs L (a0 :: t) rstδ_bk_hs
    show rstTM.run (1 + 1) (⟨RS.bk, hs :: L, a0, t⟩ : Cfg RS ΓH) = _
    rw [TM.run_add]
    simp only [rst_run_one]
    rw [hstep, hstep2]
    simp  | cons b A' ih =>
    have hb : b ≠ hs := fun h => hA (by simp [h])
    have hA' : hs ∉ A' := fun h => hA (by simp [h])
    have hstep : rstTM.step (⟨RS.bk, b :: (A' ++ hs :: L), a0, t⟩ : Cfg RS ΓH)
        = ⟨RS.bk, A' ++ hs :: L, b, a0 :: t⟩ :=
      step_L RS.bk RS.bk (by decide) (by decide) a0 a0 b (A' ++ hs :: L) t
        (rstδ_bk_other a0 ha0)
    rw [show (b :: A').length + 2 = 1 + (A'.length + 2) from by
      rw [List.length_cons]; omega]
    rw [TM.run_add, rst_run_one, List.cons_append, hstep]
    rw [ih hA' b hb (a0 :: t)]
    simp [List.reverse_cons, List.append_assoc]

/-! ## 5. `hz` 串相位与「抹旧标记 + 回墙」相位 -/

/-- **`hz` 串相位**（状态 `h2`）：头压 `hz`，右方 `G` 全 `hz`、再往前是 `ho`。
`|G| + 2` 步后头压**段尾那个 `hz`**（即第二块块首的位置）、左带回到 `L`、
右带只留 `ho :: post`（沿途 `hz` 一字不改）。 -/
theorem rst_h2_phase (G : List ΓH) (hG : ∀ z ∈ G, z = hz) (L post : List ΓH) :
    rstTM.run (G.length + 2) (⟨RS.h2, L, hz, G ++ ho :: post⟩ : Cfg RS ΓH)
      = ⟨RS.h3, G.reverse ++ L, hz, ho :: post⟩ := by
  induction G generalizing L with
  | nil =>
    have h1 : rstTM.step (⟨RS.h2, L, hz, ho :: post⟩ : Cfg RS ΓH)
        = ⟨RS.h2, hz :: L, ho, post⟩ :=
      step_R RS.h2 RS.h2 (by decide) (by decide) hz hz L ho post rstδ_h2_hz
    have h2 : rstTM.step (⟨RS.h2, hz :: L, ho, post⟩ : Cfg RS ΓH)
        = ⟨RS.h3, L, hz, ho :: post⟩ :=
      step_L RS.h2 RS.h3 (by decide) (by decide) ho ho hz L post rstδ_h2_ho
    show rstTM.run (0 + 2) (⟨RS.h2, L, hz, ho :: post⟩ : Cfg RS ΓH) = _
    rw [show (0 : ℕ) + 2 = 1 + 1 from rfl, TM.run_add]
    simp only [rst_run_one]
    rw [h1, h2]
    simp
  | cons z G' ih =>
    have hz_mem : z = hz := hG z (by simp)
    have hG' : ∀ y ∈ G', y = hz := fun y hy => hG y (by simp [hy])
    subst hz_mem
    have h1 : rstTM.step (⟨RS.h2, L, hz, hz :: (G' ++ ho :: post)⟩ : Cfg RS ΓH)
        = ⟨RS.h2, hz :: L, hz, G' ++ ho :: post⟩ :=
      step_R RS.h2 RS.h2 (by decide) (by decide) hz hz L hz (G' ++ ho :: post) rstδ_h2_hz
    rw [show (hz :: G').length + 2 = 1 + (G'.length + 2) from by
      rw [List.length_cons]; omega]
    rw [TM.run_add, rst_run_one, List.cons_append, h1, ih hG' (hz :: L)]
    simp [List.reverse_cons, List.append_assoc]

/-- **「抹旧标记 + 回墙」相位**（状态 `h4`）：头压新标记 `hhd`（第二块块首），
左带 `V ++ hhd :: L`（`V` 全 `ho`/`hz`，即第一块块体的倒序）。先向左踏进块体，
再左扫路过 `V`，撞旧标记 `hhd`（第一块块首）即写 `hz`、转回墙态 `bk`。
`|V| + 2` 步。 -/
theorem rst_h4_h5 (V : List ΓH) (hV : ∀ z ∈ V, z = ho ∨ z = hz)
    (L R : List ΓH) :
    rstTM.run (V.length + 2) (⟨RS.h4, V ++ (hhd :: L), hhd, R⟩ : Cfg RS ΓH)
      = ⟨RS.bk, L, hz, V.reverse ++ hhd :: R⟩ := by
  cases V with
  | nil =>
    have h1 : rstTM.step (⟨RS.h4, hhd :: L, hhd, R⟩ : Cfg RS ΓH)
        = ⟨RS.h5, L, hhd, hhd :: R⟩ :=
      step_L RS.h4 RS.h5 (by decide) (by decide) hhd hhd hhd L R rstδ_h4_hhd
    have h2 : rstTM.step (⟨RS.h5, L, hhd, hhd :: R⟩ : Cfg RS ΓH)
        = ⟨RS.bk, L, hz, hhd :: R⟩ :=
      step_S RS.h5 RS.bk (by decide) (by decide) hhd hz L (hhd :: R) rstδ_h5_hhd
    show rstTM.run (0 + 2) (⟨RS.h4, hhd :: L, hhd, R⟩ : Cfg RS ΓH) = _
    rw [show (0 : ℕ) + 2 = 1 + 1 from rfl, TM.run_add]
    simp only [rst_run_one]
    rw [h1, h2]
    simp
  | cons v0 V' =>
    have hv0 : v0 = ho ∨ v0 = hz := hV v0 (by simp)
    have hV' : ∀ z ∈ V', z = ho ∨ z = hz := fun z hz => hV z (by simp [hz])
    have h1 : rstTM.step (⟨RS.h4, v0 :: (V' ++ (hhd :: L)), hhd, R⟩ : Cfg RS ΓH)
        = ⟨RS.h5, V' ++ (hhd :: L), v0, hhd :: R⟩ :=
      step_L RS.h4 RS.h5 (by decide) (by decide) hhd hhd v0 (V' ++ (hhd :: L)) R rstδ_h4_hhd
    have h2 : rstTM.run (V'.length + 1)
        (⟨RS.h5, V' ++ (hhd :: L), v0, hhd :: R⟩ : Cfg RS ΓH)
        = ⟨RS.h5, L, hhd, V'.reverse ++ (v0 :: hhd :: R)⟩ :=
      rst_h5_left V' hV' v0 hv0 hhd L (hhd :: R)
    have h3 : rstTM.step (⟨RS.h5, L, hhd, V'.reverse ++ (v0 :: hhd :: R)⟩ : Cfg RS ΓH)
        = ⟨RS.bk, L, hz, (v0 :: V').reverse ++ hhd :: R⟩ := by
      rw [show (v0 :: V').reverse ++ hhd :: R = V'.reverse ++ (v0 :: hhd :: R) from by
        simp [List.reverse_cons, List.append_assoc]]
      exact step_S RS.h5 RS.bk (by decide) (by decide) hhd hz L _ rstδ_h5_hhd
    rw [show (v0 :: V').length + 2 = 1 + ((V'.length + 1) + 1) from by
      rw [List.length_cons]; omega]
    rw [TM.run_add, rst_run_one, List.cons_append, h1, TM.run_add, h2, rst_run_one, h3]

/-! ## 6. 主定理：区域复位 -/

/-- **分块：跑到「刚抹完旧标记」（状态 `bk`，还没回墙）**。 -/
theorem reset_run_to_bk (A : List ΓH) (hA : hhd ∉ A) (hAhs : hs ∉ A)
    (B : List ΓH) (hB : ∀ z ∈ B, z = ho)
    (F1 : List ΓH) (hF1 : ∀ z ∈ F1, z = hz)
    (C : List ΓH) (L : List ΓH) :
    rstTM.run (A.length + 2 * B.length + 2 * F1.length + 10)
      ⟨RS.scan, L, hs, A ++ hhd :: (ho :: (B ++ (hz :: (F1 ++ (ho :: C)))))⟩
    = ⟨RS.bk, A.reverse ++ hs :: L, hz,
        (F1.reverse ++ (ho :: B).reverse).reverse ++ hhd :: (ho :: C)⟩ := by
  -- ① 从墙走到第一块块首
  have h1 : rstTM.run (A.length + 2)
      ⟨RS.scan, L, hs, A ++ hhd :: (ho :: (B ++ (hz :: (F1 ++ (ho :: C)))))⟩
      = ⟨RS.h1, hhd :: (A.reverse ++ hs :: L), ho, B ++ (hz :: (F1 ++ (ho :: C)))⟩ := by
    have h := PvsNP.ApplyTM.walkHit rstTM hhd RS.scan RS.h1 hhd Dir.right
      (by decide) (by decide)
      (fun g hg => rstδ_scan_other g hg) rstδ_scan_hhd
      A hA hs (by decide) L (ho :: (B ++ (hz :: (F1 ++ (ho :: C)))))
    simpa [TM.move] using h
  -- ② `ho` 串相位
  have h2 : rstTM.run (B.length + 1)
      ⟨RS.h1, hhd :: (A.reverse ++ hs :: L), ho, B ++ (hz :: (F1 ++ (ho :: C)))⟩
      = ⟨RS.h1, (ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L)), hz,
          F1 ++ (ho :: C)⟩ :=
    rst_h1_ho B hB (hhd :: (A.reverse ++ hs :: L)) hz (F1 ++ (ho :: C))
  -- ③ 换相（原地）
  have h3 : rstTM.step
      (⟨RS.h1, (ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L)), hz,
        F1 ++ (ho :: C)⟩ : Cfg RS ΓH)
      = ⟨RS.h2, (ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L)), hz,
          F1 ++ (ho :: C)⟩ :=
    step_S RS.h1 RS.h2 (by decide) (by decide) hz hz _ _ rstδ_h1_hz
  -- ④ `hz` 串相位
  have h4 : rstTM.run (F1.length + 2)
      ⟨RS.h2, (ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L)), hz, F1 ++ (ho :: C)⟩
      = ⟨RS.h3, F1.reverse ++ ((ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L))), hz,
          ho :: C⟩ :=
    rst_h2_phase F1 hF1 ((ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L))) C
  -- ⑤ 打新标记
  have h5 : rstTM.step
      (⟨RS.h3, F1.reverse ++ ((ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L))), hz,
        ho :: C⟩ : Cfg RS ΓH)
      = ⟨RS.h4, F1.reverse ++ ((ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L))), hhd,
          ho :: C⟩ :=
    step_S RS.h3 RS.h4 (by decide) (by decide) hz hhd _ _ rstδ_h3_hz
  -- ⑥ 跨块体抹旧标记
  have hVmem : ∀ z ∈ F1.reverse ++ (ho :: B).reverse, z = ho ∨ z = hz := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact Or.inr (hF1 z (List.mem_reverse.mp h))
    · rw [List.mem_reverse] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inl (hB z h')
  have h6 : rstTM.run ((F1.reverse ++ (ho :: B).reverse).length + 2)
      ⟨RS.h4, F1.reverse ++ ((ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L))), hhd,
        ho :: C⟩
      = ⟨RS.bk, A.reverse ++ hs :: L, hz,
          (F1.reverse ++ (ho :: B).reverse).reverse ++ hhd :: (ho :: C)⟩ := by
    have := rst_h4_h5 (F1.reverse ++ (ho :: B).reverse) hVmem
      (A.reverse ++ hs :: L) (ho :: C)
    simpa only [List.append_assoc] using this
  have hlen : (F1.reverse ++ (ho :: B).reverse).length = F1.length + B.length + 1 := by
    rw [List.length_append, List.length_reverse, List.length_reverse, List.length_cons]
    omega
  have s2 : rstTM.run ((A.length + 2) + (B.length + 1))
      ⟨RS.scan, L, hs, A ++ hhd :: (ho :: (B ++ (hz :: (F1 ++ (ho :: C)))))⟩
      = ⟨RS.h1, (ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L)), hz,
          F1 ++ (ho :: C)⟩ := by
    rw [TM.run_add, h1, h2]
  have s3 : rstTM.run ((A.length + 2) + (B.length + 1) + 1)
      ⟨RS.scan, L, hs, A ++ hhd :: (ho :: (B ++ (hz :: (F1 ++ (ho :: C)))))⟩
      = ⟨RS.h2, (ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L)), hz,
          F1 ++ (ho :: C)⟩ := by
    rw [TM.run_add, s2, rst_run_one, h3]
  have s4 : rstTM.run ((A.length + 2) + (B.length + 1) + 1 + (F1.length + 2))
      ⟨RS.scan, L, hs, A ++ hhd :: (ho :: (B ++ (hz :: (F1 ++ (ho :: C)))))⟩
      = ⟨RS.h3, F1.reverse ++ ((ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L))), hz,
          ho :: C⟩ := by
    rw [TM.run_add, s3, h4]
  have s5 : rstTM.run ((A.length + 2) + (B.length + 1) + 1 + (F1.length + 2) + 1)
      ⟨RS.scan, L, hs, A ++ hhd :: (ho :: (B ++ (hz :: (F1 ++ (ho :: C)))))⟩
      = ⟨RS.h4, F1.reverse ++ ((ho :: B).reverse ++ (hhd :: (A.reverse ++ hs :: L))), hhd,
          ho :: C⟩ := by
    rw [TM.run_add, s4, rst_run_one, h5]
  have s6 : rstTM.run (A.length + 2 * B.length + 2 * F1.length + 10)
      ⟨RS.scan, L, hs, A ++ hhd :: (ho :: (B ++ (hz :: (F1 ++ (ho :: C)))))⟩
      = ⟨RS.bk, A.reverse ++ hs :: L, hz,
          (F1.reverse ++ (ho :: B).reverse).reverse ++ hhd :: (ho :: C)⟩ := by
    rw [show A.length + 2 * B.length + 2 * F1.length + 10
        = (A.length + 2) + (B.length + 1) + 1 + (F1.length + 2) + 1
          + ((F1.reverse ++ (ho :: B).reverse).length + 2) from by
      rw [hlen]; omega,
      TM.run_add, s5, h6]
  exact s6

/-- **分块核心（墙上 → 墙上，逐字）**：右带
`A ++ hhd :: (ho :: (B ++ (hz :: (F1 ++ (ho :: C)))))`（第一块头格 + 块体 + 第二块 `hz` 头 + 块体首格）
→ `A ++ hz :: (ho :: (B ++ (F1 ++ (hhd :: (ho :: C)))))`（两块首符号对调）。
`2|A| + 2|B| + 2|F1| + 12` 步。 -/
theorem reset_run_core (A : List ΓH) (hA : hhd ∉ A) (hAhs : hs ∉ A)
    (B : List ΓH) (hB : ∀ z ∈ B, z = ho)
    (F1 : List ΓH) (hF1 : ∀ z ∈ F1, z = hz)
    (C : List ΓH) (L : List ΓH) :
    rstTM.run (2 * A.length + 2 * B.length + 2 * F1.length + 12)
      ⟨RS.scan, L, hs, A ++ hhd :: (ho :: (B ++ (hz :: (F1 ++ (ho :: C)))))⟩
    = ⟨RS.fin, L, hs,
        A ++ hz :: (ho :: (B ++ (F1 ++ (hhd :: (ho :: C)))))⟩ := by
  have h7 : rstTM.run (A.length + 2)
      ⟨RS.bk, A.reverse ++ hs :: L, hz,
        (F1.reverse ++ (ho :: B).reverse).reverse ++ hhd :: (ho :: C)⟩
      = ⟨RS.fin, L, hs,
          A ++ hz :: ((F1.reverse ++ (ho :: B).reverse).reverse ++ hhd :: (ho :: C))⟩ := by
    have hA' : hs ∉ A.reverse := fun h => hAhs (List.mem_reverse.mp h)
    have := rst_bk_left A.reverse hA' hz (by decide) L
      ((F1.reverse ++ (ho :: B).reverse).reverse ++ hhd :: (ho :: C))
    simpa using this
  rw [show 2 * A.length + 2 * B.length + 2 * F1.length + 12
      = (A.length + 2 * B.length + 2 * F1.length + 10) + (A.length + 2) from by omega,
    TM.run_add, reset_run_to_bk A hA hAhs B hB F1 hF1 C L, h7]
  simp [List.reverse_append, List.append_assoc]

/-- `hz` 串的「挪一格」：`hz^n ++ hz :: X = hz :: (hz^n ++ X)`（串里全是 `hz`）。 -/
theorem hz_shift (n : ℕ) (X : List ΓH) :
    List.replicate n hz ++ hz :: X = hz :: (List.replicate n hz ++ X) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

/-- **区域编码对账**：`headcell W a ++ cell W b` 展开成核心引理要的分块形（`a + 2 ≤ W`）。 -/
theorem region_shape (W a b : ℕ) (ha : a + 2 ≤ W) (vsL : List ℕ) (rest : List ΓH) :
    cellsOf W vsL ++ headcell W a ++ cell W b ++ rest
      = cellsOf W vsL ++ hhd :: (ho :: (List.replicate a ho
          ++ (hz :: (List.replicate (W - (a + 2)) hz
            ++ (ho :: (List.replicate b ho ++ (List.replicate (W - (b + 2)) hz
              ++ rest))))))) := by
  unfold cell headcell
  rw [PvsNP.ApplyTM.cbody_cons W a, PvsNP.ApplyTM.cbody_cons W b]
  simp only [List.cons_append, List.append_assoc, hz_shift]

/-- **① 区域复位主定理（墙上 → 墙上，逐字）**：`nL + 2W + 8` 步把模拟区
`headcell W a ++ cell W b` 换成 `cell W a ++ headcell W b`，左带与读头位置一字不变
（`nL = |cellsOf W vsL|`）。无任何前提（`a`、`b` 可以任意）。 -/
theorem reset_run (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest L : List ΓH) :
    rstTM.run (rstSteps W (cellsOf W vsL).length)
      ⟨RS.scan, L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩
    = ⟨RS.fin, L, hs, cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ := by
  have hF1 : ∀ z ∈ List.replicate (W - (a + 2)) hz, z = hz := by
    intro z hz; exact List.eq_of_mem_replicate hz
  have hB : ∀ z ∈ List.replicate a ho, z = ho := by
    intro z hz; exact List.eq_of_mem_replicate hz
  have hcore := reset_run_core (cellsOf W vsL) (PvsNP.ApplyTM.hhd_notMem_cellsOf W vsL)
    (PvsNP.ApplyTM.hs_notMem_cellsOf W vsL)
    (List.replicate a ho) hB (List.replicate (W - (a + 2)) hz) hF1
    (List.replicate b ho ++ (List.replicate (W - (b + 2)) hz ++ rest)) L
  conv_lhs => rw [region_shape W a b ha vsL rest]
  rw [show rstSteps W (cellsOf W vsL).length
      = 2 * (cellsOf W vsL).length + 2 * (List.replicate a ho).length
        + 2 * (List.replicate (W - (a + 2)) hz).length + 12 from by
    rw [rstSteps, List.length_replicate, List.length_replicate]
    omega]
  rw [hcore]
  simp [cell, headcell, PvsNP.ApplyTM.cbody_cons, List.append_assoc]

/-- **① 出口投影**（`Cfg` 三字段说法）。 -/
theorem reset_out_shape (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest L : List ΓH) :
    (rstTM.run (rstSteps W (cellsOf W vsL).length)
        ⟨RS.scan, L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩).left = L
      ∧ (rstTM.run (rstSteps W (cellsOf W vsL).length)
        ⟨RS.scan, L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩).head = hs
      ∧ (rstTM.run (rstSteps W (cellsOf W vsL).length)
        ⟨RS.scan, L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩).right
          = cellsOf W vsL ++ cell W a ++ headcell W b ++ rest := by
  rw [reset_run W a b ha hb]
  exact ⟨rfl, rfl, rfl⟩

/-- **① 空间中性（整条带串逐字变化）**：`tapeStr` 从入口串变到出口串，一个符号不多少。 -/
theorem reset_tapeStr (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest L : List ΓH) :
    (rstTM.run (rstSteps W (cellsOf W vsL).length)
        ⟨RS.scan, L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩).left.reverse
      ++ (rstTM.run (rstSteps W (cellsOf W vsL).length)
        ⟨RS.scan, L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩).head
        :: (rstTM.run (rstSteps W (cellsOf W vsL).length)
          ⟨RS.scan, L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩).right
    = L.reverse ++ (hs :: (cellsOf W vsL ++ cell W a ++ headcell W b ++ rest)) := by
  rw [reset_run W a b ha hb]

/-- **`decide` 实例（`W = 2`、`a = b = 0`、`vsL = []` 真跑 12 步）**：
`headcell 2 0 ++ cell 2 0 = [hhd, ho, hz, ho] ↦ cell 2 0 ++ headcell 2 0 = [hz, ho, hhd, ho]`。 -/
theorem reset_demo :
    rstTM.run 12 (⟨RS.scan, [], hs, [hhd, ho, hz, ho]⟩ : Cfg RS ΓH)
      = ⟨RS.fin, [], hs, [hz, ho, hhd, ho]⟩ := by
  decide

/-- `decide` 实例逐字（与 `reset_run` 的 `W = 2` 实例对得上）。 -/
theorem reset_demo_raw :
    rstTM.run (rstSteps 2 (cellsOf 2 ([] : List ℕ)).length)
      ⟨RS.scan, [], hs, cellsOf 2 ([] : List ℕ) ++ headcell 2 0 ++ cell 2 0 ++ []⟩
      = ⟨RS.fin, [], hs, cellsOf 2 ([] : List ℕ) ++ cell 2 0 ++ headcell 2 0 ++ []⟩ :=
  reset_run 2 0 0 (by decide) (by decide) [] [] []

/-- **③ 空间界**：跑 `t ≤ T` 步，带长 `≤ 入口 + T`。 -/
theorem reset_space (T : ℕ) (e : Cfg RS ΓH) :
    ∀ t, t ≤ T → PvsNP.SpaceBound.totalLen (rstTM.run t e)
      ≤ PvsNP.SpaceBound.totalLen e + T := by
  intro t ht
  have h := PvsNP.SpaceBound.run_totalLen_le rstTM t e
  omega

/-! ## 7. 全程不停机 -/

/-- **`bk` 走段的「还没停」**：`|A| + 1` 步内状态保持 `bk`（最后一步才落到 `fin`）。 -/
theorem rst_bk_state (A : List ΓH) (hA : hs ∉ A) (a0 : ΓH) (ha0 : a0 ≠ hs)
    (L t : List ΓH) :
    (rstTM.run (A.length + 1) (⟨RS.bk, A ++ hs :: L, a0, t⟩ : Cfg RS ΓH)).state = RS.bk := by
  induction A generalizing a0 t with
  | nil =>
    have hstep : rstTM.step (⟨RS.bk, hs :: L, a0, t⟩ : Cfg RS ΓH) = ⟨RS.bk, L, hs, a0 :: t⟩ :=
      step_L RS.bk RS.bk (by decide) (by decide) a0 a0 hs L t (rstδ_bk_other a0 ha0)
    show (rstTM.run 1 (⟨RS.bk, hs :: L, a0, t⟩ : Cfg RS ΓH)).state = RS.bk
    rw [rst_run_one, hstep]
  | cons b A' ih =>
    have hb : b ≠ hs := fun h => hA (by simp [h])
    have hA' : hs ∉ A' := fun h => hA (by simp [h])
    have hstep : rstTM.step (⟨RS.bk, b :: (A' ++ hs :: L), a0, t⟩ : Cfg RS ΓH)
        = ⟨RS.bk, A' ++ hs :: L, b, a0 :: t⟩ :=
      step_L RS.bk RS.bk (by decide) (by decide) a0 a0 b (A' ++ hs :: L) t
        (rstδ_bk_other a0 ha0)
    rw [show (b :: A').length + 1 = 1 + (A'.length + 1) from by
      rw [List.length_cons]; omega]
    rw [TM.run_add, rst_run_one, List.cons_append, hstep]
    exact ih hA' b hb (a0 :: t)

/-- **倒数一格（分块版）**：`N - 1` 步后仍在 `bk`。 -/
theorem rst_penult_core (A : List ΓH) (hA : hhd ∉ A) (hAhs : hs ∉ A)
    (B : List ΓH) (hB : ∀ z ∈ B, z = ho)
    (F1 : List ΓH) (hF1 : ∀ z ∈ F1, z = hz)
    (C : List ΓH) (L : List ΓH) :
    (rstTM.run (2 * A.length + 2 * B.length + 2 * F1.length + 12 - 1)
      ⟨RS.scan, L, hs, A ++ hhd :: (ho :: (B ++ (hz :: (F1 ++ (ho :: C)))))⟩).state
      = RS.bk := by
  have hA' : hs ∉ A.reverse := fun h => hAhs (List.mem_reverse.mp h)
  have hbk := rst_bk_state A.reverse hA' hz (by decide) L
    ((F1.reverse ++ (ho :: B).reverse).reverse ++ hhd :: (ho :: C))
  rw [show 2 * A.length + 2 * B.length + 2 * F1.length + 12 - 1
      = (A.length + 2 * B.length + 2 * F1.length + 10) + (A.length + 1) from by omega,
    TM.run_add, reset_run_to_bk A hA hAhs B hB F1 hF1 C L]
  simpa [List.length_reverse] using hbk

/-- **倒数一格**：`rstSteps - 1` 步后状态仍是 `bk`（在墙上，尚未停机）。 -/
theorem rst_penult (W a b : ℕ) (ha : a + 2 ≤ W) (vsL : List ℕ) (rest L : List ΓH) :
    (rstTM.run (rstSteps W (cellsOf W vsL).length - 1)
        ⟨RS.scan, L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩).state = RS.bk := by
  have hF1 : ∀ z ∈ List.replicate (W - (a + 2)) hz, z = hz := by
    intro z hz; exact List.eq_of_mem_replicate hz
  have hB : ∀ z ∈ List.replicate a ho, z = ho := by
    intro z hz; exact List.eq_of_mem_replicate hz
  conv_lhs => rw [region_shape W a b ha vsL rest]
  rw [show rstSteps W (cellsOf W vsL).length - 1
      = 2 * (cellsOf W vsL).length + 2 * (List.replicate a ho).length
        + 2 * (List.replicate (W - (a + 2)) hz).length + 12 - 1 from by
    rw [rstSteps, List.length_replicate, List.length_replicate]
    omega]
  exact rst_penult_core (cellsOf W vsL) (PvsNP.ApplyTM.hhd_notMem_cellsOf W vsL)
    (PvsNP.ApplyTM.hs_notMem_cellsOf W vsL) (List.replicate a ho) hB
    (List.replicate (W - (a + 2)) hz) hF1
    (List.replicate b ho ++ (List.replicate (W - (b + 2)) hz ++ rest)) L

/-- **② 全程不停机**：`rstSteps` 步之内状态既不是 `fin` 也不是 `bad`。 -/
theorem rst_noHalt (W a b : ℕ) (ha : a + 2 ≤ W) (vsL : List ℕ) (rest L : List ΓH) :
    ∀ i < rstSteps W (cellsOf W vsL).length,
      (rstTM.run i ⟨RS.scan, L, hs,
        cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩).state ≠ RS.fin
      ∧ (rstTM.run i ⟨RS.scan, L, hs,
        cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩).state ≠ RS.bad := by
  intro i hi
  have hpen := rst_penult W a b ha vsL rest L
  have hnh : ¬ rstTM.halted (rstTM.run (rstSteps W (cellsOf W vsL).length - 1)
      ⟨RS.scan, L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩) := by
    unfold TM.halted
    rw [hpen]
    exact fun h => h.elim (by decide) (by decide)
  have hle : i ≤ rstSteps W (cellsOf W vsL).length - 1 := by omega
  have h := PvsNP.WallHeadH.not_halted_run_le rstTM hnh hle
  exact ⟨fun hh => h (Or.inl hh), fun hh => h (Or.inr hh)⟩

/-! ## 7.5 整圈机不停机（自带一份）

本 checkout 里 `RoundLoopFull` 的 `.olean` 落后于源码（源码有 `swapRig_noHalt` / `mswapRet_noHalt`，
`.olean` 里没有），而 §8 的两段同步都要用。这里把那条证明自带给本文件用，机器表一字不改。 -/

/-- 字面格局的四个投影（`rfl`）。 -/
theorem rs_state_mk {Q : Type} (q : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (⟨q, l, a, r⟩ : Cfg Q ΓH).state = q := rfl

theorem rs_left_mk {Q : Type} (q : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (⟨q, l, a, r⟩ : Cfg Q ΓH).left = l := rfl

theorem rs_head_mk {Q : Type} (q : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (⟨q, l, a, r⟩ : Cfg Q ΓH).head = a := rfl

theorem rs_right_mk {Q : Type} (q : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (⟨q, l, a, r⟩ : Cfg Q ΓH).right = r := rfl

/-- **`seq` 复合体沿途不停机**（`RoundLoopFull.seq_noHalt_from` 的自带副本）：
把两半的停表义务抬到复合体上（`i ≤ t` 时状态是 `Sum.inl`，之后是 `Sum.inr`）。 -/
theorem seq_noHalt_gen {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ ΓH) (N : TM Q₂ ΓH) (hbl : M.blank = N.blank) (c c' : Cfg Q₁ ΓH)
    {t s : ℕ} (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : c'.state = M.accept)
    (hst : N.start ≠ N.accept ∧ N.start ≠ N.reject)
    (hN : ∀ i < s, (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.accept
      ∧ (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.reject) :
    ∀ i < t + 1 + s,
      ((M.seq N).run i ⟨Sum.inl c.state, c.left, c.head, c.right⟩).state
          ≠ Sum.inr N.accept
      ∧ ((M.seq N).run i ⟨Sum.inl c.state, c.left, c.head, c.right⟩).state
          ≠ Sum.inr N.reject := by
  subst hrun
  intro i hi
  have hinl : ∀ j ≤ t,
      ((M.seq N).run j ⟨Sum.inl c.state, c.left, c.head, c.right⟩)
        = ⟨Sum.inl (M.run j c).state, (M.run j c).left, (M.run j c).head,
            (M.run j c).right⟩ := by
    intro j hj
    exact TM.seq_run_inl_from M N c j (fun k hk => hM k (by omega))
  have hhand : (M.seq N).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr N.start, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩ := by
    rw [TM.run_succ, hinl t (by omega), hacc, TM.seq_step_accept]
  by_cases h1 : i ≤ t
  · rw [hinl i h1]
    exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  · by_cases h2 : i = t + 1
    · subst h2
      rw [hhand]
      exact ⟨fun h => hst.1 (Sum.inr.inj h), fun h => hst.2 (Sum.inr.inj h)⟩
    · have hi2 : i = (t + 1) + (i - (t + 1)) := by omega
      have hj : i - (t + 1) < s := by omega
      rw [hi2, TM.run_add, hhand,
        TM.seq_run_inr M N hbl _ _ _ (i - (t + 1)) (fun k hk => hN k (by omega))]
      exact ⟨fun h => (hN _ hj).1 (Sum.inr.inj h), fun h => (hN _ hj).2 (Sum.inr.inj h)⟩

/-- **内层腿 `mswap ▸ ret` 沿途不停机**（`mswapRet_noHalt` 的自带副本）。 -/
theorem msRet_nh (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) :
    ∀ i < MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3),
      ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run i
        ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩).state ≠ Sum.inr WallRoundH.RT.done
      ∧ ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run i
        ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩).state ≠ Sum.inr WallRoundH.RT.done := by
  have hbl : MarkerSwapH.mswapTM.blank = WallRoundH.retTM.blank := by
    rw [MarkerSwapH.mswap_blank]; rfl
  have h3nh := WallHeadH.ret_noHalt ((cellsOf W vsL).reverse)
    (fun h => PvsNP.ApplyTM.hs_notMem_cellsOf W vsL (List.mem_reverse.mp h))
    hhd WallHeadH.wh_hs_ne_hhd.symm L (cbody W a ++ hz :: (cbody W b ++ rest))
  have h3nh' : ∀ i < (cellsOf W vsL).length + 3,
      (WallRoundH.retTM.run i
        ⟨WallRoundH.RT.turn, (cellsOf W vsL).reverse ++ hs :: L, hhd,
          cbody W a ++ hz :: (cbody W b ++ rest)⟩).state ≠ WallRoundH.RT.done := by
    intro i hi
    exact h3nh i (by rw [List.length_reverse]; exact hi)
  intro i hi
  exact seq_noHalt_gen (M := MarkerSwapH.mswapTM) (N := WallRoundH.retTM) hbl
    (MarkerSwapH.mswapIn W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)
    (MarkerSwapH.mswapOut W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)
    (MarkerSwapH.mswap_run W a b ha hb _ rest)
    (WallHeadH.ms_noHalt W a b ha hb ((cellsOf W vsL).reverse ++ hs :: L) rest)
    rfl ⟨by decide, by decide⟩
    (fun j hj => ⟨h3nh' j (by omega), h3nh' j (by omega)⟩) i hi

/-- **整圈机全程不停机**（`swapRig_noHalt` 的自带副本）：`rigSteps` 步之内状态既不是
`inr (inr done)`（接受 = 拒绝），也不是 `inl bad`。 -/
theorem swapRig_nh (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) :
    ∀ i < RoundLoopFull.rigSteps W (cellsOf W vsL).length,
      (RoundLoopFull.swapRigTM.run i ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩).state
        ≠ Sum.inr (Sum.inr WallRoundH.RT.done)
      ∧ (RoundLoopFull.swapRigTM.run i ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩).state
        ≠ Sum.inl WallHeadH.WH1.bad := by
  have h1nh := WallHeadH.wh1_noHalt W a b vsL rest L ha
  have hinner := msRet_nh W a b vsL rest L ha hb
  have hbl : WallHeadH.wh1TM.blank
      = (MarkerSwapH.mswapTM.seq WallRoundH.retTM).blank := by
    rw [WallHeadH.wh1_blank]
    rw [show (MarkerSwapH.mswapTM.seq WallRoundH.retTM).blank = MarkerSwapH.mswapTM.blank
      from rfl, MarkerSwapH.mswap_blank]
  have hcomp : RoundLoopFull.swapRigTM
      = WallHeadH.wh1TM.seq (MarkerSwapH.mswapTM.seq WallRoundH.retTM) := rfl
  have hhand : RoundLoopFull.swapRigTM.run (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
      = ⟨Sum.inr (MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
          (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩ := by
    rw [hcomp, TM.run_succ,
      TM.seq_run_inl_from _ _ _ (WallHeadH.wh1Steps W (cellsOf W vsL).length)
        (fun k hk => ⟨(h1nh k hk).1, (h1nh k hk).2⟩),
      WallHeadH.wh1_run W a b vsL rest L ha, rs_state_mk, rs_left_mk, rs_head_mk, rs_right_mk,
      show (Sum.inl WallHeadH.WH1.done : Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT))
        = Sum.inl WallHeadH.wh1TM.accept from rfl, TM.seq_step_accept]
  intro i hi
  have hi' : i < WallHeadH.wh1Steps W (cellsOf W vsL).length + 1
      + (MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3)) := hi
  by_cases hi1 : i ≤ WallHeadH.wh1Steps W (cellsOf W vsL).length
  · rw [hcomp,
      TM.seq_run_inl_from _ _ _ i
        (fun k hk => ⟨(h1nh k (by omega)).1, (h1nh k (by omega)).2⟩),
      rs_state_mk]
    rcases lt_or_eq_of_le hi1 with hlt | heq
    · exact ⟨Sum.inl_ne_inr, fun h => (h1nh i hlt).2 (Sum.inl.inj h)⟩
    · subst heq
      rw [WallHeadH.wh1_run W a b vsL rest L ha, rs_state_mk]
      exact ⟨Sum.inl_ne_inr, fun h => by cases h⟩
  · have hi2 : i = (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1)
        + (i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1)) := by omega
    have hj : i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1)
        < MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3) := by omega
    have hcfg : RoundLoopFull.swapRigTM.run i
        ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
          cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
        = ⟨Sum.inr ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
              (i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1))
              ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
                (cellsOf W vsL).reverse ++ hs :: L, hz,
                cbody W a ++ hhd :: (cbody W b ++ rest)⟩).state,
            ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
              (i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1))
              ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
                (cellsOf W vsL).reverse ++ hs :: L, hz,
                cbody W a ++ hhd :: (cbody W b ++ rest)⟩).left,
            ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
              (i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1))
              ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
                (cellsOf W vsL).reverse ++ hs :: L, hz,
                cbody W a ++ hhd :: (cbody W b ++ rest)⟩).head,
            ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
              (i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1))
              ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
                (cellsOf W vsL).reverse ++ hs :: L, hz,
                cbody W a ++ hhd :: (cbody W b ++ rest)⟩).right⟩ := by
      rw [hi2, TM.run_add, hhand, hcomp,
        TM.seq_run_inr _ _ hbl _ _ _ _ (fun k hk => hinner k (by omega))]
      rw [Nat.add_sub_cancel_left]
    rw [congrArg Cfg.state hcfg, rs_state_mk]
    exact ⟨fun h => (hinner _ hj).1 (Sum.inr.inj h), fun h => by cases h⟩

/-! ## 8. 接续：`loopTM` 那一圈的机器 + 复位机 = `loop2TM`（`k` 圈真机）

`RoundLoopFull.loopTM` 的 accept 被故意挪到不可达的 `inl bad`（为了「标签回入口族」），
所以 `TM.seq` 在它身上接不出去 —— 它根本不接受。本文件用两条路都接一遍：

1. `seqTripTM := swapRigTM.seq rstTM`（**库里的 `TM.seq` 直连**，`seqTrip_run` 由
   `TM.seq_run_accept_from` 拼）：一圈 `swapRigTM` 接受后交棒给复位机；
2. `loop2TM`：与 `swapRigTM`/`rstTM` 逐字同表、只把**两处接缝改成活边**的单台机
   （回合的 accept → 复位机起点；复位机的 accept → 回合起点）。于是它能**自己连跑**，
   这就是 `k` 圈的真机（`trip2_run` + `loopK_trip2_run`）。

两处接缝的落点都是「一个符号都不改、原地 `stay`」，所以接缝不花带子。
-/

open RoundLoopFull in
/-- **`TM.seq` 直连**：`swapRigTM ▸ rstTM`（状态 `Sum (Sum WH1 (Sum ℕ RT)) RS`）。 -/
def seqTripTM : TM (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH :=
  RoundLoopFull.swapRigTM.seq rstTM

/-- 一圈带复位的步数：`rigSteps + 1（交棒）+ rstSteps`。 -/
def seqTripSteps (W nL : ℕ) : ℕ := RoundLoopFull.rigSteps W nL + 1 + rstSteps W nL

/-- `swapRigTM` 的接受/拒绝态与具体形态的等号（后面 `▸` 用）。 -/
theorem swapRig_accept_eq : RoundLoopFull.swapRigTM.accept
    = Sum.inr (Sum.inr WallRoundH.RT.done) := rfl
theorem swapRig_reject_eq : RoundLoopFull.swapRigTM.reject
    = Sum.inr (Sum.inr WallRoundH.RT.done) := rfl
theorem rst_accept_eq : rstTM.accept = RS.fin := rfl
theorem rst_start_eq : rstTM.start = RS.scan := rfl
theorem rst_reject_eq : rstTM.reject = RS.bad := rfl

/-- **`TM.seq` 直连主定理**：`cell a ++ headcell b ↦ cell a ++ headcell b`（区**字回到入口形**）。 -/
theorem seqTrip_run (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest L : List ΓH) :
    seqTripTM.run (seqTripSteps W (cellsOf W vsL).length)
      ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    = ⟨Sum.inr RS.fin, L, hs, cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ := by
  have hbl : RoundLoopFull.swapRigTM.blank = rstTM.blank := rfl
  -- 回合跑完的出口（块体形 → `headcell a ++ cell b` 形）
  have hrun : RoundLoopFull.swapRigTM.run (RoundLoopFull.rigSteps W (cellsOf W vsL).length)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
      = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
          cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩ := by
    rw [RoundLoopFull.swapRig_run W a b vsL rest L ha hb]
    simp only [headcell, cell, List.cons_append, List.append_assoc]
  have hkey := TM.seq_run_accept_from' (M := RoundLoopFull.swapRigTM) (N := rstTM) hbl
    (c := ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
      cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩)
    (c' := ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
      cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩)
    hrun (fun i hi => by
      obtain ⟨h1, _⟩ := swapRig_nh W a b vsL rest L ha hb i hi
      exact ⟨by simpa only [swapRig_accept_eq] using h1,
             by simpa only [swapRig_reject_eq] using h1⟩) rfl
    (rstSteps W (cellsOf W vsL).length)
    (fun i hi => by
      obtain ⟨h1, h2⟩ := rst_noHalt W a b ha vsL rest L i hi
      exact ⟨by simpa only [rst_start_eq, rst_accept_eq] using h1,
             by simpa only [rst_start_eq, rst_reject_eq] using h2⟩)
  change (RoundLoopFull.swapRigTM.seq rstTM).run
      (RoundLoopFull.rigSteps W (cellsOf W vsL).length + 1
        + rstSteps W (cellsOf W vsL).length)
      ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ = _
  rw [hkey, rst_start_eq, reset_run W a b ha hb]

/-! ### 8.1 单台接缝机 `loop2TM` -/

/-- 两处接缝都改活边的单台机（表与 `swapRigTM`/`rstTM` 逐字同）。 -/
def l2δ (q : Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) (g : ΓH) :
    Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS × ΓH × Dir :=
  match q with
  | Sum.inl q1 =>
    if q1 = Sum.inr (Sum.inr WallRoundH.RT.done) then (Sum.inr RS.scan, g, Dir.stay)
    else (let t := RoundLoopFull.swapRigTM.δ q1 g
          (Sum.inl t.1, t.2.1, t.2.2))
  | Sum.inr s =>
    if s = RS.fin then (Sum.inl (Sum.inl WallHeadH.WH1.scan), g, Dir.stay)
    else (let t := rstTM.δ s g
          (Sum.inr t.1, t.2.1, t.2.2))

/-- 单台接缝机：start = 回合一脚（`inl (inl scan)`），accept/reject 挪到不可达的 `inl (inl bad)`。 -/
def loop2TM : TM (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH where
  start := Sum.inl (Sum.inl WallHeadH.WH1.scan)
  accept := Sum.inl (Sum.inl WallHeadH.WH1.bad)
  reject := Sum.inl (Sum.inl WallHeadH.WH1.bad)
  blank := hz
  inp := inpB
  δ := l2δ

/-- 一圈（回合 + 复位）的步数闭式。 -/
def trip2Steps (W nL : ℕ) : ℕ := RoundLoopFull.rigSteps W nL + 1 + rstSteps W nL + 1

/-- 一圈步数的显式闭式：`4·nL + 6·W + 19`。 -/
theorem trip2Steps_eq (W nL : ℕ) : trip2Steps W nL = 4 * nL + 6 * W + 19 := by
  simp only [trip2Steps, rstSteps, RoundLoopFull.rigSteps, WallHeadH.wh1Steps,
    MarkerSwapH.mswapSteps]
  omega

/-- `l2δ` 在 `inl` 半边（非接缝）：就是 `swapRigTM.δ` 包一层 `inl`。 -/
theorem l2δ_inl (q : Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) (g : ΓH)
    (h : q ≠ Sum.inr (Sum.inr WallRoundH.RT.done)) :
    l2δ ((Sum.inl q : Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS)) g
      = (Sum.inl (RoundLoopFull.swapRigTM.δ q g).1,
          (RoundLoopFull.swapRigTM.δ q g).2.1,
          (RoundLoopFull.swapRigTM.δ q g).2.2) := by
  dsimp only [l2δ]
  rw [if_neg h]

/-- `l2δ` 在 `inr` 半边（非接缝）：就是 `rstTM.δ` 包一层 `inr`。 -/
theorem l2δ_inr (s : RS) (g : ΓH) (h : s ≠ RS.fin) :
    l2δ ((Sum.inr s : Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS)) g
      = (Sum.inr (rstTM.δ s g).1,
          (rstTM.δ s g).2.1, (rstTM.δ s g).2.2) := by
  dsimp only [l2δ]
  rw [if_neg h]

/-- **两台 `blank` 相同的机器 `move` 同一格**（`move` 只通过 `blank` 用到机器）。 -/
theorem move_congr_blank {Q : Type} (M N : TM Q ΓH) (hbl : M.blank = N.blank)
    (s : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (M.move s l a r d : Cfg Q ΓH) = N.move s l a r d := by
  cases d with
  | stay => rfl
  | left => cases l <;> simp only [TM.move, hbl]
  | right => cases r <;> simp only [TM.move, hbl]

/-- **接缝前**：`loop2TM` 在 `Sum.inl q`（`q` 非回合 accept/reject）上与 `swapRigTM` 单步同步。 -/
theorem l2_inl_step (c : Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH)
    (hacc : c.state ≠ Sum.inr (Sum.inr WallRoundH.RT.done))
    (hbad : c.state ≠ Sum.inl WallHeadH.WH1.bad) :
    loop2TM.step ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (RoundLoopFull.swapRigTM.step c).state,
          (RoundLoopFull.swapRigTM.step c).left,
          (RoundLoopFull.swapRigTM.step c).head,
          (RoundLoopFull.swapRigTM.step c).right⟩ := by
  have h1 : ¬ loop2TM.halted (⟨Sum.inl c.state, c.left, c.head, c.right⟩ :
      Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH) := by
    intro h
    unfold TM.halted at h
    exact h.elim (fun hh => hbad (Sum.inl.inj hh)) (fun hh => hbad (Sum.inl.inj hh))
  have h2 : ¬ RoundLoopFull.swapRigTM.halted c := by
    intro h
    unfold TM.halted at h
    exact h.elim (fun hh => hacc (swapRig_accept_eq ▸ hh))
      (fun hh => hacc (swapRig_reject_eq ▸ hh))
  have hR : RoundLoopFull.swapRigTM.step c
      = (RoundLoopFull.swapRigTM.move (RoundLoopFull.swapRigTM.δ c.state c.head).1 c.left
          (RoundLoopFull.swapRigTM.δ c.state c.head).2.1 c.right
          (RoundLoopFull.swapRigTM.δ c.state c.head).2.2 :
          Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH) := by
    rw [TM.step, if_neg h2]
  have hL : loop2TM.step (⟨Sum.inl c.state, c.left, c.head, c.right⟩ :
      Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH)
      = (loop2TM.move (Sum.inl (RoundLoopFull.swapRigTM.δ c.state c.head).1) c.left
          (RoundLoopFull.swapRigTM.δ c.state c.head).2.1 c.right
          (RoundLoopFull.swapRigTM.δ c.state c.head).2.2 :
          Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH) := by
    rw [TM.step, if_neg h1]
    dsimp only [loop2TM]
    rw [l2δ_inl c.state c.head hacc]
  rw [hL, hR]
  cases hd : RoundLoopFull.swapRigTM.δ c.state c.head with
  | mk s' x' =>
    obtain ⟨g', dd⟩ := x'
    cases dd <;> cases c.left <;> cases c.right <;> rfl

/-- **接缝后**：`loop2TM` 在 `Sum.inr s`（`s` 非复位机 accept/reject）上与 `rstTM` 单步同步。 -/
theorem l2_inr_step (c : Cfg RS ΓH)
    (hacc : c.state ≠ RS.fin) (hbad : c.state ≠ RS.bad) :
    loop2TM.step ⟨Sum.inr c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (rstTM.step c).state,
          (rstTM.step c).left, (rstTM.step c).head, (rstTM.step c).right⟩ := by
  have h1 : ¬ loop2TM.halted (⟨Sum.inr c.state, c.left, c.head, c.right⟩ :
      Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH) := by
    intro h
    unfold TM.halted at h
    exact h.elim (fun hh => Sum.inr_ne_inl hh) (fun hh => Sum.inr_ne_inl hh)
  have h2 : ¬ rstTM.halted c := by
    intro h
    unfold TM.halted at h
    exact h.elim (fun hh => hacc (rst_accept_eq ▸ hh)) (fun hh => hbad (rst_reject_eq ▸ hh))
  have hR : rstTM.step c
      = (rstTM.move (rstTM.δ c.state c.head).1 c.left
          (rstTM.δ c.state c.head).2.1 c.right (rstTM.δ c.state c.head).2.2 :
          Cfg RS ΓH) := by
    rw [TM.step, if_neg h2]
  have hL : loop2TM.step (⟨Sum.inr c.state, c.left, c.head, c.right⟩ :
      Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH)
      = (loop2TM.move (Sum.inr (rstTM.δ c.state c.head).1) c.left
          (rstTM.δ c.state c.head).2.1 c.right (rstTM.δ c.state c.head).2.2 :
          Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH) := by
    rw [TM.step, if_neg h1]
    dsimp only [loop2TM]
    rw [l2δ_inr c.state c.head hacc]
  rw [hL, hR]
  cases hd : rstTM.δ c.state c.head with
  | mk s' x' =>
    obtain ⟨g', dd⟩ := x'
    cases dd <;> cases c.left <;> cases c.right <;> rfl

/-- **两处接缝的单步**：回合 accept → 复位机起点。 -/
theorem l2_seam_accept (L Y : List ΓH) :
    loop2TM.step (⟨Sum.inl (Sum.inr (Sum.inr WallRoundH.RT.done)), L, hs, Y⟩ :
        Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH)
      = ⟨Sum.inr RS.scan, L, hs, Y⟩ := by
  have h : ¬ loop2TM.halted (⟨Sum.inl (Sum.inr (Sum.inr WallRoundH.RT.done)), L, hs, Y⟩ :
      Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH) := by
    intro hh
    unfold TM.halted at hh
    exact hh.elim (fun h => Sum.inr_ne_inl (Sum.inl.inj h))
      (fun h => Sum.inr_ne_inl (Sum.inl.inj h))
  unfold TM.step
  rw [if_neg h]
  rfl

/-- **两处接缝的单步**：复位机 accept → 回合起点。 -/
theorem l2_seam_fin (L Y : List ΓH) :
    loop2TM.step (⟨Sum.inr RS.fin, L, hs, Y⟩ :
        Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH)
      = ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), L, hs, Y⟩ := by
  have h : ¬ loop2TM.halted (⟨Sum.inr RS.fin, L, hs, Y⟩ :
      Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH) := by
    intro hh
    unfold TM.halted at hh
    exact hh.elim (fun h => Sum.inr_ne_inl h) (fun h => Sum.inr_ne_inl h)
  unfold TM.step
  rw [if_neg h]
  rfl

/-- **回合段同步（任意步）**：`swapRigTM` 没停的地方，`loop2TM` 逐字跟走。 -/
theorem l2_transport_inl (c : Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH) (n : ℕ)
    (h : ∀ j < n, (RoundLoopFull.swapRigTM.run j c).state ≠ RoundLoopFull.swapRigTM.accept
      ∧ (RoundLoopFull.swapRigTM.run j c).state ≠ Sum.inl WallHeadH.WH1.bad) :
    ∀ i ≤ n, loop2TM.run i ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (RoundLoopFull.swapRigTM.run i c).state,
          (RoundLoopFull.swapRigTM.run i c).left,
          (RoundLoopFull.swapRigTM.run i c).head,
          (RoundLoopFull.swapRigTM.run i c).right⟩ := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [TM.run_succ, ih (by omega),
      l2_inl_step _ (h i (by omega)).1 (h i (by omega)).2, TM.run_succ]

/-- **复位段同步（任意步）**：`rstTM` 没停的地方，`loop2TM` 逐字跟走。 -/
theorem l2_transport_inr (c : Cfg RS ΓH) (n : ℕ)
    (h : ∀ j < n, (rstTM.run j c).state ≠ RS.fin ∧ (rstTM.run j c).state ≠ RS.bad) :
    ∀ i ≤ n, loop2TM.run i ⟨Sum.inr c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (rstTM.run i c).state,
          (rstTM.run i c).left, (rstTM.run i c).head, (rstTM.run i c).right⟩ := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [TM.run_succ, ih (by omega),
      l2_inr_step _ (h i (by omega)).1 (h i (by omega)).2, TM.run_succ]

/-- **一圈（回合 + 复位）主定理**：区域**逐字回到入口形**、标签也回入口（`inl (inl scan)`）。 -/
theorem trip2_run (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest L : List ΓH) :
    loop2TM.run (trip2Steps W (cellsOf W vsL).length)
      ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    = ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ := by
  have h1 := l2_transport_inl
    ⟨Sum.inl WallHeadH.WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    (RoundLoopFull.rigSteps W (cellsOf W vsL).length)
    (fun j hj => swapRig_nh W a b vsL rest L ha hb j hj)
    (RoundLoopFull.rigSteps W (cellsOf W vsL).length) (le_refl _)
  have h2 : loop2TM.run (RoundLoopFull.rigSteps W (cellsOf W vsL).length)
      ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
      = ⟨Sum.inl (Sum.inr (Sum.inr WallRoundH.RT.done)), L, hs,
          cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩ := by
    rw [h1, RoundLoopFull.swapRig_run W a b vsL rest L ha hb]
    simp only [headcell, cell, List.cons_append, List.append_assoc]
  have h3 : loop2TM.run (rstSteps W (cellsOf W vsL).length)
      ⟨Sum.inr RS.scan, L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩
      = ⟨Sum.inr RS.fin, L, hs, cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ := by
    rw [l2_transport_inr ⟨RS.scan, L, hs, cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩
      (rstSteps W (cellsOf W vsL).length)
      (fun j hj => rst_noHalt W a b ha vsL rest L j hj)
      (rstSteps W (cellsOf W vsL).length) (le_refl _), reset_run W a b ha hb]
  have hr1 : ∀ c : Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH,
      loop2TM.run 1 c = loop2TM.step c := fun c => rfl
  have hB : loop2TM.run 1
      (⟨Sum.inl (Sum.inr (Sum.inr WallRoundH.RT.done)), L, hs,
        cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩ :
        Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH)
      = ⟨Sum.inr RS.scan, L, hs,
          cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩ := by
    rw [hr1]; exact l2_seam_accept L (cellsOf W vsL ++ headcell W a ++ cell W b ++ rest)
  have hD : loop2TM.run 1
      (⟨Sum.inr RS.fin, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ :
        Cfg (Sum (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) RS) ΓH)
      = ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), L, hs,
          cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ := by
    rw [hr1]; exact l2_seam_fin L (cellsOf W vsL ++ cell W a ++ headcell W b ++ rest)
  rw [trip2Steps,
    show RoundLoopFull.rigSteps W (cellsOf W vsL).length + 1 + rstSteps W (cellsOf W vsL).length + 1
      = (RoundLoopFull.rigSteps W (cellsOf W vsL).length + 1)
        + (rstSteps W (cellsOf W vsL).length + 1) from rfl,
    TM.run_add (m := (RoundLoopFull.rigSteps W (cellsOf W vsL).length + 1))
      (n := (rstSteps W (cellsOf W vsL).length + 1)),
    TM.run_add (m := rstSteps W (cellsOf W vsL).length) (n := 1),
    TM.run_add (m := RoundLoopFull.rigSteps W (cellsOf W vsL).length) (n := 1),
    h2, hB, h3, hD]

/-! ### 8.2 `k` 圈：族版与真机版 -/

/-- **`k` 圈族版（右带逐圈给 `reg : ℕ → List ΓH`、左带也逐圈给）**：
每圈的事实由 `hstep` 逐圈供给（`WallHeadH` 的 `costSum` 记账骨架）。 -/
theorem loopK_family_run {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (st : ℕ → Q)
    (L reg : ℕ → List ΓH) (cost : ℕ → ℕ) (K : ℕ)
    (hstep : ∀ r < K, R.run (cost r) ⟨st r, L r, hs, reg r⟩
      = ⟨st (r + 1), L (r + 1), hs, reg (r + 1)⟩) :
    R.run (PvsNP.StepLoopH.costSum cost K) ⟨st 0, L 0, hs, reg 0⟩
      = ⟨st K, L K, hs, reg K⟩ := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [show PvsNP.StepLoopH.costSum cost (K + 1)
        = PvsNP.StepLoopH.costSum cost K + cost K from rfl,
      TM.run_add, ih (fun r hr => hstep r (by omega)), hstep K (by omega)]

/-- **`k` 圈真机版**：`K` 圈 `loop2TM` 的闭式 —— 带子逐字不动。 -/
theorem loopK_trip2_run (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest L : List ΓH) (K : ℕ) :
    loop2TM.run (K * trip2Steps W (cellsOf W vsL).length)
      ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    = ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ := by
  induction K with
  | zero => rw [Nat.zero_mul]; rfl
  | succ K ih =>
    rw [show (K + 1) * trip2Steps W (cellsOf W vsL).length
        = K * trip2Steps W (cellsOf W vsL).length + trip2Steps W (cellsOf W vsL).length from by
      ring,
      TM.run_add, ih, trip2_run W a b ha hb vsL rest L]

/-- **`k` 圈族版实例**：同一族 `reg ≡ cell a ++ headcell b ++ rest`、`cost ≡ trip2Steps`。 -/
theorem loopK_trip2_family (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (vsL : List ℕ) (rest L : List ΓH) (K : ℕ) :
    loop2TM.run (PvsNP.StepLoopH.costSum
        (fun _ => trip2Steps W (cellsOf W vsL).length) K)
      ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    = ⟨Sum.inl (Sum.inl WallHeadH.WH1.scan), L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ := by
  refine loopK_family_run loop2TM (fun _ => Sum.inl (Sum.inl WallHeadH.WH1.scan))
    (fun _ => L) (fun _ => cellsOf W vsL ++ cell W a ++ headcell W b ++ rest)
    (fun _ => trip2Steps W (cellsOf W vsL).length) K ?_
  intro r _
  exact trip2_run W a b ha hb vsL rest L

/-- **`reset_noHalt`（对外名）**：同 `rst_noHalt`。 -/
theorem reset_noHalt (W a b : ℕ) (ha : a + 2 ≤ W) (vsL : List ℕ) (rest L : List ΓH) :
    ∀ i < rstSteps W (cellsOf W vsL).length,
      (rstTM.run i ⟨RS.scan, L, hs,
        cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩).state ≠ RS.fin
      ∧ (rstTM.run i ⟨RS.scan, L, hs,
        cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩).state ≠ RS.bad :=
  rst_noHalt W a b ha vsL rest L

/-! ## 9. 公理核对 -/

#print axioms PvsNP.RoundRegionReset.reset_run
#print axioms PvsNP.RoundRegionReset.reset_noHalt
#print axioms PvsNP.RoundRegionReset.trip2_run
#print axioms PvsNP.RoundRegionReset.loopK_family_run
#print axioms PvsNP.RoundRegionReset.loopK_trip2_run
#print axioms PvsNP.RoundRegionReset.seqTrip_run
#print axioms PvsNP.RoundRegionReset.reset_demo

end RoundRegionReset
end PvsNP
