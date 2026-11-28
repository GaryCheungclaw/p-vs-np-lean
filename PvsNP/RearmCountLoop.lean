import PvsNP.RearmLoop
import PvsNP.RearmCount

/-!
# 往返计数机 `cntTripTM`（`RearmCountLoop`）：真计数环的最后一块

起点 `f5fa3d4`（`RearmLoop` 全绿，3468 jobs）。本文件只**新增**，不动任何已绿件。

## 缺口

`RearmLoop.rearmer_k_run` 对**任意** `k ≤ c` 成立 —— 缺的是「机器自己数 `k`」那趟。
`RearmCount` §7 的配方：参数区尾段 `hw^q''` 先标成 `hj^q''`（`markTM`，长度不变），
然后**每跑一程之前**，机器从墙 `hs` 出发右行穿过模拟区、`hm` 墙、参数区两段 `hw` 块，
在计数块里把一个 `hj` 写回 `hw`，再左行回墙。块空 = 环终止；块被写回原样 = 参数区复原。

## 本文件的机器（拓扑）

```
hs | cells | hm | hw^W [ho] hw^g' [ho] | hj^m ++ hw^k [ho] dblk d | hz | rest
```

相位（`CS`）：

| 相 | 读 | 写 | 走 |
|---|---|---|---|
| `arm` | `hs` | `hs` | → `scan`，右 |
| `scan` | `≠ hm` | 原样 | `scan`，右（穿过 `cells`）|
| `scan` | `hm` | `hm` | → `b1`，右（跨墙进参数区）|
| `b1` | `hw` / `ho` | 原样 | `b1`/`b2`，右（跳过 `hw^W`，跨第一个 `ho`）|
| `b2` | `hw` / `ho` | 原样 | `b2`/`b3`，右（跳过 `hw^g'`，跨第二个 `ho`）|
| `b3` | `hj` | `hj` | → `b3w`，右（块里**有一格** `hj`）|
| `b3` | `hw`/`ho` | 原样 | → `back`，左（块**空**：无 `hj`，不写）|
| `b3w` | `hj` | `hj` | `b3w`，右（扫过剩下的 `hj`）|
| `b3w` | `hw`/`ho` | 原样 | → `bk`，左（落在最后一个 `hj` 上）|
| `bk` | `hj` | `hw` | → `back`，**不动**（**把一个 `hj` 写回 `hw`**，头停在 `hw` 上）|
| `back` | `≠ hs` | 原样 | `back`，左（沿原路回墙）|
| `back` | `hs` | `hs` | → `done`，不动 |

**消费端在远端**：先扫到最后一个 `hj` 再写回 —— 这样下一趟进块时**首格永远还是 `hj`**
（或全空后的 `hw`），「块空」判据就只是「`b3` 首格不是 `hj`」，不必另存计数器。

## 交付

* `cntTrip_run`（①）：一趟往返逐字 + 步数 `2*(|cells| + W + g' + m) + 9`
  （`m` = 块里还剩的 `hj` 数；左带 `L` 逐字不动、右带块少一格 `hj` 多一格 `hw`）；
* `cntTrip_empty_run`：块空（`m = 0`）那趟 —— 不写、直接回墙（环终止分支）；
* `cntLoop_round`（②）：对**每个** `i ≤ q''`，第 `i` 圈 = 一趟往返 + 一程 `hw` 重排，
  入口/出口带形逐字给出（对 `i` 不是归纳，是「每一圈都同一形」的 ∀ 命题）；
* `cntLoop_exit`（②的收尾）：块空后一程 `hz` ⇒ `stateIn (n+q-q'') q' q''`，参数区复原
  （= `rearmFromParam_run` 的「参数区不动」在**计数环**上的版本）；
* ③ 与 `RearmLoop.rearmerTM` 的 `seq` 复合与相位隔离：见文末「## 4」。

零 sorry、零 admit。公理只用 `propext` / `Quot.sound`。
-/

set_option autoImplicit false

namespace PvsNP
namespace RearmCountLoop

open PvsNP.HeadTM3
open PvsNP.RearmH
open PvsNP.RearmCount
open PvsNP.RearmLoop
open PvsNP.RoundDrv

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 0. 工具：`runSucc`（本文件用，不依赖 `RearmLoop` 的同名件） -/

/-- 单步推进：`run (k+1) = step ∘ run k`。 -/
theorem runOne {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (k : ℕ) (c : Cfg Q ΓH) :
    M.run (k + 1) c = M.step (M.run k c) := by
  rw [TM.run_add]; rfl

/-! ## 1. 机器 -/

/-- 计数块的带形（`m` 个 `hj` 还剩、`k` 个已写回 `hw`）。
`m = 0` 时块全是 `hw`，就是原 `pRegion W g' k d`（见 `pRegionC_zero`）。 -/
def pRegionC (W g' m k : ℕ) (d : Dir) : List ΓH :=
  List.replicate W hw ++ [ho] ++ List.replicate g' hw ++ [ho]
    ++ List.replicate m hj ++ List.replicate k hw ++ [ho] ++ PvsNP.UniformStep.dblk d

/-- 还没标 `hj`（`m = 0`，块全是 `hw`）时就是原 `pRegion`：
计数环从「没标」开始（先 `markTM` 标成 `hj^q''`），转一圈后又回到「全 `hw`」——参数区复原。 -/
theorem pRegionC_zero (W g' k : ℕ) (d : Dir) :
    pRegionC W g' 0 k d = PvsNP.UniformStep.pRegion W g' k d := by
  simp [pRegionC, PvsNP.UniformStep.pRegion, List.replicate_zero, List.append_assoc]

set_option maxHeartbeats 800000 in
/-- 定量：`pRegionC` 的格数 = `W + g' + m + k + 5`。 -/
theorem pRegionC_length (W g' m k : ℕ) (d : Dir) :
    (pRegionC W g' m k d).length = W + g' + m + k + 5 := by
  simp [pRegionC, PvsNP.UniformStep.dblk_length]
  omega

/-- 相位（10 个）。`done` = 交棒态（`seq` 的接棒点），`bad` = 兜底。 -/
inductive CS : Type
  | arm
  | scan
  | b1
  | b2
  | b3
  | b3w
  | bk
  | back
  | done
  | bad
  deriving DecidableEq, Repr

/-- 转移表。 -/
def cδ : CS → ΓH → CS × ΓH × Dir
  | .arm, g => if g = hs then (.scan, hs, Dir.right) else (.bad, g, Dir.stay)
  | .scan, g => if g = hm then (.b1, hm, Dir.right) else (.scan, g, Dir.right)
  | .b1, g =>
    if g = hw then (.b1, hw, Dir.right)
    else if g = ho then (.b2, ho, Dir.right) else (.bad, g, Dir.stay)
  | .b2, g =>
    if g = hw then (.b2, hw, Dir.right)
    else if g = ho then (.b3, ho, Dir.right) else (.bad, g, Dir.stay)
  | .b3, g =>
    if g = hj then (.b3w, hj, Dir.right)
    else if g = hw then (.back, hw, Dir.left)
    else if g = ho then (.back, ho, Dir.left) else (.bad, g, Dir.stay)
  | .b3w, g =>
    if g = hj then (.b3w, hj, Dir.right)
    else if g = hw then (.bk, hw, Dir.left)
    else if g = ho then (.bk, ho, Dir.left) else (.bad, g, Dir.stay)
  | .bk, g => if g = hj then (.back, hw, Dir.stay) else (.bad, g, Dir.stay)
  | .back, g => if g = hs then (.done, hs, Dir.stay) else (.back, g, Dir.left)
  | .done, g => (.done, g, Dir.stay)
  | .bad, g => (.bad, g, Dir.stay)

/-- 往返计数机。`accept = done`（`seq` 的接棒态）；正常带上永不停机前不落 `bad`。 -/
def cntTripTM : TM CS ΓH where
  start := CS.arm
  accept := CS.done
  reject := CS.bad
  blank := hz
  inp := inpB
  δ := cδ

/-! ## 2. 小机实例（`decide` 真跑，先钉拓扑） -/

-- C=2, W=1, g'=1, m=2, k=1：22 步，块 `hj hj hw` ⇒ `hj hw hw`。
theorem demo_trip :
    cntTripTM.run 22
        ⟨CS.arm, [ho, hw], hs,
          [ho, ho] ++ hm :: (pRegionC 1 1 2 1 Dir.right ++ hz :: [])⟩
      = ⟨CS.done, [ho, hw], hs,
          [ho, ho] ++ hm :: (pRegionC 1 1 1 2 Dir.right ++ hz :: [])⟩ := by
  decide

-- 块空（m=0, k=2）：不写、直接回墙（13 步）。
theorem demo_trip_empty :
    cntTripTM.run 13
        ⟨CS.arm, [], hs, hm :: (pRegionC 1 1 0 2 Dir.right ++ hz :: [])⟩
      = ⟨CS.done, [], hs, hm :: (pRegionC 1 1 0 2 Dir.right ++ hz :: [])⟩ := by
  decide

/-! ## 3. 单步表（`cfC` 形） -/

/-- 带上「读头 + 右带」的展开形（`[]` 时读头在空白 `hz` 上）。 -/
def cfC (q : CS) (L : List ΓH) : List ΓH → Cfg CS ΓH
  | [] => ⟨q, L, hz, []⟩
  | a :: t => ⟨q, L, a, t⟩

theorem cfC_nil (q : CS) (L : List ΓH) : cfC q L [] = ⟨q, L, hz, []⟩ := rfl

theorem cfC_cons (q : CS) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    cfC q L (a :: t) = ⟨q, L, a, t⟩ := rfl

/-- 任意机器单步（本文件通用件）。 -/
theorem stepC (q q' : CS) (a a' : ΓH) (dd : Dir)
    (hA : q ≠ CS.done) (hR : q ≠ CS.bad)
    (hδ : cntTripTM.δ q a = (q', a', dd)) (L r : List ΓH) :
    cntTripTM.run 1 ⟨q, L, a, r⟩ = cntTripTM.move q' L a' r dd := by
  have hh : ¬ cntTripTM.halted ⟨q, L, a, r⟩ := by
    show ¬(q = CS.done ∨ q = CS.bad)
    simp [hA, hR]
  have hstep : cntTripTM.step ⟨q, L, a, r⟩ = cntTripTM.move q' L a' r dd := by
    unfold TM.step
    rw [if_neg hh, hδ]
  rw [show cntTripTM.run 1 ⟨q, L, a, r⟩ = cntTripTM.step ⟨q, L, a, r⟩ from rfl, hstep]

/-! ## 4. 转移表逐条 -/

theorem d_arm : cntTripTM.δ CS.arm hs = (CS.scan, hs, Dir.right) := by simp [cntTripTM, cδ]

theorem d_scan_hm : cntTripTM.δ CS.scan hm = (CS.b1, hm, Dir.right) := by simp [cntTripTM, cδ]

theorem d_scan_other (g : ΓH) (h : g ≠ hm) :
    cntTripTM.δ CS.scan g = (CS.scan, g, Dir.right) := by simp [cntTripTM, cδ, h]

theorem d_b1_hw : cntTripTM.δ CS.b1 hw = (CS.b1, hw, Dir.right) := by simp [cntTripTM, cδ]

theorem d_b1_ho : cntTripTM.δ CS.b1 ho = (CS.b2, ho, Dir.right) := by decide

theorem d_b2_hw : cntTripTM.δ CS.b2 hw = (CS.b2, hw, Dir.right) := by simp [cntTripTM, cδ]

theorem d_b2_ho : cntTripTM.δ CS.b2 ho = (CS.b3, ho, Dir.right) := by decide

theorem d_b3_hj : cntTripTM.δ CS.b3 hj = (CS.b3w, hj, Dir.right) := by simp [cntTripTM, cδ]

theorem d_b3_hw : cntTripTM.δ CS.b3 hw = (CS.back, hw, Dir.left) := by decide

theorem d_b3_ho : cntTripTM.δ CS.b3 ho = (CS.back, ho, Dir.left) := by decide

theorem d_b3w_hj : cntTripTM.δ CS.b3w hj = (CS.b3w, hj, Dir.right) := by simp [cntTripTM, cδ]

theorem d_b3w_hw : cntTripTM.δ CS.b3w hw = (CS.bk, hw, Dir.left) := by decide

theorem d_b3w_ho : cntTripTM.δ CS.b3w ho = (CS.bk, ho, Dir.left) := by decide

theorem d_bk_hj : cntTripTM.δ CS.bk hj = (CS.back, hw, Dir.stay) := by simp [cntTripTM, cδ]

theorem d_back_hs : cntTripTM.δ CS.back hs = (CS.done, hs, Dir.stay) := by simp [cntTripTM, cδ]

theorem d_back_other (g : ΓH) (h : g ≠ hs) :
    cntTripTM.δ CS.back g = (CS.back, g, Dir.left) := by simp [cntTripTM, cδ, h]

/-! ## 5. 单步形态 -/

theorem s_arm (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.arm L (hs :: r)) = cfC CS.scan (hs :: L) r := by
  rw [show cfC CS.arm L (hs :: r) = ⟨CS.arm, L, hs, r⟩ from rfl,
    stepC CS.arm CS.scan hs hs Dir.right (by decide) (by decide) d_arm L r]
  cases r <;> rfl

theorem s_scan_other (g : ΓH) (h : g ≠ hm) (L : List ΓH) (t : List ΓH) :
    cntTripTM.run 1 (cfC CS.scan L (g :: t)) = cfC CS.scan (g :: L) t := by
  rw [show cfC CS.scan L (g :: t) = ⟨CS.scan, L, g, t⟩ from rfl,
    stepC CS.scan CS.scan g g Dir.right (by decide) (by decide) (d_scan_other g h) L t]
  cases t <;> rfl

theorem s_scan_hm (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.scan L (hm :: r)) = cfC CS.b1 (hm :: L) r := by
  rw [show cfC CS.scan L (hm :: r) = ⟨CS.scan, L, hm, r⟩ from rfl,
    stepC CS.scan CS.b1 hm hm Dir.right (by decide) (by decide) d_scan_hm L r]
  cases r <;> rfl

theorem s_b1_hw (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.b1 L (hw :: r)) = cfC CS.b1 (hw :: L) r := by
  rw [show cfC CS.b1 L (hw :: r) = ⟨CS.b1, L, hw, r⟩ from rfl,
    stepC CS.b1 CS.b1 hw hw Dir.right (by decide) (by decide) d_b1_hw L r]
  cases r <;> rfl

theorem s_b1_ho (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.b1 L (ho :: r)) = cfC CS.b2 (ho :: L) r := by
  rw [show cfC CS.b1 L (ho :: r) = ⟨CS.b1, L, ho, r⟩ from rfl,
    stepC CS.b1 CS.b2 ho ho Dir.right (by decide) (by decide) d_b1_ho L r]
  cases r <;> rfl

theorem s_b2_hw (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.b2 L (hw :: r)) = cfC CS.b2 (hw :: L) r := by
  rw [show cfC CS.b2 L (hw :: r) = ⟨CS.b2, L, hw, r⟩ from rfl,
    stepC CS.b2 CS.b2 hw hw Dir.right (by decide) (by decide) d_b2_hw L r]
  cases r <;> rfl

theorem s_b2_ho (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.b2 L (ho :: r)) = cfC CS.b3 (ho :: L) r := by
  rw [show cfC CS.b2 L (ho :: r) = ⟨CS.b2, L, ho, r⟩ from rfl,
    stepC CS.b2 CS.b3 ho ho Dir.right (by decide) (by decide) d_b2_ho L r]
  cases r <;> rfl

theorem s_b3_hj (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.b3 L (hj :: r)) = cfC CS.b3w (hj :: L) r := by
  rw [show cfC CS.b3 L (hj :: r) = ⟨CS.b3, L, hj, r⟩ from rfl,
    stepC CS.b3 CS.b3w hj hj Dir.right (by decide) (by decide) d_b3_hj L r]
  cases r <;> rfl

/-- `b3` 读 `hw`（空块的终止分支）：写回、左移（左带必须非空，读头换成左邻格）。 -/
theorem s_b3_hw (b : ΓH) (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.b3 (b :: L) (hw :: r)) = cfC CS.back L (b :: hw :: r) := by
  rw [show cfC CS.b3 (b :: L) (hw :: r) = ⟨CS.b3, b :: L, hw, r⟩ from rfl,
    stepC CS.b3 CS.back hw hw Dir.left (by decide) (by decide) d_b3_hw (b :: L) r]
  cases r <;> rfl

theorem s_b3_ho (b : ΓH) (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.b3 (b :: L) (ho :: r)) = cfC CS.back L (b :: ho :: r) := by
  rw [show cfC CS.b3 (b :: L) (ho :: r) = ⟨CS.b3, b :: L, ho, r⟩ from rfl,
    stepC CS.b3 CS.back ho ho Dir.left (by decide) (by decide) d_b3_ho (b :: L) r]
  cases r <;> rfl

theorem s_b3w_hj (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.b3w L (hj :: r)) = cfC CS.b3w (hj :: L) r := by
  rw [show cfC CS.b3w L (hj :: r) = ⟨CS.b3w, L, hj, r⟩ from rfl,
    stepC CS.b3w CS.b3w hj hj Dir.right (by decide) (by decide) d_b3w_hj L r]
  cases r <;> rfl

theorem s_b3w_hw (b : ΓH) (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.b3w (b :: L) (hw :: r)) = cfC CS.bk L (b :: hw :: r) := by
  rw [show cfC CS.b3w (b :: L) (hw :: r) = ⟨CS.b3w, b :: L, hw, r⟩ from rfl,
    stepC CS.b3w CS.bk hw hw Dir.left (by decide) (by decide) d_b3w_hw (b :: L) r]
  cases r <;> rfl

theorem s_b3w_ho (b : ΓH) (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.b3w (b :: L) (ho :: r)) = cfC CS.bk L (b :: ho :: r) := by
  rw [show cfC CS.b3w (b :: L) (ho :: r) = ⟨CS.b3w, b :: L, ho, r⟩ from rfl,
    stepC CS.b3w CS.bk ho ho Dir.left (by decide) (by decide) d_b3w_ho (b :: L) r]
  cases r <;> rfl

/-- `bk`：在最后一个 `hj` 上写回 `hw`，**原地不动**（读头留在这格 `hw` 上）。 -/
theorem s_bk_hj (L : List ΓH) (r : List ΓH) :
    cntTripTM.run 1 (cfC CS.bk L (hj :: r)) = cfC CS.back L (hw :: r) := by
  rw [show cfC CS.bk L (hj :: r) = ⟨CS.bk, L, hj, r⟩ from rfl,
    stepC CS.bk CS.back hj hw Dir.stay (by decide) (by decide) d_bk_hj L r]
  cases r <;> rfl

theorem s_back_other (g : ΓH) (h : g ≠ hs) (b : ΓH) (L : List ΓH) (t : List ΓH) :
    cntTripTM.run 1 (cfC CS.back (b :: L) (g :: t)) = cfC CS.back L (b :: g :: t) := by
  rw [show cfC CS.back (b :: L) (g :: t) = ⟨CS.back, b :: L, g, t⟩ from rfl,
    stepC CS.back CS.back g g Dir.left (by decide) (by decide) (d_back_other g h) (b :: L) t]
  cases t <;> rfl

theorem s_back_hs (L : List ΓH) (t : List ΓH) :
    cntTripTM.run 1 (cfC CS.back L (hs :: t)) = cfC CS.done L (hs :: t) := by
  rw [show cfC CS.back L (hs :: t) = ⟨CS.back, L, hs, t⟩ from rfl,
    stepC CS.back CS.done hs hs Dir.stay (by decide) (by decide) d_back_hs L t]
  rfl

/-! ## 6. 行走引理 -/

/-- 一整块 `x^n` 与紧接的一个 `x` 可交换到队首（任意符号的版本）。 -/
theorem rep_cons_swap (n : ℕ) (x : ΓH) (Y : List ΓH) :
    List.replicate n x ++ x :: Y = x :: (List.replicate n x ++ Y) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih, List.cons_append]

/-- 扫过一段不含 `hm` 的任意表（`cells`）。 -/
theorem walkScan (A : List ΓH) (hA : hm ∉ A) (L t : List ΓH) :
    cntTripTM.run A.length (cfC CS.scan L (A ++ hm :: t))
      = cfC CS.scan (A.reverse ++ L) (hm :: t) := by
  induction A generalizing L t with
  | nil => rfl
  | cons b A' ih =>
    have hb : b ≠ hm := fun h => hA (by simp [h])
    have hA' : hm ∉ A' := fun h => hA (by simp [h])
    rw [show (b :: A') ++ hm :: t = b :: (A' ++ hm :: t) from rfl,
      show (b :: A').length = 1 + A'.length from by rw [List.length_cons]; omega,
      TM.run_add, s_scan_other b hb L (A' ++ hm :: t), ih hA' (b :: L) t,
      List.reverse_cons]
    simp only [List.append_assoc, List.singleton_append]

/-- 扫过一段一元 `hw^N`（撞到 `a ≠ hw` 停），供 `b1`/`b2` 用。 -/
theorem repHW (q : CS)
    (hstep : ∀ (L' : List ΓH) (r : List ΓH),
      cntTripTM.run 1 (cfC q L' (hw :: r)) = cfC q (hw :: L') r) :
    ∀ (N : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH), a ≠ hw →
      cntTripTM.run N (cfC q L (List.replicate N hw ++ a :: t))
        = cfC q (List.replicate N hw ++ L) (a :: t) := by
  intro N
  induction N with
  | zero => intro L a t _; rfl
  | succ n ih =>
    intro L a t ha
    rw [show List.replicate (n+1) hw ++ a :: t = hw :: (List.replicate n hw ++ a :: t) from by
        rw [List.replicate_succ, List.cons_append],
      show n + 1 = 1 + n from by omega, TM.run_add,
      hstep L (List.replicate n hw ++ a :: t), ih (hw :: L) a t ha]
    have hl : List.replicate n hw ++ (hw :: L) = List.replicate (1 + n) hw ++ L := by
      rw [show 1 + n = n + 1 from by omega, List.replicate_succ, List.cons_append]
      exact rep_cons_swap n hw L
    rw [hl]

/-- 扫过计数块里剩下的 `hj^N`（撞到 `a ≠ hj` 停）。 -/
theorem repHJ (N : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH) (ha : a ≠ hj) :
    cntTripTM.run N (cfC CS.b3w L (List.replicate N hj ++ a :: t))
      = cfC CS.b3w (List.replicate N hj ++ L) (a :: t) := by
  induction N generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n+1) hj ++ a :: t = hj :: (List.replicate n hj ++ a :: t) from by
        rw [List.replicate_succ, List.cons_append],
      show n + 1 = 1 + n from by omega, TM.run_add,
      s_b3w_hj L (List.replicate n hj ++ a :: t), ih (hj :: L)]
    have hl : List.replicate n hj ++ (hj :: L) = List.replicate (1 + n) hj ++ L := by
      rw [show 1 + n = n + 1 from by omega, List.replicate_succ, List.cons_append]
      exact rep_cons_swap n hj L
    rw [hl]

/-- **左行回墙**：从任意 `a0` 左行穿过 `A`，撞 `hs` 停（`|A| + 1` 步）。 -/
theorem backWalk (A : List ΓH) (hA : hs ∉ A) (a0 : ΓH) (ha0 : a0 ≠ hs) (L t : List ΓH) :
    cntTripTM.run (A.length + 2) (cfC CS.back (A ++ hs :: L) (a0 :: t))
      = cfC CS.done L (hs :: (A.reverse ++ a0 :: t)) := by
  induction A generalizing a0 t with
  | nil =>
    rw [show ([] : List ΓH).length + 2 = 1 + 1 from rfl, List.nil_append, TM.run_add,
      s_back_other a0 ha0 hs L t]
    simp only [List.reverse_nil, List.nil_append]
    exact s_back_hs L (a0 :: t)
  | cons b A' ih =>
    have hb : b ≠ hs := fun h => hA (by simp [h])
    have hA' : hs ∉ A' := fun h => hA (by simp [h])
    rw [show (b :: A').length + 2 = 1 + (A'.length + 2) from by
        rw [List.length_cons]; omega,
      TM.run_add, List.cons_append, s_back_other a0 ha0 b (A' ++ hs :: L) t,
      ih hA' b hb (a0 :: t)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 7. 带形缩写（`abbrev` ⇒ 判断相等时自动展开） -/

/-- 参数区尾段（`dblk ++ hz :: rest`）。 -/
abbrev uR (d : Dir) (rest : List ΓH) : List ΓH := PvsNP.UniformStep.dblk d ++ (hz :: rest)

/-- 计数块之后的那一截：`hj^m ++ hw^k ++ ho :: uR`。 -/
abbrev r3 (m k : ℕ) (d : Dir) (rest : List ΓH) : List ΓH :=
  List.replicate m hj ++ (List.replicate k hw ++ (ho :: uR d rest))

/-- 过第二段 `hw^g'` + 第二个 `ho` 之后。 -/
abbrev r2 (g' m k : ℕ) (d : Dir) (rest : List ΓH) : List ΓH :=
  List.replicate g' hw ++ (ho :: r3 m k d rest)

/-- 过 `hm` 之后（参数区主体）。 -/
abbrev r1 (W g' m k : ℕ) (d : Dir) (rest : List ΓH) : List ΓH :=
  List.replicate W hw ++ (ho :: r2 g' m k d rest)

/-- `pRegionC` 与 `r1` 一致（只是 `++` 结合）。 -/
theorem reg_bridge (W g' m k : ℕ) (d : Dir) (rest : List ΓH) :
    pRegionC W g' m k d ++ hz :: rest = r1 W g' m k d rest := by
  simp [pRegionC, r1, r2, r3, uR, List.singleton_append, List.append_assoc]

/-- `hm` 之左的那一截（去程走过的部分，倒序后正好是模拟区 + 参数区前缀）。 -/
abbrev Apre (g' W : ℕ) (cells : List ΓH) : List ΓH :=
  ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ (hm :: cells.reverse))))

/-- 回程开始的左带（含 `hs :: L` 之前的部分）。 -/
abbrev L7 (g' W : ℕ) (cells : List ΓH) (L : List ΓH) : List ΓH :=
  ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw
    ++ (hm :: (cells.reverse ++ (hs :: L))))))

/-! ## 8. ① 一趟往返（非空块） -/

/-- 复合两条 `run`（`run (n1+n2) = run n2 ∘ run n1`）。 -/
theorem chain {c0 c1 c2 : Cfg CS ΓH} {n1 n2 : ℕ}
    (h1 : cntTripTM.run n1 c0 = c1) (h2 : cntTripTM.run n2 c1 = c2) :
    cntTripTM.run (n1 + n2) c0 = c2 := by
  rw [TM.run_add, h1]; exact h2

/-- `replicate n a` 拆一格（`n ≥ 1`）。 -/
theorem rep_eq_succ (n : ℕ) (a : ΓH) (h : 1 ≤ n) :
    List.replicate n a = a :: List.replicate (n-1) a := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show n' + 1 - 1 = n' from by omega, List.replicate_succ]

/-- **① 一趟往返**（块里还剩 `m ≥ 1` 个 `hj`，`k ≥ 1` 个已写回）：

从墙 `hs`（`arm`）出发，右行穿过 `cells`、`hm`、两段 `hw` 块，在计数块**远端**
把一个 `hj` 写回 `hw`，再左行回墙。`2*(|cells| + W + g' + m) + 10` 步，
左带 `L` **逐字不动**（模拟区/参数区之外什么都没碰）。 -/
theorem cntTrip_run (W g' m k : ℕ) (d : Dir) (cells rest L : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1m : 1 ≤ m) :
    cntTripTM.run (2*(cells.length + W + g' + m) + 10)
        ⟨CS.arm, L, hs, cells ++ hm :: (pRegionC W g' m k d ++ hz :: rest)⟩
      = ⟨CS.done, L, hs,
          cells ++ hm :: (pRegionC W g' (m-1) (k+1) d ++ hz :: rest)⟩ := by
  have hm1 := rep_eq_succ m hj h1m
  rw [reg_bridge W g' m k d rest, reg_bridge W g' (m-1) (k+1) d rest]
  -- 去程：1 → scan → hm → b1(W) → b2(g') → b3 → b3w(m-1) → bk → back
  have h1 : cntTripTM.run 1
      ⟨CS.arm, L, hs, cells ++ hm :: r1 W g' m k d rest⟩
      = cfC CS.scan (hs :: L) (cells ++ hm :: r1 W g' m k d rest) := by
    rw [show (⟨CS.arm, L, hs, cells ++ hm :: r1 W g' m k d rest⟩ : Cfg CS ΓH)
        = cfC CS.arm L (hs :: (cells ++ hm :: r1 W g' m k d rest)) from rfl]
    exact s_arm L _
  have h2 : cntTripTM.run cells.length
      (cfC CS.scan (hs :: L) (cells ++ hm :: r1 W g' m k d rest))
      = cfC CS.scan (cells.reverse ++ hs :: L) (hm :: r1 W g' m k d rest) :=
    walkScan cells hmc (hs :: L) (r1 W g' m k d rest)
  have h3 : cntTripTM.run 1
      (cfC CS.scan (cells.reverse ++ hs :: L) (hm :: r1 W g' m k d rest))
      = cfC CS.b1 (hm :: (cells.reverse ++ hs :: L)) (r1 W g' m k d rest) :=
    s_scan_hm (cells.reverse ++ hs :: L) _
  have h4 : cntTripTM.run W
      (cfC CS.b1 (hm :: (cells.reverse ++ hs :: L)) (r1 W g' m k d rest))
      = cfC CS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))
          (ho :: r2 g' m k d rest) :=
    repHW CS.b1 (fun L' r => s_b1_hw L' r) W _ ho _ (by decide)
  have h5 : cntTripTM.run 1
      (cfC CS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))
        (ho :: r2 g' m k d rest))
      = cfC CS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))
          (r2 g' m k d rest) :=
    s_b1_ho (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))) _
  have h6 : cntTripTM.run g'
      (cfC CS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))
        (r2 g' m k d rest))
      = cfC CS.b2 (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))))
          (ho :: r3 m k d rest) :=
    repHW CS.b2 (fun L' r => s_b2_hw L' r) g' _ ho _ (by decide)
  have h7 : cntTripTM.run 1
      (cfC CS.b2 (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))))
        (ho :: r3 m k d rest))
      = cfC CS.b3 (ho :: (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))))
          (r3 m k d rest) :=
    s_b2_ho (List.replicate g' hw
      ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))) _
  have h8 : cntTripTM.run 1
      (cfC CS.b3 (L7 g' W cells L) (r3 m k d rest))
      = cfC CS.b3w (hj :: L7 g' W cells L)
          (List.replicate (m-1) hj ++ (List.replicate k hw ++ (ho :: uR d rest))) := by
    simp only [r3]
    rw [hm1, List.cons_append]
    exact s_b3_hj (L7 g' W cells L) _
  have h9 : cntTripTM.run (m-1)
      (cfC CS.b3w (hj :: L7 g' W cells L)
        (List.replicate (m-1) hj ++ (List.replicate k hw ++ (ho :: uR d rest))))
      = cfC CS.b3w (List.replicate (m-1) hj ++ (hj :: L7 g' W cells L))
          (List.replicate k hw ++ (ho :: uR d rest)) := by
    rcases k with _ | k'
    · exact repHJ (m-1) (hj :: L7 g' W cells L) ho (uR d rest) (by decide)
    · rw [List.replicate_succ]
      exact repHJ (m-1) (hj :: L7 g' W cells L) hw (List.replicate k' hw ++ (ho :: uR d rest))
        (by decide)
  have h10 : cntTripTM.run 1
      (cfC CS.b3w (List.replicate (m-1) hj ++ (hj :: L7 g' W cells L))
        (List.replicate k hw ++ (ho :: uR d rest)))
      = cfC CS.bk (List.replicate (m-1) hj ++ L7 g' W cells L)
          (hj :: (List.replicate k hw ++ (ho :: uR d rest))) := by
    rcases k with _ | k'
    · rw [rep_cons_swap (m-1) hj (L7 g' W cells L)]
      exact s_b3w_ho hj (List.replicate (m-1) hj ++ L7 g' W cells L) (uR d rest)
    · rw [rep_cons_swap (m-1) hj (L7 g' W cells L), List.replicate_succ]
      exact s_b3w_hw hj (List.replicate (m-1) hj ++ L7 g' W cells L)
        (List.replicate k' hw ++ (ho :: uR d rest))
  have h11 : cntTripTM.run 1
      (cfC CS.bk (List.replicate (m-1) hj ++ L7 g' W cells L)
        (hj :: (List.replicate k hw ++ (ho :: uR d rest))))
      = cfC CS.back (List.replicate (m-1) hj ++ L7 g' W cells L)
          (hw :: (List.replicate k hw ++ (ho :: uR d rest))) :=
    s_bk_hj _ _
  have hA_sub : hs ∉ (List.replicate (m-1) hj ++ Apre g' W cells) := by
    have hs_ho : (hs : ΓH) ≠ ho := by decide
    have hs_hj : (hs : ΓH) ≠ hj := by decide
    simp [Apre, hsc, hs_ho, hs_hj, hs_ne_hm, hs_ne_hw]
  have hAL : List.replicate (m-1) hj ++ L7 g' W cells L
      = (List.replicate (m-1) hj ++ Apre g' W cells) ++ (hs :: L) := by
    simp [L7, Apre, List.append_assoc]
  have h12 : cntTripTM.run ((List.replicate (m-1) hj ++ Apre g' W cells).length + 2)
      (cfC CS.back (List.replicate (m-1) hj ++ L7 g' W cells L)
        (hw :: (List.replicate k hw ++ (ho :: uR d rest))))
      = cfC CS.done L (hs :: ((List.replicate (m-1) hj ++ Apre g' W cells).reverse
          ++ (hw :: (List.replicate k hw ++ (ho :: uR d rest))))) := by
    rw [hAL]
    exact backWalk (List.replicate (m-1) hj ++ Apre g' W cells) hA_sub hw (by decide) L
      (List.replicate k hw ++ (ho :: uR d rest))
  -- 组装
  have hmain := chain h1 (chain h2 (chain h3 (chain h4 (chain h5 (chain h6 (chain h7
    (chain h8 (chain h9 (chain h10 (chain h11 h12))))))))))
  -- 步数账
  have hlenA : (List.replicate (m-1) hj ++ Apre g' W cells).length
      = (m-1) + 1 + g' + 1 + W + 1 + cells.length := by
    simp [Apre, List.length_append, List.length_replicate]
    omega
  rw [show 2*(cells.length + W + g' + m) + 10
      = 1 + (cells.length + (1 + (W + (1 + (g' + (1 + (1 + ((m-1)
          + (1 + (1 + ((List.replicate (m-1) hj ++ Apre g' W cells).length + 2)))))))))))
      from by rw [hlenA]; omega]
  rw [hmain]
  -- 尾部带形对齐
  rw [cfC_cons]
  congr 1
  simp [Apre, uR, List.append_assoc, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.singleton_append, List.replicate_succ, List.nil_append]

/-- **①′ 空块那趟（环终止分支）**：块里没有 `hj`（`pRegionC W g' 0 k d`、`k ≥ 1`）时，
`b3` 首格读到 `hw` ⇒ 不写、直接回墙，带子**逐字不变**、状态 `arm ↦ done`。
这就是「环该停了」的判据 —— 不必另存计数器：**块空 ⇔ `b3` 首格不是 `hj`**。
（`k = 0` 且 `m = 0` 的退化情形（`q'' = 0`）是「一圈都不跑」，与计数无关。） -/
theorem cntTrip_empty_run (W g' k : ℕ) (d : Dir) (cells rest L : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (h1k : 1 ≤ k) :
    cntTripTM.run (2*(cells.length + W + g') + 9)
        ⟨CS.arm, L, hs, cells ++ hm :: (pRegionC W g' 0 k d ++ hz :: rest)⟩
      = ⟨CS.done, L, hs, cells ++ hm :: (pRegionC W g' 0 k d ++ hz :: rest)⟩ := by
  rw [reg_bridge W g' 0 k d rest]
  have hA_sub : hs ∉ (List.replicate g' hw ++ (ho :: (List.replicate W hw
      ++ (hm :: cells.reverse)))) := by
    have hs_ho : (hs : ΓH) ≠ ho := by decide
    have hs_hj : (hs : ΓH) ≠ hj := by decide
    simp [hsc, hs_ho, hs_hj, hs_ne_hm, hs_ne_hw, List.mem_reverse]
  have hAL : (List.replicate g' hw ++ (ho :: (List.replicate W hw
      ++ (hm :: (cells.reverse ++ (hs :: L))))))
      = (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ (hm :: cells.reverse))))
        ++ (hs :: L) := by
    simp [List.append_assoc]
  have e1 : cntTripTM.run 1
      ⟨CS.arm, L, hs, cells ++ hm :: r1 W g' 0 k d rest⟩
      = cfC CS.scan (hs :: L) (cells ++ hm :: r1 W g' 0 k d rest) := by
    rw [show (⟨CS.arm, L, hs, cells ++ hm :: r1 W g' 0 k d rest⟩ : Cfg CS ΓH)
        = cfC CS.arm L (hs :: (cells ++ hm :: r1 W g' 0 k d rest)) from rfl]
    exact s_arm L _
  have e2 : cntTripTM.run cells.length
      (cfC CS.scan (hs :: L) (cells ++ hm :: r1 W g' 0 k d rest))
      = cfC CS.scan (cells.reverse ++ hs :: L) (hm :: r1 W g' 0 k d rest) :=
    walkScan cells hmc (hs :: L) (r1 W g' 0 k d rest)
  have e3 : cntTripTM.run 1
      (cfC CS.scan (cells.reverse ++ hs :: L) (hm :: r1 W g' 0 k d rest))
      = cfC CS.b1 (hm :: (cells.reverse ++ hs :: L)) (r1 W g' 0 k d rest) :=
    s_scan_hm (cells.reverse ++ hs :: L) _
  have e4 : cntTripTM.run W
      (cfC CS.b1 (hm :: (cells.reverse ++ hs :: L)) (r1 W g' 0 k d rest))
      = cfC CS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))
          (ho :: r2 g' 0 k d rest) :=
    repHW CS.b1 (fun L' r => s_b1_hw L' r) W _ ho _ (by decide)
  have e5 : cntTripTM.run 1
      (cfC CS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))
        (ho :: r2 g' 0 k d rest))
      = cfC CS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))
          (r2 g' 0 k d rest) :=
    s_b1_ho (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))) _
  have e6 : cntTripTM.run g'
      (cfC CS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))
        (r2 g' 0 k d rest))
      = cfC CS.b2 (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))))
          (ho :: r3 0 k d rest) :=
    repHW CS.b2 (fun L' r => s_b2_hw L' r) g' _ ho _ (by decide)
  have e7 : cntTripTM.run 1
      (cfC CS.b2 (List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L)))))
        (ho :: r3 0 k d rest))
      = cfC CS.b3 (L7 g' W cells L) (r3 0 k d rest) :=
    s_b2_ho (List.replicate g' hw
      ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ hs :: L))))) _
  have e8 : cntTripTM.run 1 (cfC CS.b3 (L7 g' W cells L) (r3 0 k d rest))
      = cfC CS.back (List.replicate g' hw ++ (ho :: (List.replicate W hw
          ++ (hm :: (cells.reverse ++ (hs :: L))))))
          (ho :: hw :: (List.replicate (k-1) hw ++ (ho :: uR d rest))) := by
    rw [show r3 0 k d rest = List.replicate k hw ++ (ho :: uR d rest) from rfl,
      rep_eq_succ k hw h1k, List.cons_append,
      show L7 g' W cells L = ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw
        ++ (hm :: (cells.reverse ++ (hs :: L)))))) from rfl]
    exact s_b3_hw ho (List.replicate g' hw ++ (ho :: (List.replicate W hw
      ++ (hm :: (cells.reverse ++ (hs :: L)))))) _
  have e9 : cntTripTM.run ((List.replicate g' hw ++ (ho :: (List.replicate W hw
        ++ (hm :: cells.reverse)))).length + 2)
      (cfC CS.back (List.replicate g' hw ++ (ho :: (List.replicate W hw
          ++ (hm :: (cells.reverse ++ (hs :: L))))))
        (ho :: hw :: (List.replicate (k-1) hw ++ (ho :: uR d rest))))
      = cfC CS.done L (hs :: ((List.replicate g' hw ++ (ho :: (List.replicate W hw
          ++ (hm :: cells.reverse)))).reverse
          ++ (ho :: hw :: (List.replicate (k-1) hw ++ (ho :: uR d rest))))) := by
    rw [hAL]
    exact backWalk _ hA_sub ho (by decide) L (hw :: (List.replicate (k-1) hw ++ (ho :: uR d rest)))
  have hmain := chain e1 (chain e2 (chain e3 (chain e4 (chain e5 (chain e6 (chain e7
    (chain e8 e9)))))))
  have hlenA : (List.replicate g' hw ++ (ho :: (List.replicate W hw
      ++ (hm :: cells.reverse)))).length = g' + 1 + W + 1 + cells.length := by
    simp [List.length_append, List.length_replicate]
    omega
  rw [show 2*(cells.length + W + g') + 9
      = 1 + (cells.length + (1 + (W + (1 + (g' + (1 + (1 + ((List.replicate g' hw
          ++ (ho :: (List.replicate W hw ++ (hm :: cells.reverse)))).length + 2))))))))
      from by rw [hlenA]; omega]
  rw [hmain]
  rw [cfC_cons]
  congr 1
  simp [r1, r2, r3, uR, rep_eq_succ k hw h1k, List.append_assoc, List.reverse_append,
    List.reverse_cons, List.reverse_replicate, List.singleton_append, List.replicate_succ,
    List.nil_append]

/-! ## 9. ② 一圈 = 一趟往返 + 一程重排（对每一圈同一形） -/

/-- **② 第 `i` 圈**（`i < q''`，块里还剩 `q''-i ≥ 1` 个 `hj`）：

* 先一趟往返（①，`2*(|cells|+W+g')+2*(q''-i)+10` 步）：左带**逐字不动**、
  块里少一个 `hj` 多一个 `hw`，状态 `arm ↦ done`（`CS` 侧）；
* 再一程 `hw` 重排（`RearmLoop.rearmer_pass_tape`，`2i + 2q' + 10` 步）：
  右带**逐字不动**、左带 `rearmTape i q' (n+q-i) ↦ rearmTape (i+1) q' (n+q-i-1)`。

两段各碰**一半**带子（往返只碰右带、重排只碰左带），所以「交替」在定理层面就是
同一个 `i` 上的两个 `run` 并列 —— 边界（读头在 `hs`）两边都是自己那半的入口形。 -/
theorem cntLoop_round (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (hc : q'' ≤ n + q) (i : ℕ) (hi : i < q'') :
    (cntTripTM.run (2*(cells.length + W + g' + (q''-i)) + 10)
        ⟨CS.arm, rearmTape i q' (n + q - i), hs,
          cells ++ hm :: (pRegionC W g' (q''-i) i d ++ hz :: rest)⟩
      = ⟨CS.done, rearmTape i q' (n + q - i), hs,
          cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩)
    ∧ ((rearmerTM hw).run (2*i + 2*q' + 10)
        ⟨RS.arm, rearmTape i q' (n + q - i), hs,
          cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩
      = ⟨RS.arm, rearmTape (i+1) q' (n + q - i - 1), hs,
          cells ++ hm :: (pRegionC W g' (q''-i-1) (i+1) d ++ hz :: rest)⟩) := by
  have hm1 : 1 ≤ q'' - i := by omega
  refine ⟨?_, ?_⟩
  · exact cntTrip_run W g' (q''-i) i d cells rest (rearmTape i q' (n + q - i)) hmc hsc hm1
  · exact rearmer_pass_tape i q' (n + q - i) (by omega) _

/-! ## 10. ② 收尾：块清空 + 一程 `hz` ⇒ `stateIn`（参数区复原） -/

/-- **收尾**：`q''` 圈之后块里没有 `hj` 了（`pRegionC W g' 0 q'' d = pRegion W g' q'' d`，
参数区**逐字复原**），左带 `rearmTape q'' q' (n+q-q'')`，再跑一程 `hz`
（`RearmLoop.rearmerTM hz`，闭环体的那张 δ 在前 `2q''+2q'+9` 步与 `rearmTM hz` 逐字相同）⇒
`stateIn (n+q-q'') q' q''` —— 正是下一回合的入口形。 -/
theorem cntLoop_exit (n q q' W g' q'' : ℕ) (d : Dir) (cells rest : List ΓH)
    (hq'' : 1 ≤ q'') (hc : q'' ≤ n + q) :
    (rearmerTM hz).run (2*q'' + 2*q' + 9)
        ⟨RS.arm, rearmTape q'' q' (n + q - q''), hs,
          cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩
      = ⟨RS.halt, stateIn (n+q-q'') q' q'', hs,
          cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ := by
  rw [rearmTape_eq]
  rw [RearmLoop.rearmerTM_run_eq hz (Or.inr rfl) q'' q' (List.replicate (n + q - q'') hz) _
    (2*q'' + 2*q' + 9) le_rfl]
  rw [PvsNP.RearmH.rearmTM_run hz (Or.inr rfl) q'' q' (List.replicate (n + q - q'') hz)]
  rw [stateIn_nf]
  simp [List.append_assoc]

/-- 参数区复原（出口带形）：`pRegionC W g' 0 q'' d = pRegion W g' q'' d`。 -/
theorem cntLoop_region_restored (W g' q'' : ℕ) (d : Dir) :
    pRegionC W g' 0 q'' d = PvsNP.UniformStep.pRegion W g' q'' d :=
  pRegionC_zero W g' q'' d

/-! ## 11. ③ 与 `RearmLoop.rearmerTM` 的复合：`seq` + 一条回边、相位隔离 -/

/-- **闭环机**（把两个相位装进一个状态空间 `CS ⊕ RS`）：

* `Sum.inl` 半边 = 本文件 `cntTripTM` 的 δ（往返）；
* `Sum.inr` 半边 = `RearmLoop.rearmerTM w` 的 δ（重排）；
* 两条**交接边**各一格 δ：`Sum.inl CS.done ↦ Sum.inr RS.arm`（交棒）、
  `Sum.inr RS.halt ↦ Sum.inl CS.arm`（回边，`seq` 没有、这是「环」多出的一格）。

`accept = reject = Sum.inr RS.bad`：正常带上永不停机（和 `rearmerTM` 同一取法）。 -/
def cntRearmTM (w : ΓH) : TM (CS ⊕ RS) ΓH where
  start := Sum.inl CS.arm
  accept := Sum.inr RS.bad
  reject := Sum.inr RS.bad
  blank := hz
  inp := inpB
  δ := fun q g =>
    match q with
    | Sum.inl q1 =>
      if q1 = CS.done then (Sum.inr RS.arm, g, Dir.stay)
      else match cδ q1 g with
        | (q', a', dd) => (Sum.inl q', a', dd)
    | Sum.inr q2 =>
      if q2 = RS.halt then (Sum.inl CS.arm, g, Dir.stay)
      else match rδ w q2 g with
        | (q', a', dd) => (Sum.inr q', a', dd)

/-- 交接边（往返 → 重排）：一格 δ、原地不动。 -/
theorem cntRearm_δ_hand (w : ΓH) (g : ΓH) :
    (cntRearmTM w).δ (Sum.inl CS.done) g = (Sum.inr RS.arm, g, Dir.stay) := by
  simp [cntRearmTM]

/-- 回边（重排 → 往返）：一格 δ、原地不动。 -/
theorem cntRearm_δ_back (w : ΓH) (g : ΓH) :
    (cntRearmTM w).δ (Sum.inr RS.halt) g = (Sum.inl CS.arm, g, Dir.stay) := by
  simp [cntRearmTM]

/-- **相位隔离（往返侧）**：`Sum.inl q`（`q ≠ done`）上，闭环机的 δ 就是
`cntTripTM` 的 δ 抬一层 —— 重排机的 δ 在 `Sum.inr` 半边，两边**永不串相**。 -/
theorem cntRearm_δ_inl (w : ΓH) (q : CS) (g : ΓH) (hq : q ≠ CS.done) :
    (cntRearmTM w).δ (Sum.inl q) g
      = (match cδ q g with | (q', a', dd) => (Sum.inl q', a', dd)) := by
  simp [cntRearmTM, hq]

/-- **相位隔离（重排侧）**：`Sum.inr q`（`q ≠ RS.halt`）上，闭环机的 δ 就是
`rδ w` 抬一层。两台的「`arm` 相」读的都是墙 `hs` —— 带子分不出来，**靠 `Sum` 标签分相**。 -/
theorem cntRearm_δ_inr (w : ΓH) (q : RS) (g : ΓH) (hq : q ≠ RS.halt) :
    (cntRearmTM w).δ (Sum.inr q) g
      = (match rδ w q g with | (q', a', dd) => (Sum.inr q', a', dd)) := by
  simp [cntRearmTM, hq]

/-- `seq` 版复合机：`cntTripTM ▸ rearmerTM`（只一条交接边，没有回边）。 -/
def ctlTripSeq (w : ΓH) : TM (CS ⊕ RS) ΓH := cntTripTM.seq (rearmerTM w)

/-- **`seq` 版本的接棒**：`TM.seq cntTripTM (rearmerTM w)` 在 `Sum.inl CS.done`
上一步落到 `Sum.inr RS.arm`（与 `cntRearm_δ_hand` 同一格；`seq` 只给这一条边）。 -/
theorem cntTrip_seq_hand (w : ΓH) (g : ΓH) :
    (ctlTripSeq w).δ (Sum.inl CS.done) g = (Sum.inr RS.arm, g, Dir.stay) := by
  simp [ctlTripSeq, TM.seq, cntTripTM, rearmerTM, cδ]

/-! ### ③ 的结账（还差什么）

* `cntLoop_round` 把「一圈」写成**两个并列的 `run`**（往返 + 重排），
  `cntLoop_exit` 给收尾。要写成**一台机一口气**跑 `q''` 圈，还差一族
  cntTrip_nh（与 `RearmLoop.rearmerTM_nh` 同形的「沿途不停机」），
  有了它就能用 `SeqTM.seq_run_append` / `cntRearm_δ_inl` / `cntRearm_δ_back`
  把 `2q''` 段串成一条 `run`，步数账就是
  `Σ_{i<q''} (2*(|cells|+W+g'+q''-i) + 10 + 2i + 2q' + 10) + (2q''+2q'+9)`。
* 相位隔离的**实质**不是 δ 的写法，而是两条「半边不动」定理：
  `cntTrip_run` 的左带 `L` 逐字不动、`rearmer_pass_tape` 的右带 `R` 逐字不动
  —— 两个相位在带子层面各自封闭，交替才不需要任何「保存/恢复」步骤。
-/

end RearmCountLoop
end PvsNP
