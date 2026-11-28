import PvsNP.MarkPreH

/-!
# 标块机的两个位移相（`WalkPosH`）：从墙走到块首 / 从块尾走回墙

`MarkPreH` 的标块趟（`markVerify_run`）从「已就位」配置起：读头已经在计数块首格 `hw` 上，
参数区两段 `hw^W`、`hw^g'` 已经落在**左带**（最近优先）。缺的是两段位移：

```
[墙 hs] --右行--> [块首 hw]  --标块--> [块尾 ho] --左行（顺手复原）--> [墙 hs]
```

本文件造一台把三段串起来的机 `wpTM`（状态类型 `WS`，`mk : MS → WS` 把 `MarkPreH` 的
`markTM` 原样嵌在内侧），并给出：

| 定理 | 动作 | 步数 |
|---|---|---|
| `walkToBlock_run` | 墙 → 右行穿 `cells`、过 `hm`、跳两段 `hw` 块 → 停在块首 `hw`（就位形，最后 1 步 `arm` 是「决定」步） | `\|cells\| + W + g' + 5` |
| `markVerify_wp` | 就位形 → 标块 `hw^q'' ↦ hj^q''`（与 `MarkPreH.markVerify_run` 逐字同带） | `q'' + 1` |
| `walkBack_run` | 块尾 `ho` → 左行、顺手把 `hj^q''` 复原成 `hw^q''` → 回墙 `hs` | `\|cells\| + W + g' + q'' + 6` |
| `wallRoundTrip_run` | 上面三段 `run_add` 串成一条：从墙出发、跑完标块（标完顺手复原）再回墙 | 三段之和 |

出口带形逐字是 `cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)`，按
`RearmCountLoop.pRegionC_zero` 就是 `pRegion W g' q'' d` —— 即 `RearmCountLoop.cntTrip_run`
的入口带形（`RearmCountLoop` 的计数往返、以及 `RearmLoopFull.rearmLoopFull_run` 的入口前置）。

方向对得上：`pRegion` 的物理次序是 `hw^W | ho | hw^g' | ho | 块`，右行穿过去后最近优先的
左带就是 `ho :: hw^g' ++ ho :: hw^W ++ …`（见 `readyLeft`）；左行走回来时按**镜像**顺序
复原（`hj^q'' ↦ hw^q''`，与 `MarkPreH.markRestore_run` 同一净效果，方向相反）。

零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace WalkPosH

open PvsNP.HeadTM3
open PvsNP.RearmCount
open PvsNP.MarkPreH
open PvsNP.RearmCountLoop

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 0. 状态表与机器 -/

/-- 闭环标块机（一台机跑完三个位移相 + 标块 + 复原）：

| 状态 | 含义 |
|---|---|
| `scan` | 右行扫 `cells`，撞 `hm` 转 `b1` |
| `b1` | 右行穿第一段 `hw^W`，撞 `ho` 转 `b2` |
| `b2` | 右行穿第二段 `hw^g'`，撞 `ho` 转 `arm` |
| `arm` | **决定**步：原地一步交棒给标块相（`mk MS.go`） |
| `mk m` | `markTM` 原样（`hw ↦ hj` 右行；撞非 `hw` 转 `unm0`） |
| `unm0` | 转身步：左移一格（从块尾的 `ho` 落到块尾 `hj`） |
| `unm` | 左行复原 `hj ↦ hw`，撞非 `hj` 转 `back` |
| `back` | 左行回墙，撞 `hs` 停机 |
| `done` | 接受 = 拒绝 = 停机 |
-/
inductive WS
  | scan | b1 | b2 | arm
  | mk : MS → WS
  | unm0 | unm
  | back
  | done
  deriving DecidableEq, Repr

/-- 转移表。三段右行都「原样写回、右移」，只在各自的分隔符号上换相；
`mk` 相与 `MarkPreH.markTM` 逐字一致（`hw ↦ hj` 右移），只是「撞非 `hw`」时转 `unm0`
（标完顺手复原）而不是停机。 -/
def wδ : WS → ΓH → WS × ΓH × Dir
  | .scan, g => if g = hm then (.b1, g, Dir.right) else (.scan, g, Dir.right)
  | .b1, g => if g = ho then (.b2, g, Dir.right) else (.b1, g, Dir.right)
  | .b2, g => if g = ho then (.arm, g, Dir.right) else (.b2, g, Dir.right)
  | .arm, g => (.mk MS.go, g, Dir.stay)
  | .mk MS.go, g => if g = hw then (.mk MS.go, hj, Dir.right) else (.unm0, g, Dir.stay)
  | .mk MS.done, g => (.unm0, g, Dir.stay)
  | .unm0, g => (.unm, g, Dir.left)
  | .unm, g => if g = hj then (.unm, hw, Dir.left) else (.back, g, Dir.stay)
  | .back, g => if g = hs then (.done, g, Dir.stay) else (.back, g, Dir.left)
  | .done, g => (.done, g, Dir.stay)

/-- 闭环标块机。空白 = `hz`、输入符号 = `hw`、接受 = 拒绝 = `done`（停态）。 -/
def wpTM : TM WS ΓH where
  start := .scan
  accept := .done
  reject := .done
  blank := hz
  inp := inpB
  δ := wδ

/-- 带上「读头 + 右带」的展开形（与 `RearmCountLoop.cfC` 同款）。 -/
def cfW (q : WS) (L : List ΓH) : List ΓH → Cfg WS ΓH
  | [] => ⟨q, L, hz, []⟩
  | a :: t => ⟨q, L, a, t⟩

theorem cfW_nil (q : WS) (L : List ΓH) : cfW q L [] = ⟨q, L, hz, []⟩ := rfl

theorem cfW_cons (q : WS) (L : List ΓH) (a : ΓH) (t : List ΓH) :
    cfW q L (a :: t) = ⟨q, L, a, t⟩ := rfl

/-! ## 1. 单步 -/

/-- `run 1 = step`（`run` 的 `n+1` 分支直接是 `run n (step ·)`）。 -/
theorem run_one (c : Cfg WS ΓH) : wpTM.run 1 c = wpTM.step c := rfl

/-- 任意状态单步（本文件通用件，`done` 之外都不停机）。 -/
theorem stepW (q q' : WS) (a a' : ΓH) (dd : Dir)
    (hA : q ≠ WS.done) (hδ : wpTM.δ q a = (q', a', dd)) (L r : List ΓH) :
    wpTM.run 1 ⟨q, L, a, r⟩ = wpTM.move q' L a' r dd := by
  have hh : ¬ wpTM.halted ⟨q, L, a, r⟩ := by
    show ¬(q = WS.done ∨ q = WS.done)
    simp [hA]
  have hstep : wpTM.step ⟨q, L, a, r⟩ = wpTM.move q' L a' r dd := by
    unfold TM.step
    rw [if_neg hh, hδ]
  rw [run_one, hstep]

theorem d_scan_hm : wpTM.δ WS.scan hm = (WS.b1, hm, Dir.right) := by
  simp [wpTM, wδ]

theorem d_scan_other (g : ΓH) (h : g ≠ hm) :
    wpTM.δ WS.scan g = (WS.scan, g, Dir.right) := by
  simp [wpTM, wδ, h]

theorem d_b1_hw : wpTM.δ WS.b1 hw = (WS.b1, hw, Dir.right) := by
  decide

theorem d_b1_ho : wpTM.δ WS.b1 ho = (WS.b2, ho, Dir.right) := by
  decide

theorem d_b2_hw : wpTM.δ WS.b2 hw = (WS.b2, hw, Dir.right) := by
  decide

theorem d_b2_ho : wpTM.δ WS.b2 ho = (WS.arm, ho, Dir.right) := by
  decide

theorem d_arm (g : ΓH) : wpTM.δ WS.arm g = (WS.mk MS.go, g, Dir.stay) := by
  simp [wpTM, wδ]

theorem d_mk_hw : wpTM.δ (WS.mk MS.go) hw = (WS.mk MS.go, hj, Dir.right) := by
  simp [wpTM, wδ]

theorem d_mk_stop (g : ΓH) (h : g ≠ hw) :
    wpTM.δ (WS.mk MS.go) g = (WS.unm0, g, Dir.stay) := by
  simp [wpTM, wδ, h]

theorem d_unm0 (g : ΓH) : wpTM.δ WS.unm0 g = (WS.unm, g, Dir.left) := by
  simp [wpTM, wδ]

theorem d_unm_hj : wpTM.δ WS.unm hj = (WS.unm, hw, Dir.left) := by
  decide

theorem d_unm_other (g : ΓH) (h : g ≠ hj) :
    wpTM.δ WS.unm g = (WS.back, g, Dir.stay) := by
  simp [wpTM, wδ, h]

theorem d_back_hs : wpTM.δ WS.back hs = (WS.done, hs, Dir.stay) := by
  decide

theorem d_back_other (g : ΓH) (h : g ≠ hs) :
    wpTM.δ WS.back g = (WS.back, g, Dir.left) := by
  simp [wpTM, wδ, h]

/-! ### 单步形态（`cfW` 形） -/

theorem s_scan_other (g : ΓH) (h : g ≠ hm) (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.scan L (g :: t)) = cfW WS.scan (g :: L) t := by
  rw [show cfW WS.scan L (g :: t) = ⟨WS.scan, L, g, t⟩ from rfl,
    stepW WS.scan WS.scan g g Dir.right (by decide) (d_scan_other g h) L t]
  cases t <;> rfl

theorem s_scan_hm (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.scan L (hm :: t)) = cfW WS.b1 (hm :: L) t := by
  rw [show cfW WS.scan L (hm :: t) = ⟨WS.scan, L, hm, t⟩ from rfl,
    stepW WS.scan WS.b1 hm hm Dir.right (by decide) d_scan_hm L t]
  cases t <;> rfl

theorem s_b1_hw (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.b1 L (hw :: t)) = cfW WS.b1 (hw :: L) t := by
  rw [show cfW WS.b1 L (hw :: t) = ⟨WS.b1, L, hw, t⟩ from rfl,
    stepW WS.b1 WS.b1 hw hw Dir.right (by decide) d_b1_hw L t]
  cases t <;> rfl

theorem s_b1_ho (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.b1 L (ho :: t)) = cfW WS.b2 (ho :: L) t := by
  rw [show cfW WS.b1 L (ho :: t) = ⟨WS.b1, L, ho, t⟩ from rfl,
    stepW WS.b1 WS.b2 ho ho Dir.right (by decide) d_b1_ho L t]
  cases t <;> rfl

theorem s_b2_hw (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.b2 L (hw :: t)) = cfW WS.b2 (hw :: L) t := by
  rw [show cfW WS.b2 L (hw :: t) = ⟨WS.b2, L, hw, t⟩ from rfl,
    stepW WS.b2 WS.b2 hw hw Dir.right (by decide) d_b2_hw L t]
  cases t <;> rfl

theorem s_b2_ho (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.b2 L (ho :: t)) = cfW WS.arm (ho :: L) t := by
  rw [show cfW WS.b2 L (ho :: t) = ⟨WS.b2, L, ho, t⟩ from rfl,
    stepW WS.b2 WS.arm ho ho Dir.right (by decide) d_b2_ho L t]
  cases t <;> rfl

theorem s_arm (g : ΓH) (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.arm L (g :: t)) = cfW (WS.mk MS.go) L (g :: t) := by
  rw [show cfW WS.arm L (g :: t) = ⟨WS.arm, L, g, t⟩ from rfl,
    stepW WS.arm (WS.mk MS.go) g g Dir.stay (by decide) (d_arm g) L t]
  rfl

theorem s_mk_hw (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW (WS.mk MS.go) L (hw :: t)) = cfW (WS.mk MS.go) (hj :: L) t := by
  rw [show cfW (WS.mk MS.go) L (hw :: t) = ⟨WS.mk MS.go, L, hw, t⟩ from rfl,
    stepW (WS.mk MS.go) (WS.mk MS.go) hw hj Dir.right (by decide) d_mk_hw L t]
  cases t <;> rfl

theorem s_mk_stop (g : ΓH) (h : g ≠ hw) (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW (WS.mk MS.go) L (g :: t)) = cfW WS.unm0 L (g :: t) := by
  rw [show cfW (WS.mk MS.go) L (g :: t) = ⟨WS.mk MS.go, L, g, t⟩ from rfl,
    stepW (WS.mk MS.go) WS.unm0 g g Dir.stay (by decide) (d_mk_stop g h) L t]
  rfl

theorem s_unm0 (b : ΓH) (L : List ΓH) (g : ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.unm0 (b :: L) (g :: t)) = cfW WS.unm L (b :: g :: t) := by
  rw [show cfW WS.unm0 (b :: L) (g :: t) = ⟨WS.unm0, b :: L, g, t⟩ from rfl,
    stepW WS.unm0 WS.unm g g Dir.left (by decide) (d_unm0 g) (b :: L) t]
  rfl

theorem s_unm_hj (b : ΓH) (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.unm (b :: L) (hj :: t)) = cfW WS.unm L (b :: hw :: t) := by
  rw [show cfW WS.unm (b :: L) (hj :: t) = ⟨WS.unm, b :: L, hj, t⟩ from rfl,
    stepW WS.unm WS.unm hj hw Dir.left (by decide) d_unm_hj (b :: L) t]
  rfl

theorem s_unm_other (g : ΓH) (h : g ≠ hj) (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.unm L (g :: t)) = cfW WS.back L (g :: t) := by
  rw [show cfW WS.unm L (g :: t) = ⟨WS.unm, L, g, t⟩ from rfl,
    stepW WS.unm WS.back g g Dir.stay (by decide) (d_unm_other g h) L t]
  rfl

theorem s_back_other (g : ΓH) (h : g ≠ hs) (b : ΓH) (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.back (b :: L) (g :: t)) = cfW WS.back L (b :: g :: t) := by
  rw [show cfW WS.back (b :: L) (g :: t) = ⟨WS.back, b :: L, g, t⟩ from rfl,
    stepW WS.back WS.back g g Dir.left (by decide) (d_back_other g h) (b :: L) t]
  rfl

theorem s_back_hs (L : List ΓH) (t : List ΓH) :
    wpTM.run 1 (cfW WS.back L (hs :: t)) = cfW WS.done L (hs :: t) := by
  rw [show cfW WS.back L (hs :: t) = ⟨WS.back, L, hs, t⟩ from rfl,
    stepW WS.back WS.done hs hs Dir.stay (by decide) d_back_hs L t]
  rfl

/-! ## 2. 行走引理 -/

theorem hm_ne_hs : hm ≠ hs := by decide

theorem hs_ne_hm : hs ≠ hm := fun h => hm_ne_hs h.symm

theorem ho_ne_hj : ho ≠ hj := by decide

theorem ho_ne_hs : ho ≠ hs := by decide

theorem hw_ne_hj : hw ≠ hj := by decide

theorem hj_ne_hw : hj ≠ hw := fun h => hw_ne_hj h.symm

/-- `x^n` 与紧跟的一格 `x` 换到队首（`x^(n+1)`）。 -/
theorem rep_step (n : ℕ) (a : ΓH) (t : List ΓH) :
    List.replicate n a ++ a :: t = List.replicate (n + 1) a ++ t := by
  rw [List.replicate_succ, List.cons_append, rep_cons_swap]

/-- 扫过一段不含 `hm` 的任意表（`cells`）：`|A| + 1` 步（先吃掉读头那一格 `x`），
读头落到 `hm` 上。 -/
theorem walkScan (A : List ΓH) (hA : hm ∉ A) (L : List ΓH) (x : ΓH) (hx : x ≠ hm)
    (t : List ΓH) :
    wpTM.run (A.length + 1) (cfW WS.scan L (x :: (A ++ hm :: t)))
      = cfW WS.scan (A.reverse ++ (x :: L)) (hm :: t) := by
  induction A generalizing L x t with
  | nil => exact s_scan_other x hx L (hm :: t)
  | cons b A' ih =>
    have hb : b ≠ hm := fun h => hA (by simp [h])
    have hA' : hm ∉ A' := fun h => hA (by simp [h])
    rw [show (b :: A') ++ hm :: t = b :: (A' ++ hm :: t) from rfl,
      show (b :: A').length + 1 = 1 + (A'.length + 1) from by
        rw [List.length_cons]; omega,
      TM.run_add, s_scan_other x hx L (b :: (A' ++ hm :: t)),
      ih hA' (x :: L) b hb t]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- 扫过一元 `hw^N`（撞到 `a ≠ hw` 停），供 `b1`/`b2` 用。 -/
theorem repHW (q : WS)
    (hstep : ∀ (L' : List ΓH) (r : List ΓH),
      wpTM.run 1 (cfW q L' (hw :: r)) = cfW q (hw :: L') r) :
    ∀ (N : ℕ) (L : List ΓH) (a : ΓH) (t : List ΓH), a ≠ hw →
      wpTM.run N (cfW q L (List.replicate N hw ++ a :: t))
        = cfW q (List.replicate N hw ++ L) (a :: t) := by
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

/-- 左行 `N` 步把 `hj` 块原地写回 `hw`（`hj^N ↦ hw^N`，读头落到左边那格）。 -/
theorem unm_restore (N : ℕ) (a : ΓH) (L : List ΓH) (t : List ΓH) :
    wpTM.run (N + 1) ⟨WS.unm, List.replicate N hj ++ (a :: L), hj, t⟩
      = ⟨WS.unm, L, a, List.replicate (N + 1) hw ++ t⟩ := by
  induction N generalizing L t with
  | zero =>
    show wpTM.run 1 ⟨WS.unm, a :: L, hj, t⟩ = ⟨WS.unm, L, a, hw :: t⟩
    exact s_unm_hj a L t
  | succ k ih =>
    have hstep : wpTM.run 1 ⟨WS.unm, List.replicate (k+1) hj ++ (a :: L), hj, t⟩
        = ⟨WS.unm, List.replicate k hj ++ (a :: L), hj, hw :: t⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact s_unm_hj hj (List.replicate k hj ++ (a :: L)) t
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep,
      ih L (hw :: t)]
    congr 1
    rw [show 1 + (k + 1) = k + 1 + 1 from by omega]
    exact rep_step (k + 1) hw t

/-- 左行回墙：从任意 `a0` 左行穿过 `A`，撞 `hs` 停（`|A| + 2` 步）。 -/
theorem backWalk (A : List ΓH) (hA : hs ∉ A) (a0 : ΓH) (ha0 : a0 ≠ hs)
    (L t : List ΓH) :
    wpTM.run (A.length + 2) (cfW WS.back (A ++ hs :: L) (a0 :: t))
      = cfW WS.done L (hs :: (A.reverse ++ a0 :: t)) := by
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

/-! ## 3. 标块相（`mk`）：`MarkPreH.mark_run_block` 的同构（撞非 `hw` 转 `unm0`） -/

theorem mk_run_block : ∀ (B : List ΓH) (L : List ΓH) (g : ΓH) (R : List ΓH),
    (∀ x ∈ B, x = hw) → g ≠ hw →
    wpTM.run (B.length + 2) (cfW (WS.mk MS.go) L (hw :: (B ++ g :: R)))
      = cfW WS.unm0 (List.replicate B.length hj ++ hj :: L) (g :: R) := by
  intro B
  induction B with
  | nil =>
    intro L g R _ hg
    rw [show ([] : List ΓH).length + 2 = 1 + 1 from rfl, TM.run_add,
      show hw :: ([] ++ g :: R) = hw :: (g :: R) from rfl,
      s_mk_hw L (g :: R)]
    exact s_mk_stop g hg (hj :: L) R
  | cons b Bs ih =>
    intro L g R hB hg
    have hb : b = hw := hB b (by simp)
    have hBs : ∀ x ∈ Bs, x = hw := fun x hx => hB x (by simp [hx])
    subst hb
    rw [show (hw :: Bs) ++ g :: R = hw :: (Bs ++ g :: R) from rfl]
    have hstep : wpTM.run 1 (cfW (WS.mk MS.go) L (hw :: (hw :: (Bs ++ g :: R))))
        = cfW (WS.mk MS.go) (hj :: L) (hw :: (Bs ++ g :: R)) :=
      s_mk_hw L (hw :: (Bs ++ g :: R))
    rw [show (hw :: Bs).length + 2 = 1 + (Bs.length + 2) from by
      rw [List.length_cons]; omega, TM.run_add, hstep]
    rw [ih (hj :: L) g R hBs hg]
    rw [show (hw :: Bs).length = Bs.length + 1 from by rw [List.length_cons]]
    rw [rep_step Bs.length hj (hj :: L)]

/-- **标块（`q'' ≥ 1`）**：块 `hw^q''`（含读头那一格）⇒ `hj^q''`，`q'' + 1` 步，
块长不变；出口读头停在块尾的 `ho` 上，状态已转 `unm0`（下一步就转身复原）。 -/
theorem markVerify_wp (q'' : ℕ) (L T : List ΓH) (hq : 1 ≤ q'') :
    wpTM.run (q'' + 1) ⟨WS.mk MS.go, L, hw, List.replicate (q'' - 1) hw ++ ho :: T⟩
      = ⟨WS.unm0, List.replicate q'' hj ++ L, ho, T⟩ := by
  have hB : ∀ x ∈ List.replicate (q'' - 1) hw, x = hw :=
    fun _ hx => List.eq_of_mem_replicate hx
  have h : wpTM.run ((q'' - 1) + 2)
      ⟨WS.mk MS.go, L, hw, List.replicate (q'' - 1) hw ++ ho :: T⟩
      = ⟨WS.unm0, List.replicate (q'' - 1) hj ++ hj :: L, ho, T⟩ := by
    have hb := mk_run_block (List.replicate (q'' - 1) hw) L ho T hB MarkPreH.ho_ne_hw
    rw [List.length_replicate] at hb
    exact hb
  rw [show q'' + 1 = (q'' - 1) + 2 from by omega, h]
  have hq' : q'' = q'' - 1 + 1 := by omega
  rw [hq', List.replicate_succ', List.append_assoc]
  rfl

/-- 与 `MarkPreH.markVerify_run` **逐字同带**：两条 `run` 的左带 / 读头 / 右带完全相同
（只有状态标签不同：`mk MS.done ↔ MS.done`）。这就是「同一趟标块」的桥。 -/
theorem markVerify_wp_agrees (q'' : ℕ) (L T : List ΓH) (hq : 1 ≤ q'') :
    (wpTM.run (q'' + 1) ⟨WS.mk MS.go, L, hw, List.replicate (q'' - 1) hw ++ ho :: T⟩).left
        = (markTM.run (q'' + 1) ⟨MS.go, L, hw, List.replicate (q'' - 1) hw ++ ho :: T⟩).left
      ∧ (wpTM.run (q'' + 1) ⟨WS.mk MS.go, L, hw, List.replicate (q'' - 1) hw ++ ho :: T⟩).head
        = (markTM.run (q'' + 1) ⟨MS.go, L, hw, List.replicate (q'' - 1) hw ++ ho :: T⟩).head
      ∧ (wpTM.run (q'' + 1) ⟨WS.mk MS.go, L, hw, List.replicate (q'' - 1) hw ++ ho :: T⟩).right
        = (markTM.run (q'' + 1) ⟨MS.go, L, hw, List.replicate (q'' - 1) hw ++ ho :: T⟩).right :=
  ⟨by rw [markVerify_wp q'' L T hq, MarkPreH.markVerify_run q'' L T hq],
   by rw [markVerify_wp q'' L T hq, MarkPreH.markVerify_run q'' L T hq],
   by rw [markVerify_wp q'' L T hq, MarkPreH.markVerify_run q'' L T hq]⟩

/-- 与 `MarkPreH.markRestore_run` **同一净效果**（方向相反）：两趟都把 `hj^q''` 复原成
`hw^q''`。左带侧（`MarkPreH` 的行进方向）与右带侧（本机的行进方向）给出同一个
`replicate q'' hw`。 -/
theorem restore_agrees (q'' : ℕ) (L T : List ΓH) (hq : 1 ≤ q'') :
    (wpTM.run q'' ⟨WS.unm, List.replicate (q'' - 1) hj ++ (ho :: L), hj, ho :: T⟩).right
      = (unmarkTM.run (q'' + 1) ⟨MS.go, [], hj, List.replicate (q'' - 1) hj ++ ho :: T⟩).left
        ++ (ho :: T) := by
  have h : wpTM.run (q'' - 1 + 1)
      ⟨WS.unm, List.replicate (q'' - 1) hj ++ (ho :: L), hj, ho :: T⟩
      = ⟨WS.unm, L, ho, List.replicate (q'' - 1 + 1) hw ++ (ho :: T)⟩ :=
    unm_restore (q'' - 1) ho L (ho :: T)
  rw [show q'' - 1 + 1 = q'' from by omega] at h
  rw [h, MarkPreH.markRestore_run q'' [] T hq]
  simp

/-! ## 4. ① 从墙走到块首（就位形） -/

/-- 就位形的左带前缀（最近优先）：`ho :: hw^g' ++ ho :: hw^W ++ hm :: cells^rev`
（即右行穿过 `cells, hm, hw^W, ho, hw^g', ho` 后的左带）。 -/
abbrev readyLeft (W g' : ℕ) (cells : List ΓH) (L : List ΓH) : List ΓH :=
  ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ L)))))

/-- **① `walkToBlock_run`**：从墙 `hs` 出发，右行穿 `cells`、过 `hm`、跳参数区前两段
`hw^W ho hw^g' ho`，停在计数块首格 `hw` 上（「已就位」：左带 `readyLeft`）。
步数 `|cells| + W + g' + 5`，其中最后 1 步是 `arm` 的**决定**步（原地交棒给标块相）。 -/
theorem walkToBlock_run (W g' : ℕ) (cells T L : List ΓH) (hmc : hm ∉ cells) :
    wpTM.run (cells.length + W + g' + 5)
      ⟨WS.scan, L, hs,
        cells ++ hm :: (List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho :: hw :: T))⟩
      = ⟨WS.mk MS.go, readyLeft W g' cells (hs :: L), hw, T⟩ := by
  set REST := List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho :: hw :: T) with hREST
  have h1 : wpTM.run (cells.length + 1) (cfW WS.scan L (hs :: (cells ++ hm :: REST)))
      = cfW WS.scan (cells.reverse ++ (hs :: L)) (hm :: REST) :=
    walkScan cells hmc L hs hs_ne_hm REST
  have h2 : wpTM.run 1 (cfW WS.scan (cells.reverse ++ (hs :: L)) (hm :: REST))
      = cfW WS.b1 (hm :: (cells.reverse ++ (hs :: L))) REST := s_scan_hm _ _
  have h3 : wpTM.run W (cfW WS.b1 (hm :: (cells.reverse ++ (hs :: L))) REST)
      = cfW WS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ (hs :: L))))
          (ho :: (List.replicate g' hw ++ ho :: hw :: T)) :=
    repHW WS.b1 s_b1_hw W _ ho _ MarkPreH.ho_ne_hw
  have h4 : wpTM.run 1
      (cfW WS.b1 (List.replicate W hw ++ (hm :: (cells.reverse ++ (hs :: L))))
        (ho :: (List.replicate g' hw ++ ho :: hw :: T)))
      = cfW WS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ (hs :: L)))))
          (List.replicate g' hw ++ ho :: hw :: T) := s_b1_ho _ _
  have h5 : wpTM.run g'
      (cfW WS.b2 (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ (hs :: L)))))
        (List.replicate g' hw ++ ho :: hw :: T))
      = cfW WS.b2 (List.replicate g' hw ++
          (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ (hs :: L))))))
          (ho :: hw :: T) :=
    repHW WS.b2 s_b2_hw g' _ ho _ MarkPreH.ho_ne_hw
  have h6 : wpTM.run 1
      (cfW WS.b2 (List.replicate g' hw ++
        (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ (hs :: L))))))
        (ho :: hw :: T))
      = cfW WS.arm (ho :: (List.replicate g' hw ++
          (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ (hs :: L)))))))
          (hw :: T) := s_b2_ho _ _
  have h7 : wpTM.run 1
      (cfW WS.arm (ho :: (List.replicate g' hw ++
        (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ (hs :: L)))))))
        (hw :: T))
      = ⟨WS.mk MS.go, readyLeft W g' cells (hs :: L), hw, T⟩ := s_arm hw _ T
  rw [show (⟨WS.scan, L, hs, cells ++ hm :: REST⟩ : Cfg WS ΓH)
      = cfW WS.scan L (hs :: (cells ++ hm :: REST)) from rfl,
    show cells.length + W + g' + 5
      = (cells.length + 1) + (1 + (W + (1 + (g' + (1 + 1))))) from by omega,
    TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4,
    TM.run_add, h5, TM.run_add, h6, h7]

/-! ## 5. ② 从块尾走回墙（顺手复原） -/

/-- **② `walkBack_run`**：从标块后的块尾 `ho`（左带 `hj^q'' ++ readyLeft`）出发，
一步转身，左行把 `hj^q''` 复原成 `hw^q''`，再一路左行穿参数区前两段、`hm`、`cells`，
撞 `hs` 停。步数 `|cells| + W + g' + q'' + 6`。
出口带形逐字是 `cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)`（= 复原后的参数区）。 -/
theorem walkBack_run (W g' q'' : ℕ) (d : Dir) (cells rest L : List ΓH)
    (hsc : hs ∉ cells) (hq : 1 ≤ q'') :
    wpTM.run (cells.length + W + g' + q'' + 6)
      ⟨WS.unm0, List.replicate q'' hj ++ readyLeft W g' cells (hs :: L), ho,
        PvsNP.UniformStep.dblk d ++ hz :: rest⟩
      = ⟨WS.done, L, hs, cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ := by
  set R0 := PvsNP.UniformStep.dblk d ++ hz :: rest with hR0
  set LM := List.replicate g' hw ++
    (ho :: (List.replicate W hw ++ (hm :: (cells.reverse ++ (hs :: L))))) with hLM
  -- (i) 转身：块尾 `ho` → 左移到块尾 `hj`
  have h1 : wpTM.run 1
      ⟨WS.unm0, List.replicate q'' hj ++ readyLeft W g' cells (hs :: L), ho, R0⟩
      = ⟨WS.unm, List.replicate (q'' - 1) hj ++ readyLeft W g' cells (hs :: L), hj,
          ho :: R0⟩ := by
    rw [rep_eq_succ q'' hj hq]
    exact s_unm0 hj _ ho R0
  -- (ii) 复原：`hj^q'' ↦ hw^q''`（左行）
  have h2 : wpTM.run q''
      ⟨WS.unm, List.replicate (q'' - 1) hj ++ readyLeft W g' cells (hs :: L), hj, ho :: R0⟩
      = ⟨WS.unm, LM, ho, List.replicate q'' hw ++ (ho :: R0)⟩ := by
    have h : wpTM.run q''
        ⟨WS.unm, List.replicate (q'' - 1) hj ++ (ho :: LM), hj, ho :: R0⟩
        = ⟨WS.unm, LM, ho, List.replicate q'' hw ++ (ho :: R0)⟩ := by
      have hh := unm_restore (q'' - 1) ho LM (ho :: R0)
      rw [show q'' - 1 + 1 = q'' from by omega] at hh
      exact hh
    rw [show readyLeft W g' cells (hs :: L) = ho :: LM from rfl]
    exact h
  -- (iii) 撞非 `hj`：转 `back`（原地）
  have h3 : wpTM.run 1 ⟨WS.unm, LM, ho, List.replicate q'' hw ++ (ho :: R0)⟩
      = ⟨WS.back, LM, ho, List.replicate q'' hw ++ (ho :: R0)⟩ :=
    s_unm_other ho ho_ne_hj LM _
  -- (iv) 左行回墙
  set Apre := List.replicate g' hw ++ (ho :: (List.replicate W hw ++ (hm :: cells.reverse)))
    with hApre
  have hLMeq : LM = Apre ++ hs :: L := by
    rw [hLM, hApre]; simp [List.append_assoc]
  have hA : hs ∉ Apre := by
    rw [hApre]
    simp [hsc, show hs ≠ ho from by decide, show hs ≠ hm from by decide,
      show hs ≠ hw from by decide]
  have h4 : wpTM.run (Apre.length + 2) ⟨WS.back, Apre ++ hs :: L, ho,
      List.replicate q'' hw ++ (ho :: R0)⟩
      = ⟨WS.done, L, hs, Apre.reverse ++ ho :: (List.replicate q'' hw ++ (ho :: R0))⟩ :=
    backWalk Apre hA ho ho_ne_hs L _
  rw [show (⟨WS.unm0, List.replicate q'' hj ++ readyLeft W g' cells (hs :: L), ho, R0⟩
        : Cfg WS ΓH) = ⟨WS.unm0, List.replicate q'' hj ++ readyLeft W g' cells (hs :: L), ho, R0⟩
      from rfl,
    show cells.length + W + g' + q'' + 6
      = 1 + (q'' + (1 + (Apre.length + 2))) from by
        rw [hApre]; simp [List.length_append, List.length_replicate]; omega,
    TM.run_add, h1, TM.run_add, h2, TM.run_add, h3,
    show LM = Apre ++ hs :: L from hLMeq, h4]
  rw [hApre]
  simp only [List.append_assoc, List.cons_append, List.reverse_append,
    List.reverse_replicate, List.reverse_cons,
    List.reverse_reverse, pRegionC, List.replicate_zero, List.nil_append,
    List.append_nil, hR0]

/-! ## 6. ③ 全流程：从墙出发、跑完标块（含复原）、再回墙 -/

/-- **③ `wallRoundTrip_run`**：`walkToBlock_run` + `markVerify_wp` + `walkBack_run`
三段 `run_add` 串成一条。入口 = 计数往返（`RearmCountLoop.cntTrip_run`）的入口带形，
出口 = 参数区逐字复原后的同形（`pRegionC W g' 0 q'' d = pRegion W g' q'' d`），
所以这就是 `rearmLoop` / 下一圈读数的**入口前置**：从墙出发、跑完标块再回墙，
带子（除读数侧的状态外）原地不动。 -/
theorem wallRoundTrip_run (W g' q'' : ℕ) (d : Dir) (cells rest L : List ΓH)
    (hmc : hm ∉ cells) (hsc : hs ∉ cells) (hq : 1 ≤ q'') :
    wpTM.run ((cells.length + W + g' + 5) + (q'' + 1) + (cells.length + W + g' + q'' + 6))
      ⟨WS.scan, L, hs,
        cells ++ hm :: (List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho ::
          (List.replicate q'' hw ++ ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest))))⟩
      = ⟨WS.done, L, hs, cells ++ hm :: (pRegionC W g' 0 q'' d ++ hz :: rest)⟩ := by
  have h1 : wpTM.run (cells.length + W + g' + 5)
      ⟨WS.scan, L, hs,
        cells ++ hm :: (List.replicate W hw ++ ho :: (List.replicate g' hw ++ ho ::
          (List.replicate q'' hw ++ ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest))))⟩
      = ⟨WS.mk MS.go, readyLeft W g' cells (hs :: L), hw,
          List.replicate (q'' - 1) hw ++ ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest)⟩ := by
    rw [show List.replicate q'' hw = hw :: List.replicate (q'' - 1) hw from
      rep_eq_succ q'' hw hq]
    exact walkToBlock_run W g' cells
      (List.replicate (q'' - 1) hw ++ ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest)) L hmc
  have h2 : wpTM.run (q'' + 1)
      ⟨WS.mk MS.go, readyLeft W g' cells (hs :: L), hw,
        List.replicate (q'' - 1) hw ++ ho :: (PvsNP.UniformStep.dblk d ++ hz :: rest)⟩
      = ⟨WS.unm0, List.replicate q'' hj ++ readyLeft W g' cells (hs :: L), ho,
          PvsNP.UniformStep.dblk d ++ hz :: rest⟩ :=
    markVerify_wp q'' _ (PvsNP.UniformStep.dblk d ++ hz :: rest) hq
  have h3 := walkBack_run W g' q'' d cells rest L hsc hq
  rw [show (cells.length + W + g' + 5) + (q'' + 1) + (cells.length + W + g' + q'' + 6)
      = (cells.length + W + g' + 5) + ((q'' + 1) + (cells.length + W + g' + q'' + 6))
    from by omega,
    TM.run_add, h1, TM.run_add, h2, h3]

/-- 出口参数区就是原 `pRegion`（`pRegionC_zero`）—— 下一圈照样能标、能读。 -/
theorem roundTrip_region (W g' q'' : ℕ) (d : Dir) :
    pRegionC W g' 0 q'' d = PvsNP.UniformStep.pRegion W g' q'' d :=
  pRegionC_zero W g' q'' d

end WalkPosH
end PvsNP

#print axioms PvsNP.WalkPosH.walkToBlock_run
#print axioms PvsNP.WalkPosH.markVerify_wp
#print axioms PvsNP.WalkPosH.walkBack_run
#print axioms PvsNP.WalkPosH.wallRoundTrip_run
