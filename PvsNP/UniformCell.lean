import PvsNP.ApplyTM
import PvsNP.ChkStateH

/-!
# `UniformCell`：值驱动的格定位机 `cellScan` / `cellW`（`W` 从带上读出）

## 为什么（`GAP_AUDIT_2_20261128.md` §1「额外致命点」）

`ApplyTM.cbody W v` 要求 `v + 2 ≤ W`，而 `W` 是被仿真机的符号数、**来自查询串**。
在 `ApplyTM` 里 `W` 是编译期参数 ⇒ 格宽写死。本文件把那件事在机器层做出来：
格宽 `W` 与位置 `v` 都在**带上**（一元块），机器自己数格子，`δ` 与状态里没有任何
`W`/`v` 参数。

## 带子布局（读头压 W 块首格）

```
物理左→右：  hw^(m+1)   hx   ho^(v+1)   hz^p   hx   T
              └─ W 块 ─┘  分隔   └ 格体（要数的符号）┘  └ 分隔 ┘
```

* `W` 块 = `m+1` 格 `hw`（读头压首格 ⇒ 状态里只剩「走到哪」，没有「W 是多少」）；
  格宽 `W - 1 = m`；
* 格体 = `ho^(v+1) ++ hz^p`，正是 `ApplyTM.cbody W v`（`p = W - (v+2)`）；
  格体第 `v` 个符号（0 基）= **最后一个 `ho`**；
* `hx` 是两侧分隔（`ApplyTM` 里 `hx` 本来就是「擦痕墙」）。

## 机器（三态 + 出口）

1. 状态 `1`：右行跨过 W 块（`hw ↦ hw`，一字不改），撞 `hx` → 状态 `2`；
2. 状态 `2`：右行跨格体（`ho`/`hz` 都一字不改 —— 这就是「数出本格还有几个符号」：
   每格走一步、照着原符号写回），撞尾部 `hx` → 状态 `5`，左移一格；
3. 状态 `5`：左行退回填充块（`hz ↦ hz`），撞 `ho` 即停（状态 `3` = accept）。

出口逐字：**头落在格体第 `v` 个符号（最后一个 `ho`）上，整条带的符号一个字都没改**
（左右 zipper 的切法变了，带串 `tapeStr` 不变），W 块照旧。`m + v + 2p + 5` 步。

## 交付（零 sorry、零 admit）

* `csTM` / `csIn` / `csOut` / `tapeStr`，走段工具 `cs_walk_right` / `cs_walk_left`；
* `cellScan_run`（主定理）、`cellScan_space`、两个 `decide` 实例；
* `cellW_run`：**不改任何符号**（`tapeStr` 相等）+ 读头落在第 `v` 个符号；
* `cellW_cell`：带子 = `ApplyTM.cbody W v` 的结算版（`v + 2 ≤ W`）；
* `cellBounds_enough` / `cellBounds_short`：`cbody` 前提的机器层对应物 ——
  看格体 `ho` 串后面还剩不剩填充格（两出口：够 / 不够）。
-/

set_option autoImplicit false

namespace PvsNP
namespace UniformCell

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 0. 符号区分与拼接口 -/

theorem hx_ne_hw : hx ≠ hw := by decide
theorem hx_ne_ho : hx ≠ ho := by decide
theorem hx_ne_hz : hx ≠ hz := by decide
theorem ho_ne_hw : ho ≠ hw := by decide
theorem ho_ne_hz : ho ≠ hz := hz_ne_ho.symm
theorem hz_ne_hx : hz ≠ hx := hx_ne_hz.symm
theorem ho_ne_hx : ho ≠ hx := hx_ne_ho.symm
theorem hw_ne_hx : hw ≠ hx := hx_ne_hw.symm

/-- 带串：左 zipper 倒过来 + 读头格 + 右 zipper = 物理带子。 -/
def tapeStr {Q : Type} (c : Cfg Q ΓH) : List ΓH :=
  c.left.reverse ++ c.head :: c.right

/-- 一格拼接：`μ^k ++ μ :: L = μ^(k+1) ++ L`。 -/
theorem cs_rep_cons (k : ℕ) (μ : ΓH) (L : List ΓH) :
    List.replicate k μ ++ μ :: L = List.replicate (k + 1) μ ++ L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show List.replicate (k + 1) μ = μ :: List.replicate k μ from List.replicate_succ,
      show List.replicate (k + 1 + 1) μ = μ :: List.replicate (k + 1) μ
        from List.replicate_succ,
      List.cons_append, List.cons_append, ih]

/-- `hz :: (hz^k ++ X) = hz^(k+1) ++ X`。 -/
theorem cs_hz_cons (k : ℕ) (X : List ΓH) :
    hz :: (List.replicate k hz ++ X) = List.replicate (k + 1) hz ++ X := by
  rw [List.replicate_succ, List.cons_append]

/-- `ho :: (ho^k ++ X) = ho^(k+1) ++ X`。 -/
theorem cs_ho_cons (k : ℕ) (X : List ΓH) :
    ho :: (List.replicate k ho ++ X) = List.replicate (k + 1) ho ++ X := by
  rw [List.replicate_succ, List.cons_append]

/-- `hw :: (hw^k ++ X) = hw^(k+1) ++ X`（即 `W` 块加一格）。 -/
theorem cs_hw_cons (k : ℕ) (X : List ΓH) :
    hw :: (List.replicate k hw ++ X) = List.replicate (k + 1) hw ++ X := by
  rw [List.replicate_succ, List.cons_append]

/-! ## 1. 机器 -/

/-- 转移。`1` 跨 W 块、`2` 跨格体、`5` 退回；`3` = accept、`4` = reject。
状态 `2` 撞非 `ho`/`hz`（即尾部 `hx`）就转身左移；状态 `5` 撞非 `hz`（即 `ho`）就停。 -/
def csδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 1 then (if g = hw then (1, hw, Dir.right) else (2, g, Dir.right))
  else if s = 2 then
    (if g = ho then (2, ho, Dir.right)
     else if g = hz then (2, hz, Dir.right) else (5, g, Dir.left))
  else if s = 5 then (if g = hz then (5, hz, Dir.left) else (3, g, Dir.stay))
  else (4, g, Dir.stay)

/-- 格定位机（值驱动：`W`/`v` 只在带上）。 -/
def csTM : TM ℕ ΓH where
  start := 1
  accept := 3
  reject := 4
  blank := hz
  inp := inpB
  δ := csδ

theorem csTM_blank : csTM.blank = hz := rfl

/-! ### 1.1 转移查表 -/

theorem cs_δ_1_hw : csTM.δ 1 hw = (1, hw, Dir.right) := by
  simp [csTM, csδ]

theorem cs_δ_1_hx : csTM.δ 1 hx = (2, hx, Dir.right) := by
  simp [csTM, csδ, hx_ne_hw]

theorem cs_δ_2_ho : csTM.δ 2 ho = (2, ho, Dir.right) := by
  simp [csTM, csδ]

theorem cs_δ_2_hz : csTM.δ 2 hz = (2, hz, Dir.right) := by
  simp [csTM, csδ]

theorem cs_δ_2_hx : csTM.δ 2 hx = (5, hx, Dir.left) := by
  simp [csTM, csδ]

theorem cs_δ_5_hz : csTM.δ 5 hz = (5, hz, Dir.left) := by
  simp [csTM, csδ]

theorem cs_δ_5_ho : csTM.δ 5 ho = (3, ho, Dir.stay) := by
  simp [csTM, csδ]

/-! ### 1.2 单步（状态/符号都是字面量，`simp` 直接算） -/

theorem cs_step_1_hw (b : ΓH) (L R : List ΓH) :
    csTM.run 1 (⟨1, L, hw, b :: R⟩ : Cfg ℕ ΓH) = ⟨1, hw :: L, b, R⟩ := by
  show csTM.step (⟨1, L, hw, b :: R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, csTM, csδ]

theorem cs_step_1_hx (b : ΓH) (L R : List ΓH) :
    csTM.run 1 (⟨1, L, hx, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, hx :: L, b, R⟩ := by
  show csTM.step (⟨1, L, hx, b :: R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, csTM, csδ, hx_ne_hw]

theorem cs_step_2_ho (b : ΓH) (L R : List ΓH) :
    csTM.run 1 (⟨2, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, ho :: L, b, R⟩ := by
  show csTM.step (⟨2, L, ho, b :: R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, csTM, csδ]

theorem cs_step_2_hz (b : ΓH) (L R : List ΓH) :
    csTM.run 1 (⟨2, L, hz, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, hz :: L, b, R⟩ := by
  show csTM.step (⟨2, L, hz, b :: R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, csTM, csδ]

/-- 状态 `2` 撞尾边界 `hx`：转身左移。 -/
theorem cs_step_2_hx (c : ΓH) (L R : List ΓH) :
    csTM.run 1 (⟨2, c :: L, hx, R⟩ : Cfg ℕ ΓH) = ⟨5, L, c, hx :: R⟩ := by
  show csTM.step (⟨2, c :: L, hx, R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, csTM, csδ]

/-- 状态 `5` 左移过 `hz`。 -/
theorem cs_step_5_hz (c : ΓH) (L R : List ΓH) :
    csTM.run 1 (⟨5, c :: L, hz, R⟩ : Cfg ℕ ΓH) = ⟨5, L, c, hz :: R⟩ := by
  show csTM.step (⟨5, c :: L, hz, R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, csTM, csδ]

/-- 状态 `5` 撞 `ho`：停（accept）。 -/
theorem cs_step_5_ho (L R : List ΓH) :
    csTM.run 1 (⟨5, L, ho, R⟩ : Cfg ℕ ΓH) = ⟨3, L, ho, R⟩ := by
  show csTM.step (⟨5, L, ho, R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, csTM, csδ]

/-! ### 1.3 走段（同符号原地回写；步法作为假设传入） -/

theorem cs_walk_right (s : ℕ) (μ : ΓH)
    (hstep : ∀ (b : ΓH) (L R : List ΓH),
      csTM.run 1 (⟨s, L, μ, b :: R⟩ : Cfg ℕ ΓH) = ⟨s, μ :: L, b, R⟩) :
    ∀ (k : ℕ) (L R : List ΓH),
      csTM.run k (⟨s, L, μ, List.replicate k μ ++ R⟩ : Cfg ℕ ΓH)
        = ⟨s, List.replicate k μ ++ L, μ, R⟩ := by
  intro k
  induction k with
  | zero => intro L R; rfl
  | succ k ih =>
    intro L R
    have hsp : csTM.run 1
        (⟨s, L, μ, List.replicate (k + 1) μ ++ R⟩ : Cfg ℕ ΓH)
        = ⟨s, μ :: L, μ, List.replicate k μ ++ R⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact hstep μ L (List.replicate k μ ++ R)
    show csTM.run k (csTM.run 1 (⟨s, L, μ, List.replicate (k + 1) μ ++ R⟩ : Cfg ℕ ΓH))
      = ⟨s, List.replicate (k + 1) μ ++ L, μ, R⟩
    rw [hsp, ih (μ :: L) R, cs_rep_cons k μ L]

theorem cs_walk_left (s : ℕ) (μ : ΓH)
    (hstep : ∀ (c : ΓH) (L R : List ΓH),
      csTM.run 1 (⟨s, c :: L, μ, R⟩ : Cfg ℕ ΓH) = ⟨s, L, c, μ :: R⟩) :
    ∀ (k : ℕ) (L R : List ΓH),
      csTM.run k (⟨s, List.replicate k μ ++ L, μ, R⟩ : Cfg ℕ ΓH)
        = ⟨s, L, μ, List.replicate k μ ++ R⟩ := by
  intro k
  induction k with
  | zero => intro L R; rfl
  | succ k ih =>
    intro L R
    have hsp : csTM.run 1
        (⟨s, List.replicate (k + 1) μ ++ L, μ, R⟩ : Cfg ℕ ΓH)
        = ⟨s, List.replicate k μ ++ L, μ, μ :: R⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact hstep μ (List.replicate k μ ++ L) R
    show csTM.run k
      (csTM.run 1 (⟨s, List.replicate (k + 1) μ ++ L, μ, R⟩ : Cfg ℕ ΓH))
      = ⟨s, L, μ, List.replicate (k + 1) μ ++ R⟩
    rw [hsp, ih L (μ :: R), cs_rep_cons k μ R]

/-! ## 2. 入口 / 出口 -/

/-- 入口：读头压 W 块首格；W 块共 `m+1` 格 `hw`，格体 `ho^(v+1) ++ hz^p`。 -/
def csIn (m v p : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, [], hw,
    List.replicate m hw ++ hx ::
      (List.replicate (v + 1) ho ++ (List.replicate p hz ++ hx :: T))⟩

/-- 出口：头落在格体第 `v` 个符号（最后一个 `ho`）上；带串不变。 -/
def csOut (m v p : ℕ) (T : List ΓH) : Cfg ℕ ΓH :=
  ⟨3, List.replicate v ho ++ hx :: hw :: List.replicate m hw, ho,
    List.replicate p hz ++ hx :: T⟩

theorem csIn_unfold (m v p : ℕ) (T : List ΓH) :
    csIn m v p T =
      ⟨1, [], hw,
        List.replicate m hw ++ hx ::
          (ho :: (List.replicate v ho ++ (List.replicate p hz ++ hx :: T)))⟩ := by
  simp [csIn, List.replicate_succ, List.cons_append]

theorem csOut_eq (m v p : ℕ) (T : List ΓH) :
    csOut m v p T =
      ⟨3, List.replicate v ho ++ hx :: hw :: List.replicate m hw, ho,
        List.replicate p hz ++ hx :: T⟩ := rfl

/-! ## 3. 尾段：跨填充块再退回

从「状态 `2`、头在格体最后一个 `ho`、右边 `hz^p ++ hx :: T`」出发，机器跨填充块、
撞 `hx` 转身、左行退回，停在**同一个** `ho` 上（accept）。出口与入口逐字相同
（只换状态）——「计数器块已复位」正是这一条。`2p + 3` 步。 -/

/-- 退回段：`hz^q` 之后是那个 `ho` ⇒ 退回 `ho` 上停。 -/
theorem cs_back (q : ℕ) (L' : List ΓH) (T : List ΓH) :
    csTM.run (q + 2)
        (⟨5, List.replicate q hz ++ ho :: L', hz, hx :: T⟩ : Cfg ℕ ΓH)
      = ⟨3, L', ho, List.replicate (q + 1) hz ++ hx :: T⟩ := by
  rw [show q + 2 = q + (1 + 1) from rfl, TM.run_add,
    cs_walk_left 5 hz cs_step_5_hz q (ho :: L') (hx :: T), TM.run_add]
  rw [cs_step_5_hz ho L' (List.replicate q hz ++ (hx :: T)), cs_hz_cons q (hx :: T)]
  exact cs_step_5_ho L' (List.replicate (q + 1) hz ++ hx :: T)

/-- `cs_tail`：`2p+3` 步后原样返回（状态换 `3`）。 -/
theorem cs_tail (p : ℕ) (L : List ΓH) (T : List ΓH) :
    csTM.run (2 * p + 3)
        (⟨2, L, ho, List.replicate p hz ++ (hx :: T)⟩ : Cfg ℕ ΓH)
      = ⟨3, L, ho, List.replicate p hz ++ (hx :: T)⟩ := by
  rcases p with _ | q
  · show csTM.run 3 (⟨2, L, ho, hx :: T⟩ : Cfg ℕ ΓH) = ⟨3, L, ho, hx :: T⟩
    rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run_add,
      show csTM.run 2 (⟨2, L, ho, hx :: T⟩ : Cfg ℕ ΓH)
        = ⟨5, L, ho, hx :: T⟩ from by
        rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
          cs_step_2_ho hx L T, cs_step_2_hx ho L T],
      cs_step_5_ho L (hx :: T)]
  · rw [show 2 * (q + 1) + 3 = 1 + (q + (1 + (1 + (q + 2)))) from by omega, TM.run_add]
    have hs1 : csTM.run 1
        (⟨2, L, ho, List.replicate (q + 1) hz ++ (hx :: T)⟩ : Cfg ℕ ΓH)
        = ⟨2, ho :: L, hz, List.replicate q hz ++ (hx :: T)⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact cs_step_2_ho hz L (List.replicate q hz ++ (hx :: T))
    rw [hs1, TM.run_add,
      cs_walk_right 2 hz cs_step_2_hz q (ho :: L) (hx :: T), TM.run_add,
      cs_step_2_hz hx (List.replicate q hz ++ ho :: L) T, TM.run_add,
      cs_step_2_hx hz (List.replicate q hz ++ ho :: L) T]
    exact cs_back q L T

/-! ## 4. `cellScan_run`：主定理 -/

/-- **主定理**：`m + v + 2p + 5` 步，出口即 `csOut`（头在格体第 `v` 个符号，
带子符号一字未改）。`W = m + 1`、格体 = `ho^(v+1) ++ hz^p`。 -/
theorem cellScan_run (m v p : ℕ) (T : List ΓH) :
    csTM.run (m + v + 2 * p + 5) (csIn m v p T) = csOut m v p T := by
  rw [csIn_unfold,
    show m + v + 2 * p + 5 = (m + 1 + 1 + v) + (2 * p + 3) from by omega, TM.run_add]
  have hA : csTM.run (m + 1 + 1 + v)
      (⟨1, [], hw,
        List.replicate m hw ++ hx ::
          (ho :: (List.replicate v ho ++ (List.replicate p hz ++ hx :: T)))⟩ : Cfg ℕ ΓH)
      = ⟨2, List.replicate v ho ++ hx :: hw :: List.replicate m hw, ho,
          List.replicate p hz ++ hx :: T⟩ := by
    rw [show m + 1 + 1 + v = m + (1 + 1 + v) from by omega, TM.run_add,
      cs_walk_right 1 hw cs_step_1_hw m [] _, List.append_nil,
      show 1 + 1 + v = 1 + (1 + v) from by omega, TM.run_add,
      cs_step_1_hw hx (List.replicate m hw)
        (ho :: (List.replicate v ho ++ (List.replicate p hz ++ hx :: T))),
      TM.run_add,
      cs_step_1_hx ho (hw :: List.replicate m hw)
        (List.replicate v ho ++ (List.replicate p hz ++ hx :: T)),
      cs_walk_right 2 ho cs_step_2_ho v
        (hx :: hw :: List.replicate m hw) (List.replicate p hz ++ (hx :: T))]
  rw [hA, cs_tail p (List.replicate v ho ++ hx :: hw :: List.replicate m hw) T]
  rfl

/-- **空间**：`cellCount` 不变（全机只在已有格上原地回写）。 -/
theorem cellScan_space (m v p : ℕ) (T : List ΓH) :
    PvsNP.ChkStateH.cellCount (csTM.run (m + v + 2 * p + 5) (csIn m v p T))
      = PvsNP.ChkStateH.cellCount (csIn m v p T) := by
  rw [cellScan_run]
  unfold PvsNP.ChkStateH.cellCount csIn csOut
  simp [List.length_append, List.length_replicate]
  omega

/-! ## 5. 两个 `decide` 实例 -/

/-- `m=0, v=0, p=1`：`hw hx ho hz hx` → 头落 `ho`、7 步（`0+0+2+5`）。 -/
theorem cellScan_demo :
    csTM.run 7 (⟨1, [], hw, [hx, ho, hz, hx]⟩ : Cfg ℕ ΓH)
      = ⟨3, [hx, hw], ho, [hz, hx]⟩ := by decide

/-- 同上但 `p=0`（格体恰好填满）：5 步（`0+0+0+5`）。 -/
theorem cellScan_demo_full :
    csTM.run 5 (⟨1, [], hw, [hx, ho, hx]⟩ : Cfg ℕ ΓH)
      = ⟨3, [hx, hw], ho, [hx]⟩ := by decide

/-! ## 6. `cellW`：走到第 `v` 个符号，且不改任何符号 -/

/-- 入口带串的规范形。 -/
theorem cs_tape_in (m v p : ℕ) (T : List ΓH) :
    tapeStr (csIn m v p T)
      = List.replicate (m + 1) hw ++ hx ::
          (List.replicate (v + 1) ho ++ (List.replicate p hz ++ hx :: T)) := by
  unfold tapeStr csIn
  rw [List.reverse_nil, List.nil_append, cs_hw_cons m]

/-- 出口带串的规范形：与入口**逐字相同**（一个符号都没改）。 -/
theorem cs_tape_out (m v p : ℕ) (T : List ΓH) :
    tapeStr (csOut m v p T)
      = List.replicate (m + 1) hw ++ hx ::
          (List.replicate (v + 1) ho ++ (List.replicate p hz ++ hx :: T)) := by
  unfold tapeStr csOut
  rw [List.reverse_append, List.reverse_cons, List.reverse_cons, List.reverse_replicate,
    List.reverse_replicate]
  simp only [List.nil_append, List.append_assoc, List.cons_append]
  rw [cs_rep_cons m hw (hx :: (List.replicate v ho ++ ho :: (List.replicate p hz ++ hx :: T))),
    cs_rep_cons v ho (List.replicate p hz ++ hx :: T)]

/-- **`cellW`**：给定带上的一元 `W`（`m+1` 格 `hw`）与一元 `v`（格体 `ho^(v+1)`），
把头走到格体第 `v` 个符号上，**整条带子的符号一个都没改**（`tapeStr` 相等），
W 块照旧。 -/
theorem cellW_run (m v p : ℕ) (T : List ΓH) :
    csTM.run (m + v + 2 * p + 5) (csIn m v p T) = csOut m v p T
    ∧ tapeStr (csOut m v p T) = tapeStr (csIn m v p T)
    ∧ (csOut m v p T).head = ho := by
  refine ⟨cellScan_run m v p T, ?_, rfl⟩
  rw [cs_tape_out, cs_tape_in]

/-- **`cellW_cell`**：真的 `ApplyTM.cbody W v`（`v + 2 ≤ W`）：
`W` 块 = `hw^W`、格体 = `cbody W v`，机器在 `(W-1) + v + 2(W-(v+2)) + 5` 步内
把头停在格体第 `v` 个符号，且符号一字未改。 -/
theorem cellW_cell (W v : ℕ) (_h : 1 ≤ W) (T : List ΓH) :
    csTM.run ((W - 1) + v + 2 * (W - (v + 2)) + 5)
        (⟨1, [], hw, List.replicate (W - 1) hw ++ hx ::
          (ApplyTM.cbody W v ++ hx :: T)⟩ : Cfg ℕ ΓH)
      = ⟨3, List.replicate v ho ++ hx :: hw :: List.replicate (W - 1) hw, ho,
          List.replicate (W - (v + 2)) hz ++ hx :: T⟩ := by
  have hrun := cellScan_run (W - 1) v (W - (v + 2)) T
  simpa [csIn, csOut, ApplyTM.cbody, List.append_assoc] using hrun

/-! ## 7. `cellBounds`：`cbody` 前提（`v + 2 ≤ W`）的机器层对应物

格体 `ho^(v+1) ++ hz^p` 里 `p = W - (v+2)`：`p ≥ 1` ⟺ 第 `v` 个符号后面**还有**填充格
⟺ 「格体没被填满、`v+2 ≤ W` 有余量」。机器跨 W 块、跨 `ho` 串，然后看下一格：
`hz` → 够（accept `3`）；`hx`（格体已到边界）→ 不够（reject `4`）。
`W` 与 `v` 同样只在带上。 -/

/-- 边界检查机：`1` 跨 W 块、`2` 跨 `ho` 串；`3` = accept（够）、`4` = reject（不够）。 -/
def cbδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 1 then (if g = hw then (1, hw, Dir.right) else (2, g, Dir.right))
  else if s = 2 then
    (if g = ho then (2, ho, Dir.right)
     else if g = hx then (4, g, Dir.stay) else (3, g, Dir.stay))
  else (s, g, Dir.stay)

/-- 边界检查机。 -/
def cbTM : TM ℕ ΓH where
  start := 1
  accept := 3
  reject := 4
  blank := hz
  inp := inpB
  δ := cbδ

theorem cb_step_1_hw (b : ΓH) (L R : List ΓH) :
    cbTM.run 1 (⟨1, L, hw, b :: R⟩ : Cfg ℕ ΓH) = ⟨1, hw :: L, b, R⟩ := by
  show cbTM.step (⟨1, L, hw, b :: R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, cbTM, cbδ]

theorem cb_step_1_hx (b : ΓH) (L R : List ΓH) :
    cbTM.run 1 (⟨1, L, hx, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, hx :: L, b, R⟩ := by
  show cbTM.step (⟨1, L, hx, b :: R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, cbTM, cbδ, hx_ne_hw]

theorem cb_step_2_ho (b : ΓH) (L R : List ΓH) :
    cbTM.run 1 (⟨2, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, ho :: L, b, R⟩ := by
  show cbTM.step (⟨2, L, ho, b :: R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, cbTM, cbδ]

/-- 停（`3` 够）。 -/
theorem cb_step_halt (L R : List ΓH) :
    cbTM.run 1 (⟨2, L, hz, R⟩ : Cfg ℕ ΓH) = ⟨3, L, hz, R⟩ := by
  show cbTM.step (⟨2, L, hz, R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, cbTM, cbδ]

/-- 停（`4` 不够）。 -/
theorem cb_step_short (L R : List ΓH) :
    cbTM.run 1 (⟨2, L, hx, R⟩ : Cfg ℕ ΓH) = ⟨4, L, hx, R⟩ := by
  show cbTM.step (⟨2, L, hx, R⟩ : Cfg ℕ ΓH) = _
  simp [TM.step, TM.halted, TM.move, cbTM, cbδ]

theorem cb_walk_right (s : ℕ) (μ : ΓH)
    (hstep : ∀ (b : ΓH) (L R : List ΓH),
      cbTM.run 1 (⟨s, L, μ, b :: R⟩ : Cfg ℕ ΓH) = ⟨s, μ :: L, b, R⟩) :
    ∀ (k : ℕ) (L R : List ΓH),
      cbTM.run k (⟨s, L, μ, List.replicate k μ ++ R⟩ : Cfg ℕ ΓH)
        = ⟨s, List.replicate k μ ++ L, μ, R⟩ := by
  intro k
  induction k with
  | zero => intro L R; rfl
  | succ k ih =>
    intro L R
    have hsp : cbTM.run 1
        (⟨s, L, μ, List.replicate (k + 1) μ ++ R⟩ : Cfg ℕ ΓH)
        = ⟨s, μ :: L, μ, List.replicate k μ ++ R⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact hstep μ L (List.replicate k μ ++ R)
    show cbTM.run k (cbTM.run 1 (⟨s, L, μ, List.replicate (k + 1) μ ++ R⟩ : Cfg ℕ ΓH))
      = ⟨s, List.replicate (k + 1) μ ++ L, μ, R⟩
    rw [hsp, ih (μ :: L) R, cs_rep_cons k μ L]

/-- 走到 `ho` 串最后一格（`m + v + 3` 步）。 -/
theorem cb_reach (m v : ℕ) (B : List ΓH) :
    cbTM.run (m + 1 + 1 + v)
        (⟨1, [], hw,
          List.replicate m hw ++ hx :: (ho :: (List.replicate v ho ++ B))⟩ : Cfg ℕ ΓH)
      = ⟨2, List.replicate v ho ++ hx :: hw :: List.replicate m hw, ho, B⟩ := by
  rw [show m + 1 + 1 + v = m + (1 + 1 + v) from by omega, TM.run_add,
    cb_walk_right 1 hw cb_step_1_hw m [] _, List.append_nil,
    show 1 + 1 + v = 1 + (1 + v) from by omega, TM.run_add,
    cb_step_1_hw hx (List.replicate m hw) (ho :: (List.replicate v ho ++ B)),
    TM.run_add,
    cb_step_1_hx ho (hw :: List.replicate m hw) (List.replicate v ho ++ B),
    cb_walk_right 2 ho cb_step_2_ho v (hx :: hw :: List.replicate m hw) B]

theorem cb_in_unfold (m v : ℕ) (B : List ΓH) :
    (⟨1, [], hw,
      List.replicate m hw ++ hx :: (List.replicate (v + 1) ho ++ B)⟩ : Cfg ℕ ΓH)
      = ⟨1, [], hw, List.replicate m hw ++ hx :: (ho :: (List.replicate v ho ++ B))⟩ := by
  simp [List.replicate_succ, List.cons_append]

/-- **够**：`ho` 串后面还有填充格 `hz` ⇒ accept（`m + v + 5` 步）。 -/
theorem cellBounds_enough (m v : ℕ) (T : List ΓH) :
    cbTM.run (m + v + 4)
        (⟨1, [], hw,
          List.replicate m hw ++ hx :: (List.replicate (v + 1) ho ++ (hz :: T))⟩ : Cfg ℕ ΓH)
      = ⟨3, List.replicate (v + 1) ho ++ hx :: hw :: List.replicate m hw, hz, T⟩ := by
  rw [cb_in_unfold, show m + v + 4 = (m + 1 + 1 + v) + (1 + 1) from by omega, TM.run_add,
    cb_reach m v (hz :: T), TM.run_add, cb_step_2_ho hz _ T,
    cs_ho_cons v (hx :: hw :: List.replicate m hw)]
  exact cb_step_halt _ T

/-- **不够**：`ho` 串直接撞上尾边界 `hx` ⇒ reject（`m + v + 5` 步）。 -/
theorem cellBounds_short (m v : ℕ) (T : List ΓH) :
    cbTM.run (m + v + 4)
        (⟨1, [], hw,
          List.replicate m hw ++ hx :: (List.replicate (v + 1) ho ++ (hx :: T))⟩ : Cfg ℕ ΓH)
      = ⟨4, List.replicate (v + 1) ho ++ hx :: hw :: List.replicate m hw, hx, T⟩ := by
  rw [cb_in_unfold, show m + v + 4 = (m + 1 + 1 + v) + (1 + 1) from by omega, TM.run_add,
    cb_reach m v (hx :: T), TM.run_add, cb_step_2_ho hx _ T,
    cs_ho_cons v (hx :: hw :: List.replicate m hw)]
  exact cb_step_short _ T

end UniformCell
end PvsNP
