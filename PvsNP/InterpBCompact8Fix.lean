/-
# L267 · `compact8TM` 修正：`fix8TM`（保**前 4** + 合法判停）

**不改任何已存在 `.lean`**（只新增本文件 + NOTES_L267.md）。

L260（`36a4e56`）机检表明 L251 `compact8TM` 的 `rounds_run` 是**假命题**，两条根因：

1. `scan` 写出的右带 = 原右带**左移 4**，答案前缀吃进来的是**尾部 4**（`x4..x7`），
   而 `keep4of8`（L249）要**前 4**（`x0..x3`）——方向相反。
2. 每轮尾部写出的 4 个空白没有跳空白相位：第二轮 `up` 遇空白即停、`adv1` 读空白即停机
   （`round2_halts`，7 步）。

## 修法选择：A（扩张状态，不动 `scan` 核）

NOTES_L260 §3 的两组：

* **A**：把前 4 格**存起来**，`scan` 之后再写回前缀位置；判停改用「`pre` 读到空白」。
* **B**：照 L253 加「跳空白」驱动相位，并把 keep 方向反过来。

选 **A**，理由三条：

1. **复用已验证的核心**：`scan` 相（4 格延迟线 + 界标）与 `back`/`up` **一字不改**，
   `scan_go8` 的证明结构可整段照抄（本文件 `scan_run`）；B 要在 `scan` 内部改写入语义，
   等于重证延迟线的代数。
2. **判停变成天然正确**：每轮出口读头**恰好落在下一块的第一个待压格**（不是空白），
   下一轮 `pre` 读到它；只有数据真跑完时 `pre` 才读到空白 ⇒ 停机。**没有「跳空白」需求**，
   根因②自动消失（这是 B 要单独处理的事）。
3. **方向自动正确**：`pre` 把 `x0` 存进 `s0`，`up1..up3` 沿路把 `x1..x3` 存进 `s1..s3`；
   `scan` 照旧把整段尾部左移 4（于是 `m..m+3` 暂时是 `x4..x7`），最后 `r0..r3` 把这 4 格
   **覆盖回 `x0..x3`**。净效果：前缀 +4 收 `x0..x3`，尾部左移 4，被丢掉的正是 `x4..x7`
   ⇒ **逐块保前 4**，与 `keep4of8` 同向。

## 相对 `compact8TM` 的改动（全部在新状态类型里）

* 状态多 4 格存档 `s0..s3`（`StF`），存本块前 4 格；
* `pre` 在**非空白**时存 `x0`→`s0`、写界标、转 `up0`；**空白**时直接 `done`（判停）；
* 新增 `up1/up2/up3`（沿路存 `x1/x2/x3`），`up0` 与 `scan` 与 `back` 不变；
* 删掉 `adv0..adv3`，换成 `r0..r3`（把 `s0..s3` 写回界标右侧 4 格，读头最后落在
  **下一块首格**）。

## 本轮交付（机检）

1. 机器 `fix8TM`（13 相位 + 4 延迟格 + 4 存档格）；
2. 全相位单步语义 `fx_*` 与 `fx_not_halted`；
3. `up_run`（`up` 相 `|R|+1` 步到行尾空白，存档格原样带过）；
4. `scan_run`（**与 L251 `scan_go8` 同形**，存档格原样带过）；
5. **`round8_last`：修正后的单轮闭式（8 格数据、`23` 步、保前 4）** ——
   `⟨pre,∅,∅⟩, P.reverse, x0,[x1..x7]` → `⟨pre,∅,∅⟩, x3::x2::x1::x0::P.reverse, ⊥, [⊥,⊥,⊥]`。

诚实口径（NOTES_L267 §4）：`round8`（带任意非空尾巴 `T` 的一般单轮）与 `rounds_run`
（`k` 轮归纳）**本轮未机检**；但本文件把 L260 的两条根因在**机器层面**修掉，且
单轮闭式已证「保前 4」，`rounds_run` 现在只是**工作量**问题（配方写在 NOTES §4），
不是命题真假问题 —— 这是与 L260「假命题」的关键区别。
-/

import PvsNP.InterpBCompact8

namespace PvsNP
namespace InterpBCompact8Fix

open PvsNP.InterpBCompact8 (scanHead8 scanRight8)
open PvsNP.InterpBFormatAlign (keep4of8)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option linter.unusedVariables false

/-! ## 1. 修正机 `fix8TM` -/

inductive PhF
  | pre | up0 | up1 | up2 | up3 | up | back | scan | r0 | r1 | r2 | r3 | done
  deriving DecidableEq, Repr

/-- 修正机状态：相位 + 4 格延迟线（`d0` 最新、`d3` 最老）+ 4 格存档（本块前 4 格）。 -/
structure StF where
  ph : PhF
  d0 : Option Bool
  d1 : Option Bool
  d2 : Option Bool
  d3 : Option Bool
  s0 : Option Bool
  s1 : Option Bool
  s2 : Option Bool
  s3 : Option Bool
  deriving DecidableEq

/-- **每 8 格保前 4 修正机**：`Option Bool` 带，空白 `none`。 -/
def fix8TM : TM StF (Option Bool) where
  start := ⟨PhF.pre, none, none, none, none, none, none, none, none⟩
  accept := ⟨PhF.done, none, none, none, none, none, none, none, none⟩
  reject := ⟨PhF.done, none, none, none, none, none, none, none, none⟩
  blank := none
  inp := fun b => some b
  δ := fun st g =>
    match st.ph with
    | PhF.pre =>
        if g = none then (⟨PhF.done, none, none, none, none, none, none, none, none⟩, g, Dir.stay)
        else
          (⟨PhF.up0, none, none, none, none, g, none, none, none⟩, none, Dir.stay)
    | PhF.up0 => (⟨PhF.up1, st.d0, st.d1, st.d2, st.d3, st.s0, st.s1, st.s2, st.s3⟩, g, Dir.right)
    | PhF.up1 => (⟨PhF.up2, st.d0, st.d1, st.d2, st.d3, st.s0, g, st.s2, st.s3⟩, g, Dir.right)
    | PhF.up2 => (⟨PhF.up3, st.d0, st.d1, st.d2, st.d3, st.s0, st.s1, g, st.s3⟩, g, Dir.right)
    | PhF.up3 => (⟨PhF.up, st.d0, st.d1, st.d2, st.d3, st.s0, st.s1, st.s2, g⟩, g, Dir.right)
    | PhF.up =>
        if g = none then (⟨PhF.back, st.d0, st.d1, st.d2, st.d3, st.s0, st.s1, st.s2, st.s3⟩, g, Dir.stay)
        else (⟨PhF.up, st.d0, st.d1, st.d2, st.d3, st.s0, st.s1, st.s2, st.s3⟩, g, Dir.right)
    | PhF.back => (⟨PhF.scan, st.d0, st.d1, st.d2, st.d3, st.s0, st.s1, st.s2, st.s3⟩, g, Dir.left)
    | PhF.scan =>
        if g = none then
          (⟨PhF.r0, none, none, none, none, st.s0, st.s1, st.s2, st.s3⟩, st.d3, Dir.stay)
        else (⟨PhF.scan, g, st.d0, st.d1, st.d2, st.s0, st.s1, st.s2, st.s3⟩, st.d3, Dir.left)
    | PhF.r0 => (⟨PhF.r1, st.d0, st.d1, st.d2, st.d3, st.s0, st.s1, st.s2, st.s3⟩, st.s0, Dir.right)
    | PhF.r1 => (⟨PhF.r2, st.d0, st.d1, st.d2, st.d3, st.s0, st.s1, st.s2, st.s3⟩, st.s1, Dir.right)
    | PhF.r2 => (⟨PhF.r3, st.d0, st.d1, st.d2, st.d3, st.s0, st.s1, st.s2, st.s3⟩, st.s2, Dir.right)
    | PhF.r3 => (⟨PhF.pre, st.d0, st.d1, st.d2, st.d3, none, none, none, none⟩, st.s3, Dir.right)
    | PhF.done => (st, g, Dir.stay)

/-! ## 2. 逐相位单步语义 -/

theorem fx_not_halted (ph : PhF) (hph : ph ≠ PhF.done)
    (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    ¬ fix8TM.halted ⟨⟨ph, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, R⟩ := by
  rintro (h | h)
  · have h' : ph = PhF.done := by
      have := congrArg (fun (s : StF) => s.ph) h; simpa [fix8TM] using this
    exact hph h'
  · have h' : ph = PhF.done := by
      have := congrArg (fun (s : StF) => s.ph) h; simpa [fix8TM] using this
    exact hph h'

/-- `pre`（当前格非空白）：存 `x0`→`s0`、写界标 `none`、转 `up0`、读头不动。 -/
theorem fx_pre_go (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (g : Option Bool) (R : List (Option Bool)) (hg : g ≠ none) :
    fix8TM.step ⟨⟨PhF.pre, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, R⟩
      = ⟨⟨PhF.up0, none, none, none, none, g, none, none, none⟩, L, none, R⟩ := by
  have hnh := fx_not_halted PhF.pre (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L g R
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.pre, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.up0, none, none, none, none, g, none, none, none⟩, none, Dir.stay) := by
    simp [fix8TM, hg]
  rw [hδ]; rfl

/-- `pre`（当前格空白）：数据跑完 ⇒ 停机（`done` = `accept`）。 -/
theorem fx_pre_halt (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.pre, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, none, R⟩
      = ⟨⟨PhF.done, none, none, none, none, none, none, none, none⟩, L, none, R⟩ := by
  have hnh := fx_not_halted PhF.pre (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L none R
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.pre, d0, d1, d2, d3, s0, s1, s2, s3⟩ none
      = (⟨PhF.done, none, none, none, none, none, none, none, none⟩, none, Dir.stay) := by
    simp [fix8TM]
  rw [hδ]; rfl

/-- `up0`：右移一格（越过界标），转 `up1`。 -/
theorem fx_up0 (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (g g₁ : Option Bool) (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.up0, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, g₁ :: R⟩
      = ⟨⟨PhF.up1, d0, d1, d2, d3, s0, s1, s2, s3⟩, g :: L, g₁, R⟩ := by
  have hnh := fx_not_halted PhF.up0 (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.up0, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.up1, d0, d1, d2, d3, s0, s1, s2, s3⟩, g, Dir.right) := by simp [fix8TM]
  rw [hδ]; rfl

/-- `up1`：右移一格，读到的值（`x1`）存进 `s1`。 -/
theorem fx_up1 (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (g g₁ : Option Bool) (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.up1, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, g₁ :: R⟩
      = ⟨⟨PhF.up2, d0, d1, d2, d3, s0, g, s2, s3⟩, g :: L, g₁, R⟩ := by
  have hnh := fx_not_halted PhF.up1 (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.up1, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.up2, d0, d1, d2, d3, s0, g, s2, s3⟩, g, Dir.right) := by simp [fix8TM]
  rw [hδ]; rfl

/-- `up2`：右移一格，读到的值（`x2`）存进 `s2`。 -/
theorem fx_up2 (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (g g₁ : Option Bool) (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.up2, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, g₁ :: R⟩
      = ⟨⟨PhF.up3, d0, d1, d2, d3, s0, s1, g, s3⟩, g :: L, g₁, R⟩ := by
  have hnh := fx_not_halted PhF.up2 (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.up2, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.up3, d0, d1, d2, d3, s0, s1, g, s3⟩, g, Dir.right) := by simp [fix8TM]
  rw [hδ]; rfl

/-- `up3`：右移一格，读到的值（`x3`）存进 `s3`，转 `up`（找行尾）。 -/
theorem fx_up3 (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (g g₁ : Option Bool) (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.up3, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, g₁ :: R⟩
      = ⟨⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, g⟩, g :: L, g₁, R⟩ := by
  have hnh := fx_not_halted PhF.up3 (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.up3, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, g⟩, g, Dir.right) := by simp [fix8TM]
  rw [hδ]; rfl

/-- `up`（非空白）：右移。 -/
theorem fx_up_right (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (g g₁ : Option Bool) (R : List (Option Bool)) (hg : g ≠ none) :
    fix8TM.step ⟨⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, g₁ :: R⟩
      = ⟨⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩, g :: L, g₁, R⟩ := by
  have hnh := fx_not_halted PhF.up (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩, g, Dir.right) := by simp [fix8TM, hg]
  rw [hδ]; rfl

/-- `up`（空白）：原地转 `back`。 -/
theorem fx_up_stop (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, none, R⟩
      = ⟨⟨PhF.back, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, none, R⟩ := by
  have hnh := fx_not_halted PhF.up (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L none R
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩ none
      = (⟨PhF.back, d0, d1, d2, d3, s0, s1, s2, s3⟩, none, Dir.stay) := by simp [fix8TM]
  rw [hδ]; rfl

/-- `up`（右带已空、非空白）：右移，头落空白。 -/
theorem fx_up_nil (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (g : Option Bool) (hg : g ≠ none) :
    fix8TM.step ⟨⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, []⟩
      = ⟨⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩, g :: L, none, []⟩ := by
  have hnh := fx_not_halted PhF.up (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L g []
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩, g, Dir.right) := by simp [fix8TM, hg]
  rw [hδ]; rfl

/-- `back`：左移一格，转 `scan`。 -/
theorem fx_back (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (b : Option Bool) (g : Option Bool) (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.back, d0, d1, d2, d3, s0, s1, s2, s3⟩, b :: L, g, R⟩
      = ⟨⟨PhF.scan, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, b, g :: R⟩ := by
  have hnh := fx_not_halted PhF.back (by simp) d0 d1 d2 d3 s0 s1 s2 s3 (b :: L) g R
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.back, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.scan, d0, d1, d2, d3, s0, s1, s2, s3⟩, g, Dir.left) := by simp [fix8TM]
  rw [hδ]; rfl

/-- `scan`（非界标）：写 `d3`、左移、延迟线推入 `g`。 -/
theorem fx_scan_left (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (b : Option Bool) (R : List (Option Bool)) (g : Option Bool) (hg : g ≠ none) :
    fix8TM.step ⟨⟨PhF.scan, d0, d1, d2, d3, s0, s1, s2, s3⟩, b :: L, g, R⟩
      = ⟨⟨PhF.scan, g, d0, d1, d2, s0, s1, s2, s3⟩, L, b, d3 :: R⟩ := by
  have hnh := fx_not_halted PhF.scan (by simp) d0 d1 d2 d3 s0 s1 s2 s3 (b :: L) g R
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.scan, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.scan, g, d0, d1, d2, s0, s1, s2, s3⟩, d3, Dir.left) := by simp [fix8TM, hg]
  rw [hδ]; rfl

/-- `scan` 收尾（界标）：写 `d3`、延迟线清空、转 `r0`。 -/
theorem fx_scan_stop (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.scan, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, none, R⟩
      = ⟨⟨PhF.r0, none, none, none, none, s0, s1, s2, s3⟩, L, d3, R⟩ := by
  have hnh := fx_not_halted PhF.scan (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L none R
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.scan, d0, d1, d2, d3, s0, s1, s2, s3⟩ none
      = (⟨PhF.r0, none, none, none, none, s0, s1, s2, s3⟩, d3, Dir.stay) := by simp [fix8TM]
  rw [hδ]; rfl

/-- `r0`：把 `s0`（= `x0`）写回、右移，转 `r1`。 -/
theorem fx_r0 (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (g g₁ : Option Bool) (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.r0, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, g₁ :: R⟩
      = ⟨⟨PhF.r1, d0, d1, d2, d3, s0, s1, s2, s3⟩, s0 :: L, g₁, R⟩ := by
  have hnh := fx_not_halted PhF.r0 (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.r0, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.r1, d0, d1, d2, d3, s0, s1, s2, s3⟩, s0, Dir.right) := by simp [fix8TM]
  rw [hδ]; rfl

/-- `r1`：写回 `s1`（= `x1`）、右移，转 `r2`。 -/
theorem fx_r1 (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (g g₁ : Option Bool) (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.r1, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, g₁ :: R⟩
      = ⟨⟨PhF.r2, d0, d1, d2, d3, s0, s1, s2, s3⟩, s1 :: L, g₁, R⟩ := by
  have hnh := fx_not_halted PhF.r1 (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.r1, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.r2, d0, d1, d2, d3, s0, s1, s2, s3⟩, s1, Dir.right) := by simp [fix8TM]
  rw [hδ]; rfl

/-- `r2`：写回 `s2`（= `x2`）、右移，转 `r3`。 -/
theorem fx_r2 (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (g g₁ : Option Bool) (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.r2, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, g₁ :: R⟩
      = ⟨⟨PhF.r3, d0, d1, d2, d3, s0, s1, s2, s3⟩, s2 :: L, g₁, R⟩ := by
  have hnh := fx_not_halted PhF.r2 (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.r2, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.r3, d0, d1, d2, d3, s0, s1, s2, s3⟩, s2, Dir.right) := by simp [fix8TM]
  rw [hδ]; rfl

/-- `r3`：写回 `s3`（= `x3`）、右移 → 回到 `pre`（下一块首格）。 -/
theorem fx_r3 (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (L : List (Option Bool))
    (g g₁ : Option Bool) (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.r3, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, g₁ :: R⟩
      = ⟨⟨PhF.pre, d0, d1, d2, d3, none, none, none, none⟩, s3 :: L, g₁, R⟩ := by
  have hnh := fx_not_halted PhF.r3 (by simp) d0 d1 d2 d3 s0 s1 s2 s3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : fix8TM.δ ⟨PhF.r3, d0, d1, d2, d3, s0, s1, s2, s3⟩ g
      = (⟨PhF.pre, d0, d1, d2, d3, none, none, none, none⟩, s3, Dir.right) := by simp [fix8TM]
  rw [hδ]; rfl

/-- `done`（延迟线、存档全空 = `accept`）是停机态。 -/
theorem fx_done_fix (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)) :
    fix8TM.step ⟨⟨PhF.done, none, none, none, none, none, none, none, none⟩, L, g, R⟩
      = ⟨⟨PhF.done, none, none, none, none, none, none, none, none⟩, L, g, R⟩ :=
  TM.step_of_halted fix8TM (Or.inl rfl)

/-! ## 3. `up` 相 `run` 闭式 -/

/-- `up` 相 `run` 闭式：`g` 非空白、`R` 全非空白 ⇒ `|R|+1` 步后读头落在行尾空白上，
左带 = `R.reverse ++ (g :: L)`，右带清空，相位仍是 `up`（`|R|+1` 步的最后一步就是命中空白）。 -/
theorem up_run (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool))
    (d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool) (hg : g ≠ none)
    (hR : ∀ x ∈ R, x ≠ none) :
    fix8TM.run (R.length + 1) ⟨⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩, L, g, R⟩
      = ⟨⟨PhF.up, d0, d1, d2, d3, s0, s1, s2, s3⟩, R.reverse ++ (g :: L), none, []⟩ := by
  induction R generalizing L g with
  | nil =>
      rw [show ([] : List (Option Bool)).length + 1 = 0 + 1 from rfl, TM.run]
      rw [fx_up_nil d0 d1 d2 d3 s0 s1 s2 s3 L g hg]; simp
  | cons g₁ R' ih =>
      rw [show (g₁ :: R').length + 1 = (R'.length + 1) + 1 from by simp, TM.run]
      rw [fx_up_right d0 d1 d2 d3 s0 s1 s2 s3 L g g₁ R' hg]
      rw [ih (L := g :: L) (g := g₁) (hR g₁ (by simp))
            (fun x hx => hR x (List.mem_cons_of_mem g₁ hx))]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 4. `scan` 相 `run` 闭式（与 L251 `scan_go8` 同形，存档格原样带过） -/

theorem scan_run (A W : List (Option Bool)) (g d0 d1 d2 d3 s0 s1 s2 s3 : Option Bool)
    (r : List (Option Bool)) (hg : g ≠ none) (hA : ∀ x ∈ A, x ≠ none) :
    fix8TM.run (A.length + 2) ⟨⟨PhF.scan, d0, d1, d2, d3, s0, s1, s2, s3⟩,
        A ++ (none :: W), g, r⟩
      = ⟨⟨PhF.r0, none, none, none, none, s0, s1, s2, s3⟩, W,
          scanHead8 A g d0 d1 d2 d3, scanRight8 A g d0 d1 d2 d3 r⟩ := by
  induction A generalizing g d0 d1 d2 d3 r with
  | nil =>
      rw [show ([].length + 2) = 1 + 1 from rfl, TM.run]
      rw [show ([] : List (Option Bool)) ++ (none :: W) = none :: W from rfl]
      rw [fx_scan_left d0 d1 d2 d3 s0 s1 s2 s3 W none r g hg]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [fx_scan_stop g d0 d1 d2 s0 s1 s2 s3 W (d3 :: r)]
      rfl
  | cons a A' ih =>
      rw [show (a :: A').length + 2 = (A'.length + 2) + 1 from by simp, TM.run]
      rw [show (a :: A') ++ (none :: W) = a :: (A' ++ (none :: W)) from rfl]
      rw [fx_scan_left d0 d1 d2 d3 s0 s1 s2 s3 (A' ++ (none :: W)) a r g hg]
      rw [ih (g := a) (d0 := g) (d1 := d0) (d2 := d1) (d3 := d2) (r := d3 :: r)
            (hA a (by simp)) (fun x hx => hA x (List.mem_cons_of_mem a hx))]
      rfl

/-! ## 5. 修正后的单轮闭式（8 格数据、`23` 步、**保前 4**） -/

/-- **修正单轮**：入口 `⟨pre,⊥,⊥⟩, P.reverse, x0, [x1..x7]`（`x0..x7` 全非空白），
`23` 步后回到 `pre`，出口 `⟨pre,⊥,⊥⟩, x3::x2::x1::x0::P.reverse, ⊥, [⊥,⊥,⊥,⊥]`
—— 答案前缀吃进来的是**前 4 格 `x0..x3`**（与 `keep4of8` 同向；对照 L260 `step8_run`
吃的是尾部 4、且出口读头压在 4 个空白上必停）。 -/
theorem round8_last (P : List (Option Bool))
    (x0 x1 x2 x3 x4 x5 x6 x7 : Option Bool)
    (h0 : x0 ≠ none) (h1 : x1 ≠ none) (h2 : x2 ≠ none) (h3 : x3 ≠ none)
    (h4 : x4 ≠ none) (h5 : x5 ≠ none) (h6 : x6 ≠ none) (h7 : x7 ≠ none) :
    fix8TM.run 23
        ⟨⟨PhF.pre, none, none, none, none, none, none, none, none⟩, P.reverse, x0,
          [x1, x2, x3, x4, x5, x6, x7]⟩
      = ⟨⟨PhF.pre, none, none, none, none, none, none, none, none⟩,
          x3 :: x2 :: x1 :: x0 :: P.reverse, none, [none, none, none, none]⟩ := by
  -- 五段：pre+up0+up1+up2+up3（5）· up（4）· up_stop+back（2）· scan（8）· r0..r3（4）
  have hA : fix8TM.run 5
        ⟨⟨PhF.pre, none, none, none, none, none, none, none, none⟩, P.reverse, x0,
          [x1, x2, x3, x4, x5, x6, x7]⟩
      = ⟨⟨PhF.up, none, none, none, none, x0, x1, x2, x3⟩,
          x3 :: x2 :: x1 :: none :: P.reverse, x4, [x5, x6, x7]⟩ := by
    simp only [TM.run]
    rw [fx_pre_go none none none none none none none none P.reverse x0
          [x1, x2, x3, x4, x5, x6, x7] h0]
    rw [fx_up0 none none none none x0 none none none P.reverse none x1
          [x2, x3, x4, x5, x6, x7]]
    rw [fx_up1 none none none none x0 none none none (none :: P.reverse) x1 x2
          [x3, x4, x5, x6, x7]]
    rw [fx_up2 none none none none x0 x1 none none (x1 :: none :: P.reverse) x2 x3
          [x4, x5, x6, x7]]
    rw [fx_up3 none none none none x0 x1 x2 none (x2 :: x1 :: none :: P.reverse) x3 x4
          [x5, x6, x7]]
  have hB : fix8TM.run 4
        ⟨⟨PhF.up, none, none, none, none, x0, x1, x2, x3⟩,
          x3 :: x2 :: x1 :: none :: P.reverse, x4, [x5, x6, x7]⟩
      = ⟨⟨PhF.up, none, none, none, none, x0, x1, x2, x3⟩,
          [x7, x6, x5] ++ (x4 :: x3 :: x2 :: x1 :: none :: P.reverse), none, []⟩ := by
    have := up_run (x3 :: x2 :: x1 :: none :: P.reverse) x4 [x5, x6, x7]
      none none none none x0 x1 x2 x3 h4 (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        exacts [h5, h6, h7])
    simpa using this
  have hC : fix8TM.run 2
        ⟨⟨PhF.up, none, none, none, none, x0, x1, x2, x3⟩,
          [x7, x6, x5] ++ (x4 :: x3 :: x2 :: x1 :: none :: P.reverse), none, []⟩
      = ⟨⟨PhF.scan, none, none, none, none, x0, x1, x2, x3⟩,
          x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: none :: P.reverse, x7, [none]⟩ := by
    simp only [TM.run]
    rw [fx_up_stop none none none none x0 x1 x2 x3
          ([x7, x6, x5] ++ (x4 :: x3 :: x2 :: x1 :: none :: P.reverse)) []]
    rw [show [x7, x6, x5] ++ (x4 :: x3 :: x2 :: x1 :: none :: P.reverse)
          = x7 :: x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: none :: P.reverse from rfl]
    rw [fx_back none none none none x0 x1 x2 x3
          (x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: none :: P.reverse) x7 none []]
  have hD : fix8TM.run 8
        ⟨⟨PhF.scan, none, none, none, none, x0, x1, x2, x3⟩,
          x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: none :: P.reverse, x7, [none]⟩
      = ⟨⟨PhF.r0, none, none, none, none, x0, x1, x2, x3⟩, P.reverse, x4,
          [x5, x6, x7, none, none, none, none, none]⟩ := by
    have hkey : scanHead8 [x6, x5, x4, x3, x2, x1] x7 none none none none = x4 := rfl
    have hkey2 : scanRight8 [x6, x5, x4, x3, x2, x1] x7 none none none none [none]
        = [x5, x6, x7, none, none, none, none, none] := rfl
    have hL : x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: none :: P.reverse
        = [x6, x5, x4, x3, x2, x1] ++ (none :: P.reverse) := rfl
    rw [show (8 : ℕ) = [x6, x5, x4, x3, x2, x1].length + 2 from rfl, hL,
        scan_run [x6, x5, x4, x3, x2, x1] P.reverse x7 none none none none
          x0 x1 x2 x3 [none] h7
          (by
            intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
            exacts [h6, h5, h4, h3, h2, h1]),
        hkey, hkey2]
  have hE : fix8TM.run 4
        ⟨⟨PhF.r0, none, none, none, none, x0, x1, x2, x3⟩, P.reverse, x4,
          [x5, x6, x7, none, none, none, none, none]⟩
      = ⟨⟨PhF.pre, none, none, none, none, none, none, none, none⟩,
          x3 :: x2 :: x1 :: x0 :: P.reverse, none, [none, none, none, none]⟩ := by
    simp only [TM.run]
    rw [fx_r0 none none none none x0 x1 x2 x3 P.reverse x4 x5
          [x6, x7, none, none, none, none, none]]
    rw [fx_r1 none none none none x0 x1 x2 x3 (x0 :: P.reverse) x5 x6
          [x7, none, none, none, none, none]]
    rw [fx_r2 none none none none x0 x1 x2 x3 (x1 :: x0 :: P.reverse) x6 x7
          [none, none, none, none, none]]
    rw [fx_r3 none none none none x0 x1 x2 x3 (x2 :: x1 :: x0 :: P.reverse) x7 none
          [none, none, none, none]]
  rw [show (23 : ℕ) = 5 + 18 from rfl, TM.run_add, hA]
  rw [show (18 : ℕ) = 4 + 14 from rfl, TM.run_add, hB]
  rw [show (14 : ℕ) = 2 + 12 from rfl, TM.run_add, hC]
  rw [show (12 : ℕ) = 8 + 4 from rfl, TM.run_add, hD]
  rw [hE]

/-- **对照 L260 `round2_halts`**：单轮出口读头落在**下一块首格**（空白），只需 `1` 步
`pre → done` 干净停机；而不是 L260 那台机器 `7` 步的退化停机（`up` 遇空白即停 + `adv1`
读空白即停）。这正是根因②被消掉的机检证据。 -/
theorem round8_then_halt (P : List (Option Bool))
    (x0 x1 x2 x3 x4 x5 x6 x7 : Option Bool)
    (h0 : x0 ≠ none) (h1 : x1 ≠ none) (h2 : x2 ≠ none) (h3 : x3 ≠ none)
    (h4 : x4 ≠ none) (h5 : x5 ≠ none) (h6 : x6 ≠ none) (h7 : x7 ≠ none) :
    fix8TM.run 24
        ⟨⟨PhF.pre, none, none, none, none, none, none, none, none⟩, P.reverse, x0,
          [x1, x2, x3, x4, x5, x6, x7]⟩
      = ⟨⟨PhF.done, none, none, none, none, none, none, none, none⟩,
          x3 :: x2 :: x1 :: x0 :: P.reverse, none, [none, none, none, none]⟩ := by
  rw [show (24 : ℕ) = 23 + 1 from rfl, TM.run_add]
  rw [round8_last P x0 x1 x2 x3 x4 x5 x6 x7 h0 h1 h2 h3 h4 h5 h6 h7]
  simp only [TM.run]
  rw [fx_pre_halt none none none none none none none none
        (x3 :: x2 :: x1 :: x0 :: P.reverse) [none, none, none, none]]

/-! ## 6. 步数账 -/

/-- 单轮 23 步 ≤ `4·(8+4)²`。 -/
theorem round8_last_cost : 23 ≤ 4 * (8 * 1 + 4) ^ 2 := by norm_num

end InterpBCompact8Fix
end PvsNP

#print axioms PvsNP.InterpBCompact8Fix.fx_not_halted
#print axioms PvsNP.InterpBCompact8Fix.up_run
#print axioms PvsNP.InterpBCompact8Fix.scan_run
#print axioms PvsNP.InterpBCompact8Fix.round8_last
#print axioms PvsNP.InterpBCompact8Fix.round8_last_cost
#print axioms PvsNP.InterpBCompact8Fix.round8_then_halt
