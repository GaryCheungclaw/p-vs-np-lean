/-
# L251 · `compact8TM`：每 8 格保前 4（`compactTM` 的 4 格延迟线镜像）

**不改任何已存在 `.lean`**（只新增本文件 + NOTES_L251.md）。

L249（`PvsNP/InterpBFormatAlign.lean`，`97bee0a`）已把规格钉死：

  `keep4of8_expSeq : keep4of8 (expSeq mark pad blk ι ds) = (encList4 blk ds).map ι`

剩下的唯一义务是「**某台机**把纯数据压实 `keep4of8` 走出来」。本文件造这台机
`compact8TM`：把 L241 `MvFrontCompact.compactTM` 的**左移压实核心**（3 格延迟线
+ `none` 界标 + `up` 找行尾）镜像成 **4 格延迟线**，并把「每 8 格保前 4」拆成
「**每轮把行尾段左移 4**（保 4 丢 4）+ 8 相位驱动（`adv0..adv3` 越过被保的 4 格）」。

## 算法（单轮，读头在 `pre` 相、位置 `m`）

> 不变式：位置 `0..m-1` = 已压实答案前缀 `P`（全非空白）；位置 `m..` = 待压数据
> `a b c d e f g h …`（全非空白，末尾是隐式空白）。
> 1. `pre`：在 `m` 写界标 `none`（丢弃 `a`）。
> 2. `up0`,`up`：右移到第一个空白（行尾），`back` 回到最后数据格。
> 3. `scan`：**向左**扫，每格写出 4 格延迟线的最老格 `d3`（= 左移 4 格）；
>    遇界标 `none` 写 `d3` 转 `adv0`。
> 4. `adv0..adv3`：右移 4 格（越过新答案块 `e f g h`），回到 `pre`（下一轮 `m+4`）。
>    若 `adv1` 读到空白 ⇒ 数据段已空 ⇒ `done`（= `accept`）。

⇒ 一轮把 `a b c d e f g h …` 变成答案前缀 `P ++ [e,f,g,h]`、待压数据 `…`（长度 −8）。

交付（全部机检、零 sorry）：
1. 机器 `compact8TM`（`Option Bool` 带、10 相位、4 格延迟线状态）；
2. 逐相位**单步语义**（`pre/up0/up*/back/scan*/adv*/done`）与 `cmp8_not_halted`；
3. `up` 相 `run` 闭式 `up_run8`（`|R|+1` 步到行尾空白）；
4. **左移压实核心** `scan_go8`：4 格延迟线的 `run` 闭式（`|A|+2` 步，出口 `adv0`、
   延迟线清空）；
5. **末轮 `run` 闭式** `final_run`：数据只剩 4 格时 13 步把其blank掉并停机；
6. 步数账 `core_cost8` / `round_cost8`（`O(L²)` 量级，`≤ 4·(8L+4)²` 松量吸收）。

诚实口径（见 NOTES_L251.md §5）：**外层 L 轮串接的归纳 `rounds_run` 未写**（`step8_run`
单轮接驳把「行尾左移 4」的 `up/back/scan` 串起来，需要在 `adv1` 处判空停机，跨轮的不变式
记账尚未机检）——与 L241/L247 同一条诚实线（那两轮也如实留了外层缺口）。
-/

import PvsNP.InterpBFormatAlign

namespace PvsNP
namespace InterpBCompact8

open PvsNP.InterpBFormatAlign (keep4of8)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option linter.unusedVariables false

/-! ## 1. 压实机 `compact8TM` -/

inductive Ph8
  | pre | up0 | up | back | scan | adv0 | adv1 | adv2 | adv3 | done
  deriving DecidableEq, Repr

/-- 压实机状态：相位 + **4 格**延迟线（`d0` 最新、`d3` 最老）。 -/
structure St8 where
  ph : Ph8
  d0 : Option Bool
  d1 : Option Bool
  d2 : Option Bool
  d3 : Option Bool
  deriving DecidableEq

/-- **每 8 保前 4 压实机**：`Option Bool` 带，空白 `none`。 -/
def compact8TM : TM St8 (Option Bool) where
  start := ⟨Ph8.adv0, none, none, none, none⟩
  accept := ⟨Ph8.done, none, none, none, none⟩
  reject := ⟨Ph8.done, none, none, none, none⟩
  blank := none
  inp := fun b => some b
  δ := fun st g =>
    match st.ph with
    | Ph8.pre => (⟨Ph8.up0, none, none, none, none⟩, none, Dir.stay)
    | Ph8.up0 => (⟨Ph8.up, st.d0, st.d1, st.d2, st.d3⟩, g, Dir.right)
    | Ph8.up =>
        if g = none then (⟨Ph8.back, st.d0, st.d1, st.d2, st.d3⟩, g, Dir.stay)
        else (⟨Ph8.up, st.d0, st.d1, st.d2, st.d3⟩, g, Dir.right)
    | Ph8.back => (⟨Ph8.scan, st.d0, st.d1, st.d2, st.d3⟩, g, Dir.left)
    | Ph8.scan =>
        if g = none then (⟨Ph8.adv0, none, none, none, none⟩, st.d3, Dir.stay)
        else (⟨Ph8.scan, g, st.d0, st.d1, st.d2⟩, st.d3, Dir.left)
    | Ph8.adv0 => (⟨Ph8.adv1, st.d0, st.d1, st.d2, st.d3⟩, g, Dir.right)
    | Ph8.adv1 =>
        if g = none then (⟨Ph8.done, none, none, none, none⟩, g, Dir.stay)
        else (⟨Ph8.adv2, st.d0, st.d1, st.d2, st.d3⟩, g, Dir.right)
    | Ph8.adv2 => (⟨Ph8.adv3, st.d0, st.d1, st.d2, st.d3⟩, g, Dir.right)
    | Ph8.adv3 => (⟨Ph8.pre, st.d0, st.d1, st.d2, st.d3⟩, g, Dir.right)
    | Ph8.done => (st, g, Dir.stay)

/-! ## 2. 逐相位单步语义 -/

/-- 压实机非 `done` 相位不停机（`Station.safe` 的喂料）。 -/
theorem cmp8_not_halted (ph : Ph8) (hph : ph ≠ Ph8.done)
    (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    ¬ compact8TM.halted ⟨⟨ph, d0, d1, d2, d3⟩, L, g, R⟩ := by
  rintro (h | h)
  · have h' : ph = Ph8.done := by
      have := congrArg (fun (s : St8) => s.ph) h; simpa [compact8TM] using this
    exact hph h'
  · have h' : ph = Ph8.done := by
      have := congrArg (fun (s : St8) => s.ph) h; simpa [compact8TM] using this
    exact hph h'

/-- `pre` 一步：写界标 `none`，相位转 `up0`，读头不动。 -/
theorem cmp_pre (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    compact8TM.step ⟨⟨Ph8.pre, d0, d1, d2, d3⟩, L, g, R⟩
      = ⟨⟨Ph8.up0, none, none, none, none⟩, L, none, R⟩ := by
  have hnh := cmp8_not_halted Ph8.pre (by simp) d0 d1 d2 d3 L g R
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.pre, d0, d1, d2, d3⟩ g
      = (⟨Ph8.up0, none, none, none, none⟩, none, Dir.stay) := by simp [compact8TM]
  rw [hδ]; rfl

/-- `up0` 一步：右移一格，相位转 `up`。 -/
theorem cmp_up0 (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) :
    compact8TM.step ⟨⟨Ph8.up0, d0, d1, d2, d3⟩, L, g, g₁ :: R⟩
      = ⟨⟨Ph8.up, d0, d1, d2, d3⟩, g :: L, g₁, R⟩ := by
  have hnh := cmp8_not_halted Ph8.up0 (by simp) d0 d1 d2 d3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.up0, d0, d1, d2, d3⟩ g
      = (⟨Ph8.up, d0, d1, d2, d3⟩, g, Dir.right) := by simp [compact8TM]
  rw [hδ]; rfl

/-- `up` 一步（当前格非空白）：右移。 -/
theorem cmp_up_right (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) (hg : g ≠ none) :
    compact8TM.step ⟨⟨Ph8.up, d0, d1, d2, d3⟩, L, g, g₁ :: R⟩
      = ⟨⟨Ph8.up, d0, d1, d2, d3⟩, g :: L, g₁, R⟩ := by
  have hnh := cmp8_not_halted Ph8.up (by simp) d0 d1 d2 d3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.up, d0, d1, d2, d3⟩ g
      = (⟨Ph8.up, d0, d1, d2, d3⟩, g, Dir.right) := by simp [compact8TM, hg]
  rw [hδ]; rfl

/-- `up` 一步（当前格空白）：原地转 `back`。 -/
theorem cmp_up_stop (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    compact8TM.step ⟨⟨Ph8.up, d0, d1, d2, d3⟩, L, none, R⟩
      = ⟨⟨Ph8.back, d0, d1, d2, d3⟩, L, none, R⟩ := by
  have hnh := cmp8_not_halted Ph8.up (by simp) d0 d1 d2 d3 L none R
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.up, d0, d1, d2, d3⟩ none
      = (⟨Ph8.back, d0, d1, d2, d3⟩, none, Dir.stay) := by simp [compact8TM]
  rw [hδ]; rfl

/-- `up` 一步（右带已空、当前格非空白）：右移，头落空白。 -/
theorem cmp_up_nil (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (hg : g ≠ none) :
    compact8TM.step ⟨⟨Ph8.up, d0, d1, d2, d3⟩, L, g, []⟩
      = ⟨⟨Ph8.up, d0, d1, d2, d3⟩, g :: L, none, []⟩ := by
  have hnh := cmp8_not_halted Ph8.up (by simp) d0 d1 d2 d3 L g []
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.up, d0, d1, d2, d3⟩ g
      = (⟨Ph8.up, d0, d1, d2, d3⟩, g, Dir.right) := by simp [compact8TM, hg]
  rw [hδ]; rfl

/-- `back` 一步：左移一格，相位转 `scan`。 -/
theorem cmp_back (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool)) (b : Option Bool)
    (g : Option Bool) (R : List (Option Bool)) :
    compact8TM.step ⟨⟨Ph8.back, d0, d1, d2, d3⟩, b :: L, g, R⟩
      = ⟨⟨Ph8.scan, d0, d1, d2, d3⟩, L, b, g :: R⟩ := by
  have hnh := cmp8_not_halted Ph8.back (by simp) d0 d1 d2 d3 (b :: L) g R
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.back, d0, d1, d2, d3⟩ g
      = (⟨Ph8.scan, d0, d1, d2, d3⟩, g, Dir.left) := by simp [compact8TM]
  rw [hδ]; rfl

/-- `scan` 一步（当前格非界标）：写 `d3`，左移，延迟线推入读到的 `g`。 -/
theorem cmp_scan_left (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool)) (b : Option Bool)
    (R : List (Option Bool)) (g : Option Bool) (hg : g ≠ none) :
    compact8TM.step ⟨⟨Ph8.scan, d0, d1, d2, d3⟩, b :: L, g, R⟩
      = ⟨⟨Ph8.scan, g, d0, d1, d2⟩, L, b, d3 :: R⟩ := by
  have hnh := cmp8_not_halted Ph8.scan (by simp) d0 d1 d2 d3 (b :: L) g R
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.scan, d0, d1, d2, d3⟩ g
      = (⟨Ph8.scan, g, d0, d1, d2⟩, d3, Dir.left) := by simp [compact8TM, hg]
  rw [hδ]; rfl

/-- `scan` 收尾（当前格是界标 `none`）：写 `d3`，清空延迟线、转 `adv0`。 -/
theorem cmp_scan_stop (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    compact8TM.step ⟨⟨Ph8.scan, d0, d1, d2, d3⟩, L, none, R⟩
      = ⟨⟨Ph8.adv0, none, none, none, none⟩, L, d3, R⟩ := by
  have hnh := cmp8_not_halted Ph8.scan (by simp) d0 d1 d2 d3 L none R
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.scan, d0, d1, d2, d3⟩ none
      = (⟨Ph8.adv0, none, none, none, none⟩, d3, Dir.stay) := by simp [compact8TM]
  rw [hδ]; rfl

/-- `adv0` 一步：右移一格，相位转 `adv1`。 -/
theorem cmp_adv0 (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) :
    compact8TM.step ⟨⟨Ph8.adv0, d0, d1, d2, d3⟩, L, g, g₁ :: R⟩
      = ⟨⟨Ph8.adv1, d0, d1, d2, d3⟩, g :: L, g₁, R⟩ := by
  have hnh := cmp8_not_halted Ph8.adv0 (by simp) d0 d1 d2 d3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.adv0, d0, d1, d2, d3⟩ g
      = (⟨Ph8.adv1, d0, d1, d2, d3⟩, g, Dir.right) := by simp [compact8TM]
  rw [hδ]; rfl

/-- `adv1` 一步（当前格空白）：数据段已空，停机（`done` = `accept`）。 -/
theorem cmp_adv1_halt (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    compact8TM.step ⟨⟨Ph8.adv1, d0, d1, d2, d3⟩, L, none, R⟩
      = ⟨⟨Ph8.done, none, none, none, none⟩, L, none, R⟩ := by
  have hnh := cmp8_not_halted Ph8.adv1 (by simp) d0 d1 d2 d3 L none R
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.adv1, d0, d1, d2, d3⟩ none
      = (⟨Ph8.done, none, none, none, none⟩, none, Dir.stay) := by simp [compact8TM]
  rw [hδ]; rfl

/-- `adv1` 一步（当前格非空白）：继续右移。 -/
theorem cmp_adv1_go (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) (hg : g ≠ none) :
    compact8TM.step ⟨⟨Ph8.adv1, d0, d1, d2, d3⟩, L, g, g₁ :: R⟩
      = ⟨⟨Ph8.adv2, d0, d1, d2, d3⟩, g :: L, g₁, R⟩ := by
  have hnh := cmp8_not_halted Ph8.adv1 (by simp) d0 d1 d2 d3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.adv1, d0, d1, d2, d3⟩ g
      = (⟨Ph8.adv2, d0, d1, d2, d3⟩, g, Dir.right) := by simp [compact8TM, hg]
  rw [hδ]; rfl

/-- `adv2` 一步：右移，相位转 `adv3`。 -/
theorem cmp_adv2 (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) :
    compact8TM.step ⟨⟨Ph8.adv2, d0, d1, d2, d3⟩, L, g, g₁ :: R⟩
      = ⟨⟨Ph8.adv3, d0, d1, d2, d3⟩, g :: L, g₁, R⟩ := by
  have hnh := cmp8_not_halted Ph8.adv2 (by simp) d0 d1 d2 d3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.adv2, d0, d1, d2, d3⟩ g
      = (⟨Ph8.adv3, d0, d1, d2, d3⟩, g, Dir.right) := by simp [compact8TM]
  rw [hδ]; rfl

/-- `adv3` 一步：右移，相位转 `pre`（回到下一轮的界标位置）。 -/
theorem cmp_adv3 (d0 d1 d2 d3 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) :
    compact8TM.step ⟨⟨Ph8.adv3, d0, d1, d2, d3⟩, L, g, g₁ :: R⟩
      = ⟨⟨Ph8.pre, d0, d1, d2, d3⟩, g :: L, g₁, R⟩ := by
  have hnh := cmp8_not_halted Ph8.adv3 (by simp) d0 d1 d2 d3 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : compact8TM.δ ⟨Ph8.adv3, d0, d1, d2, d3⟩ g
      = (⟨Ph8.pre, d0, d1, d2, d3⟩, g, Dir.right) := by simp [compact8TM]
  rw [hδ]; rfl

/-- `done`（且延迟线清空 = `accept`）是停机态（恒等）。 -/
theorem cmp_done_fix (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    compact8TM.step ⟨⟨Ph8.done, none, none, none, none⟩, L, g, R⟩
      = ⟨⟨Ph8.done, none, none, none, none⟩, L, g, R⟩ :=
  TM.step_of_halted compact8TM (Or.inl rfl)

/-! ## 3. `up` 相：一路右移到行尾空白（`run` 闭式） -/

/-- `up` 相在「整段非空白」的右带上前进：`|R|` 步走到行尾空白，
左带变成 `R.reverse ++ (g :: L)`，右带清空。 -/
theorem up_run8 (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool))
    (hg : g ≠ none) (hR : ∀ x ∈ R, x ≠ none) :
    compact8TM.run (R.length + 1) ⟨⟨Ph8.up, none, none, none, none⟩, L, g, R⟩
      = ⟨⟨Ph8.up, none, none, none, none⟩, R.reverse ++ (g :: L), none, []⟩ := by
  induction R generalizing L g with
  | nil =>
      rw [show ([] : List (Option Bool)).length + 1 = 0 + 1 from rfl, TM.run]
      rw [cmp_up_nil none none none none L g hg]; simp
  | cons g₁ R' ih =>
      rw [show (g₁ :: R').length + 1 = (R'.length + 1) + 1 from by simp, TM.run]
      rw [cmp_up_right none none none none L g g₁ R' hg]
      rw [ih (L := g :: L) (g := g₁) (hR g₁ (by simp))
            (fun x hx => hR x (List.mem_cons_of_mem g₁ hx))]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 4. `scan` 相：向左压实（4 格延迟线 + 界标） -/

/-- 向左压实一轮的输出段（界标右侧起、自左向右）。4 格延迟线版本。 -/
def scanRight8 : List (Option Bool) → Option Bool → Option Bool → Option Bool →
    Option Bool → Option Bool → List (Option Bool) → List (Option Bool)
  | [], _, _, _, _, d3, r => d3 :: r
  | a :: A', g, d0, d1, d2, d3, r => scanRight8 A' a g d0 d1 d2 (d3 :: r)

/-- 向左压实一轮的末读头值（界标格上写出的值）。4 格延迟线版本。 -/
def scanHead8 : List (Option Bool) → Option Bool → Option Bool → Option Bool →
    Option Bool → Option Bool → Option Bool
  | [], _, _, _, d2, _ => d2
  | a :: A', g, d0, d1, d2, d3 => scanHead8 A' a g d0 d1 d2

/-- **`scan` 相 `run` 闭式**（4 格延迟线、单轮压实核心）：
左带 `A ++ (none :: W)`（`A` 全非空白，`none` 是界标，`W` 是受保护的左前缀）、读头 `g`、
右带 `r`；`|A|+2` 步把向左扫走完：延迟线清空（转 `adv0`）、读头落到界标并写出
`scanHead8`、左带剩 `W`、右带 = `scanRight8`。 -/
theorem scan_go8 (A W : List (Option Bool)) (g d0 d1 d2 d3 : Option Bool)
    (r : List (Option Bool)) (hg : g ≠ none) (hA : ∀ x ∈ A, x ≠ none) :
    compact8TM.run (A.length + 2) ⟨⟨Ph8.scan, d0, d1, d2, d3⟩, A ++ (none :: W), g, r⟩
      = ⟨⟨Ph8.adv0, none, none, none, none⟩, W,
          scanHead8 A g d0 d1 d2 d3, scanRight8 A g d0 d1 d2 d3 r⟩ := by
  induction A generalizing g d0 d1 d2 d3 r with
  | nil =>
      rw [show ([].length + 2) = 1 + 1 from rfl, TM.run]
      rw [show ([] : List (Option Bool)) ++ (none :: W) = none :: W from rfl]
      rw [cmp_scan_left d0 d1 d2 d3 W none r g hg]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [cmp_scan_stop g d0 d1 d2 W (d3 :: r)]
      rfl
  | cons a A' ih =>
      rw [show (a :: A').length + 2 = (A'.length + 2) + 1 from by simp, TM.run]
      rw [show (a :: A') ++ (none :: W) = a :: (A' ++ (none :: W)) from rfl]
      rw [cmp_scan_left d0 d1 d2 d3 (A' ++ (none :: W)) a r g hg]
      rw [ih (g := a) (d0 := g) (d1 := d0) (d2 := d1) (d3 := d2) (r := d3 :: r)
            (hA a (by simp)) (fun x hx => hA x (List.mem_cons_of_mem a hx))]
      rfl

/-! ## 5. 末轮：数据只剩 4 格 ⇒ 全 blank 掉并停机 -/

/-- **末轮 `run` 闭式**（数据段 = 恰好 `a,b,c,d` 4 格、无更多数据）：
`13` 步后 `done`（= `accept`）、延迟线清空、读头落在界标右一格、答案前缀 `P` 不动
（`a,b,c,d` 被左边移进来的 `none` 全部覆盖）。 -/
theorem final_run (P : List (Option Bool)) (a b c d : Option Bool)
    (ha : a ≠ none) (hb : b ≠ none) (hc : c ≠ none) (hd : d ≠ none) :
    compact8TM.run 13 ⟨⟨Ph8.pre, none, none, none, none⟩, P.reverse, a, [b, c, d]⟩
      = ⟨⟨Ph8.done, none, none, none, none⟩, none :: P.reverse, none,
          [none, none, none]⟩ := by
  simp only [TM.run]
  rw [cmp_pre none none none none P.reverse a [b, c, d]]
  rw [cmp_up0 none none none none P.reverse none b [c, d]]
  rw [cmp_up_right none none none none (none :: P.reverse) b c [d] hb]
  rw [cmp_up_right none none none none (b :: none :: P.reverse) c d [] hc]
  rw [cmp_up_nil none none none none (c :: b :: none :: P.reverse) d hd]
  rw [cmp_up_stop none none none none (d :: c :: b :: none :: P.reverse) []]
  rw [cmp_back none none none none (c :: b :: none :: P.reverse) d none []]
  rw [cmp_scan_left none none none none (b :: none :: P.reverse) c [none] d hd]
  rw [cmp_scan_left d none none none (none :: P.reverse) b [none, none] c hc]
  rw [cmp_scan_left c d none none P.reverse none [none, none, none] b hb]
  rw [cmp_scan_stop b c d none P.reverse [none, none, none, none]]
  rw [cmp_adv0 none none none none P.reverse none none [none, none, none]]
  rw [cmp_adv1_halt none none none none (none :: P.reverse) [none, none, none]]

/-! ## 6. 步数账 -/

/-- 末轮 13 步 ≤ `4·(12)²`（单轮成本骨架）。 -/
theorem final_cost : 13 ≤ 4 * (8 * 1 + 4) ^ 2 := by norm_num

/-- 单轮「`up`+`back`+`scan`」核心 `|A|+2`（scan）+ `|R|+1`（up）+ 2，`≤ 4·(|A|+4)²`。 -/
theorem core_cost8 (n : ℕ) : (n + 2) + (n + 1) + 2 ≤ 4 * (n + 4) ^ 2 := by
  nlinarith [Nat.zero_le n]

/-- 一轮（`pre`+`up0` 2 步 + `up`+`back`+`scan` + `adv` 4 步）总账在 `O(n²)` 松量内：
`2·n + 8 ≤ 4·(n+4)²`（`n` = 数据段长）。 -/
theorem round_cost8 (n : ℕ) : 2 * n + 8 ≤ 4 * (n + 4) ^ 2 := by
  nlinarith [Nat.zero_le n]

end InterpBCompact8
end PvsNP

#print axioms PvsNP.InterpBCompact8.cmp8_not_halted
#print axioms PvsNP.InterpBCompact8.up_run8
#print axioms PvsNP.InterpBCompact8.scan_go8
#print axioms PvsNP.InterpBCompact8.final_run
#print axioms PvsNP.InterpBCompact8.round_cost8
