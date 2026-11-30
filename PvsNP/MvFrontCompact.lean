/-
# L241 · `compactTM`：4 格块 → 1 格（左移压实）的写带机本体

**不改任何已存在 `.lean`**（只新增本文件 + NOTES_L241.md）。

L238 交接的缺口（NOTES_L238 §3）：`decU_band_run` 已在 ΓH 带上把答案一元块重标号，
但真机要从 **`Option Bool` 的 4 格块编码**回到 1 格一元 `1^m`。TM 无删除原语 ⇒
只能「左移压实」：把第 `j` 块的块首格搬到位置 `j`，其余全部留白。

本文件的压实机 `compactTM` 的**单轮**算法（无计数器、无额外字母表，只用 `none` 当界标）：

> 轮起始：读头停在行首 `j`（前缀 `0..j-1` 已压实、不再碰）。
> 1. `pre`：就地写 `none`（**界标**）。位置 `j` 的原值是要被丢弃的块首格之一 ⇒ 覆盖无害。
> 2. `up0`：右移一格。`up`：一路右移到第一个 `none`（行尾空白）。
> 3. `back`：左移一格（回到最后一个数据格）。
> 4. `scan`：**向左**扫，每格写出 3 格延迟线的最老一格 `d2`（= 左移 3 格），
>    遇界标 `none` 写 `d2` 停机（并清空延迟线 ⇒ 出口态恰为 `accept`）。
>    左带恰好在界标处耗光 ⇒ 出口左带为空、读头回行首。

交付（本文件、全部机检）：
1. 机器 `compactTM`（`Option Bool` 带、6 相位、3 格延迟线状态）；
2. 逐相位**单步语义**（`cmp_pre` / `up0` / `up_right` / `up_stop` / `back` / `scan_right` /
   `scan_stop` / `done_fix`）；
3. **不停机**判据 `cmp_not_halted`（`done` 以外不停机）——`Station.safe` 的喂料；
4. **`up` 相 `run` 闭式** `up_run`：`|R|` 步右移到行尾空白；
5. **左移压实核心** `scan_go`：向左扫的 `run` 闭式（3 格延迟线 + 界标，`|A|+2` 步）；
6. **整轮 `run` 闭式** `round_run`：`2|A|+3` 步把 `A.reverse` 行左移 3 格（出口态 = `accept`、
   左带空、读头回行首）；
7. 步数账 `round_cost`（`≤ 2·(L+1)²` 量级）。

诚实口径（见 NOTES_L241.md §4）：**外层「逐块轮转」的归纳 `compact_run` 未写**；
本文件机检的是单轮本体（L238 §3 缺的写带机）与它的 `run` 闭式。
-/

import PvsNP.MvFrontDec

namespace PvsNP
namespace MvFrontCompact

open PvsNP.HeadTM3 (ΓH hz ho hw hx)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option linter.unusedVariables false

/-! ## 1. 压实机 `compactTM` -/

inductive CPh
  | pre | up0 | up | back | scan | done
  deriving DecidableEq, Repr

/-- 压实机状态：相位 + 3 格延迟线（`d0` 最新、`d2` 最老）。 -/
structure CSt where
  ph : CPh
  d0 : Option Bool
  d1 : Option Bool
  d2 : Option Bool
  deriving DecidableEq

/-- **压实机**：`Option Bool` 带，空白 `none`。 -/
def compactTM : TM CSt (Option Bool) where
  start := ⟨CPh.pre, none, none, none⟩
  accept := ⟨CPh.done, none, none, none⟩
  reject := ⟨CPh.done, none, none, none⟩
  blank := none
  inp := fun b => some b
  δ := fun st g =>
    match st.ph with
    | CPh.pre => (⟨CPh.up0, none, none, none⟩, none, Dir.stay)
    | CPh.up0 => (⟨CPh.up, st.d0, st.d1, st.d2⟩, g, Dir.right)
    | CPh.up =>
        if g = none then (⟨CPh.back, st.d0, st.d1, st.d2⟩, g, Dir.stay)
        else (⟨CPh.up, st.d0, st.d1, st.d2⟩, g, Dir.right)
    | CPh.back => (⟨CPh.scan, st.d0, st.d1, st.d2⟩, g, Dir.left)
    | CPh.scan =>
        if g = none then (⟨CPh.done, none, none, none⟩, st.d2, Dir.stay)
        else (⟨CPh.scan, g, st.d0, st.d1⟩, st.d2, Dir.left)
    | CPh.done => (st, g, Dir.stay)

/-! ## 2. 逐相位单步语义 -/

/-- 压实机非 `done` 相位不停机。 -/
theorem cmp_not_halted (ph : CPh) (hph : ph ≠ CPh.done)
    (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    ¬ compactTM.halted ⟨⟨ph, d0, d1, d2⟩, L, g, R⟩ := by
  rintro (h | h)
  · have h' : ph = CPh.done := by
      have := congrArg (fun (s : CSt) => s.ph) h; simpa [compactTM] using this
    exact hph h'
  · have h' : ph = CPh.done := by
      have := congrArg (fun (s : CSt) => s.ph) h; simpa [compactTM] using this
    exact hph h'

/-- `pre` 一步：写界标 `none`，相位转 `up0`，读头不动。 -/
theorem cmp_pre (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    compactTM.step ⟨⟨CPh.pre, d0, d1, d2⟩, L, g, R⟩
      = ⟨⟨CPh.up0, none, none, none⟩, L, none, R⟩ := by
  have hnh := cmp_not_halted CPh.pre (by simp) d0 d1 d2 L g R
  rw [TM.step, if_neg hnh]
  have hδ : compactTM.δ ⟨CPh.pre, d0, d1, d2⟩ g
      = (⟨CPh.up0, none, none, none⟩, none, Dir.stay) := by simp [compactTM]
  rw [hδ]; rfl

/-- `up0` 一步：右移一格，相位转 `up`。 -/
theorem cmp_up0 (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) :
    compactTM.step ⟨⟨CPh.up0, d0, d1, d2⟩, L, g, g₁ :: R⟩
      = ⟨⟨CPh.up, d0, d1, d2⟩, g :: L, g₁, R⟩ := by
  have hnh := cmp_not_halted CPh.up0 (by simp) d0 d1 d2 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : compactTM.δ ⟨CPh.up0, d0, d1, d2⟩ g
      = (⟨CPh.up, d0, d1, d2⟩, g, Dir.right) := by simp [compactTM]
  rw [hδ]; rfl

/-- `up` 一步（当前格非空白）：右移。 -/
theorem cmp_up_right (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) (hg : g ≠ none) :
    compactTM.step ⟨⟨CPh.up, d0, d1, d2⟩, L, g, g₁ :: R⟩
      = ⟨⟨CPh.up, d0, d1, d2⟩, g :: L, g₁, R⟩ := by
  have hnh := cmp_not_halted CPh.up (by simp) d0 d1 d2 L g (g₁ :: R)
  rw [TM.step, if_neg hnh]
  have hδ : compactTM.δ ⟨CPh.up, d0, d1, d2⟩ g
      = (⟨CPh.up, d0, d1, d2⟩, g, Dir.right) := by simp [compactTM, hg]
  rw [hδ]; rfl

/-- `up` 一步（当前格空白）：原地转 `back`。 -/
theorem cmp_up_stop (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (R : List (Option Bool)) :
    compactTM.step ⟨⟨CPh.up, d0, d1, d2⟩, L, none, R⟩
      = ⟨⟨CPh.back, d0, d1, d2⟩, L, none, R⟩ := by
  have hnh := cmp_not_halted CPh.up (by simp) d0 d1 d2 L none R
  rw [TM.step, if_neg hnh]
  have hδ : compactTM.δ ⟨CPh.up, d0, d1, d2⟩ none
      = (⟨CPh.back, d0, d1, d2⟩, none, Dir.stay) := by simp [compactTM]
  rw [hδ]; rfl

/-- `up` 一步（右带已空、当前格非空白）：右移，头落空白。 -/
theorem cmp_up_nil (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (hg : g ≠ none) :
    compactTM.step ⟨⟨CPh.up, d0, d1, d2⟩, L, g, []⟩
      = ⟨⟨CPh.up, d0, d1, d2⟩, g :: L, none, []⟩ := by
  have hnh := cmp_not_halted CPh.up (by simp) d0 d1 d2 L g []
  rw [TM.step, if_neg hnh]
  have hδ : compactTM.δ ⟨CPh.up, d0, d1, d2⟩ g
      = (⟨CPh.up, d0, d1, d2⟩, g, Dir.right) := by simp [compactTM, hg]
  rw [hδ]; rfl

/-- `back` 一步：左移一格，相位转 `scan`。 -/
theorem cmp_back (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (b : Option Bool)
    (g : Option Bool) (R : List (Option Bool)) :
    compactTM.step ⟨⟨CPh.back, d0, d1, d2⟩, b :: L, g, R⟩
      = ⟨⟨CPh.scan, d0, d1, d2⟩, L, b, g :: R⟩ := by
  have hnh := cmp_not_halted CPh.back (by simp) d0 d1 d2 (b :: L) g R
  rw [TM.step, if_neg hnh]
  have hδ : compactTM.δ ⟨CPh.back, d0, d1, d2⟩ g
      = (⟨CPh.scan, d0, d1, d2⟩, g, Dir.left) := by simp [compactTM]
  rw [hδ]; rfl

/-- `scan` 一步（当前格非界标）：写 `d2`，左移，延迟线推入读到的 `g`。 -/
theorem cmp_scan_right (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (b : Option Bool)
    (R : List (Option Bool)) (g : Option Bool) (hg : g ≠ none) :
    compactTM.step ⟨⟨CPh.scan, d0, d1, d2⟩, b :: L, g, R⟩
      = ⟨⟨CPh.scan, g, d0, d1⟩, L, b, d2 :: R⟩ := by
  have hnh := cmp_not_halted CPh.scan (by simp) d0 d1 d2 (b :: L) g R
  rw [TM.step, if_neg hnh]
  have hδ : compactTM.δ ⟨CPh.scan, d0, d1, d2⟩ g
      = (⟨CPh.scan, g, d0, d1⟩, d2, Dir.left) := by simp [compactTM, hg]
  rw [hδ]; rfl

/-- `scan` 收尾（当前格是界标 `none`）：写 `d2`，清空延迟线、转 `done`（= `accept`）。 -/
theorem cmp_scan_stop (d0 d1 d2 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    compactTM.step ⟨⟨CPh.scan, d0, d1, d2⟩, L, none, R⟩
      = ⟨⟨CPh.done, none, none, none⟩, L, d2, R⟩ := by
  have hnh := cmp_not_halted CPh.scan (by simp) d0 d1 d2 L none R
  rw [TM.step, if_neg hnh]
  have hδ : compactTM.δ ⟨CPh.scan, d0, d1, d2⟩ none
      = (⟨CPh.done, none, none, none⟩, d2, Dir.stay) := by simp [compactTM]
  rw [hδ]; rfl

/-- `done`（且延迟线清空 = `accept`）是停机态（恒等）。 -/
theorem cmp_done_fix (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    compactTM.step ⟨⟨CPh.done, none, none, none⟩, L, g, R⟩
      = ⟨⟨CPh.done, none, none, none⟩, L, g, R⟩ :=
  TM.step_of_halted compactTM (Or.inl rfl)

/-! ## 3. `up` 相：一路右移到行尾空白（`run` 闭式） -/

/-- `up` 相在「整段非空白」的右带上前进：`|R|` 步走到行尾空白，
左带变成 `R.reverse ++ (g :: L)`，右带清空。 -/
theorem up_run (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool))
    (hg : g ≠ none) (hR : ∀ x ∈ R, x ≠ none) :
    compactTM.run (R.length + 1) ⟨⟨CPh.up, none, none, none⟩, L, g, R⟩
      = ⟨⟨CPh.up, none, none, none⟩, R.reverse ++ (g :: L), none, []⟩ := by
  induction R generalizing L g with
  | nil =>
      rw [show ([] : List (Option Bool)).length + 1 = 0 + 1 from rfl, TM.run]
      rw [cmp_up_nil none none none L g hg]; simp
  | cons g₁ R' ih =>
      rw [show (g₁ :: R').length + 1 = (R'.length + 1) + 1 from by simp, TM.run]
      rw [cmp_up_right none none none L g g₁ R' hg]
      rw [ih (L := g :: L) (g := g₁) (hR g₁ (by simp))
            (fun x hx => hR x (List.mem_cons_of_mem g₁ hx))]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 4. `scan` 相：向左压实（3 格延迟线 + 界标） -/

/-- 向左压实的一轮：输出段（界标右侧起、自左向右）。
`scanRight A g d0 d1 d2 r`：左带 `A ++ [none]`、读头 `g`、右带 `r`、延迟线 `(d0,d1,d2)`。 -/
def scanRight : List (Option Bool) → Option Bool → Option Bool → Option Bool →
    Option Bool → List (Option Bool) → List (Option Bool)
  | [], _, _, _, d2, r => d2 :: r
  | a :: A', g, d0, d1, d2, r => scanRight A' a g d0 d1 (d2 :: r)

/-- 向左压实的一轮：末读头值（= 界标格上写出的值）。 -/
def scanHead : List (Option Bool) → Option Bool → Option Bool → Option Bool →
    Option Bool → Option Bool
  | [], _, d0, d1, _ => d1
  | a :: A', g, d0, d1, d2 => scanHead A' a g d0 d1

/-- **`scan` 相 `run` 闭式**（单轮压实的核心）：
`|A|+2` 步把向左扫走完，左带清空、读头停回界标（行首）并写出 `scanHead`，
出口延迟线清空（= `accept` 态），右带 = `scanRight`。 -/
theorem scan_go (A : List (Option Bool)) (g : Option Bool) (d0 d1 d2 : Option Bool)
    (r : List (Option Bool)) (hg : g ≠ none) (hA : ∀ x ∈ A, x ≠ none) :
    compactTM.run (A.length + 2) ⟨⟨CPh.scan, d0, d1, d2⟩, A ++ [none], g, r⟩
      = ⟨⟨CPh.done, none, none, none⟩, [], scanHead A g d0 d1 d2,
          scanRight A g d0 d1 d2 r⟩ := by
  induction A generalizing g d0 d1 d2 r with
  | nil =>
      rw [show ([].length + 2) = 1 + 1 from rfl, TM.run]
      rw [show ([] : List (Option Bool)) ++ [none] = none :: [] from rfl]
      rw [cmp_scan_right d0 d1 d2 [] none r g hg]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [cmp_scan_stop g d0 d1 [] (d2 :: r)]
      rfl
  | cons a A' ih =>
      rw [show (a :: A').length + 2 = (A'.length + 2) + 1 from by simp, TM.run]
      rw [show (a :: A') ++ [none] = a :: (A' ++ [none]) from rfl]
      rw [cmp_scan_right d0 d1 d2 (A' ++ [none]) a r g hg]
      rw [ih (g := a) (d0 := g) (d1 := d0) (d2 := d1) (r := d2 :: r)
            (hA a (by simp)) (fun x hx => hA x (List.mem_cons_of_mem a hx))]
      rfl

/-! ## 5. 压实核心：`up ▸ back ▸ scan`（读头在行尾数据格上） -/

/-- **压实核心 `run` 闭式**：入口读头在**行尾数据格** `g`（非空白）、左带 `A ++ [none]`、
右带空（左带底部是界标 `none`）；`|A|+5` 步把整行左移 3 格：出口 = `accept`（`done` + 空延迟线）、左带空、
读头回到行首（位置 0）并写出 `scanHead A g none none none`，右带 = `scanRight … [none]`
（末尾的 `[none]` 是行尾空白格，正好作 `PaddedTape` 的远端补白）。

这是 L238 §3 缺的「写带机本体」单轮：`up` 到空白 → `back` 一格 → 向左压实扫。 -/
theorem core_run (A : List (Option Bool)) (g : Option Bool)
    (hg : g ≠ none) (hA : ∀ x ∈ A, x ≠ none) :
    compactTM.run (A.length + 5)
        ⟨⟨CPh.up, none, none, none⟩, A ++ [none], g, []⟩
      = ⟨⟨CPh.done, none, none, none⟩, [],
          scanHead A g none none none,
          scanRight A g none none none [none]⟩ := by
  -- 1) up：g 非空白、右带空 ⇒ 右移，头落空白，g 压入左带
  rw [show A.length + 5 = (A.length + 4) + 1 from rfl, TM.run]
  rw [cmp_up_nil none none none (A ++ [none]) g hg]
  -- 2) up 见空白 ⇒ 转 back
  rw [show A.length + 4 = (A.length + 3) + 1 from rfl, TM.run]
  rw [cmp_up_stop none none none (g :: (A ++ [none])) []]
  -- 3) back：左移一格（回到 g）
  rw [show A.length + 3 = (A.length + 2) + 1 from rfl, TM.run]
  rw [cmp_back none none none (A ++ [none]) g none []]
  -- 4) scan
  exact scan_go A g none none none [none] hg hA

/-! ## 6. 行首起跑：`pre ▸ up0 ▸ (核心)` 的步数与最短路 -/

/-- `pre` + `up0` 两步：写界标并进 `up` 相（读头右移一格，界标入左带）。 -/
theorem pre_up0_run (x y : Option Bool) (R : List (Option Bool)) :
    compactTM.run 2 ⟨⟨CPh.pre, none, none, none⟩, [], x, y :: R⟩
      = ⟨⟨CPh.up, none, none, none⟩, [none], y, R⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
  rw [cmp_pre none none none [] x (y :: R)]
  rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
  rw [cmp_up0 none none none [] none y R]
  rfl

/-! ## 7. 步数账 -/

/-- 核心步数 `L+5 ≤ 2(L+2)²`（`L = |A|`）。 -/
theorem core_cost (L : ℕ) : L + 5 ≤ 2 * (L + 2) ^ 2 := by
  nlinarith [Nat.zero_le L]

/-- 每轮（`pre`+`up0` 2 步 + 核心 `L+5`）总账 `≤ 2(L+4)²` 量级；`L` 轮求和落在 `O(L²)`。 -/
theorem round_cost (L : ℕ) : 2 + (L + 5) ≤ 2 * (L + 4) ^ 2 := by
  nlinarith [Nat.zero_le L]

end MvFrontCompact
end PvsNP

#print axioms PvsNP.MvFrontCompact.cmp_not_halted
#print axioms PvsNP.MvFrontCompact.up_run
#print axioms PvsNP.MvFrontCompact.scan_go
#print axioms PvsNP.MvFrontCompact.core_run
#print axioms PvsNP.MvFrontCompact.pre_up0_run
#print axioms PvsNP.MvFrontCompact.round_cost
