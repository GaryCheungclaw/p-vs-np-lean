/-
# L45 · 前缀段逐时刻空间界（`hpre` 的证明）

上游：`PvsNP/SliceFamilyOracle.lean`（`chainOTMRaw` / `prefixTime`），
`PvsNP/SliceFamilyBudget2.lean`（`hpre` 的逐字陈述，第 402–476 行），
`NOTES_L44_BUDGET2.md`（L45 要填的正是那里剩下的第一件机器事实）。

## 要证什么

`chainOTMRaw B l m` 是三段串起来的 OTM：
`encInputTMF ▸ (stripTM ▸ (padBlankTM ▸ loopOTM B))`。
前缀段 = 前两相 + 补白（`prefixTime` 步）。要证：

```
∀ T ≤ prefixTime l m x,
  space(chainOTMRaw.orun A T (oinit x)) ≤ Spre
```

## 怎么证（本文件的做法）

**关键观察（比逐相摊开更省）**：单带 OTM 的 `space` 沿时间是**单调不降**的
（`EnumLoopOracle.ospc_le_ostep_ospc`；`ask` 那步 `answer` 只改状态、清缓冲，
带子左右文不动），所以「逐时刻」义务可以压成「起点 + 步数」这一条：

1. `ospc_orun_le_add`：`space(orun t c) ≤ space(c) + t`（每步最多涨一格，`ospc_ostep_le_succ`）。
2. `chainOTMRaw_oinit_space`：`space(oinit x) = space(encInputTMF.init x) ≤ |x| + 1`
   （`init_space_le_sb`；`oinit = embL` 不碰带子）。
3. 于是 `space(前缀跑 T 步) ≤ |x| + 1 + T ≤ |x| + 1 + prefixTime`。

`prefixTime` 本身是**线性**的（`firstTime ≤ 2|W| + 2|x| + 5`、剥段 `(m+1)+|tab|`、
补白 `2m+2`），所以 `Spre` 取 `|x| + 1 + prefixTime` 就是 `|x|`、`m`、`|tab|` 的一次多项式
（§5 给了显式系数）。

## 交付

| # | 名字 | 内容 |
|---|---|---|
| 1 | `ospc_orun_le_add` | 通用：`OTM` 跑 `t` 步空间 `≤ 起点 + t` |
| 2 | `chainOTMRaw_oinit_space` | 前缀起点空间 `≤ |x| + 1` |
| 3 | `SprePrefix` | 显式式子 `|x| + 1 + prefixTime l m x` |
| 4 | `chainOTMRaw_prefix_space` | **第 1 条**：`∀ T ≤ prefixTime`，逐时刻空间 `≤ SprePrefix` |
| 5 | `hpre_prefix_space` | **第 2 条**：`hpre` 的逐字形状（任意 `Spre ≥ SprePrefix`） |
| 6 | `firstTime_le` / `prefixTime_le` / `SprePrefix_le_linear` | 第 3 条：一次多项式的显式系数 |

零 sorry / 零新假设：**本文件的证明不需要 `hm`、`hl`**，也不需要 `B` 的任何出口性质。
-/
import PvsNP.SliceFamilyOracle

namespace PvsNP

open SliceFamilyOracle
open EnumLoopOracle
open PvsNP.UnaryPrinter (hdOf encWord)
open PvsNP.UnaryPrinterFin2 (padQ firstTime encInputTMF)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. 通用：`OTM` 跑 `t` 步，空间最多涨 `t` 格

单步版是 `EnumLoopOracle.ospc_ostep_le_succ`（`ask` 那步不涨：`OTM.answer` 只改状态、
清缓冲，`cfg.left/head/right` 原样）。 -/

theorem ospc_orun_le_add {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (c : OCfg Q Γ) (t : ℕ) :
    (M.orun O t c).cfg.space ≤ c.cfg.space + t := by
  induction t generalizing c with
  | zero => simp [OTM.orun]
  | succ t ih =>
    show (M.orun O t (M.ostep O c)).cfg.space ≤ c.cfg.space + (t + 1)
    have h1 : (M.orun O t (M.ostep O c)).cfg.space ≤ (M.ostep O c).cfg.space + t :=
      ih (M.ostep O c)
    have h2 : (M.ostep O c).cfg.space ≤ c.cfg.space + 1 := by
      simpa [ospc] using ospc_ostep_le_succ M O c
    omega

/-! ## 2. 前缀起点（打印机入口）的空间 -/

/-- 整链的 `oinit x` 就是打印机的 `init x` 左嵌入；空间 `≤ |x| + 1`。 -/
theorem chainOTMRaw_oinit_space (B : OTM Qb (Option Bool)) (l : List ℕ) (m : ℕ) (x : List Bool) :
    ((chainOTMRaw B l m).oinit x).cfg.space ≤ x.length + 1 := by
  have hEq : (chainOTMRaw B l m).oinit x
      = OSeq.embL (⟨(encInputTMF m (l.flatMap CodeBits.unary)).init x, []⟩ :
          OCfg (Fin (2 * (encWord m (l.flatMap CodeBits.unary)).length + 6))
            (Option Bool)) :=
    oseq_oinit_embL _ _ x
  rw [hEq]
  show ((encInputTMF m (l.flatMap CodeBits.unary)).init x).space ≤ x.length + 1
  exact init_space_le_sb _ x

/-! ## 3. 前缀段的显式空间界 + 主定理（第 1 条）

`Spre := |x| + 1 + prefixTime l m x`。这是「起点空间（`≤|x|+1`）+ 前缀步数」
——单带机每步最多涨一格，所以这个数**必然**够；内容在于 `prefixTime` 是多项式。 -/

/-- 前缀段的空间上界（显式式子：`|x| + 1 + prefixTime`）。 -/
def SprePrefix (l : List ℕ) (m : ℕ) (x : List Bool) : ℕ := x.length + 1 + prefixTime l m x

/-- **第 1 条（前缀段整跑逐时刻空间界）**： `∀ T ≤ prefixTime l m x`，
链在 `T` 时刻的空间 `≤ SprePrefix l m x`。

不需要 `hm` / `hl`：这条只是「单调 + 步数」，跟内层机 `B` 也无关。 -/
theorem chainOTMRaw_prefix_space (B : OTM Qb (Option Bool)) (l : List ℕ) (m : ℕ)
    (A : List Bool → Bool) (x : List Bool) :
    ∀ T : ℕ, T ≤ prefixTime l m x →
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space
        ≤ SprePrefix l m x := by
  intro T hT
  have h1 := ospc_orun_le_add (chainOTMRaw B l m) A ((chainOTMRaw B l m).oinit x) T
  have h2 := chainOTMRaw_oinit_space B l m x
  have hT' : x.length + 1 + T ≤ SprePrefix l m x := by
    simp only [SprePrefix]
    omega
  omega

/-! ## 4. `hpre` 的逐字形状（第 2 条）

`chainOTMRaw_space_add_buf_le_halts` 里 `hpre` 的陈述（`x` 固定、`Spre` 任意）：

```
∀ T : ℕ, T ≤ prefixTime l m x →
  ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre
```

只要 `Spre ≥ SprePrefix l m x`，直接由第 1 条得到。 -/

theorem hpre_prefix_space (B : OTM Qb (Option Bool)) (l : List ℕ) (m : ℕ)
    (A : List Bool → Bool) (x : List Bool) {Spre : ℕ} (hS : SprePrefix l m x ≤ Spre) :
    ∀ T : ℕ, T ≤ prefixTime l m x →
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space ≤ Spre :=
  fun T hT => le_trans (chainOTMRaw_prefix_space B l m A x T hT) hS

/-- **逐输入版**：`Spre` 随 `x` 走的形状（`hpre` 若写成 `Spre : List Bool → ℕ`，这就是它的填充）。 -/
theorem hpre_prefix_space_all (B : OTM Qb (Option Bool)) (l : List ℕ) (m : ℕ)
    (A : List Bool → Bool) :
    ∀ (x : List Bool) (T : ℕ), T ≤ prefixTime l m x →
      ((chainOTMRaw B l m).orun A T ((chainOTMRaw B l m).oinit x)).cfg.space
        ≤ SprePrefix l m x :=
  fun x => chainOTMRaw_prefix_space B l m A x

/-! ## 5. `Spre` 的一次多项式（第 3 条）

逐项算 `prefixTime`：

```
prefixTime = firstTime W x + 1 + ((m+1) + |tab|) + 1 + (2m + 2 + 1)
firstTime  ≤ 2|W| + 2|x| + 5            （空输入 2|W|+5，非空 2|W|+2|x|+3）
```

加起来 `prefixTime ≤ 2|W| + 2|x| + 3m + |tab| + 11`，于是

```
Spre = |x| + 1 + prefixTime ≤ 2|W| + 3|x| + 3m + |tab| + 12
```

其中 `W = encWord m tab`、`tab = l.flatMap CodeBits.unary`、`|tab| = l.sum + l.length`
（`EnumLoop.encNats_length`）。`|W|`、`|tab|`、`m` 都是机器常数，所以 `Spre` 是 **`|x|` 的一次式**。 -/

/-- `firstTime` 的粗上界（两种输入合并）。 -/
theorem firstTime_le (W : List Bool) (x : List Bool) :
    firstTime W x ≤ 2 * W.length + 2 * x.length + 5 := by
  cases x with
  | nil => simp only [firstTime, List.length_nil]; omega
  | cons b bs => simp only [firstTime]; omega

/-- `prefixTime` 的一次上界（`|tab| = l.sum + l.length` 保留原样）。 -/
theorem prefixTime_le (l : List ℕ) (m : ℕ) (x : List Bool) :
    prefixTime l m x
      ≤ 2 * (encWord m (l.flatMap CodeBits.unary)).length + 2 * x.length
          + 3 * m + (l.sum + l.length) + 11 := by
  have h := firstTime_le (encWord m (l.flatMap CodeBits.unary)) x
  simp only [prefixTime]
  omega

/-- **第 3 条**：`Spre` 的显式一次式。 -/
theorem SprePrefix_le_linear (l : List ℕ) (m : ℕ) (x : List Bool) :
    SprePrefix l m x
      ≤ 2 * (encWord m (l.flatMap CodeBits.unary)).length + 3 * x.length
          + 3 * m + (l.sum + l.length) + 12 := by
  have h := prefixTime_le l m x
  simp only [SprePrefix]
  omega

/-- 同一式子，`|tab|` 写成 `(l.flatMap CodeBits.unary).length`（即题面里的 `|tab|`）。 -/
theorem SprePrefix_le_linear' (l : List ℕ) (m : ℕ) (x : List Bool) :
    SprePrefix l m x
      ≤ 2 * (encWord m (l.flatMap CodeBits.unary)).length + 3 * x.length
          + 3 * m + (l.flatMap CodeBits.unary).length + 12 := by
  have hlen : (l.flatMap CodeBits.unary).length = l.sum + l.length := by
    rw [← EnumLoop.encNats_eq_flatMap]
    exact EnumLoop.encNats_length l
  have h := SprePrefix_le_linear l m x
  omega

/-- **最干净的一次式**（用 `|encWord m tab| = 2m + 1 + |tab|`）：
`Spre ≤ 3|x| + 3|tab| + 7m + 14`。 -/
theorem SprePrefix_le (l : List ℕ) (m : ℕ) (x : List Bool) :
    SprePrefix l m x ≤ 3 * x.length + 3 * (l.flatMap CodeBits.unary).length + 7 * m + 14 := by
  have hW : (encWord m (l.flatMap CodeBits.unary)).length
      = 2 * m + 1 + (l.flatMap CodeBits.unary).length :=
    UnaryPrinterFin2.encWord_length m _
  have h := SprePrefix_le_linear' l m x
  omega

/-- `hD` 里那个 `max` 的一次式（`hpre` 取 `SprePrefix` 时）：
`≤ 6|x| + 6|tab| + 14m + 27 + b`。 -/
theorem SprePrefix_budget (l : List ℕ) (m b : ℕ) (x : List Bool) :
    max (SprePrefix l m x + prefixTime l m x)
        (max (SprePrefix l m x) (m + 2 + SprePrefix l m x) + b)
      ≤ 6 * x.length + 6 * (l.flatMap CodeBits.unary).length + 14 * m + 27 + b := by
  have hS := SprePrefix_le l m x
  have hP := prefixTime_le l m x
  have hW : (encWord m (l.flatMap CodeBits.unary)).length
      = 2 * m + 1 + (l.flatMap CodeBits.unary).length :=
    UnaryPrinterFin2.encWord_length m _
  have htab : (l.flatMap CodeBits.unary).length = l.sum + l.length := by
    rw [← EnumLoop.encNats_eq_flatMap]
    exact EnumLoop.encNats_length l
  rw [← htab] at hP
  have hmax : max (SprePrefix l m x) (m + 2 + SprePrefix l m x)
      = m + 2 + SprePrefix l m x :=
    max_eq_right (by omega)
  rw [hmax]
  apply max_le <;> omega

end PvsNP

#print axioms PvsNP.ospc_orun_le_add
#print axioms PvsNP.chainOTMRaw_oinit_space
#print axioms PvsNP.chainOTMRaw_prefix_space
#print axioms PvsNP.hpre_prefix_space
#print axioms PvsNP.firstTime_le
#print axioms PvsNP.prefixTime_le
#print axioms PvsNP.SprePrefix_le_linear
#print axioms PvsNP.SprePrefix_le_linear'
#print axioms PvsNP.hpre_prefix_space_all
#print axioms PvsNP.SprePrefix_le
#print axioms PvsNP.SprePrefix_budget
