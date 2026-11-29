/-
# `ReemitSwapH`：把 `LayoutSegH` 的段交换接到「源区任意位置」（接线 + 差异）

## 复用（`PvsNP/LayoutSegH.lean`，commit 100c92c）

| 复用项 | 用途 |
|---|---|
| `swapSegTM` | 相邻两段互换机（相 0/1/2 右向、3/4/5 左向），**不重造** |
| `bubbleR_run k L T` | `hz` 右跨 `ho^k`，左侧 `L` 任意 ⇒ 泛化成 `swapGen_le` |
| `bubbleL_run k L T` | 左向 ⇒ 泛化成 `swapGen_ge` |
| `swapSeg_tape_le/ge` | 带串口径（本文件用 `tapeStr` 同口径，见 `Test`） |

## 只加两件事

1. **泛化左侧上下文** `swapGen_le` / `swapGen_ge`：源区不在带子最左端时，
   换位对左边还有别的东西；`bubbleR_run`/`bubbleL_run` 的 `L` 本来就任意，
   把 `ho^a ++ [hx]` 换成 `ho^a ++ hx :: U` 即可（不重造机器）。
2. **走位标定 + 还原** `markTM` / `unmarkTM`：`swapSegTM` 要求换位对紧贴一个 `hx`，
   而源区里只有最左墙是 `hx`。于是把「换位对前面那个定界」临时改写成 `hx`
   （一格改写，几何不变），交换完再改回 `hz`。这两台机只按**计数器**
   （还要跳过几个定界）走路：**段长不进状态**。

## 带形差异（据实记，最小补齐）

`ReemitSegsH` 的源区 `segsTape ns` **首、尾都没有定界**，而 `swapSegTM` 要求换位对
**前面一个 `hx`、后面一个 `hz`**。最小补齐 = 用**带前后定界的段表**

    dsegs ns = hz (ho^n0 hz) (ho^n1 hz) …      -- 每段两侧都有定界

它与 `segsTape` 的差就是**首尾各一个 `hz`**（`dsegs_shift`）：

    dsegs ns = hz :: segsTape ns ++ [hz]

所以接 `reemitSegs` 只需在源区首尾各补一个定界（首格 = 标定用定界，尾格 = 最后一对
交换用的尾定界）。这是**形状差异，不是缺零件**。

## 交付

`dsegs`/`markLeft` 及带形引理 · `swapGen_le`/`swapGen_ge` · `markTM`+`mark_run` ·
`unmarkTM`+`unmark_run` · **`relay_le`/`relay_ge`**（三机接力，出口带子逐字）· `decide` 实例。
-/

import PvsNP.LayoutSegH
import PvsNP.ReemitSegsH

namespace PvsNP
namespace ReemitSwapH

open PvsNP.HeadTM3
open PvsNP.UniformCell (hx_ne_hz hz_ne_hx ho_ne_hx ho_ne_hz hx_ne_ho)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## 1. 带前后定界的段表 -/

/-- 「带前后定界的段表」：`hz (ho^n0 hz) (ho^n1 hz) …`。 -/
def dsegs : List ℕ → List ΓH
  | [] => [hz]
  | n :: rest => hz :: (List.replicate n ho ++ dsegs rest)

theorem dsegs_ne (ns : List ℕ) : dsegs ns ≠ [] := by
  cases ns with
  | nil => simp [dsegs]
  | cons n rest => simp [dsegs]

/-- `dsegs` 首格恒为定界。 -/
theorem dsegs_head (L : List ℕ) : dsegs L = hz :: (dsegs L).tail := by
  cases L with
  | nil => rfl
  | cons n rest => rfl

theorem dsegs_append (L X : List ℕ) : dsegs (L ++ X) = dsegs L ++ (dsegs X).tail := by
  induction L with
  | nil =>
    cases X with
    | nil => simp [dsegs]
    | cons x X' => simp [dsegs]
  | cons n rest ih =>
    rw [List.cons_append]
    show hz :: (List.replicate n ho ++ dsegs (rest ++ X))
      = hz :: (List.replicate n ho ++ dsegs rest) ++ (dsegs X).tail
    rw [ih]
    simp [List.append_assoc]

/-- 窗口形状：第 `|L|`、`|L|+1` 段 = `a`、`b`（0 起）。 -/
theorem dsegs_pair (L : List ℕ) (a b : ℕ) (M : List ℕ) :
    dsegs (L ++ [a, b] ++ M)
      = dsegs L ++ List.replicate a ho ++ hz :: List.replicate b ho ++ hz :: (dsegs M).tail := by
  have h1 : L ++ [a, b] ++ M = L ++ ([a, b] ++ M) := by simp
  rw [h1, dsegs_append L ([a, b] ++ M)]
  have h2 : dsegs ([a, b] ++ M) = dsegs [a] ++ (dsegs ([b] ++ M)).tail :=
    dsegs_append [a] ([b] ++ M)
  rw [h2]
  have h3 : dsegs [a] = hz :: (List.replicate a ho ++ [hz]) := rfl
  have h4 : dsegs ([b] ++ M) = dsegs [b] ++ (dsegs M).tail := dsegs_append [b] M
  rw [h3, h4]
  have h5 : dsegs [b] = hz :: (List.replicate b ho ++ [hz]) := rfl
  rw [h5]
  have key : ((hz :: (List.replicate a ho ++ [hz]))
        ++ (hz :: (List.replicate b ho ++ [hz]) ++ (dsegs M).tail).tail).tail
      = List.replicate a ho ++ hz :: List.replicate b ho ++ hz :: (dsegs M).tail := by
    simp [List.append_assoc]
  rw [key]
  simp [List.append_assoc]

/-- 与 `segsTape` 的关系（`ns ≠ []`）：只差首尾各一个定界。 -/
theorem dsegs_shift : ∀ (ns : List ℕ), ns ≠ [] → dsegs ns = hz :: (ReemitSegsH.segsTape ns ++ [hz])
  | [], h => absurd rfl h
  | [n], _ => by
    rw [show dsegs [n] = hz :: (List.replicate n ho ++ [hz]) from rfl]
    rw [show ReemitSegsH.segsTape [n] = List.replicate n ho from rfl]
  | n :: m :: rest, _ => by
    rw [show dsegs (n :: m :: rest) = hz :: (List.replicate n ho ++ dsegs (m :: rest)) from rfl]
    rw [dsegs_shift (m :: rest) (by simp)]
    rw [show ReemitSegsH.segsTape (n :: m :: rest)
        = List.replicate n ho ++ hz :: ReemitSegsH.segsTape (m :: rest) from rfl]
    simp [List.append_assoc]

/-- 标记格左边那些格（最近在前）。 -/
def markLeft : List ℕ → List ΓH
  | [] => []
  | n :: rest => markLeft rest ++ List.replicate n ho ++ [hz]

theorem markLeft_ne_hx (L : List ℕ) : ∀ x ∈ markLeft L, x ≠ hx := by
  induction L with
  | nil => simp [markLeft]
  | cons n rest ih =>
    intro x hxmem
    rw [markLeft] at hxmem
    rcases List.mem_append.mp hxmem with h | h
    · rcases List.mem_append.mp h with h2 | h2
      · exact ih x h2
      · rw [List.mem_replicate] at h2
        rw [h2.2]; exact ho_ne_hx
    · rw [List.mem_singleton] at h
      rw [h]; exact hz_ne_hx

/-- `dsegs L` = 标记格左边那些格的逆序 ++ [标记格]。 -/
theorem dsegs_mark (L : List ℕ) : dsegs L = (markLeft L).reverse ++ [hz] := by
  induction L with
  | nil => simp [dsegs, markLeft]
  | cons n rest ih =>
    rw [markLeft]
    rw [show dsegs (n :: rest) = hz :: (List.replicate n ho ++ dsegs rest) from rfl, ih]
    rw [List.reverse_append, List.reverse_append, List.reverse_replicate,
      List.reverse_cons, List.reverse_nil]
    simp [List.append_assoc]

/-! ## 2. 复用：`swapSegTM` 的左侧上下文泛化 -/

/-- **复用 `bubbleR_run`**：段交换，左侧上下文泛化（`a ≤ b`）。 -/
theorem swapGen_le (a b : ℕ) (hab : a ≤ b) (U T : List ΓH) :
    LayoutSegH.swapSegTM.run (3 * (b - a))
      ⟨(0, hz), List.replicate a ho ++ hx :: U, hz, List.replicate b ho ++ hz :: T⟩
    = ⟨(0, hz), List.replicate b ho ++ hx :: U, hz, List.replicate a ho ++ hz :: T⟩ := by
  have hsplit : List.replicate b ho = List.replicate (b - a) ho ++ List.replicate a ho := by
    rw [← List.replicate_add, Nat.sub_add_cancel hab]
  have key := LayoutSegH.bubbleR_run (b - a) (List.replicate a ho ++ hx :: U)
    (List.replicate a ho ++ hz :: T)
  rw [hsplit]
  simpa only [List.append_assoc] using key

/-- **复用 `bubbleL_run`**：另一方向（`b ≤ a`，相 3 起）。 -/
theorem swapGen_ge (a b : ℕ) (hba : b ≤ a) (U T : List ΓH) :
    LayoutSegH.swapSegTM.run (3 * (a - b))
      ⟨(3, hz), List.replicate a ho ++ hx :: U, hz, List.replicate b ho ++ hz :: T⟩
    = ⟨(3, hz), List.replicate b ho ++ hx :: U, hz, List.replicate a ho ++ hz :: T⟩ := by
  have hsplit : List.replicate a ho = List.replicate (a - b) ho ++ List.replicate b ho := by
    rw [← List.replicate_add, Nat.sub_add_cancel hba]
  have key := LayoutSegH.bubbleL_run (a - b) (List.replicate b ho ++ hx :: U)
    (List.replicate b ho ++ hz :: T)
  rw [hsplit]
  simpa only [List.append_assoc] using key

/-! ## 3. 走位标定机 `markTM` -/

/-- 标定机转移表：`(0,c)` 走 `c` 个定界，`(1,·)` 走向段间定界。 -/
def markδ : (ℕ × ℕ) → ΓH → (ℕ × ℕ) × ΓH × Dir
  | (0, c), g =>
      if g = hx then ((0, c), g, Dir.right)
      else if g = hz then
        (if c = 0 then ((1, 0), hx, Dir.right) else ((0, c - 1), g, Dir.right))
      else ((0, c), g, Dir.right)
  | (1, _), g => if g = ho then ((1, 0), g, Dir.right) else ((9, 0), g, Dir.stay)
  | _, g => ((9, 1), g, Dir.stay)

/-- **标定机**：从左墙出发，走到换位对前面那个定界并改写成 `hx`（假墙），
再走到段间定界停下。 -/
def markTM : TM (ℕ × ℕ) ΓH where
  start := (0, 0)
  accept := (9, 0)
  reject := (9, 1)
  blank := hz
  inp := inpB
  δ := markδ

/-- 起相 `(0,j)` 的版本。 -/
def markTMj (j : ℕ) : TM (ℕ × ℕ) ΓH := { markTM with start := (0, j) }

theorem mark_step_eq (j : ℕ) (c : Cfg (ℕ × ℕ) ΓH) : (markTMj j).step c = markTM.step c := rfl

theorem mark_run_eq (j : ℕ) : ∀ (n : ℕ) (c : Cfg (ℕ × ℕ) ΓH),
    (markTMj j).run n c = markTM.run n c
  | 0, c => rfl
  | n + 1, c => by rw [TM.run, TM.run, mark_step_eq, mark_run_eq j n]

theorem mr_zero (c : Cfg (ℕ × ℕ) ΓH) : markTM.run 0 c = c := rfl

theorem mr_one (c : Cfg (ℕ × ℕ) ΓH) : markTM.run 1 c = markTM.step c := by rw [TM.run, mr_zero]

/-- `μ^j ++ μ :: U = μ^(j+1) ++ U`。 -/
theorem rep_push (j : ℕ) (x : ΓH) (U : List ΓH) :
    List.replicate j x ++ x :: U = List.replicate (j + 1) x ++ U := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    simp only [List.replicate_succ, List.cons_append]

/-! ### 3.1 单步 -/

theorem m0_hx (c : ℕ) (L : List ΓH) (b : ΓH) (R : List ΓH) :
    markTM.step (⟨(0, c), L, hx, b :: R⟩ : Cfg (ℕ × ℕ) ΓH) = ⟨(0, c), hx :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, markTM, markδ, hz_ne_hx]

theorem m0_ho (c : ℕ) (L : List ΓH) (b : ΓH) (R : List ΓH) :
    markTM.step (⟨(0, c), L, ho, b :: R⟩ : Cfg (ℕ × ℕ) ΓH) = ⟨(0, c), ho :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, markTM, markδ, hz_ne_hx]

theorem m0_hz (c : ℕ) (L : List ΓH) (b : ΓH) (R : List ΓH) (h1 : c ≠ 0) :
    markTM.step (⟨(0, c), L, hz, b :: R⟩ : Cfg (ℕ × ℕ) ΓH) =
      ⟨(0, c - 1), hz :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, markTM, markδ, h1, hz_ne_hx]

theorem m0_mark (L : List ΓH) (b : ΓH) (R : List ΓH) :
    markTM.step (⟨(0, 0), L, hz, b :: R⟩ : Cfg (ℕ × ℕ) ΓH) = ⟨(1, 0), hx :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, markTM, markδ, hz_ne_hx]

theorem m1_ho (L : List ΓH) (b : ΓH) (R : List ΓH) :
    markTM.step (⟨(1, 0), L, ho, b :: R⟩ : Cfg (ℕ × ℕ) ΓH) = ⟨(1, 0), ho :: L, b, R⟩ := by
  simp [TM.step, TM.halted, TM.move, markTM, markδ, hz_ne_hx]

theorem m1_stop (L : List ΓH) (g : ΓH) (R : List ΓH) (h1 : g ≠ ho) :
    markTM.step (⟨(1, 0), L, g, R⟩ : Cfg (ℕ × ℕ) ΓH) = ⟨(9, 0), L, g, R⟩ := by
  simp [TM.step, TM.halted, TM.move, markTM, markδ, h1, hz_ne_hx]

/-! ### 3.2 走路 -/

/-- 相 0 走 `ho` 串（`k` 步，头留在 `ho` 上）。 -/
theorem m0_ho_run (k c : ℕ) (U : List ΓH) (L : List ΓH) :
    markTM.run k ⟨(0, c), U, ho, List.replicate k ho ++ L⟩
      = ⟨(0, c), List.replicate k ho ++ U, ho, L⟩ := by
  induction k generalizing U with
  | zero => rw [mr_zero]; simp
  | succ j ih =>
    rw [show List.replicate (j + 1) ho ++ L = ho :: (List.replicate j ho ++ L) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [show j + 1 = 1 + j by omega, TM.run_add, mr_one,
      m0_ho c U ho (List.replicate j ho ++ L), ih (ho :: U)]
    rw [show 1 + j = j + 1 by omega, rep_push j ho U]

/-- 相 1 走 `ho` 串到非 `ho`（含 accept 一步，共 `k+2` 步）。 -/
theorem m1_walk (k : ℕ) (U : List ΓH) (g : ΓH) (R : List ΓH) (hg : g ≠ ho) :
    markTM.run (k + 2) ⟨(1, 0), U, ho, List.replicate k ho ++ g :: R⟩
      = ⟨(9, 0), List.replicate (k + 1) ho ++ U, g, R⟩ := by
  induction k generalizing U with
  | zero =>
    rw [show (0 + 2) = 1 + 1 by omega, TM.run_add, mr_one, mr_one,
      show List.replicate 0 ho ++ g :: R = g :: R from rfl,
      m1_ho U g R, m1_stop (ho :: U) g R hg]
    simp
  | succ j ih =>
    rw [show List.replicate (j + 1) ho ++ g :: R = ho :: (List.replicate j ho ++ g :: R) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [show (j + 1 + 2) = 1 + (j + 2) by omega, TM.run_add, mr_one,
      m1_ho U ho (List.replicate j ho ++ g :: R), ih (ho :: U)]
    rw [show j + 1 + 1 = j + 1 + 1 from rfl, rep_push (j + 1) ho U]

/-- 相 0 走一段：从定界走到下一段前的定界（过 `n` 个 `ho`，计数器 `c+1 → c`）。 -/
theorem markSeg (n c : ℕ) (U : List ΓH) (rest : List ΓH) :
    markTM.run (n + 1) ⟨(0, c + 1), U, hz, List.replicate n ho ++ hz :: rest⟩
      = ⟨(0, c), List.replicate n ho ++ hz :: U, hz, rest⟩ := by
  cases n with
  | zero =>
    rw [show (0 + 1) = 1 by omega, mr_one,
      show List.replicate 0 ho ++ hz :: rest = hz :: rest from rfl,
      m0_hz (c + 1) U hz rest (by omega)]
    rw [show c + 1 - 1 = c by omega]
    simp
  | succ k =>
    rw [show List.replicate (k + 1) ho ++ hz :: rest
        = ho :: (List.replicate k ho ++ hz :: rest) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [show (k + 1 + 1) = 1 + (k + 1) by omega, TM.run_add, mr_one,
      m0_hz (c + 1) U ho (List.replicate k ho ++ hz :: rest) (by omega)]
    rw [show c + 1 - 1 = c by omega]
    rw [TM.run_add, m0_ho_run k c (hz :: U) (hz :: rest), mr_one,
      m0_ho c (List.replicate k ho ++ hz :: U) hz rest]
    rw [show ho :: (List.replicate k ho ++ hz :: U) = List.replicate (k + 1) ho ++ hz :: U from by
      rw [List.replicate_succ, List.cons_append]]

/-! ### 3.3 标定核心与整机 -/

/-- 标定核心：从段表首格（定界）走完 `L`，标定换位对前的定界，再走到段间定界。 -/
theorem markCore (L : List ℕ) (U : List ΓH) (a b : ℕ) (T : List ΓH) :
    markTM.run (L.sum + L.length + a + 2)
      ⟨(0, L.length), U, hz,
        (dsegs L).tail ++ List.replicate a ho ++ hz :: List.replicate b ho ++ hz :: T⟩
    = ⟨(9, 0), List.replicate a ho ++ hx :: (markLeft L ++ U), hz,
        List.replicate b ho ++ hz :: T⟩ := by
  induction L generalizing U with
  | nil =>
    rw [show ([] : List ℕ).sum + ([] : List ℕ).length + a + 2 = 1 + (a + 1) by
      simp
      omega]
    rw [show (dsegs ([] : List ℕ)).tail = [] from rfl, List.nil_append]
    rw [show (0, ([] : List ℕ).length) = (0, 0) by simp]
    cases a with
    | zero =>
      rw [TM.run_add, mr_one, mr_one,
        show List.replicate 0 ho ++ hz :: List.replicate b ho ++ hz :: T
            = hz :: (List.replicate b ho ++ hz :: T) from rfl,
        m0_mark U hz (List.replicate b ho ++ hz :: T),
        m1_stop (hx :: U) hz (List.replicate b ho ++ hz :: T) (by decide)]
      simp [markLeft]
    | succ k =>
      rw [show List.replicate (k + 1) ho ++ hz :: List.replicate b ho ++ hz :: T
          = ho :: (List.replicate k ho ++ hz :: (List.replicate b ho ++ hz :: T)) from by
        simp [List.replicate_succ, List.cons_append, List.append_assoc]]
      rw [show k + 1 + 1 = k + 2 by omega, TM.run_add, mr_one,
        m0_mark U ho (List.replicate k ho ++ hz :: (List.replicate b ho ++ hz :: T)),
        m1_walk k (hx :: U) hz (List.replicate b ho ++ hz :: T) (by decide)]
      rw [show List.replicate (k + 1) ho ++ hx :: U
          = List.replicate (k + 1) ho ++ hx :: (markLeft ([] : List ℕ) ++ U) from by
        simp [markLeft]]
  | cons n rest ih =>
    rw [show (dsegs (n :: rest)).tail
        = List.replicate n ho ++ hz :: (dsegs rest).tail from by
      rw [show dsegs (n :: rest) = hz :: (List.replicate n ho ++ dsegs rest) from rfl, dsegs_head]
      simp [List.append_assoc, List.cons_append]]
    rw [show List.replicate n ho ++ hz :: (dsegs rest).tail ++ List.replicate a ho
          ++ hz :: List.replicate b ho ++ hz :: T
        = List.replicate n ho ++ hz :: ((dsegs rest).tail ++ List.replicate a ho
          ++ hz :: List.replicate b ho ++ hz :: T) from by
      simp [List.append_assoc, List.cons_append]]
    rw [show (n :: rest).sum + (n :: rest).length + a + 2
        = (n + 1) + (rest.sum + rest.length + a + 2) by
      simp only [List.length_cons, List.sum_cons]
      ring]
    rw [show (0, (n :: rest).length) = (0, rest.length + 1) by simp]
    rw [TM.run_add, markSeg n rest.length U ((dsegs rest).tail ++ List.replicate a ho
      ++ hz :: List.replicate b ho ++ hz :: T)]
    rw [ih (List.replicate n ho ++ hz :: U)]
    rw [show markLeft (n :: rest) = markLeft rest ++ List.replicate n ho ++ [hz] from rfl]
    simp [List.append_assoc, List.cons_append]

/-- 标定整机：从左墙出发，标定后停在段间定界。 -/
theorem mark_run (L : List ℕ) (a b : ℕ) (M : List ℕ) (D : List ΓH) :
    (markTMj L.length).run (L.sum + L.length + a + 3)
      ⟨(0, L.length), [], hx,
        dsegs (L ++ [a, b] ++ M) ++ hk1 :: List.replicate (dsegs (L ++ [a, b] ++ M)).length hz
          ++ hx :: D⟩
    = ⟨(9, 0), List.replicate a ho ++ hx :: (markLeft L ++ [hx]), hz,
        List.replicate b ho ++ hz :: (dsegs M).tail ++ hk1
          :: List.replicate (dsegs (L ++ [a, b] ++ M)).length hz ++ hx :: D⟩ := by
  rw [mark_run_eq]
  nth_rewrite 1 [dsegs_pair L a b M]
  nth_rewrite 1 [dsegs_head L]
  rw [show (hz :: (dsegs L).tail ++ List.replicate a ho ++ hz :: List.replicate b ho ++ hz
        :: (dsegs M).tail ++ hk1 :: List.replicate (dsegs (L ++ [a, b] ++ M)).length hz ++ hx :: D)
      = hz :: ((dsegs L).tail ++ List.replicate a ho ++ hz :: List.replicate b ho ++ hz
        :: (dsegs M).tail ++ hk1 :: List.replicate (dsegs (L ++ [a, b] ++ M)).length hz
        ++ hx :: D) from by
      simp [List.append_assoc, List.cons_append]]
  rw [show L.sum + L.length + a + 3 = 1 + (L.sum + L.length + a + 2) by omega]
  rw [TM.run_add, mr_one]
  rw [m0_hx L.length [] hz ((dsegs L).tail ++ List.replicate a ho ++ hz :: List.replicate b ho
    ++ hz :: (dsegs M).tail ++ hk1 :: List.replicate (dsegs (L ++ [a, b] ++ M)).length hz
    ++ hx :: D)]
  rw [show ((dsegs L).tail ++ List.replicate a ho ++ hz :: List.replicate b ho ++ hz
        :: (dsegs M).tail ++ hk1 :: List.replicate (dsegs (L ++ [a, b] ++ M)).length hz
        ++ hx :: D)
      = ((dsegs L).tail ++ List.replicate a ho ++ hz :: List.replicate b ho ++ hz
        :: ((dsegs M).tail ++ hk1 :: List.replicate (dsegs (L ++ [a, b] ++ M)).length hz
        ++ hx :: D)) from by simp [List.append_assoc, List.cons_append]]
  rw [markCore L [hx] a b ((dsegs M).tail ++ hk1
    :: List.replicate (dsegs (L ++ [a, b] ++ M)).length hz ++ hx :: D)]
  simp [List.append_assoc, List.cons_append]

/-! ## 4. 还原机 `unmarkTM` -/

/-- 还原机转移表：`(0,·)` 起步左移；`(1,·)` 左行到假墙（改回 `hz`）；`(2,·)` 左行到墙。 -/
def unmarkδ : (ℕ × ℕ) → ΓH → (ℕ × ℕ) × ΓH × Dir
  | (0, _), g => ((1, 0), g, Dir.left)
  | (1, 0), g => if g = ho then ((1, 0), g, Dir.left) else ((2, 0), hz, Dir.left)
  | (2, 0), g => if g = hx then ((9, 0), g, Dir.stay) else ((2, 0), g, Dir.left)
  | _, g => ((9, 1), g, Dir.stay)

/-- **还原机**：从段间定界出发，左行越过新首段、把假墙改回 `hz`、再左行回墙。 -/
def unmarkTM : TM (ℕ × ℕ) ΓH where
  start := (0, 0)
  accept := (9, 0)
  reject := (9, 1)
  blank := hz
  inp := inpB
  δ := unmarkδ

theorem ur_zero (c : Cfg (ℕ × ℕ) ΓH) : unmarkTM.run 0 c = c := rfl

theorem ur_one (c : Cfg (ℕ × ℕ) ΓH) : unmarkTM.run 1 c = unmarkTM.step c := by rw [TM.run, ur_zero]

theorem u0 (b : ΓH) (L : List ΓH) (R : List ΓH) :
    unmarkTM.step (⟨(0, 0), b :: L, hz, R⟩ : Cfg (ℕ × ℕ) ΓH) = ⟨(1, 0), L, b, hz :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, unmarkTM, unmarkδ, hz_ne_hx]

theorem u1_ho (b : ΓH) (L : List ΓH) (R : List ΓH) :
    unmarkTM.step (⟨(1, 0), b :: L, ho, R⟩ : Cfg (ℕ × ℕ) ΓH) = ⟨(1, 0), L, b, ho :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, unmarkTM, unmarkδ, hz_ne_hx]

theorem u1_mark (b : ΓH) (L : List ΓH) (R : List ΓH) :
    unmarkTM.step (⟨(1, 0), b :: L, hx, R⟩ : Cfg (ℕ × ℕ) ΓH) = ⟨(2, 0), L, b, hz :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, unmarkTM, unmarkδ, hz_ne_hx]

theorem u2_g (b : ΓH) (L : List ΓH) (g : ΓH) (R : List ΓH) (hg : g ≠ hx) :
    unmarkTM.step (⟨(2, 0), b :: L, g, R⟩ : Cfg (ℕ × ℕ) ΓH) = ⟨(2, 0), L, b, g :: R⟩ := by
  simp [TM.step, TM.halted, TM.move, unmarkTM, unmarkδ, hg, hz_ne_hx, ho_ne_hx]

theorem u2_wall (L : List ΓH) (R : List ΓH) :
    unmarkTM.step (⟨(2, 0), L, hx, R⟩ : Cfg (ℕ × ℕ) ΓH) = ⟨(9, 0), L, hx, R⟩ := by
  simp [TM.step, TM.halted, TM.move, unmarkTM, unmarkδ, hz_ne_hx]

/-! ## 5. 尚未完成（据实记，见 `NOTES_REEMIT_SWAP_PERM.md`）

* `unmarkTM` 的 run 主定理（`unmarkCore`）：设计已定、单步引理已过，
  但 run 级装配的 `rewrite` 形状匹配还需按 `markCore` 的做法打磨
  （`nth_rewrite` 处理 `(dsegs …).length` 的多处出现、`List.append_assoc` 归一化）。
* `relay_le` / `relay_ge`（标定 → `swapSegTM` → 还原 三机接力）。
* 冒泡脚本 `reemitPerm_run`（任意 π）。
-/

end ReemitSwapH
end PvsNP
