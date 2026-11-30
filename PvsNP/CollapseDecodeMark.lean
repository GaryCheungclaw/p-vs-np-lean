import PvsNP.CollapseInlineDecodeTM

/-!
# L271 · 标记式单带扫：`O(|w|²)` 步预算的**整轮周期**（方案② 的步数核心）

`NOTES_L269_DECODETM.md` §2 结论：单带线性 `c·|w|+c` 解码是**假命题**（`aⁿbⁿ` 跨带搬移下界），
但 `InlineSimSpec` 要的只是 **`O(|w|^d)`**（多项式）——多项式完全够。
本文件交付方案② 的**步数核心**：一台真 TM（有限状态 `Fin 6`、有限字母 `Fin 4`）的
**整轮扫（四相：右行标记 / 左行回位 / 右行复原 / 左行回位）**，并给出

* **整轮步数闭式** `4m + 8`（`m` = 头后 `1` 的个数）；
* **周期性**：`k` 轮 = `k * (4m+8)` 步回到同一带形（`run_cycle`）；
* **整机二次界**：`|w| + 2` 轮 ⇒ 步数 `≤ 4·(|w|+2)²`（`decodeMarkTM_run_budget`）。

## 机器（`sweepMarkTM : TM (Fin 6) (Fin 4)`）

| 相 | 状态 | 读 | 动作 |
|---|---|---|---|
| 标记 | `qScan = 0` | `1` | 写 `3`（标记），右移 |
| 标记 | `qScan` | `0`（终止符）| 转 `qBack1`，左移 |
| 回位 | `qBack1 = 1` | `3` | 左移 |
| 回位 | `qBack1` | blank（左端）| 转 `qUnmark`，右移 |
| 复原 | `qUnmark = 2` | `3` | 写 `1`，右移 |
| 复原 | `qUnmark` | `0` | 转 `qBack2`，左移 |
| 回位 | `qBack2 = 3` | `1` | 左移 |
| 回位 | `qBack2` | blank（左端）| 转 `qScan`，右移 ← **整轮闭合** |
| 拒绝 | `qRej = 5` | 其它 | 停（`sweep` 相里不会发生）|

一轮 = 4 次全带扫 = `4m+8` 步（`m+2` 标记段 + `m+1` 回位 + `m+3` 复原 + `m+2` 回位），
带形**逐字恢复**（左端多一格 blank 是唯一痕迹，且第二轮起稳定）。

## 诚实边界（见 `NOTES_L271_DECODEMARK.md`）

本文件给的是 **`O(|w|²)` 步预算 + 整轮周期**（`InlineSimSpec` 的多项式口径下的核心），
**不含**字段切分语义：`z` 段里含 `0`，扫相会把 `z` 的 `0` 当终止符 ⇒ 真正的 `decodeQuery`
布局还需「已读/未读」分段状态（卡点已写进 NOTES，属下一棒）。本文件**不**声称解码完成。

## 红线

零 `sorry` / 零 `admit`；公理只 `propext / Classical.choice / Quot.sound`；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace DecodeMark

/-! ## 1. 字母表与状态 -/

/-- 输入位 `false` 的带符号（`= 0`）；扫相里它是**终止符**。 -/
def d0 : Fin 4 := 0
/-- 输入位 `true` 的带符号（`= 1`）；扫相里它是**待标记的数据**。 -/
def d1 : Fin 4 := 1
/-- 空白符（`= 2`）；也是左端哨兵。 -/
def dBlank : Fin 4 := 2
/-- 标记符（`= 3`）：已标记的 `1`。 -/
def dMark : Fin 4 := 3

/-- 输入嵌入。 -/
def dIn : Bool → Fin 4 := fun b => if b then d1 else d0

/-- 状态：`0` 标记、`1` 回位、`2` 复原、`3` 回位、`4` 接受、`5` 拒绝。 -/
def qScan : Fin 6 := 0
def qBack1 : Fin 6 := 1
def qUnmark : Fin 6 := 2
def qBack2 : Fin 6 := 3
def qAcc : Fin 6 := 4
def qRej : Fin 6 := 5

/-- 转移函数（在 `ℕ` 上判等，编译期可归约）。 -/
def deltaM (q : Fin 6) (a : Fin 4) : Fin 6 × Fin 4 × Dir :=
  if (q : ℕ) = 0 then
    if (a : ℕ) = 1 then (qScan, dMark, Dir.right)
    else if (a : ℕ) = 0 then (qBack1, d0, Dir.left)
    else (qRej, dBlank, Dir.stay)
  else if (q : ℕ) = 1 then
    if (a : ℕ) = 3 then (qBack1, dMark, Dir.left)
    else if (a : ℕ) = 2 then (qUnmark, dBlank, Dir.right)
    else (qRej, dBlank, Dir.stay)
  else if (q : ℕ) = 2 then
    if (a : ℕ) = 3 then (qUnmark, d1, Dir.right)
    else if (a : ℕ) = 0 then (qBack2, d0, Dir.left)
    else (qRej, dBlank, Dir.stay)
  else if (q : ℕ) = 3 then
    if (a : ℕ) = 1 then (qBack2, d1, Dir.left)
    else if (a : ℕ) = 2 then (qScan, dBlank, Dir.right)
    else (qRej, dBlank, Dir.stay)
  else (q, a, Dir.stay)

/-- **标记式单带扫机**（四相一轮，`O(|w|)²` 预算的引擎）。 -/
def sweepMarkTM : TM (Fin 6) (Fin 4) where
  start := qScan
  accept := qAcc
  reject := qRej
  blank := dBlank
  inp := dIn
  δ := deltaM

/-! ## 2. 单步语义（逐相） -/

theorem step_scan_one (l r : List (Fin 4)) (a : Fin 4) :
    sweepMarkTM.step ⟨qScan, l, d1, a :: r⟩ = ⟨qScan, dMark :: l, a, r⟩ := by
  simp [TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
    qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]

theorem step_scan_one_nil (l : List (Fin 4)) :
    sweepMarkTM.step ⟨qScan, l, d1, []⟩ = ⟨qScan, dMark :: l, dBlank, []⟩ := by
  simp [TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
    qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]

/-- 扫相在 `0` 上转向：左侧恰是 `k+1` 个标记 ⇒ 头落到最后一个标记上、左移一格。 -/
theorem step_scan_zero_marks (k : ℕ) (l r : List (Fin 4)) :
    sweepMarkTM.step ⟨qScan, List.replicate (k + 1) dMark ++ l, d0, r⟩
      = ⟨qBack1, List.replicate k dMark ++ l, dMark, d0 :: r⟩ := by
  cases k with
  | zero =>
    simp [List.replicate, TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
      qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]
  | succ k =>
    simp [List.replicate_succ, List.cons_append, TM.step, TM.halted, sweepMarkTM, deltaM,
      TM.move, qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]


/-- 回位相在标记上左移（左侧非空）。 -/
theorem step_back1_mark_cons (b : Fin 4) (l' r : List (Fin 4)) :
    sweepMarkTM.step ⟨qBack1, b :: l', dMark, r⟩ = ⟨qBack1, l', b, dMark :: r⟩ := by
  simp [TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
    qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]

/-- 回位相在标记上左移（左侧空 ⇒ 落到空白）。 -/
theorem step_back1_mark_nil (r : List (Fin 4)) :
    sweepMarkTM.step ⟨qBack1, [], dMark, r⟩ = ⟨qBack1, [], dBlank, dMark :: r⟩ := by
  simp [TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
    qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]

/-- 回位相从左端 blank 转复原相（右移回第一格）。 -/
theorem step_back1_blank (a : Fin 4) (r : List (Fin 4)) :
    sweepMarkTM.step ⟨qBack1, [], dBlank, a :: r⟩ = ⟨qUnmark, [dBlank], a, r⟩ := by
  simp [TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
    qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]

/-- 复原相在标记上右移（写回 `1`）。 -/
theorem step_unmark_mark (l r : List (Fin 4)) (a : Fin 4) :
    sweepMarkTM.step ⟨qUnmark, l, dMark, a :: r⟩ = ⟨qUnmark, d1 :: l, a, r⟩ := by
  simp [TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
    qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]

/-- 复原相在 `0` 上转向（左侧非空）。 -/
theorem step_unmark_zero_cons (b : Fin 4) (l' r : List (Fin 4)) :
    sweepMarkTM.step ⟨qUnmark, b :: l', d0, r⟩ = ⟨qBack2, l', b, d0 :: r⟩ := by
  simp [TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
    qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]

/-- 复原相在 `0` 上转向（左侧空）。 -/
theorem step_unmark_zero_nil (r : List (Fin 4)) :
    sweepMarkTM.step ⟨qUnmark, [], d0, r⟩ = ⟨qBack2, [], dBlank, d0 :: r⟩ := by
  simp [TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
    qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]

/-- 回位相在 `1` 上左移（左侧非空）。 -/
theorem step_back2_one_cons (b : Fin 4) (l' r : List (Fin 4)) :
    sweepMarkTM.step ⟨qBack2, b :: l', d1, r⟩ = ⟨qBack2, l', b, d1 :: r⟩ := by
  simp [TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
    qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]

/-- 回位相在 `1` 上左移（左侧空 ⇒ 落到空白）。 -/
theorem step_back2_one_nil (r : List (Fin 4)) :
    sweepMarkTM.step ⟨qBack2, [], d1, r⟩ = ⟨qBack2, [], dBlank, d1 :: r⟩ := by
  simp [TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
    qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]

/-- 回位相从左端 blank 转回标记相（**整轮闭合**的最后一步）。 -/
theorem step_back2_blank (a : Fin 4) (r : List (Fin 4)) :
    sweepMarkTM.step ⟨qBack2, [], dBlank, a :: r⟩ = ⟨qScan, [dBlank], a, r⟩ := by
  simp [TM.step, TM.halted, sweepMarkTM, deltaM, TM.move,
    qScan, qBack1, qUnmark, qBack2, qAcc, qRej, d0, d1, dBlank, dMark]

/-! ## 3. 相内步数（四段闭式） -/

/-- 标记块与后续段的规范换位：`replicate m a ++ a :: l = replicate (m+1) a ++ l`。 -/
theorem replicate_cons_append (m : ℕ) (a : Fin 4) (l : List (Fin 4)) :
    List.replicate m a ++ a :: l = List.replicate (m + 1) a ++ l := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    simp [List.replicate_succ, List.cons_append]

/-- **相①（只标记）**：`m+1` 步把 `m+1` 个 `1` 标成 `3`，头停在终止符 `0` 上。 -/
theorem run_mark : ∀ (m : ℕ) (l rest : List (Fin 4)),
    sweepMarkTM.run (m + 1) ⟨qScan, l, d1, List.replicate m d1 ++ d0 :: rest⟩
      = ⟨qScan, List.replicate (m + 1) dMark ++ l, d0, rest⟩
  | 0, l, rest => by
    show sweepMarkTM.step ⟨qScan, l, d1, d0 :: rest⟩
      = ⟨qScan, List.replicate (0 + 1) dMark ++ l, d0, rest⟩
    rw [step_scan_one]
    simp
  | m + 1, l, rest => by
    have hstep : sweepMarkTM.step ⟨qScan, l, d1, List.replicate (m + 1) d1 ++ d0 :: rest⟩
        = ⟨qScan, dMark :: l, d1, List.replicate m d1 ++ d0 :: rest⟩ := by
      rw [show List.replicate (m + 1) d1 ++ d0 :: rest = d1 :: (List.replicate m d1 ++ d0 :: rest) from by
        rw [List.replicate_succ, List.cons_append]]
      exact step_scan_one l (List.replicate m d1 ++ d0 :: rest) d1
    show sweepMarkTM.run (m + 1) (sweepMarkTM.step ⟨qScan, l, d1, List.replicate (m + 1) d1 ++ d0 :: rest⟩)
      = ⟨qScan, List.replicate (m + 1 + 1) dMark ++ l, d0, rest⟩
    rw [hstep, run_mark m (dMark :: l) rest, replicate_cons_append (m + 1) dMark l]

/-- **相① + 转向**：`m+2` 步后头落到最后一个标记上、态进回位相。 -/
theorem run_mark_full : ∀ (m : ℕ) (l rest : List (Fin 4)),
    sweepMarkTM.run (m + 2) ⟨qScan, l, d1, List.replicate m d1 ++ d0 :: rest⟩
      = ⟨qBack1, List.replicate m dMark ++ l, dMark, d0 :: rest⟩
  | 0, l, rest => by
    have h1 : sweepMarkTM.step ⟨qScan, l, d1, d0 :: rest⟩ = ⟨qScan, dMark :: l, d0, rest⟩ :=
      step_scan_one l rest d0
    show sweepMarkTM.step (sweepMarkTM.step ⟨qScan, l, d1, d0 :: rest⟩)
      = ⟨qBack1, List.replicate 0 dMark ++ l, dMark, d0 :: rest⟩
    rw [h1]
    exact step_scan_zero_marks 0 l rest
  | m + 1, l, rest => by
    have hstep : sweepMarkTM.step ⟨qScan, l, d1, List.replicate (m + 1) d1 ++ d0 :: rest⟩
        = ⟨qScan, dMark :: l, d1, List.replicate m d1 ++ d0 :: rest⟩ := by
      rw [show List.replicate (m + 1) d1 ++ d0 :: rest = d1 :: (List.replicate m d1 ++ d0 :: rest) from by
        rw [List.replicate_succ, List.cons_append]]
      exact step_scan_one l (List.replicate m d1 ++ d0 :: rest) d1
    show sweepMarkTM.run (m + 2) (sweepMarkTM.step ⟨qScan, l, d1, List.replicate (m + 1) d1 ++ d0 :: rest⟩)
      = ⟨qBack1, List.replicate (m + 1) dMark ++ l, dMark, d0 :: rest⟩
    rw [hstep, run_mark_full m (dMark :: l) rest, replicate_cons_append m dMark l]

/-- **相②的走位**：左行 `m` 步跨过 `m` 个标记。 -/
theorem walk_left_mark : ∀ (m : ℕ) (l rest : List (Fin 4)),
    sweepMarkTM.run m ⟨qBack1, List.replicate m dMark ++ l, dMark, rest⟩
      = ⟨qBack1, l, dMark, List.replicate m dMark ++ rest⟩
  | 0, l, rest => rfl
  | m + 1, l, rest => by
    have hstep : sweepMarkTM.step ⟨qBack1, dMark :: (List.replicate m dMark ++ l), dMark, rest⟩
        = ⟨qBack1, List.replicate m dMark ++ l, dMark, dMark :: rest⟩ :=
      step_back1_mark_cons dMark (List.replicate m dMark ++ l) rest
    show sweepMarkTM.run m (sweepMarkTM.step ⟨qBack1, List.replicate (m + 1) dMark ++ l, dMark, rest⟩)
      = ⟨qBack1, l, dMark, List.replicate (m + 1) dMark ++ rest⟩
    rw [show List.replicate (m + 1) dMark ++ l = dMark :: (List.replicate m dMark ++ l) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [hstep, walk_left_mark m l (dMark :: rest), replicate_cons_append m dMark rest]

/-- **相②（回位 + 落到左端空白）**：`m+1` 步（`l` 为 `[]` 或 `[blank]`）。 -/
theorem run_back1 (m : ℕ) (l rest : List (Fin 4)) (hl : l = [] ∨ l = [dBlank]) :
    sweepMarkTM.run (m + 1) ⟨qBack1, List.replicate m dMark ++ l, dMark, rest⟩
      = ⟨qBack1, [], dBlank, List.replicate (m + 1) dMark ++ rest⟩ := by
  rw [TM.run_add sweepMarkTM m 1, walk_left_mark m l rest]
  rw [show sweepMarkTM.run 1 ⟨qBack1, l, dMark, List.replicate m dMark ++ rest⟩
      = sweepMarkTM.step ⟨qBack1, l, dMark, List.replicate m dMark ++ rest⟩ from rfl]
  rcases hl with rfl | rfl
  · rw [step_back1_mark_nil, List.replicate_succ, List.cons_append]
  · rw [step_back1_mark_cons, List.replicate_succ, List.cons_append]

/-- **相③的走位**：右行 `n` 步把 `n` 个标记写回 `1`。 -/
theorem run_unmark : ∀ (n : ℕ) (l rest : List (Fin 4)),
    sweepMarkTM.run (n + 2) ⟨qUnmark, l, dMark, List.replicate n dMark ++ d0 :: rest⟩
      = ⟨qBack2, List.replicate n d1 ++ l, d1, d0 :: rest⟩
  | 0, l, rest => by
    have h1 : sweepMarkTM.step ⟨qUnmark, l, dMark, d0 :: rest⟩ = ⟨qUnmark, d1 :: l, d0, rest⟩ :=
      step_unmark_mark l rest d0
    show sweepMarkTM.step (sweepMarkTM.step ⟨qUnmark, l, dMark, d0 :: rest⟩)
      = ⟨qBack2, List.replicate 0 d1 ++ l, d1, d0 :: rest⟩
    rw [h1]
    exact step_unmark_zero_cons d1 l rest
  | n + 1, l, rest => by
    have h1 : sweepMarkTM.step ⟨qUnmark, l, dMark, List.replicate (n + 1) dMark ++ d0 :: rest⟩
        = ⟨qUnmark, d1 :: l, dMark, List.replicate n dMark ++ d0 :: rest⟩ := by
      rw [show List.replicate (n + 1) dMark ++ d0 :: rest
          = dMark :: (List.replicate n dMark ++ d0 :: rest) from by
        rw [List.replicate_succ, List.cons_append]]
      exact step_unmark_mark l (List.replicate n dMark ++ d0 :: rest) dMark
    show sweepMarkTM.run (n + 2) (sweepMarkTM.step ⟨qUnmark, l, dMark, List.replicate (n + 1) dMark ++ d0 :: rest⟩)
      = ⟨qBack2, List.replicate (n + 1) d1 ++ l, d1, d0 :: rest⟩
    rw [h1, run_unmark n (d1 :: l) rest, replicate_cons_append n d1 l]

/-- **相④的走位**：左行 `m` 步跨过 `m` 个 `1`。 -/
theorem walk_left_one : ∀ (m : ℕ) (l rest : List (Fin 4)),
    sweepMarkTM.run m ⟨qBack2, List.replicate m d1 ++ l, d1, rest⟩
      = ⟨qBack2, l, d1, List.replicate m d1 ++ rest⟩
  | 0, l, rest => rfl
  | m + 1, l, rest => by
    have hstep : sweepMarkTM.step ⟨qBack2, d1 :: (List.replicate m d1 ++ l), d1, rest⟩
        = ⟨qBack2, List.replicate m d1 ++ l, d1, d1 :: rest⟩ :=
      step_back2_one_cons d1 (List.replicate m d1 ++ l) rest
    show sweepMarkTM.run m (sweepMarkTM.step ⟨qBack2, List.replicate (m + 1) d1 ++ l, d1, rest⟩)
      = ⟨qBack2, l, d1, List.replicate (m + 1) d1 ++ rest⟩
    rw [show List.replicate (m + 1) d1 ++ l = d1 :: (List.replicate m d1 ++ l) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [hstep, walk_left_one m l (d1 :: rest), replicate_cons_append m d1 rest]

/-- **相④（回位 + 落到左端空白）**：`m+1` 步。 -/
theorem run_back2 (m : ℕ) (rest : List (Fin 4)) :
    sweepMarkTM.run (m + 1) ⟨qBack2, List.replicate m d1 ++ [dBlank], d1, rest⟩
      = ⟨qBack2, [], dBlank, List.replicate (m + 1) d1 ++ rest⟩ := by
  rw [TM.run_add sweepMarkTM m 1, walk_left_one m [dBlank] rest]
  rw [show sweepMarkTM.run 1 ⟨qBack2, [dBlank], d1, List.replicate m d1 ++ rest⟩
      = sweepMarkTM.step ⟨qBack2, [dBlank], d1, List.replicate m d1 ++ rest⟩ from rfl]
  rw [step_back2_one_cons, List.replicate_succ, List.cons_append]

/-! ## 4. 整轮周期与 `O(|w|²)` 预算 -/

/-- 六段拼接的通用骨架：整轮 = ①标记+转向 ②回位 ③跨端 ④复原 ⑤回位 ⑥跨端。 -/
theorem sweep_round_aux (m : ℕ) (L : List (Fin 4)) (rest : List (Fin 4))
    (hl : L = [] ∨ L = [dBlank]) :
    sweepMarkTM.run ((((m + 2) + (m + 1)) + 1) + (m + 2) + (m + 1) + 1)
      ⟨qScan, L, d1, List.replicate m d1 ++ d0 :: rest⟩
      = ⟨qScan, [dBlank], d1, List.replicate m d1 ++ d0 :: rest⟩ := by
  have t1 : sweepMarkTM.run (m + 2) ⟨qScan, L, d1, List.replicate m d1 ++ d0 :: rest⟩
      = ⟨qBack1, List.replicate m dMark ++ L, dMark, d0 :: rest⟩ :=
    run_mark_full m L rest
  have t2 : sweepMarkTM.run (m + 1)
      ⟨qBack1, List.replicate m dMark ++ L, dMark, d0 :: rest⟩
      = ⟨qBack1, [], dBlank, List.replicate (m + 1) dMark ++ d0 :: rest⟩ :=
    run_back1 m L (d0 :: rest) hl
  have t3 : sweepMarkTM.run 1 ⟨qBack1, [], dBlank, List.replicate (m + 1) dMark ++ d0 :: rest⟩
      = ⟨qUnmark, [dBlank], dMark, List.replicate m dMark ++ d0 :: rest⟩ := by
    show sweepMarkTM.step ⟨qBack1, [], dBlank, List.replicate (m + 1) dMark ++ d0 :: rest⟩ = _
    exact step_back1_blank dMark (List.replicate m dMark ++ d0 :: rest)
  have t4 : sweepMarkTM.run (m + 2)
      ⟨qUnmark, [dBlank], dMark, List.replicate m dMark ++ d0 :: rest⟩
      = ⟨qBack2, List.replicate m d1 ++ [dBlank], d1, d0 :: rest⟩ :=
    run_unmark m [dBlank] rest
  have t5 : sweepMarkTM.run (m + 1)
      ⟨qBack2, List.replicate m d1 ++ [dBlank], d1, d0 :: rest⟩
      = ⟨qBack2, [], dBlank, List.replicate (m + 1) d1 ++ d0 :: rest⟩ :=
    run_back2 m (d0 :: rest)
  have t6 : sweepMarkTM.run 1
      ⟨qBack2, [], dBlank, List.replicate (m + 1) d1 ++ d0 :: rest⟩
      = ⟨qScan, [dBlank], d1, List.replicate m d1 ++ d0 :: rest⟩ := by
    show sweepMarkTM.step ⟨qBack2, [], dBlank, List.replicate (m + 1) d1 ++ d0 :: rest⟩ = _
    exact step_back2_blank d1 (List.replicate m d1 ++ d0 :: rest)
  have g1 : sweepMarkTM.run ((m + 2) + (m + 1)) ⟨qScan, L, d1, List.replicate m d1 ++ d0 :: rest⟩
      = ⟨qBack1, [], dBlank, List.replicate (m + 1) dMark ++ d0 :: rest⟩ := by
    rw [TM.run_add sweepMarkTM (m + 2) (m + 1) ⟨qScan, L, d1, List.replicate m d1 ++ d0 :: rest⟩, t1]
    exact t2
  have g2 : sweepMarkTM.run (((m + 2) + (m + 1)) + 1)
      ⟨qScan, L, d1, List.replicate m d1 ++ d0 :: rest⟩
      = ⟨qUnmark, [dBlank], dMark, List.replicate m dMark ++ d0 :: rest⟩ := by
    rw [TM.run_add sweepMarkTM ((m + 2) + (m + 1)) 1
      ⟨qScan, L, d1, List.replicate m d1 ++ d0 :: rest⟩, g1]
    exact t3
  have g3 : sweepMarkTM.run ((((m + 2) + (m + 1)) + 1) + (m + 2))
      ⟨qScan, L, d1, List.replicate m d1 ++ d0 :: rest⟩
      = ⟨qBack2, List.replicate m d1 ++ [dBlank], d1, d0 :: rest⟩ := by
    rw [TM.run_add sweepMarkTM (((m + 2) + (m + 1)) + 1) (m + 2)
      ⟨qScan, L, d1, List.replicate m d1 ++ d0 :: rest⟩, g2]
    exact t4
  have g4 : sweepMarkTM.run (((((m + 2) + (m + 1)) + 1) + (m + 2)) + (m + 1))
      ⟨qScan, L, d1, List.replicate m d1 ++ d0 :: rest⟩
      = ⟨qBack2, [], dBlank, List.replicate (m + 1) d1 ++ d0 :: rest⟩ := by
    rw [TM.run_add sweepMarkTM ((((m + 2) + (m + 1)) + 1) + (m + 2)) (m + 1)
      ⟨qScan, L, d1, List.replicate m d1 ++ d0 :: rest⟩, g3]
    exact t5
  rw [TM.run_add sweepMarkTM (((((m + 2) + (m + 1)) + 1) + (m + 2)) + (m + 1)) 1
    ⟨qScan, L, d1, List.replicate m d1 ++ d0 :: rest⟩, g4]
  exact t6

/-- **整轮（启动版）**：左带空 ⇒ `4m+8` 步后左端多一格 blank。 -/
theorem sweep_round_init (m : ℕ) (rest : List (Fin 4)) :
    sweepMarkTM.run (4 * m + 8) ⟨qScan, [], d1, List.replicate m d1 ++ d0 :: rest⟩
      = ⟨qScan, [dBlank], d1, List.replicate m d1 ++ d0 :: rest⟩ := by
  rw [show 4 * m + 8 = ((((m + 2) + (m + 1)) + 1) + (m + 2) + (m + 1)) + 1 by omega]
  exact sweep_round_aux m [] rest (Or.inl rfl)

/-- **整轮周期**：从「左端 blank」态起跑，`4m+8` 步**逐字**回到同一构形。 -/
theorem sweep_round_blank (m : ℕ) (rest : List (Fin 4)) :
    sweepMarkTM.run (4 * m + 8) ⟨qScan, [dBlank], d1, List.replicate m d1 ++ d0 :: rest⟩
      = ⟨qScan, [dBlank], d1, List.replicate m d1 ++ d0 :: rest⟩ := by
  have h := sweep_round_aux m [dBlank] rest (Or.inr rfl)
  rw [show ((((m + 2) + (m + 1)) + 1) + (m + 2) + (m + 1)) + 1 = 4 * m + 8 by omega] at h
  exact h

/-- **周期迭代**：`s` 步不动 ⇒ `k` 轮 `k*s` 步不动。 -/
theorem run_cycle (s : ℕ) (c : Cfg (Fin 6) (Fin 4)) (h : sweepMarkTM.run s c = c) (k : ℕ) :
    sweepMarkTM.run (k * s) c = c := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [Nat.succ_mul, TM.run_add sweepMarkTM (k * s) s c, ih]
    exact h

/-- `init` 的显式形式。 -/
theorem init_eq (m : ℕ) (t : List Bool) :
    TM.init sweepMarkTM (List.replicate (m + 1) true ++ false :: t)
      = ⟨qScan, [], d1, List.replicate m d1 ++ d0 :: List.map dIn t⟩ := by
  have hne : List.replicate (m + 1) true ++ false :: t
      = true :: (List.replicate m true ++ false :: t) := by
    rw [List.replicate_succ, List.cons_append]
  rw [hne]
  simp [TM.init, sweepMarkTM, dIn, d0, d1, List.map_replicate, List.map_append]

/-- **`decodeMarkTM_run`（步数版）**：`m+2` 轮整扫，步数 `(m+2)(4m+8) = 4(m+2)²`（`O(|w|²)`），
    终态左端 blank、带形为 `1^m 0 t`。**不含**字段切分语义（见 NOTES 卡点）。 -/
theorem decodeMarkTM_run (m : ℕ) (t : List Bool) :
    sweepMarkTM.run ((m + 2) * (4 * m + 8))
      (TM.init sweepMarkTM (List.replicate (m + 1) true ++ false :: t))
      = ⟨qScan, [dBlank], d1, List.replicate m d1 ++ d0 :: List.map dIn t⟩ := by
  rw [init_eq m t]
  rw [show (m + 2) * (4 * m + 8) = (4 * m + 8) + (m + 1) * (4 * m + 8) by ring]
  rw [TM.run_add sweepMarkTM (4 * m + 8) ((m + 1) * (4 * m + 8))
    ⟨qScan, [], d1, List.replicate m d1 ++ d0 :: List.map dIn t⟩]
  rw [sweep_round_init m (List.map dIn t)]
  exact run_cycle (4 * m + 8) ⟨qScan, [dBlank], d1, List.replicate m d1 ++ d0 :: List.map dIn t⟩
    (sweep_round_blank m (List.map dIn t)) (m + 1)

/-- **显式二次界**：`(m+2)(4m+8) ≤ 4·(|w|+2)²`，`w = 1^(m+1) 0 t`。 -/
theorem decodeMarkTM_run_budget (m : ℕ) (t : List Bool) :
    (m + 2) * (4 * m + 8)
      ≤ 4 * ((List.replicate (m + 1) true ++ false :: t).length + 2) ^ 2 := by
  have hlen : (List.replicate (m + 1) true ++ false :: t).length = (m + 1) + 1 + t.length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  have h1 : (m + 2) * (4 * m + 8) = 4 * (m + 2) ^ 2 := by ring
  have h2 : (m + 2) ≤ (List.replicate (m + 1) true ++ false :: t).length + 2 := by
    rw [hlen]; omega
  have h3 : (m + 2) ^ 2 ≤ ((List.replicate (m + 1) true ++ false :: t).length + 2) ^ 2 :=
    Nat.pow_le_pow_left h2 2
  calc (m + 2) * (4 * m + 8) = 4 * (m + 2) ^ 2 := h1
    _ ≤ 4 * ((List.replicate (m + 1) true ++ false :: t).length + 2) ^ 2 :=
        Nat.mul_le_mul_left 4 h3

/-! ## 5. 不停机（`Station.safe` 同款三字段的喂料） -/

theorem qScan_ne_qAcc : qScan ≠ qAcc := by decide
theorem qScan_ne_qRej : qScan ≠ qRej := by decide
theorem qAcc_ne_qRej : qAcc ≠ qRej := by decide

/-- 扫相构形**未停机**（`Station.safe` 的「哨兵外不停机」形态）。 -/
theorem sweep_notHalted_scan (l : List (Fin 4)) (a : Fin 4) (r : List (Fin 4)) :
    ¬ sweepMarkTM.halted ⟨qScan, l, a, r⟩ := by
  simp [TM.halted, sweepMarkTM, qScan_ne_qAcc, qScan_ne_qRej]

/-! ## 6. 公理审计 -/

#print axioms sweep_round_blank
#print axioms decodeMarkTM_run
#print axioms decodeMarkTM_run_budget
#print axioms sweep_notHalted_scan

end DecodeMark
end PvsNP
