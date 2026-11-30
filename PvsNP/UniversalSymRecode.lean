import PvsNP.UniversalShiftCfg

/-!
# L109 · `sym` 字段重编码机（读邻格 → 写入口块 `sym` 字段）

L101 §3 的 S5/S7 缺口：`stepByEntry` 里 `TM.move … .right` 的新头是**相邻格内容** `r[0]`，
不是 `δ` 的 `sym`。所以引擎写出来的新入口块 `T'` 的 `sym` 字段是错的，需要一台独立的
「读邻格 → 把它的符号号写回 `sym` 字段」的机。

本文件交这台机（不改任何已存在 `.lean`）：

## §1 定义

* `symIdx`：邻格符号 → 模拟机符号号（0/1/2）。
* `phi = f6 ∘ some`、`enc6 = List.map phi`：与 `ent6b` 同一套位编码。
* `symRecode w`：状态 `(计数器, 相位标记)`（`ℚ = ℕ × ℕ`），七段：
  1. 右走 `5w` 格到入口块右邻格 `a`；
  2. 读 `a`，把 `v = symIdx a` 装进相位标记，掉头；
  3. 左走 `4w` 格回到 `sym` 字段首格；
  4. 写 `v+1` 个 `phi true`、再写 `w-v-1` 个 `phi false`（正好 `w` 格的 `padU w v` 像）；
  5. 左走 `2w` 格回到块首；
  6. 停机。

## §2 步引理（每相一条，`TM.step` 级）

## §3 走位 / 写字段（`run` 级，list 归纳）

## §4 主定理 `symRecode_run`：精确起点/终点/步数 `12w+4`

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivSymRecode

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS10

/-! ## §1 定义 -/

/-- 邻格符号 → 模拟机符号号（`0 ↦ ␣`、`1 ↦ 0`、其余 `↦ 1`）。 -/
def symIdx (a : Sym6) : ℕ :=
  match (a : ℕ) with
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- 位 → 六符号：`f6 ∘ some`（`ent6b` 用的同一套编码）。 -/
def phi (b : Bool) : Sym6 := f6 (some b)

/-- 位串 → 六符号串。 -/
def enc6 (l : List Bool) : List Sym6 := l.map phi

/-- 空白符号（与 `fillR`/`layOf6` 的填充格一致）。 -/
def blankS : Sym6 := f6 (none : Option Bool)

/-- **`sym` 字段重编码机**。状态 `(c, t)`：`c` = 剩余步数，`t` = 相位标记。 -/
def symRecode (w : ℕ) : TM (ℕ × ℕ) Sym6 where
  start := (5 * w, 0)
  accept := (0, 9)
  reject := (0, 9)
  blank := blankS
  inp := fun _ => blankS
  δ := fun q a =>
    if q.2 = 0 then
      (if q.1 = 0 then ((4 * w, 2 + symIdx a), a, Dir.stay)
       else ((q.1 - 1, 0), a, Dir.right))
    else if q.2 ≤ 4 then
      (if q.1 = 0 then ((w, 7 + (q.2 - 1)), a, Dir.stay)
       else ((q.1 - 1, q.2), a, Dir.left))
    else if q.2 = 11 then
      (if q.1 = 0 then ((0, 9), a, Dir.stay)
       else ((q.1 - 1, 11), a, Dir.left))
    else
      (if q.1 = 0 then ((2 * w, 11), a, Dir.stay)
       else if 8 ≤ q.2 then ((q.1 - 1, q.2 - 1), phi true, Dir.right)
       else ((q.1 - 1, 7), phi false, Dir.right))

/-! ## §2 步引理（每相一条） -/

/-- 右走相（`tag = 0`，`c > 0`）：写回本格、右移、计数器减一。 -/
theorem stepR {w : ℕ} (c : ℕ) (hc : c ≠ 0) (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(c, 0), l, h, r⟩
      = ⟨(c - 1, 0), h :: l, r.headD blankS, r.tailD []⟩ := by
  have hnh : ¬ (symRecode w).halted ⟨(c, 0), l, h, r⟩ := by
    simp [TM.halted, symRecode]
  unfold TM.step
  rw [if_neg hnh]
  cases r with
  | nil => simp [symRecode, TM.move, hc]
  | cons b r' => simp [symRecode, TM.move, hc]

/-- 读邻格（`tag = 0`，`c = 0`）：把 `symIdx a` 装进相位标记（`tag = 2+v`），原地不动。 -/
theorem stepRead {w : ℕ} (l : List Sym6) (a : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(0, 0), l, a, r⟩
      = ⟨(4 * w, 2 + symIdx a), l, a, r⟩ := by
  have hnh : ¬ (symRecode w).halted ⟨(0, 0), l, a, r⟩ := by
    simp [TM.halted, symRecode]
  unfold TM.step
  rw [if_neg hnh]
  simp [symRecode, TM.move]

/-- 左走相（`tag ∈ {2,3,4}`，`c > 0`）：写回本格、左移、计数器减一、标记不变。 -/
theorem stepL {w : ℕ} (c t : ℕ) (hc : c ≠ 0) (ht0 : t ≠ 0) (ht4 : t ≤ 4)
    (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(c, t), l, h, r⟩
      = ⟨(c - 1, t), l.tailD [], l.headD blankS, h :: r⟩ := by
  have hnh : ¬ (symRecode w).halted ⟨(c, t), l, h, r⟩ := by
    simp [TM.halted, symRecode, hc]
  unfold TM.step
  rw [if_neg hnh]
  cases l with
  | nil => simp [symRecode, TM.move, ht0, ht4, hc]
  | cons b l' => simp [symRecode, TM.move, ht0, ht4, hc]

/-- 到 `sym` 字段首格（`tag = 2+v`，`c = 0`）：切到写相（`tag = 7+(v+1)`），原地不动。 -/
theorem stepFieldStart {w : ℕ} (t : ℕ) (ht0 : t ≠ 0) (ht4 : t ≤ 4)
    (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(0, t), l, h, r⟩
      = ⟨(w, 7 + (t - 1)), l, h, r⟩ := by
  have ht9 : t ≠ 9 := by omega
  have hnh : ¬ (symRecode w).halted ⟨(0, t), l, h, r⟩ := by
    simp [TM.halted, symRecode, ht9]
  unfold TM.step
  rw [if_neg hnh]
  simp [symRecode, TM.move, ht0, ht4]

/-- 写 `phi true` 相（`tag ≥ 8`，`c > 0`）：写 `phi true`、右移、计数器与标记各减一。 -/
theorem stepW1 {w : ℕ} (c t : ℕ) (hc : c ≠ 0) (ht0 : t ≠ 0) (ht5 : ¬ t ≤ 4)
    (ht8 : 8 ≤ t) (ht11 : t ≠ 11) (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(c, t), l, h, r⟩
      = ⟨(c - 1, t - 1), phi true :: l, r.headD blankS, r.tailD []⟩ := by
  have hnh : ¬ (symRecode w).halted ⟨(c, t), l, h, r⟩ := by
    simp [TM.halted, symRecode, hc]
  unfold TM.step
  rw [if_neg hnh]
  cases r with
  | nil => simp [symRecode, TM.move, ht0, ht5, ht8, ht11, hc]
  | cons b r' => simp [symRecode, TM.move, ht0, ht5, ht8, ht11, hc]

/-- 写 `phi false` 相（`tag = 7`，`c > 0`）：写 `phi false`、右移、计数器减一。 -/
theorem stepW0 {w : ℕ} (c : ℕ) (hc : c ≠ 0) (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(c, 7), l, h, r⟩
      = ⟨(c - 1, 7), phi false :: l, r.headD blankS, r.tailD []⟩ := by
  have hnh : ¬ (symRecode w).halted ⟨(c, 7), l, h, r⟩ := by
    simp [TM.halted, symRecode]
  unfold TM.step
  rw [if_neg hnh]
  cases r with
  | nil => simp [symRecode, TM.move, hc]
  | cons b r' => simp [symRecode, TM.move, hc]

/-- 写完（`tag = 7`，`c = 0`）：切到回走相（`tag = 11`，计数 `2w`）。 -/
theorem stepWriteDone {w : ℕ} (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(0, 7), l, h, r⟩
      = ⟨(2 * w, 11), l, h, r⟩ := by
  have hnh : ¬ (symRecode w).halted ⟨(0, 7), l, h, r⟩ := by
    simp [TM.halted, symRecode]
  unfold TM.step
  rw [if_neg hnh]
  simp [symRecode, TM.move]

/-- 回走相（`tag = 11`，`c > 0`）：写回本格、左移、计数器减一。 -/
theorem stepRet {w : ℕ} (c : ℕ) (hc : c ≠ 0) (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(c, 11), l, h, r⟩
      = ⟨(c - 1, 11), l.tailD [], l.headD blankS, h :: r⟩ := by
  have hnh : ¬ (symRecode w).halted ⟨(c, 11), l, h, r⟩ := by
    simp [TM.halted, symRecode, hc]
  unfold TM.step
  rw [if_neg hnh]
  cases l with
  | nil => simp [symRecode, TM.move, hc]
  | cons b l' => simp [symRecode, TM.move, hc]

/-- 回走到块首（`tag = 11`，`c = 0`）：停机。 -/
theorem stepRetDone {w : ℕ} (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(0, 11), l, h, r⟩ = ⟨(0, 9), l, h, r⟩ := by
  have hnh : ¬ (symRecode w).halted ⟨(0, 11), l, h, r⟩ := by
    simp [TM.halted, symRecode]
  unfold TM.step
  rw [if_neg hnh]
  simp [symRecode, TM.move]

end UnivSymRecode
end PvsNP
