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
* `symRecode w`：状态 `(计数器, 相位标记)`（`Q = ℕ × ℕ`），六段：
  1. 右走 `5w` 格到入口块右邻格 `a`（`tag = 0`）；
  2. 读 `a`，把 `v = symIdx a` 装进相位标记（`tag = 2+v`），原地不动；
  3. 左走 `4w` 格回到 `sym` 字段首格（`tag = 2+v`）；
  4. 写 `v+1` 个 `phi true`（`tag = 20+(v+1)` 递减）、再写 `w-v-1` 个 `phi false`（`tag = 20`）；
  5. 左走 `2w` 格回到块首（`tag = 11`）；
  6. 停机（`accept = (0,9)`）。

## §2 步引理（每相一条，`TM.step` 级）

## §3 走位 / 写字串（`run` 级，list 归纳）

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

theorem symIdx_le (a : Sym6) : symIdx a ≤ 2 := by
  unfold symIdx
  split <;> omega

/-- 位 → 六符号：`f6 ∘ some`（`ent6b` 用的同一套编码）。 -/
def phi (b : Bool) : Sym6 := f6 (some b)

/-- 位串 → 六符号串。 -/
def enc6 (l : List Bool) : List Sym6 := l.map phi

/-- 空白符号（与 `fillR`/`layOf6` 的填充格一致）。 -/
def blankS : Sym6 := f6 (none : Option Bool)

/-- `enc6` 对齐 `ent6b` 那一层：`(l.map some).map f6 = enc6 l`。 -/
theorem map_some_f6 (l : List Bool) : (l.map some).map f6 = enc6 l := by
  unfold enc6 phi
  rw [List.map_map]
  rfl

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
      (if q.1 = 0 then ((w, 20 + (q.2 - 1)), a, Dir.stay)
       else ((q.1 - 1, q.2), a, Dir.left))
    else if q.2 = 11 then
      (if q.1 = 0 then ((0, 9), a, Dir.stay)
       else ((q.1 - 1, 11), a, Dir.left))
    else
      (if q.1 = 0 then ((2 * w, 11), a, Dir.stay)
       else if 21 ≤ q.2 then ((q.1 - 1, q.2 - 1), phi true, Dir.right)
       else ((q.1 - 1, 20), phi false, Dir.right))

/-- `run 1 = step`（本文件自用；`Mathlib` 无通用版）。 -/
theorem runOne {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

/-- `run (1+n) = run n ∘ step`（本文件自用，专门匹配「一拍」分裂）。 -/
theorem run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (1 + n) c = M.run n (M.step c) := by
  rw [Nat.add_comm]; rfl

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

/-- 到 `sym` 字段首格（`tag = 2+v`，`c = 0`）：切到写相（`tag = 20+(v+1)`），原地不动。 -/
theorem stepFieldStart {w : ℕ} (t : ℕ) (ht0 : t ≠ 0) (ht4 : t ≤ 4)
    (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(0, t), l, h, r⟩
      = ⟨(w, 20 + (t - 1)), l, h, r⟩ := by
  have ht9 : t ≠ 9 := by omega
  have hnh : ¬ (symRecode w).halted ⟨(0, t), l, h, r⟩ := by
    simp [TM.halted, symRecode, ht9]
  unfold TM.step
  rw [if_neg hnh]
  simp [symRecode, TM.move, ht0, ht4]

/-- 写 `phi true` 相（`tag ≥ 21`，`c > 0`）：写 `phi true`、右移、计数器与标记各减一。 -/
theorem stepW1 {w : ℕ} (c t : ℕ) (hc : c ≠ 0) (ht21 : 21 ≤ t)
    (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(c, t), l, h, r⟩
      = ⟨(c - 1, t - 1), phi true :: l, r.headD blankS, r.tailD []⟩ := by
  have ht0 : t ≠ 0 := by omega
  have ht4 : ¬ t ≤ 4 := by omega
  have ht11 : t ≠ 11 := by omega
  have hnh : ¬ (symRecode w).halted ⟨(c, t), l, h, r⟩ := by
    simp [TM.halted, symRecode, hc]
  unfold TM.step
  rw [if_neg hnh]
  cases r with
  | nil => simp [symRecode, TM.move, ht0, ht4, ht21, ht11, hc]
  | cons b r' => simp [symRecode, TM.move, ht0, ht4, ht21, ht11, hc]

/-- 写 `phi false` 相（`tag = 20`，`c > 0`）：写 `phi false`、右移、计数器减一。 -/
theorem stepW0 {w : ℕ} (c : ℕ) (hc : c ≠ 0) (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(c, 20), l, h, r⟩
      = ⟨(c - 1, 20), phi false :: l, r.headD blankS, r.tailD []⟩ := by
  have hnh : ¬ (symRecode w).halted ⟨(c, 20), l, h, r⟩ := by
    simp [TM.halted, symRecode]
  unfold TM.step
  rw [if_neg hnh]
  cases r with
  | nil => simp [symRecode, TM.move, hc]
  | cons b r' => simp [symRecode, TM.move, hc]

/-- 写完（`tag = 20`，`c = 0`）：切到回走相（`tag = 11`，计数 `2w`）。 -/
theorem stepWriteDone {w : ℕ} (l : List Sym6) (h : Sym6) (r : List Sym6) :
    (symRecode w).step ⟨(0, 20), l, h, r⟩
      = ⟨(2 * w, 11), l, h, r⟩ := by
  have hnh : ¬ (symRecode w).halted ⟨(0, 20), l, h, r⟩ := by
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

/-! ## §3 走位 / 写字串（`run` 级） -/

/-- **右走 `|k|+1` 格**（`tag = 0`）：头落在 `k` 之后的 `x` 上。 -/
theorem walkR_run {w : ℕ} (k : List Sym6) (x h : Sym6) (l rest : List Sym6) :
    (symRecode w).run (k.length + 1) ⟨(k.length + 1, 0), l, h, k ++ (x :: rest)⟩
      = ⟨(0, 0), k.reverse ++ h :: l, x, rest⟩ := by
  induction k generalizing l h with
  | nil =>
    show (symRecode w).step ⟨(1, 0), l, h, x :: rest⟩ = _
    rw [stepR 1 (by omega) l h (x :: rest)]
    simp
  | cons c ks ih =>
    have hT : (c :: ks).length + 1 = 1 + (ks.length + 1) := by rw [List.length_cons]; omega
    rw [hT, TM.run_add, runOne]
    show (symRecode w).run (ks.length + 1)
        ((symRecode w).step ⟨(1 + (ks.length + 1), 0), l, h, c :: (ks ++ (x :: rest))⟩) = _
    rw [show 1 + (ks.length + 1) = ks.length + 2 from by omega]
    rw [stepR (ks.length + 2) (by omega) l h (c :: (ks ++ (x :: rest)))]
    simp only [List.tailD_cons, List.headD_cons]
    rw [show ks.length + 2 - 1 = ks.length + 1 from by omega]
    rw [ih (l := h :: l) (h := c)]
    simp [List.reverse_cons]

/-- **左走 `|k|+1` 格**（`tag ∈ {2,3,4}`）：头落在 `k` 之前的 `x` 上。 -/
theorem walkL_run {w : ℕ} (k : List Sym6) (x h : Sym6) (pre' r : List Sym6)
    (t : ℕ) (ht0 : t ≠ 0) (ht4 : t ≤ 4) :
    (symRecode w).run (k.length + 1) ⟨(k.length + 1, t), k ++ (x :: pre'), h, r⟩
      = ⟨(0, t), pre', x, k.reverse ++ h :: r⟩ := by
  induction k generalizing h r with
  | nil =>
    show (symRecode w).step ⟨(1, t), x :: pre', h, r⟩ = _
    rw [stepL 1 t (by omega) ht0 ht4 (x :: pre') h r]
    simp
  | cons y ks ih =>
    have hT : (y :: ks).length + 1 = 1 + (ks.length + 1) := by rw [List.length_cons]; omega
    rw [hT, TM.run_add, runOne]
    show (symRecode w).run (ks.length + 1)
        ((symRecode w).step ⟨(1 + (ks.length + 1), t), y :: (ks ++ (x :: pre')), h, r⟩) = _
    rw [show 1 + (ks.length + 1) = ks.length + 2 from by omega]
    rw [stepL (ks.length + 2) t (by omega) ht0 ht4]
    simp only [List.tailD_cons, List.headD_cons]
    rw [show ks.length + 2 - 1 = ks.length + 1 from by omega]
    rw [ih (h := y) (r := h :: r)]
    simp [List.reverse_cons, List.append_assoc]

/-- **左走 `|k|+1` 格**（回走相 `tag = 11`）。 -/
theorem walkL11_run {w : ℕ} (k : List Sym6) (x h : Sym6) (pre' r : List Sym6) :
    (symRecode w).run (k.length + 1) ⟨(k.length + 1, 11), k ++ (x :: pre'), h, r⟩
      = ⟨(0, 11), pre', x, k.reverse ++ h :: r⟩ := by
  induction k generalizing h r with
  | nil =>
    show (symRecode w).step ⟨(1, 11), x :: pre', h, r⟩ = _
    rw [stepRet 1 (by omega) (x :: pre') h r]
    simp
  | cons y ks ih =>
    have hT : (y :: ks).length + 1 = 1 + (ks.length + 1) := by rw [List.length_cons]; omega
    rw [hT, TM.run_add, runOne]
    show (symRecode w).run (ks.length + 1)
        ((symRecode w).step ⟨(1 + (ks.length + 1), 11), y :: (ks ++ (x :: pre')), h, r⟩) = _
    rw [show 1 + (ks.length + 1) = ks.length + 2 from by omega]
    rw [stepRet (ks.length + 2) (by omega)]
    simp only [List.tailD_cons, List.headD_cons]
    rw [show ks.length + 2 - 1 = ks.length + 1 from by omega]
    rw [ih (h := y) (r := h :: r)]
    simp [List.reverse_cons, List.append_assoc]

/-- `(replicate n P).reverse ++ P :: l = (replicate (n+1) P).reverse ++ l`（写相归纳用）。 -/
theorem replicate_rev_cons {α : Type} (n : ℕ) (P : α) (l : List α) :
    (List.replicate n P).reverse ++ P :: l = (List.replicate (n + 1) P).reverse ++ l := by
  rw [List.replicate_succ, List.reverse_cons]
  simp [List.append_assoc]

/-- **写 `|k|+1` 个 `phi true`**（`tag` 从 `20+(|k|+1)` 递减到 20；计数器 `C` 减到 `C-(|k|+1)`）。 -/
theorem writeOnes_run {w : ℕ} (k : List Sym6) (x : Sym6) (C : ℕ) (hC : k.length + 1 ≤ C)
    (l : List Sym6) (h : Sym6) (rest : List Sym6) :
    (symRecode w).run (k.length + 1)
        ⟨(C, 20 + (k.length + 1)), l, h, k ++ (x :: rest)⟩
      = ⟨(C - (k.length + 1), 20),
          (List.replicate (k.length + 1) (phi true)).reverse ++ l, x, rest⟩ := by
  induction k generalizing l h C with
  | nil =>
    show (symRecode w).step ⟨(C, 20 + (0 + 1)), l, h, x :: rest⟩ = _
    rw [show (20 + (0 + 1) : ℕ) = 21 from rfl,
      stepW1 C 21 (by omega) (by omega) l h (x :: rest)]
    simp
  | cons c ks ih =>
    have hT : (c :: ks).length + 1 = 1 + (ks.length + 1) := by rw [List.length_cons]; omega
    rw [hT, TM.run_add, runOne]
    show (symRecode w).run (ks.length + 1)
        ((symRecode w).step
          ⟨(C, 20 + (1 + (ks.length + 1))), l, h,
            c :: (ks ++ (x :: rest))⟩) = _
    rw [stepW1 C (20 + (1 + (ks.length + 1))) (by omega) (by omega)
      l h (c :: (ks ++ (x :: rest)))]
    simp only [List.tailD_cons, List.headD_cons]
    rw [show C - 1 = C - 1 from rfl,
        show 20 + (1 + (ks.length + 1)) - 1 = 20 + (ks.length + 1) from by omega]
    rw [ih (l := phi true :: l) (h := c) (C := C - 1) (hC := by omega)]
    rw [show C - 1 - (ks.length + 1) = C - (1 + (ks.length + 1)) from by omega]
    rw [show 1 + (ks.length + 1) = (ks.length + 1) + 1 from by omega]
    rw [← replicate_rev_cons (n := ks.length + 1) (P := phi true) (l := l)]

/-- **写 `|k|+1` 个 `phi false`**（`tag = 20` 不变；计数器 `C` 减到 `C-(|k|+1)`）。 -/
theorem writeZeros_run {w : ℕ} (k : List Sym6) (x : Sym6) (C : ℕ) (hC : k.length + 1 ≤ C)
    (l : List Sym6) (h : Sym6) (rest : List Sym6) :
    (symRecode w).run (k.length + 1) ⟨(C, 20), l, h, k ++ (x :: rest)⟩
      = ⟨(C - (k.length + 1), 20),
          (List.replicate (k.length + 1) (phi false)).reverse ++ l, x, rest⟩ := by
  induction k generalizing l h C with
  | nil =>
    show (symRecode w).step ⟨(C, 20), l, h, x :: rest⟩ = _
    rw [stepW0 C (by omega) l h (x :: rest)]
    simp
  | cons c ks ih =>
    have hT : (c :: ks).length + 1 = 1 + (ks.length + 1) := by rw [List.length_cons]; omega
    rw [hT, TM.run_add, runOne]
    show (symRecode w).run (ks.length + 1)
        ((symRecode w).step ⟨(C, 20), l, h, c :: (ks ++ (x :: rest))⟩) = _
    rw [stepW0 C (by omega) l h (c :: (ks ++ (x :: rest)))]
    simp only [List.tailD_cons, List.headD_cons]
    rw [ih (l := phi false :: l) (h := c) (C := C - 1) (hC := by omega)]
    rw [show C - 1 - (ks.length + 1) = C - (1 + (ks.length + 1)) from by omega]
    rw [show 1 + (ks.length + 1) = (ks.length + 1) + 1 from by omega]
    rw [← replicate_rev_cons (n := ks.length + 1) (P := phi false) (l := l)]

/-- **整段 `sym` 字段改写**：从字段首格起写 `w` 格，正好写成 `enc6 (padU w v)`。 -/
theorem writeField_run {w v : ℕ} (hv : v + 1 < w) (F : List Sym6) (q : Sym6)
    (Q' : List Sym6) (l : List Sym6) (h : Sym6) (hF : F.length = w - 1) :
    (symRecode w).run ((F.take v).length + 1 + (w - v - 1))
        ⟨(w, 20 + (v + 1)), l, h, F ++ q :: Q'⟩
      = ⟨(0, 20), (enc6 (padU w v)).reverse ++ l, q, Q'⟩ := by
  obtain ⟨y, F2, hF2⟩ : ∃ y F2, F.drop v = y :: F2 := by
    cases hd : F.drop v with
    | nil =>
      exfalso
      have hh : (F.drop v).length = 0 := by rw [hd]; rfl
      rw [List.length_drop, hF] at hh
      omega
    | cons y F2 => exact ⟨y, F2, rfl⟩
  have hF2len : F2.length = w - v - 2 := by
    have hh : (F.drop v).length = F2.length + 1 := by rw [hF2]; rfl
    rw [List.length_drop, hF] at hh
    omega
  have hsplit : F ++ q :: Q' = (F.take v) ++ y :: (F2 ++ q :: Q') := by
    conv_lhs => rw [← List.take_append_drop (i := v) (l := F)]
    simp only [hF2, List.append_assoc, List.cons_append]
  rw [hsplit]
  rw [show 20 + (v + 1) = 20 + ((F.take v).length + 1) from by rw [List.length_take]; omega]
  rw [TM.run_add]
  rw [writeOnes_run (w := w) (k := F.take v) (x := y) (C := w)
    (hC := by rw [List.length_take]; omega) (l := l) (h := h) (rest := F2 ++ q :: Q')]
  rw [show w - ((F.take v).length + 1) = F2.length + 1 from by
    rw [List.length_take]; omega]
  rw [show w - v - 1 = F2.length + 1 from by omega]
  rw [writeZeros_run (w := w) (k := F2) (x := q) (C := F2.length + 1) (hC := by omega)
    (l := (List.replicate ((F.take v).length + 1) (phi true)).reverse ++ l)
    (h := y) (rest := Q')]
  rw [show F2.length + 1 - (F2.length + 1) = 0 from by omega]
  rw [show (F.take v).length + 1 = v + 1 from by rw [List.length_take]; omega]
  rw [← List.append_assoc]
  congr 1
  rw [show padU w v = List.replicate (v + 1) true ++ List.replicate (w - (v + 1)) false from rfl]
  rw [show w - (v + 1) = w - v - 1 from by omega]
  simp only [enc6, List.map_append, List.map_replicate, List.reverse_append]
  rw [show F2.length + 1 = w - v - 1 from by omega]


/-! ## §4 主定理 -/

/-- **`sym` 字段重编码**（`12w+4` 步）：头从入口块首格出发，读右邻格 `a`，
把 `sym` 字段改写成 `enc6 (padU w (symIdx a))`，头回块首。 -/
theorem symRecode_run (w : ℕ) (e : Ent) (a : Sym6) (l rest : List Sym6)
    (hfit : EntFits w e) (hw : 4 ≤ w) (hav : symIdx a + 1 < w) :
    (symRecode w).run (12 * w + 4)
      ⟨(5 * w, 0), l, phi true,
        ((padU w e.dst).tail.map phi
          ++ (phi true :: (padU w e.sym).tail.map phi)
          ++ (phi true :: (padU w e.dir).tail.map phi)
          ++ (enc6 (padU w 0) ++ enc6 (padU w 0))) ++ a :: rest⟩
      = ⟨(0, 9), l, phi true,
        ((padU w e.dst).tail.map phi
          ++ enc6 (padU w (symIdx a))
          ++ (phi true :: (padU w e.dir).tail.map phi)
          ++ (enc6 (padU w 0) ++ enc6 (padU w 0))) ++ a :: rest⟩ := by
  obtain ⟨hd, hs, hdir⟩ := hfit
  set v : ℕ := symIdx a with hv
  set D : List Sym6 := (padU w e.dst).tail.map phi with hD
  set S₁ : List Sym6 := (padU w e.sym).tail.map phi with hS
  set Pd : List Sym6 := (padU w e.dir).tail.map phi with hPd
  set Z : List Sym6 := enc6 (padU w 0) ++ enc6 (padU w 0) with hZ
  have hDlen : D.length = w - 1 := by
    rw [hD, List.length_map, List.length_tail, padU_length w e.dst (by omega)]
  have hSlen : S₁.length = w - 1 := by
    rw [hS, List.length_map, List.length_tail, padU_length w e.sym (by omega)]
  have hPdlen : Pd.length = w - 1 := by
    rw [hPd, List.length_map, List.length_tail, padU_length w e.dir (by omega)]
  have hp0 : (padU w 0).length = w := padU_length w 0 (by omega)
  have hZlen : Z.length = 2 * w := by
    rw [hZ]
    simp only [enc6, List.length_map, List.length_append, hp0]
    omega
  have hv2 : v ≤ 2 := by rw [hv]; exact symIdx_le a
  have htk : (S₁.take v).length = v := by rw [List.length_take, hSlen]; omega
  -- 步数拆成六段
  rw [show 12 * w + 4 = 5 * w + (1 + (4 * w + (1
      + ((S₁.take v).length + 1 + (w - v - 1)) + (1 + (2 * w + 1))))) from by
    rw [htk]; omega]
  -- 第一段：右走 5w 到邻格 a
  rw [TM.run_add]
  rw [show 5 * w = (D ++ (phi true :: S₁) ++ (phi true :: Pd) ++ Z).length + 1 from by
    simp only [List.length_append, List.length_cons, hDlen, hSlen, hPdlen, hZlen]; omega]
  rw [walkR_run (k := D ++ (phi true :: S₁) ++ (phi true :: Pd) ++ Z) (x := a) (h := phi true)]
  -- 第二段：读邻格（1 拍）
  rw [run_succ, stepRead]
  -- 第三段：左走 4w 到 sym 字段首格
  have hleft3 : ((D ++ (phi true :: S₁) ++ (phi true :: Pd) ++ Z).reverse ++ phi true :: l)
      = (Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse)
        ++ (phi true :: (D.reverse ++ phi true :: l)) := by
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.singleton_append, List.nil_append, List.reverse_reverse]
  rw [hleft3]
  rw [show 4 * w = (Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse).length + 1 from by
    simp only [List.length_append, List.length_reverse, List.length_cons, hZlen, hSlen, hPdlen,
      List.length_nil]; omega]
  rw [TM.run_add]
  rw [show 2 + symIdx a = 2 + v from by omega]
  have h3 := walkL_run (w := w) (k := Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse)
    (x := phi true) (h := a) (pre' := D.reverse ++ phi true :: l) (r := rest) (t := 2 + v)
    (by omega) (by omega)
  rw [h3]
  -- 第四段：切到写相（1 拍）
  rw [show 1 + ((S₁.take v).length + 1 + (w - v - 1)) + (1 + (2 * w + 1))
      = 1 + (((S₁.take v).length + 1 + (w - v - 1)) + (1 + (2 * w + 1))) from by omega]
  rw [run_succ, stepFieldStart (2 + v) (by omega) (by omega)]
  rw [show 20 + (2 + v - 1) = 20 + (v + 1) from by omega]
  -- 第五段：写 sym 字段
  have hright5 : ((Z.reverse ++ Pd.reverse ++ [phi true] ++ S₁.reverse).reverse ++ a :: rest)
      = S₁ ++ (phi true :: (Pd ++ Z ++ a :: rest)) := by
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.singleton_append, List.nil_append, List.reverse_reverse]
  rw [hright5]
  rw [TM.run_add]
  have h5 := writeField_run (v := v) (F := S₁) (q := phi true) (Q' := Pd ++ Z ++ a :: rest)
    (h := phi true) (hv := by omega) (hF := hSlen)
  rw [h5]
  -- 第六段：回走 2w 到块首（1 拍切相 + 2w 步）
  rw [run_succ, stepWriteDone]
  rw [show 2 * w = ((enc6 (padU w v)).reverse ++ D.reverse).length + 1 from by
    simp only [List.length_append, List.length_reverse, List.length_map, enc6]
    rw [padU_length w v (by omega), hDlen]; omega]
  rw [TM.run_add]
  rw [show ((enc6 (padU w v)).reverse ++ (D.reverse ++ phi true :: l))
      = (((enc6 (padU w v)).reverse ++ D.reverse) ++ (phi true :: l)) from by
    simp only [List.append_assoc]]
  have h6 := walkL11_run (w := w) (k := (enc6 (padU w v)).reverse ++ D.reverse) (x := phi true)
    (h := phi true) (pre' := l) (r := Pd ++ Z ++ a :: rest)
  rw [h6]
  rw [show ((enc6 (padU w v)).reverse ++ D.reverse).reverse = D ++ enc6 (padU w v) from by
    simp only [List.reverse_append, List.reverse_reverse]]
  -- 第七段：停机（1 拍）
  rw [runOne, stepRetDone]
  simp [List.append_assoc]


/-- `enc6 (padU w n)` 的首格 = `phi true`，其余 = `(padU w n).tail` 的像。 -/
theorem enc6_padU_cons (w n : ℕ) :
    enc6 (padU w n) = phi true :: ((padU w n).tail.map phi) := by
  rw [show padU w n
      = true :: (List.replicate n true ++ List.replicate (w - (n + 1)) false)
      from padU_cons w n]
  simp [enc6]

/-- `f6 ∘ some = phi`（`ent6b` 与 `enc6` 的对齐点）。 -/
theorem comp_some_eq : (f6 ∘ some) = phi := by
  funext b
  rfl

/-- `ent6b` 按五个 `w` 格字段展开（`dst / sym / dir / 0 / 0`）。 -/
theorem ent6b_split (w : ℕ) (e : Ent) :
    ent6b w e = enc6 (padU w e.dst) ++ enc6 (padU w e.sym) ++ enc6 (padU w e.dir)
      ++ enc6 (padU w 0) ++ enc6 (padU w 0) := by
  unfold ent6b ent5 padEnt enc6
  simp only [List.map_append, List.map_map, comp_some_eq, List.append_assoc]

/-- **`ent6b` 版主定理**（装配用）：头在入口块首格，读右邻格 `a`，把 `sym` 字段改成
`enc6 (padU w (symIdx a))`，头回块首；`12w+4` 步。 -/
theorem symRecode_ent6b (w : ℕ) (e : Ent) (a : Sym6) (l rest : List Sym6)
    (hfit : EntFits w e) (hw : 4 ≤ w) (hav : symIdx a + 1 < w) :
    (symRecode w).run (12 * w + 4)
      ⟨(5 * w, 0), l, (ent6b w e).headD blankS, (ent6b w e).tailD [] ++ a :: rest⟩
      = ⟨(0, 9), l, (ent6b w ⟨e.dst, symIdx a, e.dir⟩).headD blankS,
          (ent6b w ⟨e.dst, symIdx a, e.dir⟩).tailD [] ++ a :: rest⟩ := by
  rw [ent6b_split, ent6b_split]
  rw [enc6_padU_cons (w := w) (n := e.dst)]
  rw [enc6_padU_cons (w := w) (n := e.sym), enc6_padU_cons (w := w) (n := e.dir)]
  simp only [List.headD_cons, List.tailD_cons, List.cons_append]
  simpa only [List.append_assoc] using symRecode_run w e a l rest hfit hw hav

end UnivSymRecode
end PvsNP


