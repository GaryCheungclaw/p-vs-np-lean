import PvsNP.RoundCtx

/-!
# S1b 计数器：`decCtr`（每回合消费一个 `hw`，判空后拒）

带子（物理，左→右）：

```
hz^∞  hw^(q-i)  ctxA^i  [hs]  hw^n  [hs]  (hw^n ctxB)^i  hz^∞
        └──── 计数器 ────┘   └源段┘        └──── 副本区 ────┘
```

* 计数器摆在**源段左侧**（Gary 拍板）：读头每回合从第二道墙左行 `n` 格 + 跨一道墙就到
  计数器的**右端**，距离恒定 `n+1`，与副本区长度无关。
* 计数器是**一元**的：每回合把最右边那个 `hw` 涂成 `ctxA`（已消费）。已消费块紧贴第一道
  墙，所以每回合只需在「已消费块」上左行 `i` 步就能找到下一个 `hw`。判空 = 跨完整个
  已消费块仍是空白。
* `i` 个已消费块每回合的成本是 `2i + 2n + 8`（去 `i`、回 `i`），**两条路径（继续 / 判空）
  步数完全相同**，这样总装步数才能给出统一的闭式。

## 状态表（`Fin 10`：`0` 接受、`1` 拒绝、`2`–`9` 干活）

| 状态 | 含义 | `hw` | `ctxA` | `hz` | `hs` |
|---|---|---|---|---|---|
| `2` | 起点（第二道墙上） | — | — | — | 左走 → `3` |
| `3` | 跨源段 | 左走 `3` | — | — | 不动 → `4` |
| `4` | 跨第一道墙 + 跳已消费块 | 涂 `ctxA`、左走 → `5` | 左走 `4` | 拒 `1` | 左走 `4` |
| `5` | 判空 | 右走 → `6` | — | 右走 → `8` | — |
| `6` | 回程（继续） | 右走 `6` | 右走 `6` | — | 右走 → `7` |
| `7` | 跨源段（继续） | 右走 `7` | — | — | 不动 → 接受 `0` |
| `8` | 回程（判空） | 右走 `8` | 右走 `8` | — | 右走 → `9` |
| `9` | 跨源段（判空） | 右走 `9` | — | — | 不动 → 拒 `1` |

判据：零 sorry、零 admit、无新 axiom。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PvsNP
namespace DecCtr

open PvsNP HeadTM3 HoldCfgH RoundCtx RoundCopy

/-- 计数器减一机。 -/
def decCtr : TM (Fin 10) ΓH where
  start := 2
  accept := 0
  reject := 1
  blank := hz
  inp := fun _ => hw
  δ := fun q g =>
    if q = 2 then
      (if g = hs then (3, hs, Dir.left) else (1, g, Dir.stay))
    else if q = 3 then
      (if g = hw then (3, hw, Dir.left)
       else if g = hs then (4, hs, Dir.stay)
       else (1, g, Dir.stay))
    else if q = 4 then
      (if g = hw then (5, ctxA, Dir.left)
       else if g = ctxA then (4, ctxA, Dir.left)
       else if g = hz then (1, hz, Dir.stay)
       else if g = hs then (4, hs, Dir.left)
       else (1, g, Dir.stay))
    else if q = 5 then
      (if g = hw then (6, hw, Dir.right)
       else if g = hz then (8, hz, Dir.right)
       else (1, g, Dir.stay))
    else if q = 6 then
      (if g = hw then (6, hw, Dir.right)
       else if g = ctxA then (6, ctxA, Dir.right)
       else if g = hs then (7, hs, Dir.right)
       else (1, g, Dir.stay))
    else if q = 7 then
      (if g = hw then (7, hw, Dir.right)
       else if g = hs then (0, hs, Dir.stay)
       else (1, g, Dir.stay))
    else if q = 8 then
      (if g = hw then (8, hw, Dir.right)
       else if g = ctxA then (8, ctxA, Dir.right)
       else if g = hs then (9, hs, Dir.right)
       else (1, g, Dir.stay))
    else if q = 9 then
      (if g = hw then (9, hw, Dir.right)
       else if g = hs then (1, hs, Dir.stay)
       else (1, g, Dir.stay))
    else (q, g, Dir.stay)

theorem dc_blank : decCtr.blank = hz := rfl

@[simp] theorem dc_accept : decCtr.accept = (0 : Fin 10) := rfl

@[simp] theorem dc_reject : decCtr.reject = (1 : Fin 10) := rfl

/-! ## 1. 单步与转移表 -/

theorem dc_step (st : Fin 10) (h0 : st ≠ 0) (h1 : st ≠ 1) (l : List ΓH) (a : ΓH)
    (r : List ΓH) (q' : Fin 10) (a' : ΓH) (dd : Dir)
    (h : decCtr.δ st a = (q', a', dd)) :
    decCtr.run 1 ⟨st, l, a, r⟩ = decCtr.move q' l a' r dd := by
  have hh : ¬ decCtr.halted ⟨st, l, a, r⟩ := by
    show ¬(st = 0 ∨ st = 1)
    simp [h0, h1]
  have hstep : decCtr.step ⟨st, l, a, r⟩ = decCtr.move q' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show decCtr.run 1 ⟨st, l, a, r⟩ = decCtr.step ⟨st, l, a, r⟩ from rfl, hstep]

theorem d2_hs : decCtr.δ 2 hs = (3, hs, Dir.left) := by decide
theorem d3_hw : decCtr.δ 3 hw = (3, hw, Dir.left) := by decide
theorem d3_hs : decCtr.δ 3 hs = (4, hs, Dir.stay) := by decide
theorem d4_hw : decCtr.δ 4 hw = (5, ctxA, Dir.left) := by decide
theorem d4_ctxA : decCtr.δ 4 ctxA = (4, ctxA, Dir.left) := by decide
theorem d4_hz : decCtr.δ 4 hz = (1, hz, Dir.stay) := by decide
theorem d4_hs : decCtr.δ 4 hs = (4, hs, Dir.left) := by decide
theorem d5_hw : decCtr.δ 5 hw = (6, hw, Dir.right) := by decide
theorem d5_hz : decCtr.δ 5 hz = (8, hz, Dir.right) := by decide
theorem d6_hw : decCtr.δ 6 hw = (6, hw, Dir.right) := by decide
theorem d6_ctxA : decCtr.δ 6 ctxA = (6, ctxA, Dir.right) := by decide
theorem d6_hs : decCtr.δ 6 hs = (7, hs, Dir.right) := by decide
theorem d7_hw : decCtr.δ 7 hw = (7, hw, Dir.right) := by decide
theorem d7_hs : decCtr.δ 7 hs = (0, hs, Dir.stay) := by decide
theorem d8_hw : decCtr.δ 8 hw = (8, hw, Dir.right) := by decide
theorem d8_ctxA : decCtr.δ 8 ctxA = (8, ctxA, Dir.right) := by decide
theorem d8_hs : decCtr.δ 8 hs = (9, hs, Dir.right) := by decide
theorem d9_hw : decCtr.δ 9 hw = (9, hw, Dir.right) := by decide
theorem d9_hs : decCtr.δ 9 hs = (1, hs, Dir.stay) := by decide

/-! ## 2. 通用走程（任意机器、任意列表） -/

/-- 右行跨过 `l`（先吃掉头格 `c`）：成本 `|l| + 1`。 -/
theorem wR_core {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (q : Q) (c : ΓH) (l : List ΓH)
    (d : ΓH) (L R : List ΓH)
    (hc : M.δ q c = (q, c, Dir.right))
    (hl : ∀ x ∈ l, M.δ q x = (q, x, Dir.right))
    (h0 : q ≠ M.accept) (h1 : q ≠ M.reject) :
    M.run (l.length + 1) ⟨q, L, c, l ++ d :: R⟩
      = ⟨q, l.reverse ++ (c :: L), d, R⟩ := by
  induction l generalizing L c with
  | nil =>
    show M.run 1 ⟨q, L, c, d :: R⟩ = ⟨q, [] ++ (c :: L), d, R⟩
    rw [show M.run 1 ⟨q, L, c, d :: R⟩ = M.step ⟨q, L, c, d :: R⟩ from rfl]
    unfold TM.step
    rw [if_neg (by show ¬(q = M.accept ∨ q = M.reject); simp [h0, h1]), hc]
    simp [TM.move]
  | cons x xs ih =>
    have hstep : M.run 1 ⟨q, L, c, x :: xs ++ d :: R⟩ = ⟨q, c :: L, x, xs ++ d :: R⟩ := by
      rw [show M.run 1 ⟨q, L, c, x :: xs ++ d :: R⟩
          = M.step ⟨q, L, c, x :: xs ++ d :: R⟩ from rfl]
      unfold TM.step
      rw [if_neg (by show ¬(q = M.accept ∨ q = M.reject); simp [h0, h1]), hc]
      simp [TM.move]
    rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
      simp [List.length_cons]; omega]
    rw [TM.run_add (M := M) 1 (xs.length + 1), hstep]
    rw [ih x (hl x (by simp)) (L := c :: L) (fun y hy => hl y (List.mem_cons_of_mem x hy))]
    simp [List.reverse_cons]

/-- 右行跨到「已写区尽头」（落到空白）：成本 `|l| + 1`。 -/
theorem wRend_core {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (q : Q) (c : ΓH) (l : List ΓH)
    (L : List ΓH) (hb : M.blank = hz)
    (hc : M.δ q c = (q, c, Dir.right))
    (hl : ∀ x ∈ l, M.δ q x = (q, x, Dir.right))
    (h0 : q ≠ M.accept) (h1 : q ≠ M.reject) :
    M.run (l.length + 1) ⟨q, L, c, l⟩ = ⟨q, l.reverse ++ (c :: L), hz, []⟩ := by
  induction l generalizing L c with
  | nil =>
    show M.run 1 ⟨q, L, c, []⟩ = ⟨q, [] ++ (c :: L), hz, []⟩
    rw [show M.run 1 ⟨q, L, c, []⟩ = M.step ⟨q, L, c, []⟩ from rfl]
    unfold TM.step
    rw [if_neg (by show ¬(q = M.accept ∨ q = M.reject); simp [h0, h1]), hc]
    simp [TM.move, hb]
  | cons x xs ih =>
    have hstep : M.run 1 ⟨q, L, c, x :: xs⟩ = ⟨q, c :: L, x, xs⟩ := by
      rw [show M.run 1 ⟨q, L, c, x :: xs⟩ = M.step ⟨q, L, c, x :: xs⟩ from rfl]
      unfold TM.step
      rw [if_neg (by show ¬(q = M.accept ∨ q = M.reject); simp [h0, h1]), hc]
      simp [TM.move]
    rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
      simp [List.length_cons]; omega]
    rw [TM.run_add (M := M) 1 (xs.length + 1), hstep]
    rw [ih x (hl x (by simp)) (L := c :: L) (fun y hy => hl y (List.mem_cons_of_mem x hy))]
    simp [List.reverse_cons]

/-- 左行跨过 `l`（先吃掉头格 `c`，落在 `d` 上）：成本 `|l| + 1`。 -/
theorem wL_core {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (q : Q) (c : ΓH) (l : List ΓH)
    (d : ΓH) (L R : List ΓH)
    (hc : M.δ q c = (q, c, Dir.left))
    (hl : ∀ x ∈ l, M.δ q x = (q, x, Dir.left))
    (h0 : q ≠ M.accept) (h1 : q ≠ M.reject) :
    M.run (l.length + 1) ⟨q, l ++ d :: L, c, R⟩
      = ⟨q, L, d, l.reverse ++ (c :: R)⟩ := by
  induction l generalizing R c with
  | nil =>
    show M.run 1 ⟨q, d :: L, c, R⟩ = ⟨q, L, d, [] ++ (c :: R)⟩
    rw [show M.run 1 ⟨q, d :: L, c, R⟩ = M.step ⟨q, d :: L, c, R⟩ from rfl]
    unfold TM.step
    rw [if_neg (by show ¬(q = M.accept ∨ q = M.reject); simp [h0, h1]), hc]
    simp [TM.move]
  | cons x xs ih =>
    have hstep : M.run 1 ⟨q, x :: xs ++ d :: L, c, R⟩ = ⟨q, xs ++ d :: L, x, c :: R⟩ := by
      rw [show M.run 1 ⟨q, x :: xs ++ d :: L, c, R⟩
          = M.step ⟨q, x :: xs ++ d :: L, c, R⟩ from rfl]
      unfold TM.step
      rw [if_neg (by show ¬(q = M.accept ∨ q = M.reject); simp [h0, h1]), hc]
      simp [TM.move]
    rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
      simp [List.length_cons]; omega]
    rw [TM.run_add (M := M) 1 (xs.length + 1), hstep]
    rw [ih x (hl x (by simp)) (R := c :: R) (fun y hy => hl y (List.mem_cons_of_mem x hy))]
    simp [List.reverse_cons]

/-- 长度参数化版（右行）。 -/
theorem wR {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (q : Q) (c : ΓH) (l : List ΓH)
    (d : ΓH) (L R : List ΓH) (j : ℕ) (hj : l.length = j)
    (hc : M.δ q c = (q, c, Dir.right))
    (hl : ∀ x ∈ l, M.δ q x = (q, x, Dir.right))
    (h0 : q ≠ M.accept) (h1 : q ≠ M.reject) :
    M.run (j + 1) ⟨q, L, c, l ++ d :: R⟩ = ⟨q, l.reverse ++ (c :: L), d, R⟩ := by
  rw [← hj]
  exact wR_core M q c l d L R hc hl h0 h1

theorem wRend {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (q : Q) (c : ΓH) (l : List ΓH)
    (L : List ΓH) (j : ℕ) (hj : l.length = j) (hb : M.blank = hz)
    (hc : M.δ q c = (q, c, Dir.right))
    (hl : ∀ x ∈ l, M.δ q x = (q, x, Dir.right))
    (h0 : q ≠ M.accept) (h1 : q ≠ M.reject) :
    M.run (j + 1) ⟨q, L, c, l⟩ = ⟨q, l.reverse ++ (c :: L), hz, []⟩ := by
  rw [← hj]
  exact wRend_core M q c l L hb hc hl h0 h1

theorem wL {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (q : Q) (c : ΓH) (l : List ΓH)
    (d : ΓH) (L R : List ΓH) (j : ℕ) (hj : l.length = j)
    (hc : M.δ q c = (q, c, Dir.left))
    (hl : ∀ x ∈ l, M.δ q x = (q, x, Dir.left))
    (h0 : q ≠ M.accept) (h1 : q ≠ M.reject) :
    M.run (j + 1) ⟨q, l ++ d :: L, c, R⟩ = ⟨q, L, d, l.reverse ++ (c :: R)⟩ := by
  rw [← hj]
  exact wL_core M q c l d L R hc hl h0 h1

/-! ## 3. 走块前提（`ctxA` / `hw` / `hs`） -/

theorem passA (q : Fin 10) (h : decCtr.δ q ctxA = (q, ctxA, Dir.right)) (k : ℕ) :
    ∀ x ∈ List.replicate k ctxA, decCtr.δ q x = (q, x, Dir.right) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact h

theorem passA4 (k : ℕ) : ∀ x ∈ List.replicate k ctxA,
    decCtr.δ 4 x = (4, x, Dir.left) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact d4_ctxA

theorem passA6 (k : ℕ) : ∀ x ∈ List.replicate k ctxA,
    decCtr.δ 6 x = (6, x, Dir.right) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact d6_ctxA

theorem passA8 (k : ℕ) : ∀ x ∈ List.replicate k ctxA,
    decCtr.δ 8 x = (8, x, Dir.right) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact d8_ctxA

theorem passH3 (k : ℕ) : ∀ x ∈ List.replicate k hw, decCtr.δ 3 x = (3, x, Dir.left) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact d3_hw

theorem passH7 (k : ℕ) : ∀ x ∈ List.replicate k hw, decCtr.δ 7 x = (7, x, Dir.right) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact d7_hw

theorem passH9 (k : ℕ) : ∀ x ∈ List.replicate k hw, decCtr.δ 9 x = (9, x, Dir.right) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact d9_hw

theorem passH6 (k : ℕ) : ∀ x ∈ List.replicate k hw, decCtr.δ 6 x = (6, x, Dir.right) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact d6_hw

theorem passH8 (k : ℕ) : ∀ x ∈ List.replicate k hw, decCtr.δ 8 x = (8, x, Dir.right) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact d8_hw

/-- `replicate m c = c :: replicate (m-1) c`（`m ≥ 1`）。 -/
theorem repl_split_gen {m : ℕ} (c : ΓH) (h : 1 ≤ m) :
    List.replicate m c = c :: List.replicate (m - 1) c := by
  nth_rewrite 1 [show m = (m - 1) + 1 from by omega]
  rw [List.replicate_succ]

theorem repl_split {m : ℕ} (h : 1 ≤ m) :
    List.replicate m hw = hw :: List.replicate (m - 1) hw :=
  repl_split_gen hw h

/-- 走程的时间直接给定（右行）。 -/
theorem wR_t {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (q : Q) (c : ΓH) (l : List ΓH)
    (d : ΓH) (L R : List ΓH) (t : ℕ) (ht : l.length + 1 = t)
    (hc : M.δ q c = (q, c, Dir.right))
    (hl : ∀ x ∈ l, M.δ q x = (q, x, Dir.right))
    (h0 : q ≠ M.accept) (h1 : q ≠ M.reject) :
    M.run t ⟨q, L, c, l ++ d :: R⟩ = ⟨q, l.reverse ++ (c :: L), d, R⟩ := by
  rw [← ht]
  exact wR_core M q c l d L R hc hl h0 h1

/-- 走程的时间直接给定（左行）。 -/
theorem wL_t {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (q : Q) (c : ΓH) (l : List ΓH)
    (d : ΓH) (L R : List ΓH) (t : ℕ) (ht : l.length + 1 = t)
    (hc : M.δ q c = (q, c, Dir.left))
    (hl : ∀ x ∈ l, M.δ q x = (q, x, Dir.left))
    (h0 : q ≠ M.accept) (h1 : q ≠ M.reject) :
    M.run t ⟨q, l ++ d :: L, c, R⟩ = ⟨q, L, d, l.reverse ++ (c :: R)⟩ := by
  rw [← ht]
  exact wL_core M q c l d L R hc hl h0 h1

/-- `replicate k c ++ (c :: X) = replicate (k+1) c ++ X`。 -/
theorem repl_cons (k : ℕ) (c : ΓH) (X : List ΓH) :
    List.replicate k c ++ (c :: X) = List.replicate (k + 1) c ++ X := by
  nth_rewrite 1 [show k + 1 = k + 1 from rfl]
  rw [show List.replicate (k + 1) c = List.replicate k c ++ [c] from (rep_snoc k c).symm,
    List.append_assoc, List.singleton_append]

/-- `replicate (m-1) c ++ (c :: X) = replicate m c ++ X`（`m ≥ 1`）。 -/
theorem repl_cons' {m : ℕ} (h : 1 ≤ m) (c : ΓH) (X : List ΓH) :
    List.replicate (m - 1) c ++ (c :: X) = List.replicate m c ++ X := by
  rw [repl_cons, show m - 1 + 1 = m from by omega]

/-! ## 4. 单步（显式配置版） -/

theorem dc2_hs (L : List ΓH) (a : ΓH) (R : List ΓH) :
    decCtr.run 1 ⟨2, a :: L, hs, R⟩ = ⟨3, L, a, hs :: R⟩ := by
  rw [dc_step 2 (by decide) (by decide) (a :: L) hs R 3 hs Dir.left d2_hs]
  simp [TM.move]

theorem dc3_hs (L : List ΓH) (R : List ΓH) :
    decCtr.run 1 ⟨3, L, hs, R⟩ = ⟨4, L, hs, R⟩ := by
  rw [dc_step 3 (by decide) (by decide) L hs R 4 hs Dir.stay d3_hs]
  simp [TM.move]

theorem dc4_hw (L : List ΓH) (b : ΓH) (R : List ΓH) :
    decCtr.run 1 ⟨4, b :: L, hw, R⟩ = ⟨5, L, b, ctxA :: R⟩ := by
  rw [dc_step 4 (by decide) (by decide) (b :: L) hw R 5 ctxA Dir.left d4_hw]
  simp [TM.move]

theorem dc4_hw_nil (R : List ΓH) :
    decCtr.run 1 ⟨4, [], hw, R⟩ = ⟨5, [], hz, ctxA :: R⟩ := by
  rw [dc_step 4 (by decide) (by decide) [] hw R 5 ctxA Dir.left d4_hw]
  simp [TM.move, dc_blank]

theorem dc4_hz (L : List ΓH) (R : List ΓH) :
    decCtr.run 1 ⟨4, L, hz, R⟩ = ⟨1, L, hz, R⟩ := by
  rw [dc_step 4 (by decide) (by decide) L hz R 1 hz Dir.stay d4_hz]
  simp [TM.move]

theorem dc5_hw (L : List ΓH) (r : ΓH) (R : List ΓH) :
    decCtr.run 1 ⟨5, L, hw, r :: R⟩ = ⟨6, hw :: L, r, R⟩ := by
  rw [dc_step 5 (by decide) (by decide) L hw (r :: R) 6 hw Dir.right d5_hw]
  simp [TM.move]

theorem dc5_hz (L : List ΓH) (r : ΓH) (R : List ΓH) :
    decCtr.run 1 ⟨5, L, hz, r :: R⟩ = ⟨8, hz :: L, r, R⟩ := by
  rw [dc_step 5 (by decide) (by decide) L hz (r :: R) 8 hz Dir.right d5_hz]
  simp [TM.move]

theorem dc6_hs (L : List ΓH) (r : ΓH) (R : List ΓH) :
    decCtr.run 1 ⟨6, L, hs, r :: R⟩ = ⟨7, hs :: L, r, R⟩ := by
  rw [dc_step 6 (by decide) (by decide) L hs (r :: R) 7 hs Dir.right d6_hs]
  simp [TM.move]

theorem dc7_hs (L : List ΓH) (R : List ΓH) :
    decCtr.run 1 ⟨7, L, hs, R⟩ = ⟨0, L, hs, R⟩ := by
  rw [dc_step 7 (by decide) (by decide) L hs R 0 hs Dir.stay d7_hs]
  simp [TM.move]

theorem dc8_hs (L : List ΓH) (r : ΓH) (R : List ΓH) :
    decCtr.run 1 ⟨8, L, hs, r :: R⟩ = ⟨9, hs :: L, r, R⟩ := by
  rw [dc_step 8 (by decide) (by decide) L hs (r :: R) 9 hs Dir.right d8_hs]
  simp [TM.move]

theorem dc9_hs (L : List ΓH) (R : List ΓH) :
    decCtr.run 1 ⟨9, L, hs, R⟩ = ⟨1, L, hs, R⟩ := by
  rw [dc_step 9 (by decide) (by decide) L hs R 1 hs Dir.stay d9_hs]
  simp [TM.move]

/-! ## 5. 一回合的减一（继续路径）：`2i + 2n + 8` 步 -/

theorem decCtr_spec (n q i : ℕ) (hn : 1 ≤ n) (hi : i + 1 < q) (R : List ΓH) :
    decCtr.run (2 * i + 2 * n + 8)
        ⟨2, List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (q - i) hw)),
          hs, R⟩
      = ⟨0, List.replicate n hw ++
            (hs :: (List.replicate (i + 1) ctxA ++ List.replicate (q - i - 1) hw)), hs, R⟩ := by
  have hq1 : 1 ≤ q - i := by omega
  have hq2 : 1 ≤ q - i - 1 := by omega
  have hT : 2 * i + 2 * n + 8
      = 1 + (n + (1 + ((i + 1) + (1 + (1 + ((i + 1) + (1 + (n + 1)))))))) := by ring
  rw [hT]
  -- 1) 跨第二道墙
  rw [TM.run_add, repl_split hn, List.cons_append]
  rw [dc2_hs (List.replicate (n - 1) hw ++
    (hs :: (List.replicate i ctxA ++ List.replicate (q - i) hw))) hw R]
  -- 2) 跨源段
  rw [TM.run_add, wL_t decCtr 3 hw (List.replicate (n - 1) hw) hs
    (L := List.replicate i ctxA ++ List.replicate (q - i) hw) (R := hs :: R) n
    (by rw [List.length_replicate]; exact Nat.sub_add_cancel hn)
    d3_hw (passH3 (n - 1)) (by decide) (by decide)]
  rw [repl_rev, repl_cons' hn hw (hs :: R)]
  -- 3) 跨第一道墙（不动）
  rw [TM.run_add, dc3_hs (List.replicate i ctxA ++ List.replicate (q - i) hw)
    (List.replicate n hw ++ (hs :: R))]
  -- 4) 左行跨已消费块，落在下一个 `hw`
  rw [TM.run_add, repl_split hq1]
  rw [wL_t decCtr 4 hs (List.replicate i ctxA) hw
    (L := List.replicate (q - i - 1) hw) (R := List.replicate n hw ++ (hs :: R)) (i + 1)
    (by rw [List.length_replicate])
    d4_hs (passA4 i) (by decide) (by decide)]
  -- 5) 消费
  rw [TM.run_add, repl_split hq2, repl_rev]
  rw [dc4_hw (List.replicate (q - i - 1 - 1) hw) hw
    (List.replicate i ctxA ++ (hs :: (List.replicate n hw ++ (hs :: R))))]
  -- 6) 判空（还有 `hw`）
  rw [TM.run_add, dc5_hw (List.replicate (q - i - 1 - 1) hw) ctxA
    (List.replicate i ctxA ++ (hs :: (List.replicate n hw ++ (hs :: R))))]
  -- 7) 右行跨已消费块
  rw [TM.run_add, wR_t decCtr 6 ctxA (List.replicate i ctxA) hs
    (L := hw :: List.replicate (q - i - 1 - 1) hw)
    (R := List.replicate n hw ++ (hs :: R)) (i + 1) (by rw [List.length_replicate]) d6_ctxA (passA6 i)
    (by decide) (by decide)]
  -- 8) 跨回第一道墙
  rw [TM.run_add, repl_rev, repl_split hn, List.cons_append]
  rw [dc6_hs (List.replicate i ctxA ++ (ctxA :: (hw :: List.replicate (q - i - 1 - 1) hw)))
    hw (List.replicate (n - 1) hw ++ (hs :: R))]
  -- 9) 右行跨源段
  rw [TM.run_add, wR_t decCtr 7 hw (List.replicate (n - 1) hw) hs
    (L := hs :: (List.replicate i ctxA ++ (ctxA :: (hw :: List.replicate (q - i - 1 - 1) hw))))
    (R := R) n (by rw [List.length_replicate]; exact Nat.sub_add_cancel hn) d7_hw (passH7 (n - 1))
    (by decide) (by decide)]
  -- 10) 接受
  rw [dc7_hs _ R]
  simp only [repl_rev]
  rw [repl_cons' hn hw (hs :: (List.replicate i ctxA ++
    (ctxA :: (hw :: List.replicate (q - i - 1 - 1) hw))))]
  rw [repl_cons i ctxA (hw :: List.replicate (q - i - 1 - 1) hw)]
  rw [← repl_split (m := q - i - 1) hq2, ← repl_split (m := n) hn]

/-! ## 6. 判空路径（最后一回合）：`2(q-1) + 2n + 8` 步，拒 -/

theorem decCtr_last (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) (R : List ΓH) :
    decCtr.run (2 * (q - 1) + 2 * n + 8)
        ⟨2, List.replicate n hw ++ (hs :: (List.replicate (q - 1) ctxA ++ [hw])), hs, R⟩
      = ⟨1, List.replicate n hw ++ (hs :: (List.replicate q ctxA ++ [hz])), hs, R⟩ := by
  have hq0 : 2 * (q - 1) + 2 * n + 8 = 2 * q + 2 * n + 6 := by omega
  have hT : 2 * q + 2 * n + 6
      = 1 + (n + (1 + (q + (1 + (1 + (q + (1 + (n + 1)))))))) := by ring
  rw [hq0, hT]
  rw [TM.run_add, repl_split hn, List.cons_append]
  rw [dc2_hs (List.replicate (n - 1) hw ++
    (hs :: (List.replicate (q - 1) ctxA ++ [hw]))) hw R]
  rw [TM.run_add, wL_t decCtr 3 hw (List.replicate (n - 1) hw) hs
    (L := List.replicate (q - 1) ctxA ++ [hw]) (R := hs :: R) n
    (by rw [List.length_replicate]; exact Nat.sub_add_cancel hn)
    d3_hw (passH3 (n - 1)) (by decide) (by decide)]
  rw [repl_rev, repl_cons' hn hw (hs :: R)]
  rw [TM.run_add, dc3_hs (List.replicate (q - 1) ctxA ++ [hw])
    (List.replicate n hw ++ (hs :: R))]
  rw [TM.run_add]
  rw [wL_t decCtr 4 hs (List.replicate (q - 1) ctxA) hw
    (L := []) (R := List.replicate n hw ++ (hs :: R)) q
    (by rw [List.length_replicate]; exact Nat.sub_add_cancel hq)
    d4_hs (passA4 (q - 1)) (by decide) (by decide)]
  rw [TM.run_add, repl_rev, dc4_hw_nil
    (List.replicate (q - 1) ctxA ++ (hs :: (List.replicate n hw ++ (hs :: R))))]
  rw [TM.run_add, dc5_hz [] ctxA
    (List.replicate (q - 1) ctxA ++ (hs :: (List.replicate n hw ++ (hs :: R))))]
  rw [TM.run_add, wR_t decCtr 8 ctxA (List.replicate (q - 1) ctxA) hs
    (L := [hz]) (R := List.replicate n hw ++ (hs :: R)) q
    (by rw [List.length_replicate]; exact Nat.sub_add_cancel hq) d8_ctxA
    (passA8 (q - 1)) (by decide) (by decide)]
  rw [TM.run_add, repl_rev, repl_split hn, List.cons_append]
  rw [dc8_hs (List.replicate (q - 1) ctxA ++ (ctxA :: [hz])) hw
    (List.replicate (n - 1) hw ++ (hs :: R))]
  rw [TM.run_add, wR_t decCtr 9 hw (List.replicate (n - 1) hw) hs
    (L := hs :: (List.replicate (q - 1) ctxA ++ (ctxA :: [hz]))) (R := R) n
    (by rw [List.length_replicate]; exact Nat.sub_add_cancel hn)
    d9_hw (passH9 (n - 1)) (by decide) (by decide)]
  rw [dc9_hs _ R]
  simp only [repl_rev]
  rw [repl_cons' hn hw (hs :: (List.replicate (q - 1) ctxA ++ (ctxA :: [hz])))]
  rw [repl_cons' hq ctxA [hz], ← repl_split (m := n) hn]

/-- **继续路径（除最后一步）**：`2i + 2n + 7` 步后落在状态 `7`。 -/
theorem decCtr_spec_pre (n q i : ℕ) (hn : 1 ≤ n) (hi : i + 1 < q) (R : List ΓH) :
    decCtr.run (2 * i + 2 * n + 7)
        ⟨2, List.replicate n hw ++ (hs :: (List.replicate i ctxA ++ List.replicate (q - i) hw)), hs, R⟩
      = ⟨7, List.replicate n hw ++
            (hs :: (List.replicate (i + 1) ctxA ++ List.replicate (q - i - 1) hw)), hs, R⟩ := by
  have hq1 : 1 ≤ q - i := by omega
  have hq2 : 1 ≤ q - i - 1 := by omega
  have hT : 2 * i + 2 * n + 7
      = 1 + (n + (1 + ((i + 1) + (1 + (1 + ((i + 1) + (1 + n))))))) := by ring
  rw [hT]
  rw [TM.run_add, repl_split hn, List.cons_append]
  rw [dc2_hs (List.replicate (n - 1) hw ++
    (hs :: (List.replicate i ctxA ++ List.replicate (q - i) hw))) hw R]
  rw [TM.run_add, wL_t decCtr 3 hw (List.replicate (n - 1) hw) hs
    (L := List.replicate i ctxA ++ List.replicate (q - i) hw) (R := hs :: R) n
    (by rw [List.length_replicate]; exact Nat.sub_add_cancel hn)
    d3_hw (passH3 (n - 1)) (by decide) (by decide)]
  rw [repl_rev, repl_cons' hn hw (hs :: R)]
  rw [TM.run_add, dc3_hs (List.replicate i ctxA ++ List.replicate (q - i) hw)
    (List.replicate n hw ++ (hs :: R))]
  rw [TM.run_add, repl_split hq1]
  rw [wL_t decCtr 4 hs (List.replicate i ctxA) hw
    (L := List.replicate (q - i - 1) hw) (R := List.replicate n hw ++ (hs :: R)) (i + 1)
    (by rw [List.length_replicate]) d4_hs (passA4 i) (by decide) (by decide)]
  rw [TM.run_add, repl_split hq2, repl_rev]
  rw [dc4_hw (List.replicate (q - i - 1 - 1) hw) hw
    (List.replicate i ctxA ++ (hs :: (List.replicate n hw ++ (hs :: R))))]
  rw [TM.run_add, dc5_hw (List.replicate (q - i - 1 - 1) hw) ctxA
    (List.replicate i ctxA ++ (hs :: (List.replicate n hw ++ (hs :: R))))]
  rw [TM.run_add, wR_t decCtr 6 ctxA (List.replicate i ctxA) hs
    (L := hw :: List.replicate (q - i - 1 - 1) hw)
    (R := List.replicate n hw ++ (hs :: R)) (i + 1) (by rw [List.length_replicate]) d6_ctxA
    (passA6 i) (by decide) (by decide)]
  rw [TM.run_add, repl_rev, repl_split hn, List.cons_append]
  rw [dc6_hs (List.replicate i ctxA ++ (ctxA :: (hw :: List.replicate (q - i - 1 - 1) hw)))
    hw (List.replicate (n - 1) hw ++ (hs :: R))]
  rw [wR_t decCtr 7 hw (List.replicate (n - 1) hw) hs
    (L := hs :: (List.replicate i ctxA ++ (ctxA :: (hw :: List.replicate (q - i - 1 - 1) hw))))
    (R := R) n (by rw [List.length_replicate]; exact Nat.sub_add_cancel hn)
    d7_hw (passH7 (n - 1)) (by decide) (by decide)]
  simp only [repl_rev]
  rw [repl_cons' hn hw (hs :: (List.replicate i ctxA ++
    (ctxA :: (hw :: List.replicate (q - i - 1 - 1) hw))))]
  rw [repl_cons i ctxA (hw :: List.replicate (q - i - 1 - 1) hw)]
  rw [← repl_split (m := q - i - 1) hq2, ← repl_split (m := n) hn]

/-- **继续路径全程不停机**（最后一步才接受）。 -/
theorem decCtr_spec_safe (n q i : ℕ) (hn : 1 ≤ n) (hi : i + 1 < q) (R : List ΓH) :
    ∀ j < 2 * i + 2 * n + 8,
      (decCtr.run j ⟨2, List.replicate n hw ++
          (hs :: (List.replicate i ctxA ++ List.replicate (q - i) hw)), hs, R⟩).state
        ≠ decCtr.accept
      ∧ (decCtr.run j ⟨2, List.replicate n hw ++
          (hs :: (List.replicate i ctxA ++ List.replicate (q - i) hw)), hs, R⟩).state
        ≠ decCtr.reject := by
  have hpre := decCtr_spec_pre n q i hn hi R
  rw [show 2 * i + 2 * n + 8 = (2 * i + 2 * n + 7) + 1 from by omega]
  refine safe_append (M := decCtr) hpre
    (seg_safe hpre (by rw [dc_accept]; simp) (by rw [dc_reject]; simp))
    (one_safe (M := decCtr)
      (c := ⟨7, List.replicate n hw ++
        (hs :: (List.replicate (i + 1) ctxA ++ List.replicate (q - i - 1) hw)), hs, R⟩)
      (by rw [dc_accept]; simp) (by rw [dc_reject]; simp))

/-- **判空路径（除最后一步）**：`2(q-1) + 2n + 7` 步后落在状态 `9`。 -/
theorem decCtr_last_pre (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) (R : List ΓH) :
    decCtr.run (2 * (q - 1) + 2 * n + 7)
        ⟨2, List.replicate n hw ++ (hs :: (List.replicate (q - 1) ctxA ++ [hw])), hs, R⟩
      = ⟨9, List.replicate n hw ++ (hs :: (List.replicate q ctxA ++ [hz])), hs, R⟩ := by
  have hq0 : 2 * (q - 1) + 2 * n + 7 = 2 * q + 2 * n + 5 := by omega
  have hT : 2 * q + 2 * n + 5
      = 1 + (n + (1 + (q + (1 + (1 + (q + (1 + n))))))) := by ring
  rw [hq0, hT]
  rw [TM.run_add, repl_split hn, List.cons_append]
  rw [dc2_hs (List.replicate (n - 1) hw ++
    (hs :: (List.replicate (q - 1) ctxA ++ [hw]))) hw R]
  rw [TM.run_add, wL_t decCtr 3 hw (List.replicate (n - 1) hw) hs
    (L := List.replicate (q - 1) ctxA ++ [hw]) (R := hs :: R) n
    (by rw [List.length_replicate]; exact Nat.sub_add_cancel hn)
    d3_hw (passH3 (n - 1)) (by decide) (by decide)]
  rw [repl_rev, repl_cons' hn hw (hs :: R)]
  rw [TM.run_add, dc3_hs (List.replicate (q - 1) ctxA ++ [hw])
    (List.replicate n hw ++ (hs :: R))]
  rw [TM.run_add]
  rw [wL_t decCtr 4 hs (List.replicate (q - 1) ctxA) hw
    (L := []) (R := List.replicate n hw ++ (hs :: R)) q
    (by rw [List.length_replicate]; exact Nat.sub_add_cancel hq)
    d4_hs (passA4 (q - 1)) (by decide) (by decide)]
  rw [TM.run_add, repl_rev, dc4_hw_nil
    (List.replicate (q - 1) ctxA ++ (hs :: (List.replicate n hw ++ (hs :: R))))]
  rw [TM.run_add, dc5_hz [] ctxA
    (List.replicate (q - 1) ctxA ++ (hs :: (List.replicate n hw ++ (hs :: R))))]
  rw [TM.run_add, wR_t decCtr 8 ctxA (List.replicate (q - 1) ctxA) hs
    (L := [hz]) (R := List.replicate n hw ++ (hs :: R)) q
    (by rw [List.length_replicate]; exact Nat.sub_add_cancel hq) d8_ctxA
    (passA8 (q - 1)) (by decide) (by decide)]
  rw [TM.run_add, repl_rev, repl_split hn, List.cons_append]
  rw [dc8_hs (List.replicate (q - 1) ctxA ++ (ctxA :: [hz])) hw
    (List.replicate (n - 1) hw ++ (hs :: R))]
  rw [wR_t decCtr 9 hw (List.replicate (n - 1) hw) hs
    (L := hs :: (List.replicate (q - 1) ctxA ++ (ctxA :: [hz]))) (R := R) n
    (by rw [List.length_replicate]; exact Nat.sub_add_cancel hn)
    d9_hw (passH9 (n - 1)) (by decide) (by decide)]
  simp only [repl_rev]
  rw [repl_cons' hn hw (hs :: (List.replicate (q - 1) ctxA ++ (ctxA :: [hz])))]
  rw [repl_cons' hq ctxA [hz], ← repl_split (m := n) hn]

/-- **判空路径全程不停机**（最后一步才接受到 `0`）。 -/
theorem decCtr_last_safe (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) (R : List ΓH) :
    ∀ j < 2 * (q - 1) + 2 * n + 8,
      (decCtr.run j ⟨2, List.replicate n hw ++
          (hs :: (List.replicate (q - 1) ctxA ++ [hw])), hs, R⟩).state ≠ decCtr.accept
      ∧ (decCtr.run j ⟨2, List.replicate n hw ++
          (hs :: (List.replicate (q - 1) ctxA ++ [hw])), hs, R⟩).state ≠ decCtr.reject := by
  have hpre := decCtr_last_pre n q hn hq R
  rw [show 2 * (q - 1) + 2 * n + 8 = (2 * (q - 1) + 2 * n + 7) + 1 from by omega]
  refine safe_append (M := decCtr) hpre
    (seg_safe hpre (by rw [dc_accept]; simp) (by rw [dc_reject]; simp))
    (one_safe (M := decCtr)
      (c := ⟨9, List.replicate n hw ++ (hs :: (List.replicate q ctxA ++ [hz])), hs, R⟩)
      (by rw [dc_accept]; simp) (by rw [dc_reject]; simp))

end DecCtr
end PvsNP
