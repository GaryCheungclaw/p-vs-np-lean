import PvsNP.UniversalFinS10

/-!
# L55 · δ 引擎：从带上的表查 `U.δ(q,a)`，写回 `(dst, sym, dir)`

L53（`UniversalFinS10.lean`）把整步机的**表示层**（六符号、`decLay6_parts`、全 `dir` 的
`decLay6_layStep6`）和**语义层**做完，但诚实指出 `step6TM_run` 缺的**不是符号**，
是一台 **δ 引擎**：新状态号 `δ.dst`、被写符号 `δ.sym`、方向 `δ.dir`
**不在带子任何一格上**，它们是 `U.δ` 的输出，`TM.seq` 的共享带子传不了。

本文件（**新增，不改任何已存在 `.lean`**）就把这台引擎造出来并证明它对**全 `q a`**正确。

## 设计

引擎作用的带子区段 = 「定宽入口」`padEnt w e = padU w e.dst ++ padU w e.sym ++ padU w e.dir`
（`3w` 格；`e = ⟨q, a, d₀⟩`），`padU w n = 1^(n+1) 0^(w-n-1)`（一元前缀 + 补零）。
引擎的字母表是 `Option Bool`（`some`/`none`），入口之后紧跟一格空白 `none`（标出区段右界）。

分六相（状态 = 相位 × 计数器，计数器用 `ℕ` 便于证明；**可达状态是有限集**，
大小见 §5 的 `reachStates` 账）：

1. `go1 c`：数 `dst` 段开头的 `1`（`c` = 已数个数）；到 `1` 串尽头的 `0` 时 `q = c-1`。
2. `skip1 q`：`q` 已定，右走 `dst` 段补零，遇 `sym` 段首 `1` 即止。
3. `go2 q c`：数 `sym` 段开头的 `1`（`a ≤ 2` ⇒ `c ≤ 3`）；到 `0` 时 `a = c-1`。
4. `skip2 q a`：`(q,a)` 已定，右走 `sym` 段补零，遇 `dir` 段首 `1` 即止（此时头在 `2w`）。
5. `back q a r`：左走 `2w` 格回头（`r` 倒数），落回入口首格。
6. `wr q a t`：从 `t=0` 起逐格写 `padEnt w (entryOf U q a)` 的第 `t` 位，直到 `3w` 格写完。

`U.δ q a = (q', s, d)` 在 `wr` 相的**转移里**一次算出（`q' = (U.δ q a).1` 等），
「查表」这一步就发生在控制里（表是有限函数、`k·3` 支硬连线）。

**主定理** `deltaEngine_run`：对**任意** `U : TM (Fin k) (Fin 3)`、任意
`q : Fin k`、`a : Fin 3`、任意 `d₀`（入口里那个不被读的 `dir` 字段的值），跑 `7w+3` 步后，
入口区段逐字变成 `padEnt w (entryOf U q a)`（`tapeOf` 层面）：
`pre ++ padEnt w ⟨q,a,d₀⟩ ++ none::post ↦ pre ++ padEnt w (entryOf U q a) ++ none::post`。
即：「读 `(q,a)` → 查表 → 写 `(dst,sym,dir)`」对**全 `q a`**兑现。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivDelta

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2

/-- 引擎的状态集（计数器用 `ℕ`；`q : Fin k` 才是真正有限的状态号）。
可达状态见 §5。 -/
inductive DSt (k : ℕ) where
  | go1 : ℕ → DSt k
  | skip1 : Fin k → DSt k
  | go2 : Fin k → ℕ → DSt k
  | skip2 : Fin k → Fin 3 → DSt k
  | back : Fin k → Fin 3 → ℕ → DSt k
  | wr : Fin k → Fin 3 → ℕ → DSt k
  | haltAccept : DSt k
  | haltReject : DSt k
deriving DecidableEq

/-- 写第 `t` 位的目标位：`padEnt w (entryOf U q a)` 的第 `t` 位（越界补 `false`）。 -/
def bitAt {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) (q : Fin k) (a : Fin 3) (t : ℕ) : Bool :=
  (padEnt w (entryOf U q a)).getD t false

/-- **δ 引擎**：读定宽入口 `padEnt w ⟨q,a,d₀⟩`，写回 `padEnt w (entryOf U q a)`。 -/
def deltaEngineTM {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) : TM (DSt k) (Option Bool) where
  start := DSt.go1 0
  accept := DSt.haltAccept
  reject := DSt.haltReject
  blank := none
  inp := some
  δ := fun st g =>
    match st with
    | DSt.go1 c =>
      match g with
      | some true =>
        if c + 1 < w + 1 then (DSt.go1 (c + 1), some true, Dir.right)
        else (DSt.haltReject, g, Dir.stay)
      | some false =>
        if h : 1 ≤ c ∧ c - 1 < k then
          (DSt.skip1 ⟨c - 1, h.2⟩, some false, Dir.right)
        else (DSt.haltReject, g, Dir.stay)
      | none => (DSt.haltReject, g, Dir.stay)
    | DSt.skip1 q =>
      match g with
      | some false => (DSt.skip1 q, some false, Dir.right)
      | some true => (DSt.go2 q 1, some true, Dir.right)
      | none => (DSt.haltReject, g, Dir.stay)
    | DSt.go2 q c =>
      match g with
      | some true =>
        if c + 1 < 4 then (DSt.go2 q (c + 1), some true, Dir.right)
        else (DSt.haltReject, g, Dir.stay)
      | some false =>
        if h : 1 ≤ c ∧ c - 1 < 3 then
          (DSt.skip2 q ⟨c - 1, h.2⟩, some false, Dir.right)
        else (DSt.haltReject, g, Dir.stay)
      | none => (DSt.haltReject, g, Dir.stay)
    | DSt.skip2 q a =>
      match g with
      | some false => (DSt.skip2 q a, some false, Dir.right)
      | some true => (DSt.back q a (2 * w), some true, Dir.stay)
      | none => (DSt.haltReject, g, Dir.stay)
    | DSt.back q a r =>
      if r = 0 then (DSt.wr q a 0, g, Dir.stay)
      else (DSt.back q a (r - 1), g, Dir.left)
    | DSt.wr q a t =>
      if t = 3 * w then (DSt.haltAccept, g, Dir.stay)
      else (DSt.wr q a (t + 1), some (bitAt U w q a t), Dir.right)
    | DSt.haltAccept => (DSt.haltAccept, g, Dir.stay)
    | DSt.haltReject => (DSt.haltReject, g, Dir.stay)

/-! ## §1 单步化简：每个相位的 `δ` -/

theorem delta_go1_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) {c : ℕ}
    (h : c + 1 < w + 1) :
    (deltaEngineTM U w).δ (DSt.go1 c) (some true)
      = (DSt.go1 (c + 1), some true, Dir.right) := by
  simp only [deltaEngineTM]
  first | rw [if_pos h] | rw [dif_pos h]

theorem delta_go1_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) {c : ℕ}
    (h : 1 ≤ c ∧ c - 1 < k) :
    (deltaEngineTM U w).δ (DSt.go1 c) (some false)
      = (DSt.skip1 ⟨c - 1, h.2⟩, some false, Dir.right) := by
  simp only [deltaEngineTM]
  first | rw [if_pos h] | rw [dif_pos h]

theorem delta_skip1_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) :
    (deltaEngineTM U w).δ (DSt.skip1 q) (some false)
      = (DSt.skip1 q, some false, Dir.right) := by
  simp only [deltaEngineTM]

theorem delta_skip1_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) :
    (deltaEngineTM U w).δ (DSt.skip1 q) (some true)
      = (DSt.go2 q 1, some true, Dir.right) := by
  simp only [deltaEngineTM]

theorem delta_go2_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) {c : ℕ}
    (h : c + 1 < 4) :
    (deltaEngineTM U w).δ (DSt.go2 q c) (some true)
      = (DSt.go2 q (c + 1), some true, Dir.right) := by
  simp only [deltaEngineTM]
  first | rw [if_pos h] | rw [dif_pos h]

theorem delta_go2_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) {c : ℕ}
    (h : 1 ≤ c ∧ c - 1 < 3) :
    (deltaEngineTM U w).δ (DSt.go2 q c) (some false)
      = (DSt.skip2 q ⟨c - 1, h.2⟩, some false, Dir.right) := by
  simp only [deltaEngineTM]
  first | rw [if_pos h] | rw [dif_pos h]

theorem delta_skip2_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) :
    (deltaEngineTM U w).δ (DSt.skip2 q a) (some false)
      = (DSt.skip2 q a, some false, Dir.right) := by
  simp only [deltaEngineTM]

theorem delta_skip2_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) :
    (deltaEngineTM U w).δ (DSt.skip2 q a) (some true)
      = (DSt.back q a (2 * w), some true, Dir.stay) := by
  simp only [deltaEngineTM]

theorem delta_back_pos {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    {r : ℕ} (h : r ≠ 0) (g : Option Bool) :
    (deltaEngineTM U w).δ (DSt.back q a r) g
      = (DSt.back q a (r - 1), g, Dir.left) := by
  simp only [deltaEngineTM]
  first | rw [if_neg h] | rw [dif_neg h]

theorem delta_back_zero {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (g : Option Bool) :
    (deltaEngineTM U w).δ (DSt.back q a 0) g
      = (DSt.wr q a 0, g, Dir.stay) := by
  simp only [deltaEngineTM]
  simp

theorem delta_wr_go {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    {t : ℕ} (h : t ≠ 3 * w) (g : Option Bool) :
    (deltaEngineTM U w).δ (DSt.wr q a t) g
      = (DSt.wr q a (t + 1), some (bitAt U w q a t), Dir.right) := by
  simp only [deltaEngineTM]
  first | rw [if_neg h] | rw [dif_neg h]

theorem delta_wr_done {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (g : Option Bool) :
    (deltaEngineTM U w).δ (DSt.wr q a (3 * w)) g
      = (DSt.haltAccept, g, Dir.stay) := by
  simp only [deltaEngineTM]
  simp

/-! ## §2 单步 `step` 化简 -/

theorem step_go1_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) {c : ℕ}
    (h : c + 1 < w + 1) (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.go1 c, l, some true, r⟩
      = ⟨DSt.go1 (c + 1), some true :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.go1 c, l, some true, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_go1_true U h]
  cases r <;> simp [TM.move, deltaEngineTM]

theorem step_go1_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) {c : ℕ}
    (h : 1 ≤ c ∧ c - 1 < k) (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.go1 c, l, some false, r⟩
      = ⟨DSt.skip1 ⟨c - 1, h.2⟩, some false :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.go1 c, l, some false, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_go1_false U h]
  cases r <;> simp [TM.move, deltaEngineTM]

theorem step_skip1_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.skip1 q, l, some false, r⟩
      = ⟨DSt.skip1 q, some false :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.skip1 q, l, some false, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_skip1_false U q]
  cases r <;> simp [TM.move, deltaEngineTM]

theorem step_skip1_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.skip1 q, l, some true, r⟩
      = ⟨DSt.go2 q 1, some true :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.skip1 q, l, some true, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_skip1_true U q]
  cases r <;> simp [TM.move, deltaEngineTM]

theorem step_go2_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) {c : ℕ}
    (h : c + 1 < 4) (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.go2 q c, l, some true, r⟩
      = ⟨DSt.go2 q (c + 1), some true :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.go2 q c, l, some true, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_go2_true U q h]
  cases r <;> simp [TM.move, deltaEngineTM]

theorem step_go2_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) {c : ℕ}
    (h : 1 ≤ c ∧ c - 1 < 3) (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.go2 q c, l, some false, r⟩
      = ⟨DSt.skip2 q ⟨c - 1, h.2⟩, some false :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.go2 q c, l, some false, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_go2_false U q h]
  cases r <;> simp [TM.move, deltaEngineTM]

theorem step_skip2_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.skip2 q a, l, some false, r⟩
      = ⟨DSt.skip2 q a, some false :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.skip2 q a, l, some false, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_skip2_false U q a]
  cases r <;> simp [TM.move, deltaEngineTM]

theorem step_skip2_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.skip2 q a, l, some true, r⟩
      = ⟨DSt.back q a (2 * w), l, some true, r⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.skip2 q a, l, some true, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_skip2_true U q a]
  simp [TM.move, deltaEngineTM]

theorem step_back_pos {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    {r : ℕ} (h : r ≠ 0) (l : List (Option Bool)) (g : Option Bool) (r' : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.back q a r, l, g, r'⟩
      = ⟨DSt.back q a (r - 1), l.tailD [], l.headD none, g :: r'⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.back q a r, l, g, r'⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_back_pos U q a h g]
  cases l <;> simp [TM.move, deltaEngineTM]

theorem step_back_zero {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l : List (Option Bool)) (g : Option Bool) (r' : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.back q a 0, l, g, r'⟩
      = ⟨DSt.wr q a 0, l, g, r'⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.back q a 0, l, g, r'⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_back_zero U q a g]
  simp [TM.move, deltaEngineTM]

theorem step_wr_go {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    {t : ℕ} (h : t ≠ 3 * w) (l : List (Option Bool)) (g : Option Bool) (r' : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.wr q a t, l, g, r'⟩
      = ⟨DSt.wr q a (t + 1), some (bitAt U w q a t) :: l, r'.headD none, r'.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.wr q a t, l, g, r'⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_wr_go U q a h g]
  cases r' <;> simp [TM.move, deltaEngineTM]

theorem step_wr_done {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l : List (Option Bool)) (g : Option Bool) (r' : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.wr q a (3 * w), l, g, r'⟩
      = ⟨DSt.haltAccept, l, g, r'⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.wr q a (3 * w), l, g, r'⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_wr_done U q a g]
  simp [TM.move, deltaEngineTM]


/-! ## §3 走位：各相位的 `run` 引理（`Option Bool` 复刻串，避开 `map` 重写） -/

/-- `go1` 连走 `n+1` 个 `1`。 -/
theorem go1_run_gen {k w : ℕ} (U : TM (Fin k) (Fin 3)) :
    ∀ (n c : ℕ) (hc : c + n + 1 < w + 1) (l : List (Option Bool)) (hh : Option Bool)
      (R : List (Option Bool)),
    (deltaEngineTM U w).run (n + 1)
        ⟨DSt.go1 c, l, some true, List.replicate n (some true) ++ hh :: R⟩
      = ⟨DSt.go1 (c + n + 1), List.replicate (n + 1) (some true) ++ l, hh, R⟩ := by
  intro n
  induction n with
  | zero =>
    intro c hc l hh R
    rw [show (0 + 1 : ℕ) = 1 from rfl,
        show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
    simp only [List.replicate_zero, List.nil_append]
    rw [step_go1_true U (show c + 1 < w + 1 by omega)]
    rfl
  | succ n ih =>
    intro c hc l hh R
    rw [show (n + 1 + 1 : ℕ) = 1 + (n + 1) from by ring, TM.run_add]
    rw [show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
    rw [List.replicate_succ, List.cons_append, step_go1_true U (show c + 1 < w + 1 by omega)]
    simp only [List.headD_cons, List.tailD_cons]
    rw [ih (c + 1) (by omega) (some true :: l) hh R]
    rw [show (c + 1 + n + 1 : ℕ) = c + (n + 1) + 1 from by ring]
    rw [replicate_cons_append]
    rw [show (n + 1 + 1 : ℕ) = 1 + (n + 1) from by ring]

/-- `skip1` 连走 `n+1` 个 `0`。 -/
theorem skip1_run_gen {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) :
    ∀ (n : ℕ) (l : List (Option Bool)) (R : List (Option Bool)),
    (deltaEngineTM U w).run (n + 1)
        ⟨DSt.skip1 q, l, some false, List.replicate n (some false) ++ R⟩
      = ⟨DSt.skip1 q, List.replicate (n + 1) (some false) ++ l, R.headD none, R.tailD []⟩ := by
  intro n
  induction n with
  | zero =>
    intro l R
    rw [show (0 + 1 : ℕ) = 1 from rfl,
        show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
    simp only [List.replicate_zero, List.nil_append]
    rw [step_skip1_false U q]
    rfl
  | succ n ih =>
    intro l R
    rw [show (n + 1 + 1 : ℕ) = 1 + (n + 1) from by ring, TM.run_add]
    rw [show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
    rw [List.replicate_succ, List.cons_append, step_skip1_false U q]
    simp only [List.headD_cons, List.tailD_cons]
    rw [ih (some false :: l) R]
    rw [replicate_cons_append]
    rw [show (n + 1 + 1 : ℕ) = 1 + (n + 1) from by ring]

/-- `go2` 连走 `n+1` 个 `1`（计数器 ≤ 3）。 -/
theorem go2_run_gen {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) :
    ∀ (n c : ℕ) (hc : c + n + 1 < 4) (l : List (Option Bool)) (hh : Option Bool)
      (R : List (Option Bool)),
    (deltaEngineTM U w).run (n + 1)
        ⟨DSt.go2 q c, l, some true, List.replicate n (some true) ++ hh :: R⟩
      = ⟨DSt.go2 q (c + n + 1), List.replicate (n + 1) (some true) ++ l, hh, R⟩ := by
  intro n
  induction n with
  | zero =>
    intro c hc l hh R
    rw [show (0 + 1 : ℕ) = 1 from rfl,
        show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
    simp only [List.replicate_zero, List.nil_append]
    rw [step_go2_true U q (show c + 1 < 4 by omega)]
    rfl
  | succ n ih =>
    intro c hc l hh R
    rw [show (n + 1 + 1 : ℕ) = 1 + (n + 1) from by ring, TM.run_add]
    rw [show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
    rw [List.replicate_succ, List.cons_append, step_go2_true U q (show c + 1 < 4 by omega)]
    simp only [List.headD_cons, List.tailD_cons]
    rw [ih (c + 1) (by omega) (some true :: l) hh R]
    rw [show (c + 1 + n + 1 : ℕ) = c + (n + 1) + 1 from by ring]
    rw [replicate_cons_append]
    rw [show (n + 1 + 1 : ℕ) = 1 + (n + 1) from by ring]

/-- `skip2` 连走 `n+1` 个 `0`。 -/
theorem skip2_run_gen {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) :
    ∀ (n : ℕ) (l : List (Option Bool)) (R : List (Option Bool)),
    (deltaEngineTM U w).run (n + 1)
        ⟨DSt.skip2 q a, l, some false, List.replicate n (some false) ++ R⟩
      = ⟨DSt.skip2 q a, List.replicate (n + 1) (some false) ++ l, R.headD none, R.tailD []⟩ := by
  intro n
  induction n with
  | zero =>
    intro l R
    rw [show (0 + 1 : ℕ) = 1 from rfl,
        show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
    simp only [List.replicate_zero, List.nil_append]
    rw [step_skip2_false U q a]
    rfl
  | succ n ih =>
    intro l R
    rw [show (n + 1 + 1 : ℕ) = 1 + (n + 1) from by ring, TM.run_add]
    rw [show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
    rw [List.replicate_succ, List.cons_append, step_skip2_false U q a]
    simp only [List.headD_cons, List.tailD_cons]
    rw [ih (some false :: l) R]
    rw [replicate_cons_append]
    rw [show (n + 1 + 1 : ℕ) = 1 + (n + 1) from by ring]


/-- 把一个入口 `padEnt` 的 `some` 化（带子格）。 -/
def bitsList (w : ℕ) (e : Ent) : List (Option Bool) := (padEnt w e).map some

/-- `bitsList` 某一格 = `some` 目标位。 -/
theorem bitsList_getElem {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    {j : ℕ} (h : j < (padEnt w (entryOf U q a)).length) :
    (bitsList w (entryOf U q a))[j]'(by rw [bitsList, List.length_map]; exact h)
      = some (bitAt U w q a j) := by
  unfold bitsList bitAt
  rw [List.getElem_map]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- 右移累积对齐：`(b::L').dropLast` 的 reverse 摊平。 -/
theorem back_right_succ (b : Option Bool) (L' : List (Option Bool)) (h : Option Bool)
    (r : List (Option Bool)) (hL' : L' ≠ []) :
    (L'.dropLast).reverse ++ b :: h :: r = ((b :: L').dropLast).reverse ++ h :: r := by
  have hd : (b :: L').dropLast = b :: L'.dropLast := by
    cases L' with
    | nil => exact absurd rfl hL'
    | cons c cs => rfl
  rw [hd, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- 非空前缀的 `headD`。 -/
theorem headD_append_left (Y Z : List (Option Bool)) (hY : Y ≠ []) :
    (Y ++ Z).headD none = Y.headD none := by
  cases Y with
  | nil => exact absurd rfl hY
  | cons y ys => rfl

/-- `back` 左走：`L`（非空）全部弹出，落回前缀 `l0`。 -/
theorem back_run_gen {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) :
    ∀ (L : List (Option Bool)) (l0 : List (Option Bool)) (h : Option Bool) (r : List (Option Bool)),
    L ≠ [] →
    (deltaEngineTM U w).run L.length ⟨DSt.back q a L.length, L ++ l0, h, r⟩
      = ⟨DSt.back q a 0, l0, L.reverse.headD none, (L.dropLast).reverse ++ h :: r⟩ := by
  intro L
  induction L with
  | nil => intro l0 h r hne; exact absurd rfl hne
  | cons b L' ih =>
    intro l0 h r _
    cases L' with
    | nil =>
      rw [show ([b] : List (Option Bool)).length = 1 from rfl]
      rw [show (([b] : List (Option Bool)) ++ l0) = b :: l0 from rfl]
      rw [show (deltaEngineTM U w).run 1 ⟨DSt.back q a 1, b :: l0, h, r⟩
            = (deltaEngineTM U w).step ⟨DSt.back q a 1, b :: l0, h, r⟩ from rfl]
      rw [step_back_pos U q a (r := 1) (by decide) (b :: l0) h r]
      simp [List.dropLast]
    | cons b2 L'' =>
      rw [show (b :: b2 :: L'').length = 1 + (b2 :: L'').length from by simp only [List.length_cons]; omega]
      rw [TM.run_add]
      rw [show ((b :: b2 :: L'') ++ l0 : List (Option Bool)) = b :: ((b2 :: L'') ++ l0) from rfl]
      rw [show (deltaEngineTM U w).run 1
            ⟨DSt.back q a (1 + (b2 :: L'').length), b :: ((b2 :: L'') ++ l0), h, r⟩
          = (deltaEngineTM U w).step
              ⟨DSt.back q a (1 + (b2 :: L'').length), b :: ((b2 :: L'') ++ l0), h, r⟩ from rfl]
      rw [step_back_pos U q a (r := 1 + (b2 :: L'').length) (by omega) (b :: ((b2 :: L'') ++ l0)) h r]
      simp only [List.headD_cons, List.tailD_cons]
      rw [show 1 + (b2 :: L'').length - 1 = (b2 :: L'').length from by omega]
      rw [ih l0 b (h :: r) (by simp)]
      rw [show (b :: b2 :: L'').reverse.headD none = (b2 :: L'').reverse.headD none from by
        rw [List.reverse_cons]
        exact headD_append_left _ _ (by simp)]
      rw [back_right_succ b (b2 :: L'') h r (by simp)]


/-- `wr` 写回：`cells` = 待覆写的格（位置 `j..3w-1`），其后 `none::post`。 -/
theorem wr_run {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (he' : EntFits w (entryOf U q a)) (cells : List (Option Bool)) :
    ∀ (j : ℕ) (l : List (Option Bool)) (post : List (Option Bool)) (hd : Option Bool)
      (rest : List (Option Bool)),
    j + cells.length = 3 * w → hd :: rest = cells ++ (none : Option Bool) :: post →
    (deltaEngineTM U w).run (cells.length + 1) ⟨DSt.wr q a j, l, hd, rest⟩
      = ⟨DSt.haltAccept, ((bitsList w (entryOf U q a)).drop j).reverse ++ l, none, post⟩ := by
  have hlen3 : (bitsList w (entryOf U q a)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he']
  induction cells with
  | nil =>
    intro j l post hd rest hj hshape
    simp only [List.length_nil, List.nil_append] at hj hshape
    injection hshape with hhd hrest
    rw [hrest, hhd]
    have hj3 : j = 3 * w := by omega
    subst hj3
    simp only [List.length_nil]
    rw [show (deltaEngineTM U w).run (0 + 1) ⟨DSt.wr q a (3 * w), l, none, post⟩
          = (deltaEngineTM U w).step ⟨DSt.wr q a (3 * w), l, none, post⟩ from rfl]
    rw [step_wr_done U q a l none post]
    rw [List.drop_eq_nil_of_le (by rw [hlen3])]
    simp
  | cons c0 cells' ih =>
    intro j l post hd rest hj hshape
    rw [List.length_cons] at hj
    have hj' : j + 1 + cells'.length = 3 * w := by omega
    have hshape' : hd :: rest = c0 :: (cells' ++ (none : Option Bool) :: post) := hshape
    injection hshape' with hhd hrest
    rw [hrest, hhd]
    have hjw : j ≠ 3 * w := by omega
    rw [show ((c0 :: cells').length + 1 : ℕ) = 1 + (cells'.length + 1) from by
      simp only [List.length_cons]; ring]
    rw [TM.run_add]
    rw [show (deltaEngineTM U w).run 1 ⟨DSt.wr q a j, l, c0, cells' ++ (none : Option Bool) :: post⟩
          = (deltaEngineTM U w).step ⟨DSt.wr q a j, l, c0, cells' ++ (none : Option Bool) :: post⟩ from rfl]
    rw [step_wr_go U q a hjw l c0 (cells' ++ (none : Option Bool) :: post)]
    have hshape2 : ((cells' ++ (none : Option Bool) :: post).headD none) :: ((cells' ++ (none : Option Bool) :: post).tailD [])
        = cells' ++ (none : Option Bool) :: post := by cases cells' <;> simp
    rw [ih (j + 1) (some (bitAt U w q a j) :: l) post _ _ hj' hshape2]
    have hlt : j < (bitsList w (entryOf U q a)).length := by rw [hlen3]; omega
    have hdrop : (bitsList w (entryOf U q a)).drop j
        = some (bitAt U w q a j) :: (bitsList w (entryOf U q a)).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hlt,
        bitsList_getElem U q a (j := j) (by rw [padEnt_length w _ he']; omega)]
    rw [hdrop, List.reverse_cons, List.append_assoc, List.singleton_append]


/-- `back` 的「磁带序」版：`X` 为回头要经过的格（磁带序），左走 `|X|` 步。 -/
theorem back_run2 {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (X : List (Option Bool)) (hX : X ≠ []) :
    ∀ (l0 : List (Option Bool)) (h : Option Bool) (r : List (Option Bool)),
    (deltaEngineTM U w).run X.length ⟨DSt.back q a X.length, X.reverse ++ l0, h, r⟩
      = ⟨DSt.back q a 0, l0, X.headD none, X.tail ++ h :: r⟩ := by
  intro l0 h r
  have hne : X.reverse ≠ [] := by simpa using hX
  have hh := back_run_gen (w := w) U q a X.reverse l0 h r hne
  rw [List.length_reverse] at hh
  rw [List.reverse_reverse, List.dropLast_reverse, List.reverse_reverse] at hh
  exact hh


/-- `go1` 撞见 `some false` 且 `c = q+1` 时退到 `skip1 q`。 -/
theorem step_go1_false_q {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (l r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.go1 ((q:ℕ) + 1), l, some false, r⟩
      = ⟨DSt.skip1 q, some false :: l, r.headD none, r.tailD []⟩ := by
  have h2 : 1 ≤ (q:ℕ) + 1 ∧ (q:ℕ) + 1 - 1 < k := by omega
  rw [step_go1_false U (c := (q:ℕ) + 1) h2]
  rw [show (⟨(q:ℕ) + 1 - 1, h2.2⟩ : Fin k) = q from Fin.ext (by simp)]

/-- 场 1（`dst` 段）：吃掉 `padEnt` 的第一个段 `w` 格，左栈得该段 reverse。 -/
theorem field1_run {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (hq : (q:ℕ) + 2 < w) (l R : List (Option Bool)) :
    (deltaEngineTM U w).run w
      ⟨DSt.go1 0, l, some true, ((padU w (q:ℕ)).map some).tail ++ R⟩
    = ⟨DSt.skip1 q, ((padU w (q:ℕ)).map some).reverse ++ l, R.headD none, R.tailD []⟩ := by
  have hmap : (padU w (q:ℕ)).map some
      = List.replicate ((q:ℕ)+1) (some true) ++ List.replicate (w - ((q:ℕ)+1)) (some false) := by
    simp only [padU, List.map_append, List.map_replicate]
  have htail : ((padU w (q:ℕ)).map some).tail
      = List.replicate (q:ℕ) (some true) ++ some false :: List.replicate (w - (q:ℕ) - 2) (some false) := by
    rw [hmap, List.replicate_succ, List.cons_append, List.tail_cons]
    rw [show w - ((q:ℕ)+1) = (w - (q:ℕ) - 2) + 1 from by omega, List.replicate_succ]
  have hrev : ((padU w (q:ℕ)).map some).reverse
      = List.replicate (w - (q:ℕ) - 2) (some false) ++ some false :: List.replicate ((q:ℕ)+1) (some true) := by
    rw [hmap, List.reverse_append, List.reverse_replicate, List.reverse_replicate]
    rw [show w - ((q:ℕ)+1) = (w - (q:ℕ) - 2) + 1 from by omega, ← replicate_cons_append]
  have hB : List.replicate (w - (q:ℕ) - 2) (some false)
      = some false :: List.replicate (w - (q:ℕ) - 3) (some false) := by
    rw [show w - (q:ℕ) - 2 = (w - (q:ℕ) - 3) + 1 from by omega, List.replicate_succ]
  rw [htail, List.append_assoc, List.cons_append, hrev]
  rw [show (deltaEngineTM U w).run w
          ⟨DSt.go1 0, l, some true,
            List.replicate (q:ℕ) (some true) ++ some false ::
              (List.replicate (w - (q:ℕ) - 2) (some false) ++ R)⟩
        = (deltaEngineTM U w).run (((q:ℕ)+1) + 1 + (w - (q:ℕ) - 2))
          ⟨DSt.go1 0, l, some true,
            List.replicate (q:ℕ) (some true) ++ some false ::
              (List.replicate (w - (q:ℕ) - 2) (some false) ++ R)⟩ from
      congrArg (fun n => (deltaEngineTM U w).run n
        ⟨DSt.go1 0, l, some true,
          List.replicate (q:ℕ) (some true) ++ some false ::
            (List.replicate (w - (q:ℕ) - 2) (some false) ++ R)⟩) (by omega)]
  rw [TM.run_add]
  rw [TM.run_add]
  rw [go1_run_gen U (q:ℕ) 0 (by omega) l (some false)
        (List.replicate (w - (q:ℕ) - 2) (some false) ++ R)]
  simp only [Nat.zero_add]
  rw [show (deltaEngineTM U w).run 1
        ⟨DSt.go1 ((q:ℕ)+1), List.replicate ((q:ℕ)+1) (some true) ++ l, some false,
          List.replicate (w - (q:ℕ) - 2) (some false) ++ R⟩
      = ⟨DSt.skip1 q, some false :: (List.replicate ((q:ℕ)+1) (some true) ++ l),
          (List.replicate (w - (q:ℕ) - 2) (some false) ++ R).headD none,
          (List.replicate (w - (q:ℕ) - 2) (some false) ++ R).tailD []⟩ from by
      rw [show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
      rw [step_go1_false_q U q _ _]]
  rw [hB]
  simp only [List.cons_append, List.headD_cons, List.tailD_cons]
  rw [show w - (q:ℕ) - 2 = (w - (q:ℕ) - 3) + 1 from by omega]
  rw [skip1_run_gen U q (w - (q:ℕ) - 3)
        (some false :: (List.replicate ((q:ℕ)+1) (some true) ++ l)) R]
  rw [show w - (q:ℕ) - 3 + 1 = w - (q:ℕ) - 2 from by omega]
  rw [List.append_assoc, List.cons_append]
  rw [hB, List.cons_append]

/-- `go2` 计数到 `a+1` 撞 `some false` 时退到 `skip2 q a`（`c = a+1`）。 -/
theorem step_go2_skip2 {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (c : ℕ) (hc : c = (a:ℕ) + 1) (h3 : 1 ≤ c ∧ c - 1 < 3)
    (l r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.go2 q c, l, some false, r⟩
      = ⟨DSt.skip2 q a, some false :: l, r.headD none, r.tailD []⟩ := by
  rw [step_go2_false U q (c := c) h3]
  rw [show (⟨c - 1, h3.2⟩ : Fin 3) = a from Fin.ext (by simp only [Fin.val_mk]; omega)]

/-- 场 2（`sym` 段）：吃掉 `padEnt` 的第二个段 `w` 格，左栈得该段 reverse。 -/
theorem field2_run {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (ha : (a:ℕ) + 2 < w) (l R : List (Option Bool)) :
    (deltaEngineTM U w).run w
      ⟨DSt.skip1 q, l, some true, ((padU w (a:ℕ)).map some).tail ++ R⟩
    = ⟨DSt.skip2 q a, ((padU w (a:ℕ)).map some).reverse ++ l, R.headD none, R.tailD []⟩ := by
  have hmap : (padU w (a:ℕ)).map some
      = List.replicate ((a:ℕ)+1) (some true) ++ List.replicate (w - ((a:ℕ)+1)) (some false) := by
    simp only [padU, List.map_append, List.map_replicate]
  have htail : ((padU w (a:ℕ)).map some).tail
      = List.replicate (a:ℕ) (some true) ++ some false :: List.replicate (w - (a:ℕ) - 2) (some false) := by
    rw [hmap, List.replicate_succ, List.cons_append, List.tail_cons]
    rw [show w - ((a:ℕ)+1) = (w - (a:ℕ) - 2) + 1 from by omega, List.replicate_succ]
  have hrev : ((padU w (a:ℕ)).map some).reverse
      = List.replicate (w - (a:ℕ) - 2) (some false) ++ some false :: List.replicate ((a:ℕ)+1) (some true) := by
    rw [hmap, List.reverse_append, List.reverse_replicate, List.reverse_replicate]
    rw [show w - ((a:ℕ)+1) = (w - (a:ℕ) - 2) + 1 from by omega, ← replicate_cons_append]
  have hC : List.replicate (w - (a:ℕ) - 2) (some false)
      = some false :: List.replicate (w - (a:ℕ) - 3) (some false) := by
    rw [show w - (a:ℕ) - 2 = (w - (a:ℕ) - 3) + 1 from by omega, List.replicate_succ]
  rw [htail, hrev, List.append_assoc, List.cons_append]
  rw [show (deltaEngineTM U w).run w
          ⟨DSt.skip1 q, l, some true,
            List.replicate (a:ℕ) (some true) ++ some false ::
              (List.replicate (w - (a:ℕ) - 2) (some false) ++ R)⟩
        = (deltaEngineTM U w).run (1 + (w - 1))
          ⟨DSt.skip1 q, l, some true,
            List.replicate (a:ℕ) (some true) ++ some false ::
              (List.replicate (w - (a:ℕ) - 2) (some false) ++ R)⟩ from
      congrArg (fun n => (deltaEngineTM U w).run n
        ⟨DSt.skip1 q, l, some true,
          List.replicate (a:ℕ) (some true) ++ some false ::
            (List.replicate (w - (a:ℕ) - 2) (some false) ++ R)⟩) (by omega)]
  rw [TM.run_add]
  rw [show (deltaEngineTM U w).run 1
        ⟨DSt.skip1 q, l, some true,
          List.replicate (a:ℕ) (some true) ++ some false ::
            (List.replicate (w - (a:ℕ) - 2) (some false) ++ R)⟩
      = ⟨DSt.go2 q 1, some true :: l,
          (List.replicate (a:ℕ) (some true) ++ some false ::
            (List.replicate (w - (a:ℕ) - 2) (some false) ++ R)).headD none,
          (List.replicate (a:ℕ) (some true) ++ some false ::
            (List.replicate (w - (a:ℕ) - 2) (some false) ++ R)).tailD []⟩ from by
      rw [show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
      rw [step_skip1_true U q _ _]]
  rcases Nat.eq_zero_or_pos (a:ℕ) with h0 | hpos
  · -- a = 0
    rw [h0]
    rw [h0] at hC
    simp only [List.replicate_zero, List.nil_append, List.headD_cons, List.tailD_cons]
    rw [show w - 1 = 1 + (w - 0 - 2) from by omega]
    rw [TM.run_add]
    rw [show (deltaEngineTM U w).run 1
          ⟨DSt.go2 q 1, some true :: l, some false, List.replicate (w - 0 - 2) (some false) ++ R⟩
        = ⟨DSt.skip2 q a, some false :: some true :: l,
            (List.replicate (w - 0 - 2) (some false) ++ R).headD none,
            (List.replicate (w - 0 - 2) (some false) ++ R).tailD []⟩ from by
        rw [show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
        rw [step_go2_skip2 U q a 1 (by omega) (by omega)]]
    rw [hC]
    simp only [List.cons_append, List.headD_cons, List.tailD_cons]
    rw [show w - 0 - 2 = (w - 0 - 3) + 1 from by omega]
    rw [skip2_run_gen U q a (w - 0 - 3) (some false :: some true :: l) R]
    rw [show w - 0 - 3 + 1 = w - 0 - 2 from by omega]
    simp only [List.nil_append, List.replicate_zero, List.replicate_succ, List.cons_append,
      List.append_assoc]
    rw [hC, List.cons_append]
  · -- a ≥ 1
    have hrep : List.replicate (a:ℕ) (some true)
        = some true :: List.replicate ((a:ℕ)-1) (some true) := by
      conv_lhs => rw [show (a:ℕ) = ((a:ℕ)-1) + 1 from by omega]
      rw [List.replicate_succ]
    rw [hrep]
    rw [List.cons_append, List.headD_cons, List.tailD_cons]
    rw [show w - 1 = ((a:ℕ)-1+1) + 1 + (w - (a:ℕ) - 2) from by omega]
    rw [TM.run_add]
    rw [TM.run_add]
    rw [go2_run_gen U q ((a:ℕ)-1) 1 (by omega) (some true :: l) (some false)
          (List.replicate (w - (a:ℕ) - 2) (some false) ++ R)]
    rw [show (deltaEngineTM U w).run 1
          ⟨DSt.go2 q (1 + ((a:ℕ)-1) + 1), List.replicate (((a:ℕ)-1)+1) (some true) ++ some true :: l,
            some false, List.replicate (w - (a:ℕ) - 2) (some false) ++ R⟩
        = ⟨DSt.skip2 q a,
            some false :: (List.replicate (((a:ℕ)-1)+1) (some true) ++ some true :: l),
            (List.replicate (w - (a:ℕ) - 2) (some false) ++ R).headD none,
            (List.replicate (w - (a:ℕ) - 2) (some false) ++ R).tailD []⟩ from by
        rw [show (deltaEngineTM U w).run 1 _ = (deltaEngineTM U w).step _ from rfl]
        rw [step_go2_skip2 U q a (1 + ((a:ℕ)-1) + 1) (by omega) (by omega)]]
    rw [show ((a:ℕ)-1)+1 = (a:ℕ) from by omega]
    rw [hC]
    simp only [List.cons_append, List.headD_cons, List.tailD_cons]
    rw [show w - (a:ℕ) - 2 = (w - (a:ℕ) - 3) + 1 from by omega]
    rw [skip2_run_gen U q a (w - (a:ℕ) - 3)
          (some false :: (List.replicate (a:ℕ) (some true) ++ some true :: l)) R]
    rw [show w - (a:ℕ) - 3 + 1 = w - (a:ℕ) - 2 from by omega]
    simp only [List.replicate_succ, replicate_cons_append, List.cons_append, List.append_assoc,
      List.nil_append, Nat.add_sub_cancel, hC]

/-- `bitsList` 拆成三个定宽段的 `some` 化。 -/
theorem bitsList_eq (w : ℕ) (e : Ent) :
    bitsList w e = (padU w e.dst).map some ++ (padU w e.sym).map some ++ (padU w e.dir).map some := by
  simp only [bitsList, padEnt, List.map_append, List.append_assoc]

theorem padU_map_cons (w n : ℕ) :
    (padU w n).map some = some true :: ((padU w n).map some).tail := by
  rw [padU]; rfl

theorem length_map_padU (w n : ℕ) (h : n + 1 ≤ w) : ((padU w n).map some).length = w := by
  rw [List.length_map, padU_length w n h]

theorem headD_map_padU (w n : ℕ) : ((padU w n).map some).headD none = some true := by
  rw [padU_map_cons]; rfl

theorem tailD_map_padU (w n : ℕ) :
    ((padU w n).map some).tailD [] = ((padU w n).map some).tail := by
  rw [padU_map_cons]; rfl

theorem headD_append_map_padU (M : List (Option Bool)) (w n : ℕ) :
    (((padU w n).map some) ++ M).headD none = some true := by
  rw [padU_map_cons, List.cons_append]; rfl

theorem tailD_append_map_padU (M : List (Option Bool)) (w n : ℕ) :
    (((padU w n).map some) ++ M).tailD [] = ((padU w n).map some).tail ++ M := by
  rw [padU_map_cons, List.cons_append]; rfl

/-- `(bitsList e).tail` 拆成第一段剩尾 + 第二段 + 第三段（逐字）。 -/
theorem bitsList_tail_decomp (w : ℕ) (q : ℕ) (a : ℕ) (d0 : ℕ) :
    (bitsList w (⟨q, a, d0⟩ : Ent)).tail
      = ((padU w q).map some).tail ++ (padU w a).map some ++ (padU w d0).map some := by
  rw [bitsList_eq]
  simp only [List.append_assoc]
  conv_lhs => rw [padU_map_cons]
  rw [List.cons_append, List.tail_cons]

theorem tail_append_map_padU (M : List (Option Bool)) (w n : ℕ) :
    (((padU w n).map some) ++ M).tail = ((padU w n).map some).tail ++ M := by
  rw [padU_map_cons, List.cons_append]; rfl

theorem dropLast_reverse_tail (l : List (Option Bool)) :
    (l.dropLast).reverse = l.reverse.tail := by
  have h : (List.reverse l).reverse.dropLast = (List.reverse l).tail.reverse :=
    List.dropLast_reverse
  rw [List.reverse_reverse] at h
  rw [h, List.reverse_reverse]

/-- **δ 引擎主定理**：读 `padEnt w ⟨q,a,d₀⟩`，`7w+3` 步后逐字改写为 `padEnt w (U.δ q a)`。 -/
theorem deltaEngine_run {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w)
    (pre post : List (Option Bool)) :
    (deltaEngineTM U w).run (7 * w + 3)
        ⟨DSt.go1 0, pre, some true,
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ (none : Option Bool) :: post⟩
      = ⟨DSt.haltAccept, (bitsList w (entryOf U q a)).reverse ++ pre, none, post⟩ := by
  rw [bitsList_tail_decomp]
  simp only [List.append_assoc]
  -- phase 1: field1 (w steps)
  rw [show (deltaEngineTM U w).run (7 * w + 3) ⟨DSt.go1 0, pre, some true,
          ((padU w (q:ℕ)).map some).tail ++ ((padU w (a:ℕ)).map some ++ ((padU w d0).map some ++ (none : Option Bool) :: post))⟩
        = (deltaEngineTM U w).run (w + (w + (1 + (2*w + (1 + (3*w+1)))))) ⟨DSt.go1 0, pre, some true,
          ((padU w (q:ℕ)).map some).tail ++ ((padU w (a:ℕ)).map some ++ ((padU w d0).map some ++ (none : Option Bool) :: post))⟩ from
      congrArg (fun n => (deltaEngineTM U w).run n ⟨DSt.go1 0, pre, some true,
          ((padU w (q:ℕ)).map some).tail ++ ((padU w (a:ℕ)).map some ++ ((padU w d0).map some ++ (none : Option Bool) :: post))⟩) (by omega)]
  rw [TM.run_add]
  rw [field1_run U q hq pre (((padU w (a:ℕ)).map some) ++ ((padU w d0).map some ++ (none : Option Bool) :: post))]
  rw [headD_append_map_padU, tailD_append_map_padU]
  -- phase 2: field2 (w steps)
  rw [TM.run_add]
  rw [field2_run U q a ha (((padU w (q:ℕ)).map some).reverse ++ pre)
        (((padU w d0).map some) ++ (none : Option Bool) :: post)]
  rw [headD_append_map_padU, tailD_append_map_padU]
  -- phase 3: skip2_true (1 step)
  rw [TM.run_add]
  rw [show (deltaEngineTM U w).run 1
        ⟨DSt.skip2 q a, ((padU w (a:ℕ)).map some).reverse ++ (((padU w (q:ℕ)).map some).reverse ++ pre), some true,
          ((padU w d0).map some).tail ++ (none : Option Bool) :: post⟩
      = (deltaEngineTM U w).step
        ⟨DSt.skip2 q a, ((padU w (a:ℕ)).map some).reverse ++ (((padU w (q:ℕ)).map some).reverse ++ pre), some true,
          ((padU w d0).map some).tail ++ (none : Option Bool) :: post⟩ from rfl]
  rw [step_skip2_true U q a _ _]
  -- phase 4: back (2w steps)
  rw [TM.run_add]
  rw [show 2 * w = List.length (((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse) from by
        rw [List.length_append, List.length_reverse, List.length_reverse,
          length_map_padU w (a:ℕ) (by omega), length_map_padU w (q:ℕ) (by omega)]
        ring]
  rw [← List.append_assoc]
  rw [back_run_gen U q a (((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse) pre (some true)
        (((padU w d0).map some).tail ++ (none : Option Bool) :: post)
        (by intro h; have hh := congrArg List.length h
            rw [List.length_append, List.length_reverse, List.length_reverse,
              length_map_padU w (a:ℕ) (by omega), length_map_padU w (q:ℕ) (by omega)] at hh
            simp at hh; omega)]
  -- phase 5: back_zero (1 step)
  have hLrev : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse)
      = ((padU w (q:ℕ)).map some) ++ ((padU w (a:ℕ)).map some) := by
    rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse]
  have hhead : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse).headD none = some true := by
    rw [hLrev]; exact headD_append_map_padU ((padU w (a:ℕ)).map some) w (q:ℕ)
  rw [show ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse).headD none = some true from hhead]
  rw [TM.run_add]
  rw [show (deltaEngineTM U w).run 1
        ⟨DSt.back q a 0, pre, some true,
          ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
            ++ some true :: (((padU w d0).map some).tail ++ (none : Option Bool) :: post)⟩
      = (deltaEngineTM U w).step
        ⟨DSt.back q a 0, pre, some true,
          ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
            ++ some true :: (((padU w d0).map some).tail ++ (none : Option Bool) :: post)⟩ from rfl]
  rw [step_back_zero U q a pre (some true) _]
  -- phase 6: wr (3w+1 steps)
  have hlen : (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he]
  rw [show 3 * w + 1 = (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).length + 1 from by rw [hlen]]
  have hrest : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
        ++ some true :: (((padU w d0).map some).tail ++ (none : Option Bool) :: post)
      = ((padU w (q:ℕ)).map some).tail ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ (none : Option Bool) :: post)) := by
    rw [dropLast_reverse_tail, hLrev, tail_append_map_padU]
    have hd0 : some true :: (((padU w d0).map some).tail ++ (none:Option Bool) :: post)
        = ((padU w d0).map some) ++ (none:Option Bool) :: post := by
      rw [← List.cons_append, ← padU_map_cons]
    rw [hd0]
    simp only [List.append_assoc]
  have hshape : some true ::
        (((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
          ++ some true :: (((padU w d0).map some).tail ++ (none : Option Bool) :: post))
      = (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) ++ (none : Option Bool) :: post := by
    rw [hrest]
    have hq0 : some true :: (((padU w (q:ℕ)).map some).tail ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ (none:Option Bool) :: post)))
        = ((padU w (q:ℕ)).map some) ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ (none:Option Bool) :: post)) := by
      rw [← List.cons_append, ← padU_map_cons]
    rw [hq0, bitsList_eq]
    simp only [List.append_assoc]
  rw [wr_run U q a he' (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) 0 pre post (some true) _ (by rw [hlen]; ring) hshape]
  simp only [List.drop_zero]

/-- **步数**：引擎在 `7w+3` 步后停机（进入接受态）。 -/
theorem deltaEngine_steps {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w) (pre post : List (Option Bool)) :
    (deltaEngineTM U w).halted
      ((deltaEngineTM U w).run (7 * w + 3)
        ⟨DSt.go1 0, pre, some true,
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ (none : Option Bool) :: post⟩) := by
  rw [deltaEngine_run U q a d0 he he' hq ha pre post]
  simp [TM.halted, deltaEngineTM]

/-- **空间**：`7w+3` 步后整条带子长度 = `|pre| + 3w + 1 + |post|`（引擎只在前 `3w` 格内改写，不越界）。 -/
theorem deltaEngine_space {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w) (pre post : List (Option Bool)) :
    ((deltaEngineTM U w).run (7 * w + 3)
        ⟨DSt.go1 0, pre, some true,
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ (none : Option Bool) :: post⟩).left.length + 1
      + ((deltaEngineTM U w).run (7 * w + 3)
        ⟨DSt.go1 0, pre, some true,
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ (none : Option Bool) :: post⟩).right.length
      = pre.length + 3 * w + 1 + post.length := by
  rw [deltaEngine_run U q a d0 he he' hq ha pre post]
  simp only [List.length_append, List.length_reverse]
  rw [show (bitsList w (entryOf U q a)).length = 3 * w from by
        rw [bitsList, List.length_map, padEnt_length w _ he']]
  omega

end UnivDelta
end PvsNP
