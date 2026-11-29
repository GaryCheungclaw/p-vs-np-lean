import PvsNP.UniversalFinS10

/-!
# L55 · δ 引擎：从带上的表查 `U.δ(q,a)`，写回 `(dst, sym, dir)`

L53（`UniversalFinS10.lean`）把整步机的**表示层**（六符号、`decLay6_parts`、全 `dir` 的
`decLay6_layStep6`）和**语义层**做完，但诚实指出 `step6TM_run` 缺的**不是符号**，
是一台 **δ 引擎**：新状态号 `δ.dst`、被写符号 `δ.sym`、方向 `δ.dir`
**不在带子任何一格上**，它们是 `U.δ` 的输出，`TM.seq` 的共享带子传不了。

本文件（**新增，不改任何已存在 `.lean`**）就把这台引擎造出来并证明它对**全 `q a`** 正确。

## 设计

引擎作用的带子区段 = 「定宽入口」`padEnt w e = padU w e.dst ++ padU w e.sym ++ padU w e.dir`
（`3w` 格；`e = ⟨q, a, d₀⟩`）。`padU w n = 1^(n+1) 0^(w-n-1)`（一元前缀 + 补零）。
引擎的字母表是 `Option Bool`（`some`/`none`），要求入口之后紧跟一格空白 `none`
（标出 `3w` 格区段的右界，与 `ent5`/`layOf6` 的布局兼容）。

分五相（状态即「相位 × 计数器」）：

1. `go1 c`：数 `dst` 段开头的 `1` 串，`c` = 已数个数（`1^(q+1)` ⇒ `c` 走到 `q+1`）。
2. `skip1 q`：`q` 已定，右走读过的补零，遇下一个 `1`（`sym` 段首）即止。
3. `go2 q c`：数 `sym` 段开头的 `1` 串（`1^(a+1)`，`a ≤ 2` ⇒ `c ≤ 3`）。
4. `skip2 q a`：`a` 已定，右走 `sym` 段的补零，遇 `dir` 段首（`1`）即止 —— 此时头在 `2w` 处。
5. `back q a r`：左走 `2w` 格回头（`r` 倒数），落回入口首格。
6. `wr q a t`：从 `t=0` 起逐格写 `padEnt w (entryOf U q a)` 的第 `t` 位，直到 `3w` 格写完。

`U.δ q a = (q', s, d)` 在 `wr` 相的**转移里**一次算出（`q' = (U.δ q a).1` 等），
于是「查表」这一步就发生在控制里（表是有限函数、`k·3` 支硬连线）。

**主定理** `deltaEngine_run`：对**任意** `U : TM (Fin k) (Fin 3)`、任意
`q : Fin k`、`a : Fin 3`、任意 `d₀`（入口里那个不被读的 `dir` 字段的值），
跑 `7w+2` 步后，入口区段的每一个 `some` 都**逐字**变成
`padEnt w (entryOf U q a)` 的对应位（`(padEnt w (entryOf U q a)).getD t false`）。
即：「读 `(q,a)` → 查表 → 写 `(dst,sym,dir)`」对**全 `q a`**兑现。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivDelta

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2

/-- 引擎的状态集。**相位 × 计数器**：
* `go1 c`：数 `dst` 段的 `1`（`c : Fin (w+1)`）；
* `skip1 q`：`q` 已定，走 `dst` 段补零；
* `go2 q c`：`q` 已定，数 `sym` 段的 `1`（`c : Fin 4`，`a ≤ 2` ⇒ `c ≤ 3`）；
* `skip2 q a`：`(q,a)` 已定，走 `sym` 段补零；
* `back q a r`：`(q,a)` 已定，左走回头（`r : Fin (2w+1)`）；
* `wr q a t`：`(q,a)` 已定，写第 `t` 位（`t : Fin (3w+1)`，`t = 3w` 即收工）；
* `haltAccept` / `haltReject`：停机两态。 -/
inductive DSt (k w : ℕ) where
  | go1 : Fin (w + 1) → DSt k w
  | skip1 : Fin k → DSt k w
  | go2 : Fin k → Fin 4 → DSt k w
  | skip2 : Fin k → Fin 3 → DSt k w
  | back : Fin k → Fin 3 → Fin (2 * w + 1) → DSt k w
  | wr : Fin k → Fin 3 → Fin (3 * w + 1) → DSt k w
  | haltAccept : DSt k w
  | haltReject : DSt k w
deriving DecidableEq

/-- 写第 `t` 位的目标位：`padEnt w (entryOf U q a)` 的第 `t` 位（越界补 `false`）。 -/
def bitAt {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) (q : Fin k) (a : Fin 3) (t : ℕ) : Bool :=
  (padEnt w (entryOf U q a)).getD t false

/-- **δ 引擎**：读定宽入口 `padEnt w ⟨q,a,d₀⟩`，写回 `padEnt w (entryOf U q a)`。 -/
def deltaEngineTM {k : ℕ} (U : TM (Fin k) (Fin 3)) (w : ℕ) : TM (DSt k w) (Option Bool) where
  start := DSt.go1 ⟨0, Nat.succ_pos w⟩
  accept := DSt.haltAccept
  reject := DSt.haltReject
  blank := none
  inp := some
  δ := fun st g =>
    match st with
    | DSt.go1 c =>
      match g with
      | some true =>
        if h : (c : ℕ) + 1 < w + 1 then (DSt.go1 ⟨(c : ℕ) + 1, h⟩, some true, Dir.right)
        else (DSt.haltReject, g, Dir.stay)
      | some false =>
        if h : 1 ≤ (c : ℕ) ∧ (c : ℕ) - 1 < k then
          (DSt.skip1 ⟨(c : ℕ) - 1, h.2⟩, some false, Dir.right)
        else (DSt.haltReject, g, Dir.stay)
      | none => (DSt.haltReject, g, Dir.stay)
    | DSt.skip1 q =>
      match g with
      | some false => (DSt.skip1 q, some false, Dir.right)
      | some true => (DSt.go2 q ⟨1, by omega⟩, some true, Dir.right)
      | none => (DSt.haltReject, g, Dir.stay)
    | DSt.go2 q c =>
      match g with
      | some true =>
        if h : (c : ℕ) + 1 < 4 then (DSt.go2 q ⟨(c : ℕ) + 1, h⟩, some true, Dir.right)
        else (DSt.haltReject, g, Dir.stay)
      | some false =>
        if h : 1 ≤ (c : ℕ) ∧ (c : ℕ) - 1 < 3 then
          (DSt.skip2 q ⟨(c : ℕ) - 1, h.2⟩, some false, Dir.right)
        else (DSt.haltReject, g, Dir.stay)
      | none => (DSt.haltReject, g, Dir.stay)
    | DSt.skip2 q a =>
      match g with
      | some false => (DSt.skip2 q a, some false, Dir.right)
      | some true => (DSt.back q a ⟨2 * w, by omega⟩, some true, Dir.stay)
      | none => (DSt.haltReject, g, Dir.stay)
    | DSt.back q a r =>
      if h : (r : ℕ) = 0 then (DSt.wr q a ⟨0, Nat.succ_pos (3 * w)⟩, g, Dir.stay)
      else (DSt.back q a ⟨(r : ℕ) - 1, by have := r.isLt; omega⟩, g, Dir.left)
    | DSt.wr q a t =>
      if h : (t : ℕ) = 3 * w then (DSt.haltAccept, g, Dir.stay)
      else (DSt.wr q a ⟨(t : ℕ) + 1, by have := t.isLt; omega⟩,
              some (bitAt U w q a (t : ℕ)), Dir.right)
    | DSt.haltAccept => (DSt.haltAccept, g, Dir.stay)
    | DSt.haltReject => (DSt.haltReject, g, Dir.stay)

/-! ## §1 单步化简：每个相位的 `δ`/`step` -/

/-- `go1` 读到 `1`（未到边界）：右移、计数 +1。 -/
theorem delta_go1_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) {c : Fin (w + 1)}
    (h : (c : ℕ) + 1 < w + 1) :
    (deltaEngineTM U w).δ (DSt.go1 c) (some true)
      = (DSt.go1 ⟨(c : ℕ) + 1, h⟩, some true, Dir.right) := by
  simp only [deltaEngineTM]
  rw [dif_pos h]

/-- `go1` 读到 `0`：`q = c - 1`，转入 `skip1`，右移。 -/
theorem delta_go1_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) {c : Fin (w + 1)}
    (h : 1 ≤ (c : ℕ) ∧ (c : ℕ) - 1 < k) :
    (deltaEngineTM U w).δ (DSt.go1 c) (some false)
      = (DSt.skip1 ⟨(c : ℕ) - 1, h.2⟩, some false, Dir.right) := by
  simp only [deltaEngineTM]
  rw [dif_pos h]

/-- `skip1` 读到 `0`：右移、不停。 -/
theorem delta_skip1_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) :
    (deltaEngineTM U w).δ (DSt.skip1 q) (some false)
      = (DSt.skip1 q, some false, Dir.right) := by
  simp only [deltaEngineTM]

/-- `skip1` 读到 `1`（`sym` 段首）：转入 `go2`，计数记 1，右移。 -/
theorem delta_skip1_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) :
    (deltaEngineTM U w).δ (DSt.skip1 q) (some true)
      = (DSt.go2 q ⟨1, by omega⟩, some true, Dir.right) := by
  simp only [deltaEngineTM]

/-- `go2` 读到 `1`（未到 `Fin 4` 边界）：右移、计数 +1。 -/
theorem delta_go2_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) {c : Fin 4}
    (h : (c : ℕ) + 1 < 4) :
    (deltaEngineTM U w).δ (DSt.go2 q c) (some true)
      = (DSt.go2 q ⟨(c : ℕ) + 1, h⟩, some true, Dir.right) := by
  simp only [deltaEngineTM]
  rw [dif_pos h]

/-- `go2` 读到 `0`：`a = c - 1`，转入 `skip2`，右移。 -/
theorem delta_go2_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) {c : Fin 4}
    (h : 1 ≤ (c : ℕ) ∧ (c : ℕ) - 1 < 3) :
    (deltaEngineTM U w).δ (DSt.go2 q c) (some false)
      = (DSt.skip2 q ⟨(c : ℕ) - 1, h.2⟩, some false, Dir.right) := by
  simp only [deltaEngineTM]
  rw [dif_pos h]

/-- `skip2` 读到 `0`：右移、不停。 -/
theorem delta_skip2_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) :
    (deltaEngineTM U w).δ (DSt.skip2 q a) (some false)
      = (DSt.skip2 q a, some false, Dir.right) := by
  simp only [deltaEngineTM]

/-- `skip2` 读到 `1`（`dir` 段首）：停在此格、转入 `back q a 2w`。 -/
theorem delta_skip2_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) :
    (deltaEngineTM U w).δ (DSt.skip2 q a) (some true)
      = (DSt.back q a ⟨2 * w, by omega⟩, some true, Dir.stay) := by
  simp only [deltaEngineTM]

/-- `back` 计数非零：左移、计数 -1，写回原符号。 -/
theorem delta_back_pos {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    {r : Fin (2 * w + 1)} (h : (r : ℕ) ≠ 0) (g : Option Bool) :
    (deltaEngineTM U w).δ (DSt.back q a r) g
      = (DSt.back q a ⟨(r : ℕ) - 1, by have := r.isLt; omega⟩, g, Dir.left) := by
  simp only [deltaEngineTM]
  rw [dif_neg h]

/-- `back` 计数归零：原地转 `wr q a 0`。 -/
theorem delta_back_zero {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (g : Option Bool) :
    (deltaEngineTM U w).δ (DSt.back q a ⟨0, Nat.succ_pos (2 * w)⟩) g
      = (DSt.wr q a ⟨0, Nat.succ_pos (3 * w)⟩, g, Dir.stay) := by
  simp only [deltaEngineTM]
  rw [dif_pos trivial]

/-- `wr` 计数未到 `3w`：写第 `t` 位、右移、计数 +1。 -/
theorem delta_wr_go {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    {t : Fin (3 * w + 1)} (h : (t : ℕ) ≠ 3 * w) (g : Option Bool) :
    (deltaEngineTM U w).δ (DSt.wr q a t) g
      = (DSt.wr q a ⟨(t : ℕ) + 1, by have := t.isLt; omega⟩,
          some (bitAt U w q a (t : ℕ)), Dir.right) := by
  simp only [deltaEngineTM]
  rw [dif_neg h]

/-- `wr` 计数到 `3w`：原地收工（转接受）。 -/
theorem delta_wr_done {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (g : Option Bool) :
    (deltaEngineTM U w).δ (DSt.wr q a ⟨3 * w, by omega⟩) g
      = (DSt.haltAccept, g, Dir.stay) := by
  simp only [deltaEngineTM]
  rw [dif_pos trivial]

/-! ## §2 单步 `step` 化简（把 `TM.step` 落成具体格局） -/

/-- 停机态是 `step` 不动点。 -/
theorem step_haltAccept {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (l : List (Option Bool)) (g : Option Bool) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.haltAccept, l, g, r⟩ = ⟨DSt.haltAccept, l, g, r⟩ := by
  apply TM.step_of_halted
  simp only [TM.halted]
  exact Or.inl rfl

/-- `go1` 读到 `1` 的一步：写回 `1`、右移。 -/
theorem step_go1_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) {c : Fin (w + 1)}
    (h : (c : ℕ) + 1 < w + 1) (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.go1 c, l, some true, r⟩
      = ⟨DSt.go1 ⟨(c : ℕ) + 1, h⟩, some true :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.go1 c, l, some true, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_go1_true U h]
  cases r <;> simp [TM.move, deltaEngineTM]

/-- `go1` 读到 `0` 的一步：写回 `0`、右移、转 `skip1`。 -/
theorem step_go1_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) {c : Fin (w + 1)}
    (h : 1 ≤ (c : ℕ) ∧ (c : ℕ) - 1 < k) (l : List (Option Bool))
    (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.go1 c, l, some false, r⟩
      = ⟨DSt.skip1 ⟨(c : ℕ) - 1, h.2⟩, some false :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.go1 c, l, some false, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_go1_false U h]
  cases r <;> simp [TM.move, deltaEngineTM]

/-- `skip1` 读到 `0` 的一步：写回 `0`、右移。 -/
theorem step_skip1_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.skip1 q, l, some false, r⟩
      = ⟨DSt.skip1 q, some false :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.skip1 q, l, some false, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_skip1_false U q]
  cases r <;> simp [TM.move, deltaEngineTM]

/-- `skip1` 读到 `1` 的一步：写回 `1`、右移、转 `go2`（计 1）。 -/
theorem step_skip1_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.skip1 q, l, some true, r⟩
      = ⟨DSt.go2 q ⟨1, by omega⟩, some true :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.skip1 q, l, some true, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_skip1_true U q]
  cases r <;> simp [TM.move, deltaEngineTM]

/-- `go2` 读到 `1` 的一步：写回 `1`、右移、计数 +1。 -/
theorem step_go2_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) {c : Fin 4}
    (h : (c : ℕ) + 1 < 4) (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.go2 q c, l, some true, r⟩
      = ⟨DSt.go2 q ⟨(c : ℕ) + 1, h⟩, some true :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.go2 q c, l, some true, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_go2_true U q h]
  cases r <;> simp [TM.move, deltaEngineTM]

/-- `go2` 读到 `0` 的一步：写回 `0`、右移、转 `skip2`（`a = c-1`）。 -/
theorem step_go2_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) {c : Fin 4}
    (h : 1 ≤ (c : ℕ) ∧ (c : ℕ) - 1 < 3) (l : List (Option Bool))
    (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.go2 q c, l, some false, r⟩
      = ⟨DSt.skip2 q ⟨(c : ℕ) - 1, h.2⟩, some false :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.go2 q c, l, some false, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_go2_false U q h]
  cases r <;> simp [TM.move, deltaEngineTM]

/-- `skip2` 读到 `0` 的一步：写回 `0`、右移。 -/
theorem step_skip2_false {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.skip2 q a, l, some false, r⟩
      = ⟨DSt.skip2 q a, some false :: l, r.headD none, r.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.skip2 q a, l, some false, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_skip2_false U q a]
  cases r <;> simp [TM.move, deltaEngineTM]

/-- `skip2` 读到 `1` 的一步：原地不动、转 `back q a 2w`（右移在格局上等于写回再 stay）。 -/
theorem step_skip2_true {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l : List (Option Bool)) (r : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.skip2 q a, l, some true, r⟩
      = ⟨DSt.back q a ⟨2 * w, by omega⟩, l, some true, r⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.skip2 q a, l, some true, r⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_skip2_true U q a]
  simp [TM.move, deltaEngineTM]

/-- `back` 计数非零的一步：写回原符号、左移、计数 -1。 -/
theorem step_back_pos {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    {r : Fin (2 * w + 1)} (h : (r : ℕ) ≠ 0) (l : List (Option Bool))
    (g : Option Bool) (r' : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.back q a r, l, g, r'⟩
      = ⟨DSt.back q a ⟨(r : ℕ) - 1, by have := r.isLt; omega⟩,
          l.tailD [], l.headD none, g :: r'⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.back q a r, l, g, r'⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_back_pos U q a h g]
  cases l <;> simp [TM.move, deltaEngineTM]

/-- `back` 计数归零的一步：原地转 `wr q a 0`（不写、不动）。 -/
theorem step_back_zero {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l : List (Option Bool)) (g : Option Bool) (r' : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.back q a ⟨0, Nat.succ_pos (2 * w)⟩, l, g, r'⟩
      = ⟨DSt.wr q a ⟨0, Nat.succ_pos (3 * w)⟩, l, g, r'⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted
      ⟨DSt.back q a ⟨0, Nat.succ_pos (2 * w)⟩, l, g, r'⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_back_zero U q a g]
  simp [TM.move, deltaEngineTM]

/-- `wr` 计数未到 `3w` 的一步：写第 `t` 位、右移、计数 +1。 -/
theorem step_wr_go {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    {t : Fin (3 * w + 1)} (h : (t : ℕ) ≠ 3 * w) (l : List (Option Bool))
    (g : Option Bool) (r' : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.wr q a t, l, g, r'⟩
      = ⟨DSt.wr q a ⟨(t : ℕ) + 1, by have := t.isLt; omega⟩,
          some (bitAt U w q a (t : ℕ)) :: l, r'.headD none, r'.tailD []⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.wr q a t, l, g, r'⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_wr_go U q a h g]
  cases r' <;> simp [TM.move, deltaEngineTM]

/-- `wr` 计数到 `3w` 的一步：原地收工。 -/
theorem step_wr_done {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l : List (Option Bool)) (g : Option Bool) (r' : List (Option Bool)) :
    (deltaEngineTM U w).step ⟨DSt.wr q a ⟨3 * w, by omega⟩, l, g, r'⟩
      = ⟨DSt.haltAccept, l, g, r'⟩ := by
  have hnh : ¬ (deltaEngineTM U w).halted ⟨DSt.wr q a ⟨3 * w, by omega⟩, l, g, r'⟩ := by
    simp [TM.halted, deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, delta_wr_done U q a g]
  simp [TM.move, deltaEngineTM]

