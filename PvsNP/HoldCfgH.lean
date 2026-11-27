import PvsNP.CfgH

/-!
# G5p：`hw` 版配置搬运机 `holdCfgH`（把一段 `hw` 原样复制到右邻，源段不改）

带子（左→右）：`A  hs :: src  hs :: hz^∞`，跑完 = `A  hs :: src  hs :: src  hz^∞`，
停机读头停在副本后第一格空白（`hz`）。

## 机器（`Fin 6`：`0` 接受、`1` 拒绝、`2`–`5` 干活）

两光标法，源侧已抄的 `hw` 涂成 `ctxA`（`= 2`）：

* `4`（源侧光标，向左走）：`ctxA → 左走`；`hw → 涂 ctxA，原地不动`（转 `2`）；`hs → 收尾`（转 `5`）。
* `2`（右行到副本尾）：`ctxA / hs / hw → 右走`；`hz → 写 hw，原地`（转 `3`）。
* `3`（左行回源）：`hw → 左走`；`hs → 左走`（转 `4`）。
* `5`（收尾右行）：`ctxA → 写回 hw，右走`；`hw / hs → 右走`；`hz → 接受`。
* `3` 同时是起始态：读头压在**第二道墙** `hs` 上，一步进 `4`。

主线 `holdCfgH_spec`：`|src| = n` 时正好 `2n² + 7n + 4` 步
（单带头复制本来就是平方级：每个符号都要来回走一遍已有副本）。

判据：零 sorry、零 admit、无新 axiom。
-/

set_option autoImplicit false

namespace PvsNP
namespace HoldCfgH

open PvsNP HeadTM3

/-- 源侧「已抄」记号（`ΓH` 里空着的 `2`）。 -/
abbrev ctxA : ΓH := 2
/-- 备用记号（本机不用，留给上层）。 -/
abbrev ctxB : ΓH := 4

/-- 配置搬运机。 -/
def holdCfgH : TM (Fin 6) ΓH where
  start := 3
  accept := 0
  reject := 1
  blank := hz
  inp := fun _ => hw
  δ := fun q g =>
    if q = 2 then
      (if g = ctxA then (2, ctxA, Dir.right)
       else if g = hs then (2, hs, Dir.right)
       else if g = hw then (2, hw, Dir.right)
       else if g = ctxB then (2, ctxB, Dir.right)
       else if g = hz then (3, hw, Dir.stay)
       else (1, g, Dir.stay))
    else if q = 3 then
      (if g = hw then (3, hw, Dir.left)
       else if g = hs then (4, hs, Dir.left)
       else if g = ctxB then (3, ctxB, Dir.left)
       else (1, g, Dir.stay))
    else if q = 4 then
      (if g = ctxA then (4, ctxA, Dir.left)
       else if g = hw then (2, ctxA, Dir.stay)
       else if g = hs then (5, hs, Dir.right)
       else (1, g, Dir.stay))
    else if q = 5 then
      (if g = ctxA then (5, hw, Dir.right)
       else if g = hw then (5, hw, Dir.right)
       else if g = hs then (5, hs, Dir.right)
       else if g = ctxB then (5, ctxB, Dir.right)
       else if g = hz then (0, hz, Dir.stay)
       else (1, g, Dir.stay))
    else (q, g, Dir.stay)

theorem hcfg_blank : holdCfgH.blank = hz := rfl

/-! ## 1. 单步 -/

theorem step_run (st : Fin 6) (h0 : st ≠ 0) (h1 : st ≠ 1) (l : List ΓH) (a : ΓH)
    (r : List ΓH) (q' : Fin 6) (a' : ΓH) (dd : Dir)
    (h : holdCfgH.δ st a = (q', a', dd)) :
    holdCfgH.run 1 ⟨st, l, a, r⟩ = holdCfgH.move q' l a' r dd := by
  have hh : ¬ holdCfgH.halted ⟨st, l, a, r⟩ := by
    show ¬(st = 0 ∨ st = 1)
    simp [h0, h1]
  have hstep : holdCfgH.step ⟨st, l, a, r⟩ = holdCfgH.move q' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show holdCfgH.run 1 ⟨st, l, a, r⟩ = holdCfgH.step ⟨st, l, a, r⟩ from rfl, hstep]

theorem d2_ctxA : holdCfgH.δ 2 ctxA = (2, ctxA, Dir.right) := by decide
theorem d2_hs : holdCfgH.δ 2 hs = (2, hs, Dir.right) := by decide
theorem d2_ho : holdCfgH.δ 2 hw = (2, hw, Dir.right) := by decide
theorem d2_hz : holdCfgH.δ 2 hz = (3, hw, Dir.stay) := by decide
theorem d2_ctxB : holdCfgH.δ 2 ctxB = (2, ctxB, Dir.right) := by decide
theorem d3_ctxB : holdCfgH.δ 3 ctxB = (3, ctxB, Dir.left) := by decide
theorem d5_ctxB : holdCfgH.δ 5 ctxB = (5, ctxB, Dir.right) := by decide
theorem d3_ho : holdCfgH.δ 3 hw = (3, hw, Dir.left) := by decide
theorem d3_hs : holdCfgH.δ 3 hs = (4, hs, Dir.left) := by decide
theorem d4_ctxA : holdCfgH.δ 4 ctxA = (4, ctxA, Dir.left) := by decide
theorem d4_ho : holdCfgH.δ 4 hw = (2, ctxA, Dir.stay) := by decide
theorem d4_hs : holdCfgH.δ 4 hs = (5, hs, Dir.right) := by decide
theorem d5_ctxA : holdCfgH.δ 5 ctxA = (5, hw, Dir.right) := by decide
theorem d5_ho : holdCfgH.δ 5 hw = (5, hw, Dir.right) := by decide
theorem d5_hs : holdCfgH.δ 5 hs = (5, hs, Dir.right) := by decide
theorem d5_hz : holdCfgH.δ 5 hz = (0, hz, Dir.stay) := by decide

/-- 源侧光标停在 `hw` 上：涂 `ctxA`，原地（进 `2`）。 -/
theorem st_mark (L : List ΓH) (R : List ΓH) :
    holdCfgH.run 1 ⟨4, L, hw, R⟩ = ⟨2, L, ctxA, R⟩ := by
  rw [step_run 4 (by decide) (by decide) L hw R 2 ctxA Dir.stay d4_ho]
  simp [TM.move]

/-- `2` 撞到空白：写一个 `hw`，原地（进 `3`）。 -/
theorem st_write (L : List ΓH) (R : List ΓH) :
    holdCfgH.run 1 ⟨2, L, hz, R⟩ = ⟨3, L, hw, R⟩ := by
  rw [step_run 2 (by decide) (by decide) L hz R 3 hw Dir.stay d2_hz]
  simp [TM.move]

/-- `3` 跨第二道墙：左移，进 `4`。 -/
theorem st_wall3 (L : List ΓH) (a : ΓH) (R : List ΓH) :
    holdCfgH.run 1 ⟨3, a :: L, hs, R⟩ = ⟨4, L, a, hs :: R⟩ := by
  rw [step_run 3 (by decide) (by decide) (a :: L) hs R 4 hs Dir.left d3_hs]
  simp [TM.move]

/-- `4` 撞第一道墙：右移一格，进 `5`（收尾）。 -/
theorem st_wall4 (L : List ΓH) (a : ΓH) (R : List ΓH) :
    holdCfgH.run 1 ⟨4, L, hs, a :: R⟩ = ⟨5, hs :: L, a, R⟩ := by
  rw [step_run 4 (by decide) (by decide) L hs (a :: R) 5 hs Dir.right d4_hs]
  simp [TM.move, hcfg_blank]

/-- `5` 从 `hw` 右移一格（右边是空白）。 -/
theorem st_blank5 (L : List ΓH) :
    holdCfgH.run 1 ⟨5, L, hw, []⟩ = ⟨5, hw :: L, hz, []⟩ := by
  rw [step_run 5 (by decide) (by decide) L hw [] 5 hw Dir.right d5_ho]
  simp [TM.move, hcfg_blank]

/-- `5` 见到空白：接受。 -/
theorem st_acc (L : List ΓH) (R : List ΓH) :
    holdCfgH.run 1 ⟨5, L, hz, R⟩ = ⟨0, L, hz, R⟩ := by
  rw [step_run 5 (by decide) (by decide) L hz R 0 hz Dir.stay d5_hz]
  simp [TM.move]

/-! ## 2. 块公式 -/

/-- `c^k ++ c :: t = c :: (c^k ++ t)`（把块头拎出来，便于单步匹配）。 -/
theorem rep_head (k : ℕ) (c : ΓH) (t : List ΓH) :
    List.replicate k c ++ (c :: t) = c :: (List.replicate k c ++ t) := by
  induction k with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ, List.cons_append, ih, List.cons_append]

/-! ## 3. 走块引理 -/

/-- 右行：头上 `c`，右边 `c^j`，再撞上 `d`。 -/
theorem walkR (c : ΓH) (j : ℕ) {L : List ΓH} {d : ΓH} {R : List ΓH}
    (h : holdCfgH.δ 2 c = (2, c, Dir.right)) :
    holdCfgH.run (j + 1) ⟨2, L, c, List.replicate j c ++ (d :: R)⟩
      = ⟨2, List.replicate j c ++ (c :: L), d, R⟩ := by
  induction j generalizing L d R with
  | zero =>
    show holdCfgH.run 1 ⟨2, L, c, d :: R⟩ = ⟨2, c :: L, d, R⟩
    rw [step_run 2 (by decide) (by decide) L c (d :: R) 2 c Dir.right h]
    simp [TM.move]
  | succ k ih =>
    show holdCfgH.run (k + 1 + 1) ⟨2, L, c, c :: (List.replicate k c ++ (d :: R))⟩
      = ⟨2, List.replicate (k + 1) c ++ (c :: L), d, R⟩
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [step_run 2 (by decide) (by decide) L c
      (c :: (List.replicate k c ++ (d :: R))) 2 c Dir.right h]
    rw [show holdCfgH.move 2 L c (c :: (List.replicate k c ++ (d :: R))) Dir.right
      = ⟨2, c :: L, c, List.replicate k c ++ (d :: R)⟩ from by simp [TM.move]]
    rw [ih (L := c :: L)]
    rw [rep_cons_append k c (c :: L)]

/-- 右行到底：头上 `c`，右边 `c^j` 之后就是空白。 -/
theorem walkZ (c : ΓH) (j : ℕ) {L : List ΓH}
    (h : holdCfgH.δ 2 c = (2, c, Dir.right)) :
    holdCfgH.run (j + 1) ⟨2, L, c, List.replicate j c⟩
      = ⟨2, List.replicate j c ++ (c :: L), hz, []⟩ := by
  induction j generalizing L with
  | zero =>
    show holdCfgH.run 1 ⟨2, L, c, []⟩ = ⟨2, c :: L, hz, []⟩
    rw [step_run 2 (by decide) (by decide) L c [] 2 c Dir.right h]
    simp [TM.move, hcfg_blank]
  | succ k ih =>
    show holdCfgH.run (k + 1 + 1) ⟨2, L, c, c :: List.replicate k c⟩
      = ⟨2, List.replicate (k + 1) c ++ (c :: L), hz, []⟩
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [step_run 2 (by decide) (by decide) L c (c :: List.replicate k c) 2 c Dir.right h]
    rw [show holdCfgH.move 2 L c (c :: List.replicate k c) Dir.right
      = ⟨2, c :: L, c, List.replicate k c⟩ from by simp [TM.move]]
    rw [ih (L := c :: L)]
    rw [rep_cons_append k c (c :: L)]

/-- 从第二道墙起右行过 `hw^j`，停在空白上。 -/
theorem walkZ2 (j : ℕ) {L : List ΓH} :
    holdCfgH.run (j + 1) ⟨2, L, hs, List.replicate j hw⟩
      = ⟨2, List.replicate j hw ++ (hs :: L), hz, []⟩ := by
  induction j generalizing L with
  | zero =>
    show holdCfgH.run 1 ⟨2, L, hs, []⟩ = ⟨2, hs :: L, hz, []⟩
    rw [step_run 2 (by decide) (by decide) L hs [] 2 hs Dir.right d2_hs]
    simp [TM.move, hcfg_blank]
  | succ k ih =>
    show holdCfgH.run (k + 1 + 1) ⟨2, L, hs, hw :: List.replicate k hw⟩
      = ⟨2, List.replicate (k + 1) hw ++ (hs :: L), hz, []⟩
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [step_run 2 (by decide) (by decide) L hs (hw :: List.replicate k hw) 2 hs Dir.right d2_hs]
    rw [show holdCfgH.move 2 L hs (hw :: List.replicate k hw) Dir.right
      = ⟨2, hs :: L, hw, List.replicate k hw⟩ from by simp [TM.move]]
    rw [walkZ hw k (L := hs :: L) d2_ho]
    rw [rep_cons_append k hw (hs :: L)]

/-- 左行：头上 `c`，左边 `c^j`，再撞上 `d`。 -/
theorem walkL (q : Fin 6) (c : ΓH) (j : ℕ) {L : List ΓH} {d : ΓH} {R : List ΓH}
    (h0 : q ≠ 0) (h1 : q ≠ 1) (h : holdCfgH.δ q c = (q, c, Dir.left)) :
    holdCfgH.run (j + 1) ⟨q, List.replicate j c ++ (d :: L), c, R⟩
      = ⟨q, L, d, List.replicate j c ++ (c :: R)⟩ := by
  induction j generalizing L d R with
  | zero =>
    show holdCfgH.run 1 ⟨q, d :: L, c, R⟩ = ⟨q, L, d, c :: R⟩
    rw [step_run q h0 h1 (d :: L) c R q c Dir.left h]
    simp [TM.move]
  | succ k ih =>
    show holdCfgH.run (k + 1 + 1) ⟨q, c :: (List.replicate k c ++ (d :: L)), c, R⟩
      = ⟨q, L, d, List.replicate (k + 1) c ++ (c :: R)⟩
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [step_run q h0 h1 (c :: (List.replicate k c ++ (d :: L))) c R q c Dir.left h]
    rw [show holdCfgH.move q (c :: (List.replicate k c ++ (d :: L))) c R Dir.left
      = ⟨q, List.replicate k c ++ (d :: L), c, c :: R⟩ from by simp [TM.move]]
    rw [ih (R := c :: R)]
    rw [rep_cons_append k c (c :: R)]

/-! ## 4. 单轮（`4k+7` 步） -/

/-- `5` 右行到底（把 `ctxA` 写回 `hw`）：头上 `c`，右边 `c^j` 之后就是空白。 -/
theorem walkZ5 (j : ℕ) {L : List ΓH} :
    holdCfgH.run (j + 1) ⟨5, L, hw, List.replicate j hw⟩
      = ⟨5, List.replicate j hw ++ (hw :: L), hz, []⟩ := by
  induction j generalizing L with
  | zero =>
    show holdCfgH.run 1 ⟨5, L, hw, []⟩ = ⟨5, hw :: L, hz, []⟩
    exact st_blank5 L
  | succ k ih =>
    show holdCfgH.run (k + 1 + 1) ⟨5, L, hw, hw :: List.replicate k hw⟩
      = ⟨5, List.replicate (k + 1) hw ++ (hw :: L), hz, []⟩
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [step_run 5 (by decide) (by decide) L hw (hw :: List.replicate k hw) 5 hw Dir.right d5_ho]
    rw [show holdCfgH.move 5 L hw (hw :: List.replicate k hw) Dir.right
      = ⟨5, hw :: L, hw, List.replicate k hw⟩ from by simp [TM.move]]
    rw [ih (L := hw :: L)]
    rw [rep_cons_append k hw (hw :: L)]

/-- `5` 右行过 `ctxA` 块（顺手写回 `hw`）：头上 `ctxA`，右边 `ctxA^j`，再撞上 `d`。 -/
theorem walkR5 (j : ℕ) {L : List ΓH} {d : ΓH} {R : List ΓH} :
    holdCfgH.run (j + 1) ⟨5, L, ctxA, List.replicate j ctxA ++ (d :: R)⟩
      = ⟨5, List.replicate j hw ++ (hw :: L), d, R⟩ := by
  induction j generalizing L d R with
  | zero =>
    show holdCfgH.run 1 ⟨5, L, ctxA, d :: R⟩ = ⟨5, hw :: L, d, R⟩
    rw [step_run 5 (by decide) (by decide) L ctxA (d :: R) 5 hw Dir.right d5_ctxA]
    simp [TM.move]
  | succ k ih =>
    show holdCfgH.run (k + 1 + 1) ⟨5, L, ctxA, ctxA :: (List.replicate k ctxA ++ (d :: R))⟩
      = ⟨5, List.replicate (k + 1) hw ++ (hw :: L), d, R⟩
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [step_run 5 (by decide) (by decide) L ctxA
      (ctxA :: (List.replicate k ctxA ++ (d :: R))) 5 hw Dir.right d5_ctxA]
    rw [show holdCfgH.move 5 L hw (ctxA :: (List.replicate k ctxA ++ (d :: R))) Dir.right
      = ⟨5, hw :: L, ctxA, List.replicate k ctxA ++ (d :: R)⟩ from by simp [TM.move]]
    rw [ih (L := hw :: L)]
    rw [rep_cons_append k hw (hw :: L)]

/-- `5` 从第二道墙起右行过 `hw^j`，停在空白上。 -/
theorem walkZ2_5 (j : ℕ) {L : List ΓH} :
    holdCfgH.run (j + 1) ⟨5, L, hs, List.replicate j hw⟩
      = ⟨5, List.replicate j hw ++ (hs :: L), hz, []⟩ := by
  induction j generalizing L with
  | zero =>
    show holdCfgH.run 1 ⟨5, L, hs, []⟩ = ⟨5, hs :: L, hz, []⟩
    rw [step_run 5 (by decide) (by decide) L hs [] 5 hs Dir.right d5_hs]
    simp [TM.move, hcfg_blank]
  | succ k ih =>
    show holdCfgH.run (k + 1 + 1) ⟨5, L, hs, hw :: List.replicate k hw⟩
      = ⟨5, List.replicate (k + 1) hw ++ (hs :: L), hz, []⟩
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add]
    rw [step_run 5 (by decide) (by decide) L hs (hw :: List.replicate k hw) 5 hs Dir.right d5_hs]
    rw [show holdCfgH.move 5 L hs (hw :: List.replicate k hw) Dir.right
      = ⟨5, hs :: L, hw, List.replicate k hw⟩ from by simp [TM.move]]
    rw [walkZ5 k (L := hs :: L)]
    rw [rep_cons_append k hw (hs :: L)]

/-- **一轮**（源侧还剩 `a ≥ 2` 个 `hw`，已抄 `k` 个）。 -/
theorem roundStep (a k : ℕ) (ha : 1 ≤ a) (L : List ΓH) :
    holdCfgH.run (4 * k + 7)
        ⟨4, List.replicate a hw ++ L, hw,
          List.replicate k ctxA ++ (hs :: List.replicate k hw)⟩
      = ⟨4, List.replicate (a - 1) hw ++ L, hw,
          List.replicate (k + 1) ctxA ++ (hs :: List.replicate (k + 1) hw)⟩ := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [show 4 * k + 7 = 1 + (k + 1 + (k + 1 + (1 + (k + 1 + (1 + (k + 1)))))) from by omega]
  rw [TM.run_add, st_mark, TM.run_add, walkR ctxA k d2_ctxA]
  rw [TM.run_add, walkZ2 k]
  rw [TM.run_add, st_write]
  rw [TM.run_add, walkL 3 hw k (by decide) (by decide) d3_ho]
  rw [TM.run_add, rep_head k ctxA (List.replicate (a' + 1) hw ++ L), st_wall3]
  rw [show List.replicate (a' + 1) hw ++ L = hw :: (List.replicate a' hw ++ L) from by
    rw [List.replicate_succ]; rfl]
  rw [walkL 4 ctxA k (by decide) (by decide) d4_ctxA]
  rw [show a' + 1 - 1 = a' from by omega]
  simp [rep_cons_append]

/-- **最后一轮**（源侧只剩一个 `hw`）：读完回到第一道墙。 -/
theorem roundLast (k : ℕ) (A0 : List ΓH) :
    holdCfgH.run (4 * k + 7)
        ⟨4, hs :: A0, hw, List.replicate k ctxA ++ (hs :: List.replicate k hw)⟩
      = ⟨4, A0, hs, List.replicate (k + 1) ctxA ++ (hs :: List.replicate (k + 1) hw)⟩ := by
  rw [show 4 * k + 7 = 1 + (k + 1 + (k + 1 + (1 + (k + 1 + (1 + (k + 1)))))) from by omega]
  rw [TM.run_add, st_mark, TM.run_add, walkR ctxA k d2_ctxA]
  rw [TM.run_add, walkZ2 k]
  rw [TM.run_add, st_write]
  rw [TM.run_add, walkL 3 hw k (by decide) (by decide) d3_ho]
  rw [TM.run_add, rep_head k ctxA (hs :: A0), st_wall3]
  rw [walkL 4 ctxA k (by decide) (by decide) d4_ctxA]
  simp [rep_cons_append]

/-! ## 5. 主循环 -/

/-- 跑 `k` 轮（`k ≤ n-1`，源串共 `n` 个 `hw`）。 -/
theorem loop_iter (n : ℕ) : ∀ (k : ℕ), k ≤ n - 1 → 0 < n → (L : List ΓH) →
    holdCfgH.run (2 * k ^ 2 + 5 * k)
        ⟨4, List.replicate (n - 1) hw ++ L, hw, [hs]⟩
      = ⟨4, List.replicate (n - 1 - k) hw ++ L, hw,
          List.replicate k ctxA ++ (hs :: List.replicate k hw)⟩
  | 0, _, _, L => by simp [TM.run]
  | k + 1, hk, hn, L => by
    have hsum : (2 * k ^ 2 + 5 * k) + (4 * k + 7) = 2 * (k + 1) ^ 2 + 5 * (k + 1) := by ring
    rw [← hsum, TM.run_add, loop_iter n k (by omega) hn L]
    have ha : 1 ≤ n - 1 - k := by omega
    rw [roundStep (n - 1 - k) k ha L]
    rw [show n - 1 - k - 1 = n - 1 - (k + 1) from by omega]

/-! ## 6. 收尾右行 -/

/-- 收尾：从第一道墙右行，把 `ctxA^n` 写回 `hw`，停在副本后第一格空白。 -/
theorem finish (n : ℕ) (A0 : List ΓH) :
    holdCfgH.run (2 * n + 3)
        ⟨4, A0, hs, List.replicate n ctxA ++ (hs :: List.replicate n hw)⟩
      = ⟨0, List.replicate n hw ++ (hs :: (List.replicate n hw ++ (hs :: A0))), hz, []⟩ := by
  cases n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    have h1 : holdCfgH.run 1 ⟨4, A0, hs, hs :: []⟩ = ⟨5, hs :: A0, hs, []⟩ := st_wall4 A0 hs []
    have h2 : holdCfgH.run 1 ⟨5, hs :: A0, hs, []⟩ = ⟨5, hs :: hs :: A0, hz, []⟩ := by
      rw [step_run 5 (by decide) (by decide) (hs :: A0) hs [] 5 hs Dir.right d5_hs]
      simp [TM.move, hcfg_blank]
    have h3 : holdCfgH.run 1 ⟨5, hs :: hs :: A0, hz, []⟩ = ⟨0, hs :: hs :: A0, hz, []⟩ :=
      st_acc _ _
    rw [show 2 * 0 + 3 = 1 + (1 + 1) from by omega, TM.run_add, h1, TM.run_add, h2, h3]
  | succ n' =>
    rw [show 2 * (n' + 1) + 3 = 1 + ((n' + 1) + ((n' + 2) + 1)) from by omega]
    rw [List.replicate_succ, List.cons_append]
    rw [TM.run_add, st_wall4]
    rw [TM.run_add, walkR5 n' (d := hs) (R := List.replicate (n' + 1) hw)]
    rw [TM.run_add, walkZ2_5 (n' + 1)]
    rw [st_acc]
    simp [rep_cons_append, List.append_assoc]

/-! ## 7. 主定理 -/

/-- 左带 ↔ 整带：`hw^n ++ hs :: hw^n ++ hs :: A.reverse` 就是整带的反向。 -/
theorem rev_tape (A : List ΓH) (n : ℕ) :
    (A ++ hs :: (List.replicate n hw ++ (hs :: List.replicate n hw))).reverse
      = List.replicate n hw ++ (hs :: (List.replicate n hw ++ (hs :: A.reverse))) := by
  simp [List.reverse_append, List.append_assoc]

/-- **配置搬运机规格**（`src = hw^n`，`n ≥ 1`）：`2n² + 7n + 4` 步，接受停机，
读头停在副本后第一格空白。 -/
theorem holdCfgH_spec_replicate (A : List ΓH) (n : ℕ) (hn : 1 ≤ n) :
    holdCfgH.run (2 * n ^ 2 + 7 * n + 4)
        ⟨3, (A ++ hs :: List.replicate n hw).reverse, hs, []⟩
      = ⟨0, (A ++ hs :: (List.replicate n hw ++ (hs :: List.replicate n hw))).reverse, hz, []⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrev : (A ++ hs :: List.replicate (m + 1) hw).reverse
      = List.replicate (m + 1) hw ++ (hs :: A.reverse) := by
    simp [List.reverse_append]
  have hsplit : List.replicate (m + 1) hw ++ (hs :: A.reverse)
      = hw :: (List.replicate m hw ++ (hs :: A.reverse)) := by
    rw [List.replicate_succ]
    rfl
  rw [hrev, hsplit]
  rw [show 2 * (m + 1) ^ 2 + 7 * (m + 1) + 4
      = 1 + ((2 * m ^ 2 + 5 * m) + ((4 * m + 7) + (2 * (m + 1) + 3))) from by ring]
  rw [TM.run_add, st_wall3]
  have hli := loop_iter (m + 1) m (by omega) (by omega) (hs :: A.reverse)
  rw [show m + 1 - 1 = m from by omega] at hli
  rw [TM.run_add, hli]
  rw [show m - m = 0 from by omega, List.replicate_zero, List.nil_append]
  rw [TM.run_add, roundLast m A.reverse]
  rw [finish (m + 1) A.reverse, rev_tape]

/-- 全是 `hw` 的串就是 `replicate`。 -/
theorem eq_replicate_ho (l : List ΓH) (h : ∀ c ∈ l, c = hw) :
    l = List.replicate l.length hw := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [ih (fun c hc => h c (List.mem_cons_of_mem a hc)),
      show a = hw from h a List.mem_cons_self]
    simp [List.replicate_succ]

/-- **配置搬运机主规格**。 -/
theorem holdCfgH_spec (A src : List ΓH) (hne : src ≠ []) (h : ∀ c ∈ src, c = hw) :
    holdCfgH.run (2 * src.length ^ 2 + 7 * src.length + 4)
        ⟨3, (A ++ hs :: src).reverse, hs, []⟩
      = ⟨0, (A ++ hs :: (src ++ (hs :: src))).reverse, hz, []⟩ := by
  have hl : src = List.replicate src.length hw := eq_replicate_ho src h
  have hn : 1 ≤ src.length := by
    cases src with
    | nil => exact absurd rfl hne
    | cons a t => simp
  rw [hl]
  simp only [List.length_replicate]
  exact holdCfgH_spec_replicate A src.length hn

#print axioms PvsNP.HoldCfgH.holdCfgH_spec

/-! ## 8. 两条 `decide` 实例 -/

/-- `src = [hw]`：13 步。 -/
example : holdCfgH.run 13 ⟨3, [hw, hs], hs, []⟩ = ⟨0, [hw, hs, hw, hs], hz, []⟩ := by
  decide

/-- `src = [hw, hw]`：26 步。 -/
example : holdCfgH.run 26 ⟨3, [hw, hw, hs], hs, []⟩
    = ⟨0, [hw, hw, hs, hw, hw, hs], hz, []⟩ := by
  decide

end HoldCfgH
end PvsNP
