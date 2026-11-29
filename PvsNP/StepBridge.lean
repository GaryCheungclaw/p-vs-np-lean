import PvsNP.SimLoopTM

/-!
# E2 · `hlink` 那一格的桥：`bridge`

## 这一棒补什么

E1 的 `LoopSpec` 把「`STEP` 的出口带子 = 下一趟入口带子」写成显式前提 `step_run`。
`NOTES_E1_SIMLOOP.md` §3/§4 与 `scratch/diff_E1.md` 把这道缝定位成「缺一台机器」。

本文件造那台机器 `bridge`（`PvsNP/StepBridge.lean`），并给出：

1. **入口 = `StepB.oneStepOut` 的带子 + 一格 `W` 宽的垫片**。关键实测事实：
   `oneStepOut` 的左文**已经是** `s :: L`、头**已经是** `o`（状态格在右文里），
   所以 `diff_E1` 里第 ④ 条（「左文状态格搬回右文」）**在这条路上是空的**，
   第 ③ 条（挪标记位）也是空的（`oneStepOut` 的末两格 `(a,false),(k,true)` 里，
   `(k,true)` 已经就是 `oneStepIn` 要的头格）。真正要干的只有两件：
   **把镜像格的值写成新状态**、**在格区尾部补一格**（写进布局预留的 `W` 格垫片，不动长度、不搬任何段）。
2. `bridge`（7 段）逐段 run/不停机，串成 `bridge_run` + 闭式步数 `bridgeSteps` + `bridge_noHalt`。
3. `bridge_hlink`：`bridge ▸ oneStep` 从第 `i` 趟出口走到第 `i+1` 趟入口（`LoopSpec.step_run` 的形状）。
4. `decide` 小实例真跑整段。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace StepBridge

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepB (Qone oneStep oneStepIn oneStepOut oneStepSteps)
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000

/-! ## 1. 三件通用机件

三台都只干「按符号走 / 按位置写」的活，状态只有「走了几步」「撞没撞 `s`」两件事，
所以 run 引理都是对**列表**归纳，不需要计数器算术。
-/

/-- **`navR`**：右走直到 `s`，再右走一步（停在 `s` 右边那一格，接受）。

状态：`0` 走 / `1` 接受 / `2` 拒绝。 -/
def navR : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 3) then
      (if g = s then ((1 : Fin 3), s, Dir.right) else ((0 : Fin 3), g, Dir.right))
    else (q, g, Dir.stay)

/-- **`navLstop`**：左走直到 `s`，停在 `s` 上（接受，不再动）。

状态：`0` 走 / `1` 接受 / `2` 拒绝。 -/
def navLstop : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 3) then
      (if g = s then ((1 : Fin 3), s, Dir.stay) else ((0 : Fin 3), g, Dir.left))
    else (q, g, Dir.stay)

/-- **`leftBy K`**：原地左走 `K` 步（不看符号），接受。

状态 = 已走步数；`K` 接受、`K+1` 拒绝。 -/
def leftBy (K : ℕ) : TM (Fin (K + 2)) ΓL where
  start := 0
  accept := ⟨K, by omega⟩
  reject := ⟨K + 1, by omega⟩
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if h : (q : ℕ) < K then (⟨q.val + 1, by omega⟩, g, Dir.left)
    else (q, g, Dir.stay)

/-- **`fillW W c`**：把头上开始的 `W` 格原地改写成 `c`（`|c| = W`），头停在第 `W+1` 格上。

状态 = 已写格数（也是当前格的序号）；写第 `i` 格用 `c[i]`（越界取 `o`，`|c| = W` 时用不到）。 -/
def fillW (W : ℕ) (c : List ΓL) : TM (Fin (W + 2)) ΓL where
  start := 0
  accept := ⟨W, by omega⟩
  reject := ⟨W + 1, by omega⟩
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if h : (q : ℕ) < W then (⟨q.val + 1, by omega⟩, c.getD q.val o, Dir.right)
    else (q, g, Dir.stay)

/-- **`fillL W c`**：左向版 —— 把头上 `W` 格改写成 `c`，**从右往左**写（带子读序是 `c.reverse`）。 -/
def fillL (W : ℕ) (c : List ΓL) : TM (Fin (W + 2)) ΓL where
  start := 0
  accept := ⟨W, by omega⟩
  reject := ⟨W + 1, by omega⟩
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if h : (q : ℕ) < W then (⟨q.val + 1, by omega⟩, c.getD q.val o, Dir.left)
    else (q, g, Dir.stay)

/-- 一步展开（从前端剥）：`run (k+1) c = run k (step c)`，`rfl` 级。 -/
theorem run_succ_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (k : ℕ) (c : Cfg Q Γ) :
    M.run (k + 1) c = M.run k (M.step c) := rfl

/-- `run 1 = step`（`rfl` 级）。 -/
theorem run_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

/-! ## 2. `navR` 的 run 引理 -/

theorem navR_accept : navR.accept = (1 : Fin 3) := rfl
theorem navR_start : navR.start = (0 : Fin 3) := rfl

/-- 非 `s` 符号上：原地写回、右走、状态不变。 -/
theorem navR_step_ns (L : List ΓL) (a b : ΓL) (ha : a ≠ s) (R : List ΓL) :
    navR.step ⟨(0 : Fin 3), L, a, b :: R⟩ = ⟨(0 : Fin 3), a :: L, b, R⟩ := by
  have hnot : ¬ navR.halted ⟨(0 : Fin 3), L, a, b :: R⟩ := by
    simp [TM.halted, navR]
  have hd : navR.δ (0 : Fin 3) a = ((0 : Fin 3), a, Dir.right) := by
    simp [navR, ha]
  rw [TM.step, if_neg hnot, hd]
  rfl

/-- 撞 `s`：写回 `s`、右走一步、进接受态。 -/
theorem navR_step_s (L : List ΓL) (b : ΓL) (R : List ΓL) :
    navR.step ⟨(0 : Fin 3), L, s, b :: R⟩ = ⟨(1 : Fin 3), s :: L, b, R⟩ := by
  have hnot : ¬ navR.halted ⟨(0 : Fin 3), L, s, b :: R⟩ := by
    simp [TM.halted, navR]
  have hd : navR.δ (0 : Fin 3) s = ((1 : Fin 3), s, Dir.right) := by
    simp [navR]
  rw [TM.step, if_neg hnot, hd]
  rfl

/-- 前缀里状态恒为 `0`。 -/
theorem navR_run0 (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ s) (L : List ΓL) (a b : ΓL)
    (ha : a ≠ s) (R : List ΓL) :
    navR.run (Xs.length + 1) ⟨(0 : Fin 3), L, a, Xs ++ s :: (b :: R)⟩
      = ⟨(0 : Fin 3), Xs.reverse ++ a :: L, s, b :: R⟩ := by
  induction Xs generalizing L a with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [run_one]
    exact navR_step_ns L a s ha (R := b :: R)
  | cons x Xs ih =>
    have hx : x ≠ s := hXs x (by simp)
    have hXs' : ∀ c ∈ Xs, c ≠ s := fun c hc => hXs c (by simp [hc])
    rw [show (x :: Xs).length + 1 = (Xs.length + 1) + 1 from by
      simp only [List.length_cons], run_succ_eq]
    rw [show (⟨(0 : Fin 3), L, a, (x :: Xs) ++ s :: (b :: R)⟩ : Cfg (Fin 3) ΓL)
      = ⟨(0 : Fin 3), L, a, x :: (Xs ++ s :: (b :: R))⟩ from rfl]
    rw [navR_step_ns L a x ha (R := Xs ++ s :: (b :: R)), ih hXs' (a :: L) x hx,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **`navR` 主定理**：`Xs` 里没有 `s` ⇒ `|Xs|+2` 步越过 `s`，落在 `s` 右边那一格。 -/
theorem navR_run (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ s) (L : List ΓL) (a b : ΓL)
    (ha : a ≠ s) (R : List ΓL) :
    navR.run (Xs.length + 2) ⟨(0 : Fin 3), L, a, Xs ++ s :: (b :: R)⟩
      = ⟨(1 : Fin 3), s :: (Xs.reverse ++ a :: L), b, R⟩ := by
  rw [show Xs.length + 2 = (Xs.length + 1) + 1 from rfl, TM.run_add,
    navR_run0 Xs hXs L a b ha R, run_one, navR_step_s]

/-- `navR` 前缀不停机：`|Xs|+2` 步之内不撞自己的两个出口。 -/
theorem navR_run_state (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ s) (L : List ΓL) (a b : ΓL)
    (ha : a ≠ s) (R : List ΓL) (i : ℕ) (hi : i < Xs.length + 2) :
    (navR.run i ⟨(0 : Fin 3), L, a, Xs ++ s :: (b :: R)⟩).state ≠ (1 : Fin 3) ∧
    (navR.run i ⟨(0 : Fin 3), L, a, Xs ++ s :: (b :: R)⟩).state ≠ (2 : Fin 3) := by
  have h0 : (navR.run (Xs.length + 1) ⟨(0 : Fin 3), L, a, Xs ++ s :: (b :: R)⟩).state
      = (0 : Fin 3) := by
    rw [navR_run0 Xs hXs L a b ha R]
  have hle : i ≤ Xs.length + 1 := by omega
  obtain ⟨d, hd⟩ : ∃ d, Xs.length + 1 = i + d := ⟨Xs.length + 1 - i, by omega⟩
  rw [hd, TM.run_add] at h0
  exact ⟨fun h => by
      have hh : navR.halted (navR.run i ⟨(0 : Fin 3), L, a, Xs ++ s :: (b :: R)⟩) := Or.inl h
      rw [TM.run_of_halted navR hh d, h] at h0
      exact absurd h0 (by decide),
    fun h => by
      have hh : navR.halted (navR.run i ⟨(0 : Fin 3), L, a, Xs ++ s :: (b :: R)⟩) := Or.inr h
      rw [TM.run_of_halted navR hh d, h] at h0
      exact absurd h0 (by decide)⟩


/-! ## 3. `navRstop`：右走停在 `s` 上 -/

def navRstop : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 3) then
      (if g = s then ((1 : Fin 3), s, Dir.stay) else ((0 : Fin 3), g, Dir.right))
    else (q, g, Dir.stay)

theorem navRstop_step_ns (L : List ΓL) (b a : ΓL) (hb : b ≠ s) (R : List ΓL) :
    navRstop.step ⟨(0 : Fin 3), L, b, a :: R⟩ = ⟨(0 : Fin 3), b :: L, a, R⟩ := by
  have hnot : ¬ navRstop.halted ⟨(0 : Fin 3), L, b, a :: R⟩ := by simp [TM.halted, navRstop]
  have hd : navRstop.δ (0 : Fin 3) b = ((0 : Fin 3), b, Dir.right) := by simp [navRstop, hb]
  rw [TM.step, if_neg hnot, hd]
  rfl

theorem navRstop_step_s (L : List ΓL) (R : List ΓL) :
    navRstop.step ⟨(0 : Fin 3), L, s, R⟩ = ⟨(1 : Fin 3), L, s, R⟩ := by
  have hnot : ¬ navRstop.halted ⟨(0 : Fin 3), L, s, R⟩ := by simp [TM.halted, navRstop]
  have hd : navRstop.δ (0 : Fin 3) s = ((1 : Fin 3), s, Dir.stay) := by simp [navRstop]
  rw [TM.step, if_neg hnot, hd]
  rfl

theorem navRstop_run0 (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ s) (L : List ΓL) (b : ΓL)
    (hb : b ≠ s) (R : List ΓL) :
    navRstop.run (Xs.length + 1) ⟨(0 : Fin 3), L, b, Xs ++ s :: R⟩
      = ⟨(0 : Fin 3), Xs.reverse ++ b :: L, s, R⟩ := by
  induction Xs generalizing L b with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, List.nil_append]
    show navRstop.run 1 ⟨(0 : Fin 3), L, b, s :: R⟩ = ⟨(0 : Fin 3), b :: L, s, R⟩
    rw [run_one, navRstop_step_ns L b s hb (R := R)]
  | cons x Xs ih =>
    have hx : x ≠ s := hXs x (by simp)
    have hXs' : ∀ c ∈ Xs, c ≠ s := fun c hc => hXs c (by simp [hc])
    rw [show (x :: Xs).length + 1 = (Xs.length + 1) + 1 from by simp only [List.length_cons], run_succ_eq]
    simp only [List.cons_append]
    rw [navRstop_step_ns L b x hb (R := Xs ++ s :: R), ih hXs' (b :: L) x hx,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **`navRstop` 主定理**：右走 `|Xs|+2` 步停在 `s` 上（接受）。 -/
theorem navRstop_run (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ s) (L : List ΓL) (b : ΓL)
    (hb : b ≠ s) (R : List ΓL) :
    navRstop.run (Xs.length + 2) ⟨(0 : Fin 3), L, b, Xs ++ s :: R⟩
      = ⟨(1 : Fin 3), Xs.reverse ++ b :: L, s, R⟩ := by
  rw [show Xs.length + 2 = (Xs.length + 1) + 1 from rfl, TM.run_add,
    navRstop_run0 Xs hXs L b hb R, run_one, navRstop_step_s]

theorem navRstop_run_state (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ s) (L : List ΓL) (b : ΓL)
    (hb : b ≠ s) (R : List ΓL) (i : ℕ) (hi : i < Xs.length + 2) :
    (navRstop.run i ⟨(0 : Fin 3), L, b, Xs ++ s :: R⟩).state ≠ (1 : Fin 3) ∧
    (navRstop.run i ⟨(0 : Fin 3), L, b, Xs ++ s :: R⟩).state ≠ (2 : Fin 3) := by
  have h0 : (navRstop.run (Xs.length + 1) ⟨(0 : Fin 3), L, b, Xs ++ s :: R⟩).state
      = (0 : Fin 3) := by rw [navRstop_run0 Xs hXs L b hb R]
  have hle : i ≤ Xs.length + 1 := by omega
  obtain ⟨d, hd⟩ : ∃ d, Xs.length + 1 = i + d := ⟨Xs.length + 1 - i, by omega⟩
  rw [hd, TM.run_add] at h0
  exact ⟨fun h => by
      have hh : navRstop.halted (navRstop.run i ⟨(0 : Fin 3), L, b, Xs ++ s :: R⟩) := Or.inl h
      rw [TM.run_of_halted navRstop hh d, h] at h0
      exact absurd h0 (by decide),
    fun h => by
      have hh : navRstop.halted (navRstop.run i ⟨(0 : Fin 3), L, b, Xs ++ s :: R⟩) := Or.inr h
      rw [TM.run_of_halted navRstop hh d, h] at h0
      exact absurd h0 (by decide)⟩

/-! ## 4. `navLpass`（左走撞 `s` 再左一步）/ `navLthenR`（左走撞 `s` 再右一步） -/

/-- 左走直到 `s`，再左走一步（跨过 `s`，落在它左边那一格）。 -/
def navLpass : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 3) then
      (if g = s then ((1 : Fin 3), s, Dir.left) else ((0 : Fin 3), g, Dir.left))
    else (q, g, Dir.stay)

/-- 左走直到 `s`，再右走一步（停在 `s` 右边那一格）。 -/
def navLthenR : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 3) then
      (if g = s then ((1 : Fin 3), s, Dir.right) else ((0 : Fin 3), g, Dir.left))
    else (q, g, Dir.stay)

theorem navLpass_step_ns (L : List ΓL) (a b : ΓL) (hb : b ≠ s) (R : List ΓL) :
    navLpass.step ⟨(0 : Fin 3), a :: L, b, R⟩ = ⟨(0 : Fin 3), L, a, b :: R⟩ := by
  have hnot : ¬ navLpass.halted ⟨(0 : Fin 3), a :: L, b, R⟩ := by simp [TM.halted, navLpass]
  have hd : navLpass.δ (0 : Fin 3) b = ((0 : Fin 3), b, Dir.left) := by simp [navLpass, hb]
  rw [TM.step, if_neg hnot, hd]
  rfl

theorem navLpass_step_s (L : List ΓL) (y : ΓL) (R : List ΓL) :
    navLpass.step ⟨(0 : Fin 3), y :: L, s, R⟩ = ⟨(1 : Fin 3), L, y, s :: R⟩ := by
  have hnot : ¬ navLpass.halted ⟨(0 : Fin 3), y :: L, s, R⟩ := by simp [TM.halted, navLpass]
  have hd : navLpass.δ (0 : Fin 3) s = ((1 : Fin 3), s, Dir.left) := by simp [navLpass]
  rw [TM.step, if_neg hnot, hd]
  rfl

theorem navLthenR_step_ns (L : List ΓL) (a b : ΓL) (hb : b ≠ s) (R : List ΓL) :
    navLthenR.step ⟨(0 : Fin 3), a :: L, b, R⟩ = ⟨(0 : Fin 3), L, a, b :: R⟩ := by
  have hnot : ¬ navLthenR.halted ⟨(0 : Fin 3), a :: L, b, R⟩ := by simp [TM.halted, navLthenR]
  have hd : navLthenR.δ (0 : Fin 3) b = ((0 : Fin 3), b, Dir.left) := by simp [navLthenR, hb]
  rw [TM.step, if_neg hnot, hd]
  rfl

theorem navLthenR_step_s (L : List ΓL) (b : ΓL) (R : List ΓL) :
    navLthenR.step ⟨(0 : Fin 3), L, s, b :: R⟩ = ⟨(1 : Fin 3), s :: L, b, R⟩ := by
  have hnot : ¬ navLthenR.halted ⟨(0 : Fin 3), L, s, b :: R⟩ := by simp [TM.halted, navLthenR]
  have hd : navLthenR.δ (0 : Fin 3) s = ((1 : Fin 3), s, Dir.right) := by simp [navLthenR]
  rw [TM.step, if_neg hnot, hd]
  rfl

/-- `navLpass` 前缀：走 `|Xs|+1` 步后站在 `s` 上（状态仍 `0`）。 -/
theorem navLpass_run0 (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ s) (Ys : List ΓL) (y : ΓL)
    (a : ΓL) (ha : a ≠ s) (R : List ΓL) :
    navLpass.run (Xs.length + 1) ⟨(0 : Fin 3), Xs ++ s :: (y :: Ys), a, R⟩
      = ⟨(0 : Fin 3), y :: Ys, s, Xs.reverse ++ a :: R⟩ := by
  induction Xs generalizing a R with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    show navLpass.run 1 ⟨(0 : Fin 3), s :: (y :: Ys), a, R⟩ = ⟨(0 : Fin 3), y :: Ys, s, a :: R⟩
    rw [run_one, navLpass_step_ns (y :: Ys) s a ha (R := R)]
  | cons x Xs ih =>
    have hx : x ≠ s := hXs x (by simp)
    have hXs' : ∀ c ∈ Xs, c ≠ s := fun c hc => hXs c (by simp [hc])
    rw [show (x :: Xs).length + 1 = (Xs.length + 1) + 1 from by simp only [List.length_cons], run_succ_eq]
    rw [show navLpass.step ⟨(0 : Fin 3), x :: Xs ++ s :: (y :: Ys), a, R⟩
        = ⟨(0 : Fin 3), Xs ++ s :: (y :: Ys), x, a :: R⟩ from
        navLpass_step_ns (Xs ++ s :: (y :: Ys)) x a ha (R := R),
      ih hXs' x hx (a :: R)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **`navLpass` 主定理**：左走 `|Xs|+2` 步跨过 `s`，落在 `s` 左边那一格。 -/
theorem navLpass_run (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ s) (Ys : List ΓL) (y : ΓL)
    (a : ΓL) (ha : a ≠ s) (R : List ΓL) :
    navLpass.run (Xs.length + 2) ⟨(0 : Fin 3), Xs ++ s :: (y :: Ys), a, R⟩
      = ⟨(1 : Fin 3), Ys, y, s :: (Xs.reverse ++ a :: R)⟩ := by
  rw [show Xs.length + 2 = (Xs.length + 1) + 1 from rfl, TM.run_add,
    navLpass_run0 Xs hXs Ys y a ha R, run_one, navLpass_step_s]

theorem navLpass_run_state (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ s) (Ys : List ΓL) (y : ΓL)
    (a : ΓL) (ha : a ≠ s) (R : List ΓL) (i : ℕ) (hi : i < Xs.length + 2) :
    (navLpass.run i ⟨(0 : Fin 3), Xs ++ s :: (y :: Ys), a, R⟩).state ≠ (1 : Fin 3) ∧
    (navLpass.run i ⟨(0 : Fin 3), Xs ++ s :: (y :: Ys), a, R⟩).state ≠ (2 : Fin 3) := by
  have h0 : (navLpass.run (Xs.length + 1) ⟨(0 : Fin 3), Xs ++ s :: (y :: Ys), a, R⟩).state
      = (0 : Fin 3) := by rw [navLpass_run0 Xs hXs Ys y a ha R]
  have hle : i ≤ Xs.length + 1 := by omega
  obtain ⟨d, hd⟩ : ∃ d, Xs.length + 1 = i + d := ⟨Xs.length + 1 - i, by omega⟩
  rw [hd, TM.run_add] at h0
  exact ⟨fun h => by
      have hh : navLpass.halted (navLpass.run i ⟨(0 : Fin 3), Xs ++ s :: (y :: Ys), a, R⟩) := Or.inl h
      rw [TM.run_of_halted navLpass hh d, h] at h0
      exact absurd h0 (by decide),
    fun h => by
      have hh : navLpass.halted (navLpass.run i ⟨(0 : Fin 3), Xs ++ s :: (y :: Ys), a, R⟩) := Or.inr h
      rw [TM.run_of_halted navLpass hh d, h] at h0
      exact absurd h0 (by decide)⟩

/-- `navLthenR` 前缀：走 `|Ys|+2` 步后站在 `s` 上（状态仍 `0`）。 -/
theorem navLthenR_run0 (Ys : List ΓL) (hYs : ∀ c ∈ Ys, c ≠ s) (t : ΓL) (ht : t ≠ s)
    (L : List ΓL) (a : ΓL) (ha : a ≠ s) (R : List ΓL) :
    navLthenR.run (Ys.length + 2) ⟨(0 : Fin 3), Ys ++ t :: (s :: L), a, R⟩
      = ⟨(0 : Fin 3), L, s, t :: (Ys.reverse ++ a :: R)⟩ := by
  induction Ys generalizing a R with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    show navLthenR.run (1 + 1) ⟨(0 : Fin 3), t :: (s :: L), a, R⟩ = ⟨(0 : Fin 3), L, s, t :: a :: R⟩
    rw [TM.run_add, run_one, run_one,
      navLthenR_step_ns (s :: L) t a ha (R := R),
      navLthenR_step_ns L s t ht (R := a :: R)]
  | cons y Ys ih =>
    have hy : y ≠ s := hYs y (by simp)
    have hYs' : ∀ c ∈ Ys, c ≠ s := fun c hc => hYs c (by simp [hc])
    rw [show (y :: Ys).length + 2 = (Ys.length + 2) + 1 from by simp only [List.length_cons], run_succ_eq]
    rw [show navLthenR.step ⟨(0 : Fin 3), y :: Ys ++ t :: (s :: L), a, R⟩
        = ⟨(0 : Fin 3), Ys ++ t :: (s :: L), y, a :: R⟩ from
        navLthenR_step_ns (Ys ++ t :: (s :: L)) y a ha (R := R),
      ih hYs' y hy (a :: R)]
    simp only [List.reverse_cons, List.singleton_append, List.append_assoc]

/-- **`navLthenR` 主定理**：左走 `|Ys|+3` 步，跨过 `s` 回到 `s` 右边那一格。 -/
theorem navLthenR_run (Ys : List ΓL) (hYs : ∀ c ∈ Ys, c ≠ s) (t : ΓL) (ht : t ≠ s)
    (L : List ΓL) (a : ΓL) (ha : a ≠ s) (R : List ΓL) :
    navLthenR.run (Ys.length + 3) ⟨(0 : Fin 3), Ys ++ t :: (s :: L), a, R⟩
      = ⟨(1 : Fin 3), s :: L, t, Ys.reverse ++ a :: R⟩ := by
  rw [show Ys.length + 3 = (Ys.length + 2) + 1 from rfl, TM.run_add,
    navLthenR_run0 Ys hYs t ht L a ha R, run_one, navLthenR_step_s]

theorem navLthenR_run_state (Ys : List ΓL) (hYs : ∀ c ∈ Ys, c ≠ s) (t : ΓL) (ht : t ≠ s)
    (L : List ΓL) (a : ΓL) (ha : a ≠ s) (R : List ΓL) (i : ℕ) (hi : i < Ys.length + 3) :
    (navLthenR.run i ⟨(0 : Fin 3), Ys ++ t :: (s :: L), a, R⟩).state ≠ (1 : Fin 3) ∧
    (navLthenR.run i ⟨(0 : Fin 3), Ys ++ t :: (s :: L), a, R⟩).state ≠ (2 : Fin 3) := by
  rcases Nat.lt_or_ge i (Ys.length + 2) with hlt | hge
  · have h0 : (navLthenR.run (Ys.length + 2)
        ⟨(0 : Fin 3), Ys ++ t :: (s :: L), a, R⟩).state = (0 : Fin 3) := by
      rw [navLthenR_run0 Ys hYs t ht L a ha R]
    have hle : i ≤ Ys.length + 2 := by omega
    obtain ⟨d, hd⟩ : ∃ d, Ys.length + 2 = i + d := ⟨Ys.length + 2 - i, by omega⟩
    rw [hd, TM.run_add] at h0
    exact ⟨fun h => by
        have hh : navLthenR.halted (navLthenR.run i ⟨(0 : Fin 3), Ys ++ t :: (s :: L), a, R⟩) := Or.inl h
        rw [TM.run_of_halted navLthenR hh d, h] at h0
        exact absurd h0 (by decide),
      fun h => by
        have hh : navLthenR.halted (navLthenR.run i ⟨(0 : Fin 3), Ys ++ t :: (s :: L), a, R⟩) := Or.inr h
        rw [TM.run_of_halted navLthenR hh d, h] at h0
        exact absurd h0 (by decide)⟩
  · have hi' : i = Ys.length + 2 := by omega
    rw [hi', navLthenR_run0 Ys hYs t ht L a ha R]
    exact ⟨by simp, by simp⟩

/-! ## 5b. `take`/`getD` 粘合 + 两条定宽改写的整趟定理 -/

/-- 逐格改写的前缀粘合：`k < |c|` 时 `(c.take (k+1)).reverse = c[k] :: (c.take k).reverse`。 -/
theorem take_succ_reverse (c : List ΓL) (k : ℕ) (hk : k < c.length) :
    c.getD k o :: (c.take k).reverse = (c.take (k + 1)).reverse := by
  induction c generalizing k with
  | nil => simp at hk
  | cons c0 c' ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < c'.length := by simpa using hk
      simp only [List.getD_cons_succ, List.take_succ_cons, List.reverse_cons]
      rw [← List.cons_append, ih k hk']

/-- 同上的**任意默认值**版（`k < |c|` 时默认值根本用不到）。 -/
theorem take_succ_reverse_d (c : List ΓL) (k : ℕ) (hk : k < c.length) (d : ΓL) :
    c.getD k d :: (c.take k).reverse = (c.take (k + 1)).reverse := by
  induction c generalizing k with
  | nil => simp at hk
  | cons c0 c' ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k < c'.length := by simpa using hk
      simp only [List.getD_cons_succ, List.take_succ_cons, List.reverse_cons]
      rw [← List.cons_append, ih k hk']

/-! ## 5a. `rightBy K`：不看符号原地右走 `K` 步（`leftBy` 的镜像）

`bridge` 的每一段导航都是「跳过一段**定长**区」（状态格 `W` 格、`A` 的 `W*|A|` 格、
标记格 `W` 格），所以要有计数式右走机。 -/

def rightBy (K : ℕ) : TM (Fin (K + 2)) ΓL where
  start := 0
  accept := ⟨K, by omega⟩
  reject := ⟨K + 1, by omega⟩
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if h : (q : ℕ) < K then (⟨q.val + 1, by omega⟩, g, Dir.right)
    else (q, g, Dir.stay)

theorem rightBy_not_halted (K : ℕ) (q : Fin (K + 2)) (hq : (q : ℕ) < K)
    (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ¬ (rightBy K).halted ⟨q, L, a, R⟩ := by
  intro h
  simp only [TM.halted, rightBy] at h
  rcases h with h | h
  · have h2 := congrArg Fin.val h; simp only at h2; omega
  · have h2 := congrArg Fin.val h; simp only at h2; omega

theorem rightBy_delta (K : ℕ) (q : Fin (K + 2)) (hq : (q : ℕ) < K) (a : ΓL) :
    (rightBy K).δ q a = (⟨q.val + 1, by omega⟩, a, Dir.right) := by
  simp only [rightBy, dif_pos hq]

theorem rightBy_step (K : ℕ) (q : Fin (K + 2)) (hq : (q : ℕ) < K)
    (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (rightBy K).step ⟨q, L, a, b :: R⟩
      = ⟨⟨q.val + 1, by omega⟩, a :: L, b, R⟩ := by
  simp only [TM.step, if_neg (rightBy_not_halted K q hq L a (b :: R)),
    rightBy_delta K q hq a, TM.move]

theorem rightBy_step_all (K : ℕ) (q : Fin (K + 2)) (hq : (q : ℕ) < K)
    (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ((rightBy K).step ⟨q, L, a, R⟩).state.val = q.val + 1 := by
  simp only [TM.step, if_neg (rightBy_not_halted K q hq L a R), rightBy_delta K q hq a, TM.move]
  cases R with
  | nil => rfl
  | cons b R => rfl

/-- 配置相等的组装器（四个字段分证）。 -/
theorem cfg_mk_eq {Q Γ : Type} {c1 c2 : Cfg Q Γ} (h1 : c1.state = c2.state)
    (h2 : c1.left = c2.left) (h3 : c1.head = c2.head) (h4 : c1.right = c2.right) :
    c1 = c2 := by
  cases c1; cases c2; simp_all

theorem rightBy_run_left (K : ℕ) :
    ∀ (i : ℕ) (q : Fin (K + 2)) (L : List ΓL) (a : ΓL) (R : List ΓL),
      q.val + i ≤ K → i ≤ R.length →
      ((rightBy K).run i ⟨q, L, a, R⟩).left = ((a :: R).take i).reverse ++ L := by
  intro i
  induction i with
  | zero => intro q L a R _ _; rfl
  | succ i ih =>
    intro q L a R hq hR
    cases R with
    | nil => simp at hR
    | cons b R' =>
      have h1 : i ≤ R'.length := by simp only [List.length_cons] at hR; omega
      rw [run_succ_eq, rightBy_step K q (by omega) L a b R',
        ih ⟨q.val + 1, by omega⟩ (a :: L) b R' (by simp only [Fin.val_mk]; omega) h1]
      simp only [Fin.val_mk, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]

theorem rightBy_run_head (K : ℕ) :
    ∀ (i : ℕ) (q : Fin (K + 2)) (L : List ΓL) (a : ΓL) (R : List ΓL),
      q.val + i ≤ K → i ≤ R.length →
      ((rightBy K).run i ⟨q, L, a, R⟩).head = (a :: R).getD i z := by
  intro i
  induction i with
  | zero => intro q L a R _ _; rfl
  | succ i ih =>
    intro q L a R hq hR
    cases R with
    | nil => simp at hR
    | cons b R' =>
      have h1 : i ≤ R'.length := by simp only [List.length_cons] at hR; omega
      rw [run_succ_eq, rightBy_step K q (by omega) L a b R',
        ih ⟨q.val + 1, by omega⟩ (a :: L) b R' (by simp only [Fin.val_mk]; omega) h1]
      simp only [Fin.val_mk, List.getD_cons_succ]

theorem rightBy_run_right (K : ℕ) :
    ∀ (i : ℕ) (q : Fin (K + 2)) (L : List ΓL) (a : ΓL) (R : List ΓL),
      q.val + i ≤ K → i ≤ R.length →
      ((rightBy K).run i ⟨q, L, a, R⟩).right = (a :: R).drop (i + 1) := by
  intro i
  induction i with
  | zero => intro q L a R _ _; rfl
  | succ i ih =>
    intro q L a R hq hR
    cases R with
    | nil => simp at hR
    | cons b R' =>
      have h1 : i ≤ R'.length := by simp only [List.length_cons] at hR; omega
      rw [run_succ_eq, rightBy_step K q (by omega) L a b R',
        ih ⟨q.val + 1, by omega⟩ (a :: L) b R' (by simp only [Fin.val_mk]; omega) h1]
      simp only [Fin.val_mk, List.drop_succ_cons]

theorem rightBy_run_state_val (K : ℕ) :
    ∀ (i : ℕ) (q : Fin (K + 2)) (L : List ΓL) (a : ΓL) (R : List ΓL),
      q.val + i ≤ K → ((rightBy K).run i ⟨q, L, a, R⟩).state.val = q.val + i := by
  intro i
  induction i with
  | zero => intro q L a R _; show q.val = q.val + 0; omega
  | succ i ih =>
    intro q L a R h
    have hq : (q : ℕ) < K := by omega
    have h2 := rightBy_step_all K q hq L a R
    rw [run_succ_eq]
    generalize hstep : (rightBy K).step ⟨q, L, a, R⟩ = c1 at h2 ⊢
    have hc1 : c1.state.val = q.val + 1 := h2
    rw [show q.val + (i + 1) = c1.state.val + i from by omega]
    exact ih c1.state c1.left c1.head c1.right (by omega)

/-- **`rightBy` 主定理**：头在 `a`、右侧还有 `i` 格可走 ⇒ `i` 步后左文 = 走过的反序、
头 = 第 `i+1` 个符号。 -/
theorem rightBy_run (K : ℕ) (i : ℕ) (q : Fin (K + 2)) (L : List ΓL) (a : ΓL) (R : List ΓL)
    (hq : q.val + i ≤ K) (hR : i ≤ R.length) :
    (rightBy K).run i ⟨q, L, a, R⟩
      = ⟨⟨q.val + i, by omega⟩, ((a :: R).take i).reverse ++ L,
          (a :: R).getD i z, (a :: R).drop (i + 1)⟩ := by
  refine cfg_mk_eq ?_ ?_ ?_ ?_
  · exact Fin.ext (rightBy_run_state_val K i q L a R hq)
  · exact rightBy_run_left K i q L a R hq hR
  · exact rightBy_run_head K i q L a R hq hR
  · exact rightBy_run_right K i q L a R hq hR

/-- `rightBy K` 在前 `K` 步里不停机（状态 = 已走步数）。 -/
theorem rightBy_run_state (K : ℕ) (i : ℕ) (hi : i < K) (L : List ΓL) (a : ΓL)
    (R : List ΓL) :
    ((rightBy K).run i ⟨(0 : Fin (K + 2)), L, a, R⟩).state ≠ (rightBy K).accept ∧
    ((rightBy K).run i ⟨(0 : Fin (K + 2)), L, a, R⟩).state ≠ (rightBy K).reject := by
  have hst : ((rightBy K).run i ⟨(0 : Fin (K + 2)), L, a, R⟩).state.val = i := by
    simpa using rightBy_run_state_val K i 0 L a R (by simpa using hi.le)
  constructor
  · intro h
    have hc : (rightBy K).accept.val = K := rfl
    rw [h, hc] at hst; omega
  · intro h
    have hc : (rightBy K).reject.val = K + 1 := rfl
    rw [h, hc] at hst; omega

open List in
set_option maxRecDepth 100000 in
/-- `#eval` 小例：`rightBy 2` 在 `[o, x, w]` 上前进 2 格。 -/
example : (rightBy 2).run 2 ⟨(0 : Fin 4), [], o, [x, w]⟩
    = ⟨(2 : Fin 4), [x, o], w, []⟩ := by decide

/-! ## 5c. 格区拼接：「补一格」的列表层恒等式

`bridge` 的出口相对入口只多一格 `(k', false)`：格区串 = 旧格区串 ++ `encCellW W k'`。
这两条把这一点钉死在 `encCellsW` / `encCfgW` 上（`bridge` 的 post-condition 直接引用）。 -/

theorem encCellsW_append_cell (W : ℕ) (vs : List (ℕ × Bool)) (v : ℕ) :
    encCellsW W (vs ++ [(v, false)]) = encCellsW W vs ++ encCellW W v := by
  induction vs with
  | nil => simp [encCellsW]
  | cons p t ih =>
    obtain ⟨n, h⟩ := p
    cases h <;> simp [encCellsW, ih, List.append_assoc]

theorem encCfgW_append_cell (W q v : ℕ) (vs : List (ℕ × Bool)) :
    encCfgW W q (vs ++ [(v, false)]) = encCfgW W q vs ++ encCellW W v := by
  simp only [encCfgW, encCellsW_append_cell, List.cons_append, List.append_assoc]

/-- 带首符号剥掉后的版本（出口两边都是 `.tail` 形状时用）。 -/
theorem encCfgW_tail_append_cell (W q v : ℕ) (vs : List (ℕ × Bool)) :
    (encCfgW W q (vs ++ [(v, false)])).tail = (encCfgW W q vs).tail ++ encCellW W v := by
  rw [encCfgW_append_cell]
  simp only [encCfgW, List.cons_append]
  cases h : encCellW W q with
  | nil => simp
  | cons c cs => simp

theorem fillW_not_halted (W : ℕ) (c : List ΓL) (q : Fin (W + 2)) (hq : (q : ℕ) < W)
    (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ¬ (fillW W c).halted ⟨q, L, a, R⟩ := by
  intro h
  simp only [TM.halted, fillW] at h
  rcases h with h | h
  · have h2 := congrArg Fin.val h; simp only at h2; omega
  · have h2 := congrArg Fin.val h; simp only at h2; omega

theorem fillL_not_halted (W : ℕ) (c : List ΓL) (q : Fin (W + 2)) (hq : (q : ℕ) < W)
    (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ¬ (fillL W c).halted ⟨q, L, a, R⟩ := by
  intro h
  simp only [TM.halted, fillL] at h
  rcases h with h | h
  · have h2 := congrArg Fin.val h; simp only at h2; omega
  · have h2 := congrArg Fin.val h; simp only at h2; omega

theorem fillW_delta (W : ℕ) (c : List ΓL) (q : Fin (W + 2)) (hq : (q : ℕ) < W) (a : ΓL) :
    (fillW W c).δ q a = (⟨q.val + 1, by omega⟩, c.getD q.val o, Dir.right) := by
  simp only [fillW, dif_pos hq]

theorem fillL_delta (W : ℕ) (c : List ΓL) (q : Fin (W + 2)) (hq : (q : ℕ) < W) (a : ΓL) :
    (fillL W c).δ q a = (⟨q.val + 1, by omega⟩, c.getD q.val o, Dir.left) := by
  simp only [fillL, dif_pos hq]

theorem fillW_step (W : ℕ) (c : List ΓL) (q : Fin (W + 2)) (hq : (q : ℕ) < W)
    (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (fillW W c).step ⟨q, L, a, b :: R⟩
      = ⟨⟨q.val + 1, by omega⟩, c.getD q.val o :: L, b, R⟩ := by
  simp only [TM.step, if_neg (fillW_not_halted W c q hq L a (b :: R)),
    fillW_delta W c q hq a, TM.move]

theorem fillW_step_all (W : ℕ) (c : List ΓL) (q : Fin (W + 2)) (hq : (q : ℕ) < W)
    (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ((fillW W c).step ⟨q, L, a, R⟩).state.val = q.val + 1 := by
  simp only [TM.step, if_neg (fillW_not_halted W c q hq L a R),
    fillW_delta W c q hq a, TM.move]
  cases R with
  | nil => rfl
  | cons b R => rfl

theorem fillL_step (W : ℕ) (c : List ΓL) (q : Fin (W + 2)) (hq : (q : ℕ) < W)
    (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (fillL W c).step ⟨q, a :: L, b, R⟩
      = ⟨⟨q.val + 1, by omega⟩, L, a, c.getD q.val o :: R⟩ := by
  simp only [TM.step, if_neg (fillL_not_halted W c q hq (a :: L) b R),
    fillL_delta W c q hq b, TM.move]

theorem fillL_step_all (W : ℕ) (c : List ΓL) (q : Fin (W + 2)) (hq : (q : ℕ) < W)
    (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ((fillL W c).step ⟨q, L, a, R⟩).state.val = q.val + 1 := by
  simp only [TM.step, if_neg (fillL_not_halted W c q hq L a R),
    fillL_delta W c q hq a, TM.move]
  cases L with
  | nil => rfl
  | cons b L => rfl

theorem fillW_state_ge (W : ℕ) (c : List ΓL) :
    ∀ (i : ℕ) (q : Fin (W + 2)) (L : List ΓL) (a : ΓL) (R : List ΓL),
      q.val + i ≤ W → ((fillW W c).run i ⟨q, L, a, R⟩).state.val = q.val + i := by
  intro i
  induction i with
  | zero => intro q L a R _; show q.val = q.val + 0; omega
  | succ i ih =>
    intro q L a R h
    have hq : (q : ℕ) < W := by omega
    have h2 := fillW_step_all W c q hq L a R
    rw [run_succ_eq]
    generalize hstep : (fillW W c).step ⟨q, L, a, R⟩ = c1 at h2 ⊢
    have hc1 : c1.state.val = q.val + 1 := h2
    rw [show q.val + (i + 1) = c1.state.val + i from by omega]
    exact ih c1.state c1.left c1.head c1.right (by omega)

theorem fillL_state_ge (W : ℕ) (c : List ΓL) :
    ∀ (i : ℕ) (q : Fin (W + 2)) (L : List ΓL) (a : ΓL) (R : List ΓL),
      q.val + i ≤ W → ((fillL W c).run i ⟨q, L, a, R⟩).state.val = q.val + i := by
  intro i
  induction i with
  | zero => intro q L a R _; show q.val = q.val + 0; omega
  | succ i ih =>
    intro q L a R h
    have hq : (q : ℕ) < W := by omega
    have h2 := fillL_step_all W c q hq L a R
    rw [run_succ_eq]
    generalize hstep : (fillL W c).step ⟨q, L, a, R⟩ = c1 at h2 ⊢
    have hc1 : c1.state.val = q.val + 1 := h2
    rw [show q.val + (i + 1) = c1.state.val + i from by omega]
    exact ih c1.state c1.left c1.head c1.right (by omega)

theorem fillW_run_state (W : ℕ) (c : List ΓL) (i : ℕ) (hi : i < W)
    (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ((fillW W c).run i ⟨(0 : Fin (W + 2)), L, a, R⟩).state ≠ (fillW W c).accept ∧
    ((fillW W c).run i ⟨(0 : Fin (W + 2)), L, a, R⟩).state ≠ (fillW W c).reject := by
  have hst : ((fillW W c).run i ⟨(0 : Fin (W + 2)), L, a, R⟩).state.val = i := by
    simpa using fillW_state_ge W c i 0 L a R (by simpa using hi.le)
  constructor
  · intro h
    have hc : (fillW W c).accept.val = W := rfl
    rw [h, hc] at hst; omega
  · intro h
    have hc : (fillW W c).reject.val = W + 1 := rfl
    rw [h, hc] at hst; omega

theorem fillL_run_state (W : ℕ) (c : List ΓL) (i : ℕ) (hi : i < W)
    (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ((fillL W c).run i ⟨(0 : Fin (W + 2)), L, a, R⟩).state ≠ (fillL W c).accept ∧
    ((fillL W c).run i ⟨(0 : Fin (W + 2)), L, a, R⟩).state ≠ (fillL W c).reject := by
  have hst : ((fillL W c).run i ⟨(0 : Fin (W + 2)), L, a, R⟩).state.val = i := by
    simpa using fillL_state_ge W c i 0 L a R (by simpa using hi.le)
  constructor
  · intro h
    have hc : (fillL W c).accept.val = W := rfl
    rw [h, hc] at hst; omega
  · intro h
    have hc : (fillL W c).reject.val = W + 1 := rfl
    rw [h, hc] at hst; omega

theorem fillW_run_ge (W : ℕ) (hW : 0 < W) (c : List ΓL) (hc : c.length = W)
    (k : ℕ) (Xs : List ΓL) (hXs : Xs.length + k = W - 1) :
    ∀ (L : List ΓL) (a b : ΓL) (R : List ΓL),
      (fillW W c).run (W - k) ⟨⟨k, by omega⟩, (c.take k).reverse ++ L, a, Xs ++ b :: R⟩
        = ⟨⟨W, by omega⟩, (c.take W).reverse ++ L, b, R⟩ := by
  revert hXs
  induction Xs generalizing k with
  | nil =>
    intro hXs L a b R
    have hk : k = W - 1 := by simpa using hXs
    have hW1 : W - 1 + 1 = W := by omega
    subst hk
    have hcl : W - 1 < c.length := by rw [hc]; omega
    simp only [List.nil_append]
    rw [show W - (W - 1) = 1 from by omega, run_one,
      fillW_step W c ⟨W - 1, by omega⟩ (by simp only [Fin.val_mk]; omega) _ a b R]
    rw [show c.getD (W - 1) o :: ((c.take (W - 1)).reverse ++ L) = (c.take W).reverse ++ L from by
      rw [← List.cons_append, take_succ_reverse c (W - 1) hcl, hW1]]
    simp only [hW1]
  | cons y Xs ih =>
    intro hXs L a b R
    have hX' : Xs.length + (k + 1) = W - 1 := by
      simp only [List.length_cons] at hXs; omega
    have hkW : W - (k + 1) + 1 = W - k := by
      simp only [List.length_cons] at hXs; omega
    have hk : k < W := by
      simp only [List.length_cons] at hXs; omega
    rw [show W - k = W - (k + 1) + 1 from hkW.symm, run_succ_eq]
    rw [show (⟨⟨k, by omega⟩, (c.take k).reverse ++ L, a, (y :: Xs) ++ b :: R⟩ : Cfg (Fin (W + 2)) ΓL)
      = ⟨⟨k, by omega⟩, (c.take k).reverse ++ L, a, y :: (Xs ++ b :: R)⟩ from rfl]
    have hkcl : k < c.length := by rw [hc]; exact hk
    rw [fillW_step W c ⟨k, by omega⟩ (by simp only [Fin.val_mk]; omega) _ a y (Xs ++ b :: R)]
    simp only [Fin.val_mk]
    have hlist : c.getD k o :: ((c.take k).reverse ++ L) = (c.take (k + 1)).reverse ++ L := by
      rw [← List.cons_append, take_succ_reverse c k hkcl]
    rw [hlist]
    exact ih (k + 1) hX' L y b R

/-- **`fillW` 主定理**：把头上 `W` 格改写成 `c`（`|c| = W`），头停在第 `W+1` 格。 -/
theorem fillW_run (W : ℕ) (hW : 0 < W) (c : List ΓL) (hc : c.length = W) (tail : List ΓL)
    (ht : tail.length + 1 = W) (L : List ΓL) (a b : ΓL) (R : List ΓL) :
    (fillW W c).run W ⟨(0 : Fin (W + 2)), L, a, tail ++ b :: R⟩
      = ⟨⟨W, by omega⟩, c.reverse ++ L, b, R⟩ := by
  have h := fillW_run_ge W hW c hc 0 tail (by omega) L a b R
  have hWc : W = c.length := hc.symm
  have h0 : (0 : Fin (W + 2)) = ⟨0, by omega⟩ := Fin.ext rfl
  simpa only [Nat.sub_zero, List.take_zero, List.reverse_nil, List.nil_append,
    hWc, List.take_length, h0] using h

theorem fillL_run_ge (W : ℕ) (hW : 0 < W) (c : List ΓL) (hc : c.length = W)
    (k : ℕ) (Ys : List ΓL) (hYs : Ys.length + k = W - 1) :
    ∀ (t : ΓL) (L : List ΓL) (a : ΓL) (R : List ΓL),
      (fillL W c).run (W - k) ⟨⟨k, by omega⟩, Ys ++ t :: L, a, (c.take k).reverse ++ R⟩
        = ⟨⟨W, by omega⟩, L, t, (c.take W).reverse ++ R⟩ := by
  revert hYs
  induction Ys generalizing k with
  | nil =>
    intro hYs t L a R
    have hk : k = W - 1 := by simpa using hYs
    have hW1 : W - 1 + 1 = W := by omega
    subst hk
    have hcl : W - 1 < c.length := by rw [hc]; omega
    simp only [List.nil_append]
    rw [show W - (W - 1) = 1 from by omega, run_one,
      fillL_step W c ⟨W - 1, by omega⟩ (by simp only [Fin.val_mk]; omega) L t a ((c.take (W - 1)).reverse ++ R)]
    rw [show c.getD (W - 1) o :: ((c.take (W - 1)).reverse ++ R) = (c.take W).reverse ++ R from by
      rw [← List.cons_append, take_succ_reverse c (W - 1) hcl, hW1]]
    simp only [hW1]
  | cons y Ys ih =>
    intro hYs t L a R
    have hY' : Ys.length + (k + 1) = W - 1 := by
      simp only [List.length_cons] at hYs; omega
    have hkW : W - (k + 1) + 1 = W - k := by
      simp only [List.length_cons] at hYs; omega
    have hk : k < W := by
      simp only [List.length_cons] at hYs; omega
    rw [show W - k = W - (k + 1) + 1 from hkW.symm, run_succ_eq]
    rw [show (⟨⟨k, by omega⟩, (y :: Ys) ++ t :: L, a, (c.take k).reverse ++ R⟩ : Cfg (Fin (W + 2)) ΓL)
      = ⟨⟨k, by omega⟩, y :: (Ys ++ t :: L), a, (c.take k).reverse ++ R⟩ from rfl]
    have hkcl : k < c.length := by rw [hc]; exact hk
    rw [fillL_step W c ⟨k, by omega⟩ (by simp only [Fin.val_mk]; omega) (Ys ++ t :: L) y a ((c.take k).reverse ++ R)]
    simp only [Fin.val_mk]
    have hlist : c.getD k o :: ((c.take k).reverse ++ R) = (c.take (k + 1)).reverse ++ R := by
      rw [← List.cons_append, take_succ_reverse c k hkcl]
    rw [hlist]
    exact ih (k + 1) hY' t L y R

/-- **`fillL` 主定理**：把头上 `W` 格改写成 `c`（**从右往左**写 ⇒ 带子读序是 `c.reverse`）。 -/
theorem fillL_run (W : ℕ) (hW : 0 < W) (c : List ΓL) (hc : c.length = W) (Ys : List ΓL)
    (hY : Ys.length + 1 = W) (t : ΓL) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    (fillL W c).run W ⟨(0 : Fin (W + 2)), Ys ++ t :: L, a, R⟩
      = ⟨⟨W, by omega⟩, L, t, c.reverse ++ R⟩ := by
  have h := fillL_run_ge W hW c hc 0 Ys (by omega) t L a R
  have hWc : W = c.length := hc.symm
  have h0 : (0 : Fin (W + 2)) = ⟨0, by omega⟩ := Fin.ext rfl
  simpa only [Nat.sub_zero, List.take_zero, List.reverse_nil, List.nil_append,
    hWc, List.take_length, h0] using h

/-! ## 5d. 「写一格」相位：`fillW` 的一格实例（`bridge` 的 B / D 段就是它） -/

theorem encCellW_tail_length (W v : ℕ) (hv : v + 2 ≤ W) :
    (encCellW W v).tail.length + 1 = W := by
  have h := encCellW_length W v hv
  cases hc : encCellW W v with
  | nil => rw [hc] at h; simp at h; omega
  | cons c cs => simp [hc] at h ⊢; omega

/-- **写一格**：头停在某格第一格符号上时，`W` 步把这一格原位改写成 `encCellW W v`，
头落到下一格第一格符号上。 -/
theorem fillW_run_cell (W : ℕ) (hW : 0 < W) (v : ℕ) (hv : v + 2 ≤ W)
    (L : List ΓL) (a : ΓL) (b : ΓL) (R : List ΓL) :
    (fillW W (encCellW W v)).run W ⟨(0 : Fin (W + 2)), L, a, (encCellW W v).tail ++ b :: R⟩
      = ⟨⟨W, by omega⟩, (encCellW W v).reverse ++ L, b, R⟩ :=
  fillW_run W hW (encCellW W v) (encCellW_length W v hv) (encCellW W v).tail
    (encCellW_tail_length W v hv) L a b R




/-! ## 6. `bridge` 的两台新机件：`toX`（右扫翻 `x→z`）/ `toZ`（左扫翻 `z→x`）

`oneStepOut` → `oneStepIn` 的差只有两格标记位：`(a,false)` 要变成 `(a,true)`（补回 `x`）、
`(k,true)` 要变成 `(k,false)`（收成 `z`）。编码里一格 = `o^(v+1) (z|x) w^(W-(v+2))`，
所以「翻标记位」= 在格内那个位置上把 `z` 改 `x`（或反过来），**不动长度、不动值**。
两台机件各干一半，都是「按符号扫到目标、写一格、退一步」。
-/

/-- **`toX`**：右走直到 `x`，把它改成 `z`，左退一步，接受。

状态：`0` 走 / `1` 接受 / `2` 拒绝。 -/
def toX : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 3) then
      (if g = x then ((1 : Fin 3), z, Dir.left) else ((0 : Fin 3), g, Dir.right))
    else (q, g, Dir.stay)

/-- **`toZ`**：左走直到 `z`，把它改成 `x`，再左走一步，接受。

状态：`0` 走 / `1` 接受 / `2` 拒绝。 -/
def toZ : TM (Fin 3) ΓL where
  start := 0
  accept := 1
  reject := 2
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 3) then
      (if g = z then ((1 : Fin 3), x, Dir.left) else ((0 : Fin 3), g, Dir.left))
    else (q, g, Dir.stay)

/-! ### 6.1 `toX` 的步与整趟 -/

/-- 非 `x` 符号上：写回、右走、状态不变。 -/
theorem toX_step_ns (L : List ΓL) (a b : ΓL) (ha : a ≠ x) (R : List ΓL) :
    toX.step ⟨(0 : Fin 3), L, a, b :: R⟩ = ⟨(0 : Fin 3), a :: L, b, R⟩ := by
  have hnot : ¬ toX.halted ⟨(0 : Fin 3), L, a, b :: R⟩ := by
    simp [TM.halted, toX]
  have hd : toX.δ (0 : Fin 3) a = ((0 : Fin 3), a, Dir.right) := by
    simp [toX, ha]
  rw [TM.step, if_neg hnot, hd]
  rfl

/-- 撞 `x`：改成 `z`、左退一步、进接受态。 -/
theorem toX_step_x (b : ΓL) (L : List ΓL) (R : List ΓL) :
    toX.step ⟨(0 : Fin 3), b :: L, x, R⟩ = ⟨(1 : Fin 3), L, b, z :: R⟩ := by
  have hnot : ¬ toX.halted ⟨(0 : Fin 3), b :: L, x, R⟩ := by
    simp [TM.halted, toX]
  have hd : toX.δ (0 : Fin 3) x = ((1 : Fin 3), z, Dir.left) := by
    simp [toX]
  rw [TM.step, if_neg hnot, hd]
  rfl

/-- 前缀里状态恒为 `0`。 -/
theorem toX_run0 (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ x) (L : List ΓL) (a : ΓL)
    (ha : a ≠ x) (R : List ΓL) :
    toX.run (Xs.length + 1) ⟨(0 : Fin 3), L, a, Xs ++ x :: R⟩
      = ⟨(0 : Fin 3), Xs.reverse ++ a :: L, x, R⟩ := by
  induction Xs generalizing L a with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 + 1 : ℕ) = 1 from rfl, run_one]
    exact toX_step_ns L a x ha R
  | cons y Xs ih =>
    have hy : y ≠ x := hXs y (by simp)
    have hXs' : ∀ c ∈ Xs, c ≠ x := fun c hc => hXs c (by simp [hc])
    rw [show (y :: Xs).length + 1 = (Xs.length + 1) + 1 from by
      simp only [List.length_cons], run_succ_eq]
    rw [show (⟨(0 : Fin 3), L, a, (y :: Xs) ++ x :: R⟩ : Cfg (Fin 3) ΓL)
      = ⟨(0 : Fin 3), L, a, y :: (Xs ++ x :: R)⟩ from rfl]
    rw [toX_step_ns L a y ha (R := Xs ++ x :: R)]
    rw [ih hXs' (a :: L) y hy]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **`toX` 主定理**：`Ys` 里没有 `x`、`t ≠ x` ⇒ `|Ys|+3` 步后 `x` 变 `z`、头回到 `t`。 -/
theorem toX_run (Ys : List ΓL) (hYs : ∀ c ∈ Ys, c ≠ x) (t : ΓL) (ht : t ≠ x)
    (L : List ΓL) (a : ΓL) (ha : a ≠ x) (R : List ΓL) :
    toX.run (Ys.length + 3) ⟨(0 : Fin 3), L, a, Ys ++ t :: x :: R⟩
      = ⟨(1 : Fin 3), Ys.reverse ++ a :: L, t, z :: R⟩ := by
  have hYs' : ∀ c ∈ Ys ++ [t], c ≠ x := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hYs c h
    · rw [List.mem_singleton.mp h]; exact ht
  rw [show (⟨(0 : Fin 3), L, a, Ys ++ t :: x :: R⟩ : Cfg (Fin 3) ΓL)
    = ⟨(0 : Fin 3), L, a, (Ys ++ [t]) ++ x :: R⟩ from by
      simp only [List.append_assoc, List.singleton_append]]
  rw [show Ys.length + 3 = ((Ys ++ [t]).length + 1) + 1 from by
    simp only [List.length_append, List.length_cons, List.length_nil], TM.run_add]
  rw [show toX.run ((Ys ++ [t]).length + 1) ⟨(0 : Fin 3), L, a, (Ys ++ [t]) ++ x :: R⟩
      = ⟨(0 : Fin 3), (Ys ++ [t]).reverse ++ a :: L, x, R⟩ from toX_run0 _ hYs' L a ha R]
  rw [show (Ys ++ [t]).reverse ++ a :: L = t :: (Ys.reverse ++ a :: L) from by
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    rfl]
  rw [show toX.run 1 ⟨(0 : Fin 3), t :: (Ys.reverse ++ a :: L), x, R⟩
      = ⟨(1 : Fin 3), Ys.reverse ++ a :: L, t, z :: R⟩ from by
    rw [run_one]; exact toX_step_x t (Ys.reverse ++ a :: L) R]

/-- `toX` 前缀不停机（撞自己的两个出口）。 -/
theorem toX_run_state (Ys : List ΓL) (hYs : ∀ c ∈ Ys, c ≠ x) (t : ΓL) (ht : t ≠ x)
    (L : List ΓL) (a : ΓL) (ha : a ≠ x) (R : List ΓL) (i : ℕ) (hi : i < Ys.length + 3) :
    (toX.run i ⟨(0 : Fin 3), L, a, Ys ++ t :: x :: R⟩).state ≠ (1 : Fin 3) ∧
    (toX.run i ⟨(0 : Fin 3), L, a, Ys ++ t :: x :: R⟩).state ≠ (2 : Fin 3) := by
  have hYs' : ∀ c ∈ Ys ++ [t], c ≠ x := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hYs c h
    · rw [List.mem_singleton.mp h]; exact ht
  have h0 : (toX.run (Ys.length + 2) ⟨(0 : Fin 3), L, a, Ys ++ t :: x :: R⟩).state
      = (0 : Fin 3) := by
    rw [show (⟨(0 : Fin 3), L, a, Ys ++ t :: x :: R⟩ : Cfg (Fin 3) ΓL)
      = ⟨(0 : Fin 3), L, a, (Ys ++ [t]) ++ x :: R⟩ from by
        simp only [List.append_assoc, List.singleton_append]]
    rw [show Ys.length + 2 = (Ys ++ [t]).length + 1 from by
      simp only [List.length_append, List.length_cons, List.length_nil]]
    rw [show toX.run ((Ys ++ [t]).length + 1) ⟨(0 : Fin 3), L, a, (Ys ++ [t]) ++ x :: R⟩
        = ⟨(0 : Fin 3), (Ys ++ [t]).reverse ++ a :: L, x, R⟩ from toX_run0 _ hYs' L a ha R]
  have hle : i ≤ Ys.length + 2 := by omega
  obtain ⟨d, hd⟩ : ∃ d, Ys.length + 2 = i + d := ⟨Ys.length + 2 - i, by omega⟩
  rw [hd, TM.run_add] at h0
  exact ⟨fun h => by
      have hh : toX.halted (toX.run i ⟨(0 : Fin 3), L, a, Ys ++ t :: x :: R⟩) := Or.inl h
      rw [TM.run_of_halted toX hh d, h] at h0
      exact absurd h0 (by decide),
    fun h => by
      have hh : toX.halted (toX.run i ⟨(0 : Fin 3), L, a, Ys ++ t :: x :: R⟩) := Or.inr h
      rw [TM.run_of_halted toX hh d, h] at h0
      exact absurd h0 (by decide)⟩

/-! ### 6.2 `toZ` 的步与整趟 -/

/-- 非 `z` 符号上：写回、左走、状态不变。 -/
theorem toZ_step_ns (b : ΓL) (L : List ΓL) (a : ΓL) (ha : a ≠ z) (R : List ΓL) :
    toZ.step ⟨(0 : Fin 3), b :: L, a, R⟩ = ⟨(0 : Fin 3), L, b, a :: R⟩ := by
  have hnot : ¬ toZ.halted ⟨(0 : Fin 3), b :: L, a, R⟩ := by
    simp [TM.halted, toZ]
  have hd : toZ.δ (0 : Fin 3) a = ((0 : Fin 3), a, Dir.left) := by
    simp [toZ, ha]
  rw [TM.step, if_neg hnot, hd]
  rfl

/-- 撞 `z`：改成 `x`、左走一步、进接受态。 -/
theorem toZ_step_z (b : ΓL) (L : List ΓL) (R : List ΓL) :
    toZ.step ⟨(0 : Fin 3), b :: L, z, R⟩ = ⟨(1 : Fin 3), L, b, x :: R⟩ := by
  have hnot : ¬ toZ.halted ⟨(0 : Fin 3), b :: L, z, R⟩ := by
    simp [TM.halted, toZ]
  have hd : toZ.δ (0 : Fin 3) z = ((1 : Fin 3), x, Dir.left) := by
    simp [toZ]
  rw [TM.step, if_neg hnot, hd]
  rfl

/-- `toZ` 前缀：走 `|Ys|+1` 步后站在 `z` 上（状态仍 `0`）。 -/
theorem toZ_run0 (Ys : List ΓL) (hYs : ∀ c ∈ Ys, c ≠ z) (X : ΓL) (L : List ΓL)
    (a : ΓL) (ha : a ≠ z) (R : List ΓL) :
    toZ.run (Ys.length + 1) ⟨(0 : Fin 3), Ys ++ z :: (X :: L), a, R⟩
      = ⟨(0 : Fin 3), X :: L, z, Ys.reverse ++ a :: R⟩ := by
  induction Ys generalizing a R with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 + 1 : ℕ) = 1 from rfl, run_one]
    exact toZ_step_ns z (X :: L) a ha R
  | cons y Ys ih =>
    have hy : y ≠ z := hYs y (by simp)
    have hYs' : ∀ c ∈ Ys, c ≠ z := fun c hc => hYs c (by simp [hc])
    rw [show (y :: Ys).length + 1 = 1 + (Ys.length + 1) from by
      simp only [List.length_cons]; omega, TM.run_add]
    rw [show (⟨(0 : Fin 3), (y :: Ys) ++ z :: (X :: L), a, R⟩ : Cfg (Fin 3) ΓL)
      = ⟨(0 : Fin 3), y :: (Ys ++ z :: (X :: L)), a, R⟩ from rfl]
    rw [show toZ.run 1 ⟨(0 : Fin 3), y :: (Ys ++ z :: (X :: L)), a, R⟩
        = ⟨(0 : Fin 3), Ys ++ z :: (X :: L), y, a :: R⟩ from by
      rw [run_one]; exact toZ_step_ns y (Ys ++ z :: (X :: L)) a ha R]
    rw [show toZ.run (Ys.length + 1) ⟨(0 : Fin 3), Ys ++ z :: (X :: L), y, a :: R⟩
        = ⟨(0 : Fin 3), X :: L, z, Ys.reverse ++ y :: (a :: R)⟩ from ih hYs' y hy (a :: R)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **`toZ` 主定理**：`Ys` 里没有 `z`、`a ≠ z` ⇒ `|Ys|+2` 步后 `z` 变 `x`、头停在其左邻。 -/
theorem toZ_run (Ys : List ΓL) (hYs : ∀ c ∈ Ys, c ≠ z) (X : ΓL) (L : List ΓL)
    (a : ΓL) (ha : a ≠ z) (R : List ΓL) :
    toZ.run (Ys.length + 2) ⟨(0 : Fin 3), Ys ++ z :: (X :: L), a, R⟩
      = ⟨(1 : Fin 3), L, X, x :: (Ys.reverse ++ a :: R)⟩ := by
  rw [show Ys.length + 2 = (Ys.length + 1) + 1 from by omega, TM.run_add]
  rw [show toZ.run (Ys.length + 1) ⟨(0 : Fin 3), Ys ++ z :: (X :: L), a, R⟩
      = ⟨(0 : Fin 3), X :: L, z, Ys.reverse ++ a :: R⟩ from toZ_run0 Ys hYs X L a ha R]
  rw [show toZ.run 1 ⟨(0 : Fin 3), X :: L, z, Ys.reverse ++ a :: R⟩
      = ⟨(1 : Fin 3), L, X, x :: (Ys.reverse ++ a :: R)⟩ from by
    rw [run_one]; exact toZ_step_z X L (Ys.reverse ++ a :: R)]

/-- `toZ` 前缀不停机。 -/
theorem toZ_run_state (Ys : List ΓL) (hYs : ∀ c ∈ Ys, c ≠ z) (X : ΓL) (L : List ΓL)
    (a : ΓL) (ha : a ≠ z) (R : List ΓL) (i : ℕ) (hi : i < Ys.length + 2) :
    (toZ.run i ⟨(0 : Fin 3), Ys ++ z :: (X :: L), a, R⟩).state ≠ (1 : Fin 3) ∧
    (toZ.run i ⟨(0 : Fin 3), Ys ++ z :: (X :: L), a, R⟩).state ≠ (2 : Fin 3) := by
  have h0 : (toZ.run (Ys.length + 1) ⟨(0 : Fin 3), Ys ++ z :: (X :: L), a, R⟩).state
      = (0 : Fin 3) := by
    rw [show toZ.run (Ys.length + 1) ⟨(0 : Fin 3), Ys ++ z :: (X :: L), a, R⟩
        = ⟨(0 : Fin 3), X :: L, z, Ys.reverse ++ a :: R⟩ from toZ_run0 Ys hYs X L a ha R]
  have hle : i ≤ Ys.length + 1 := by omega
  obtain ⟨d, hd⟩ : ∃ d, Ys.length + 1 = i + d := ⟨Ys.length + 1 - i, by omega⟩
  rw [hd, TM.run_add] at h0
  exact ⟨fun h => by
      have hh : toZ.halted (toZ.run i ⟨(0 : Fin 3), Ys ++ z :: (X :: L), a, R⟩) := Or.inl h
      rw [TM.run_of_halted toZ hh d, h] at h0
      exact absurd h0 (by decide),
    fun h => by
      have hh : toZ.halted (toZ.run i ⟨(0 : Fin 3), Ys ++ z :: (X :: L), a, R⟩) := Or.inr h
      rw [TM.run_of_halted toZ hh d, h] at h0
      exact absurd h0 (by decide)⟩


/-! ## 7. 桥的入口 / 出口带子与串联 -/

/-- 桥入口右文里 `x` 之前那一段（`toX` 要扫过的 `Ys`）：
状态格尾 + `s` + （镜像格 + `A` 的格 + 头格）+ `o^k`。 -/
def brY1 (W m k a : ℕ) (A : List (ℕ × Bool)) : List ΓL :=
  (encCellW W m).tail
    ++ s :: ((encCellW W m ++ encCellsW W A ++ encCellW W a) ++ List.replicate k o)

/-- `x` 之后到槽段末尾（`toX` 的 `R`）。 -/
def brR1 (W k : ℕ) (R6 : List ΓL) : List ΓL :=
  List.replicate (W - (k + 2)) w ++ s :: (List.replicate (k + 1) o ++ z :: R6)

/-- 桥入口右文：`oneStepOut` 的格区（`x` = 最后一格的标记位在最后）。 -/
def brRin (W m k a : ℕ) (A : List (ℕ × Bool)) (R6 : List ΓL) : List ΓL :=
  brY1 W m k a A ++ o :: x :: brR1 W k R6

/-- 桥出口右文：`(a,false)→(a,true)`、`(k,true)→(k,false)` 两格标记位翻好。 -/
def brRout (W m k a : ℕ) (A : List (ℕ × Bool)) (R6 : List ΓL) : List ΓL :=
  (encCellW W m).tail
    ++ s :: ((encCellW W m ++ encCellsW W A ++ encHeadW W a ++ encCellW W k)
      ++ s :: (List.replicate (k + 1) o ++ z :: R6))

/-- 桥的状态空间：`toX ⊕ toZ ⊕ navLpass ⊕ navLthenR`（嵌套 `Sum`，`seq` 的接线形）。 -/
abbrev Qbr : Type := ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ⊕ Fin 3

/-- **`bridge`**：`toX ▸ toZ ▸ navLpass ▸ navLthenR`。 -/
def bridge : TM Qbr ΓL := ((toX.seq toZ).seq navLpass).seq navLthenR

/-- 桥的入口配置（带形逐字 = `oneStepOut` 的带形）。 -/
def bridgeIn (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg Qbr ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 3))), s :: L, o, brRin W m k a A R6⟩

/-- 桥的出口配置（带形逐字 = `oneStepIn` 的带形）。 -/
def bridgeOut (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg Qbr ΓL :=
  ⟨Sum.inr (1 : Fin 3), s :: L, o, brRout W m k a A R6⟩

/-! ### 7.1 编码的倒序：`w^m ++ 标记 :: o^(v+1)` -/

/-- 定宽格子的倒序。 -/
theorem encCellW_reverse (W v : ℕ) :
    (encCellW W v).reverse
      = List.replicate (W - (v + 2)) w ++ z :: List.replicate (v + 1) o := by
  simp [encCellW, List.reverse_append, List.reverse_replicate]

/-- 定宽头格的倒序。 -/
theorem encHeadW_reverse (W v : ℕ) :
    (encHeadW W v).reverse
      = List.replicate (W - (v + 2)) w ++ x :: List.replicate (v + 1) o := by
  simp [encHeadW, List.reverse_append, List.reverse_replicate]

/-- `o^(n+1) = o :: o^n`。 -/
theorem replicate_o_succ (n : ℕ) : List.replicate (n + 1) o = o :: List.replicate n o := by
  simp [List.replicate_succ]

/-- `o^n` 里没有 `x`。 -/
theorem rep_o_ne_x (n : ℕ) : ∀ c ∈ List.replicate n o, c ≠ x := by
  intro c hc
  rw [(List.mem_replicate.mp hc).2]
  decide

/-- `o^n` 里没有 `z`。 -/
theorem rep_o_ne_z (n : ℕ) : ∀ c ∈ List.replicate n o, c ≠ z := by
  intro c hc
  rw [(List.mem_replicate.mp hc).2]
  decide

/-- `w^n` 里没有 `z`。 -/
theorem rep_w_ne_z (n : ℕ) : ∀ c ∈ List.replicate n w, c ≠ z := by
  intro c hc
  rw [(List.mem_replicate.mp hc).2]
  decide

/-- `s ≠ x`。 -/
theorem g_s_ne_x : (s : ΓL) ≠ x := by decide

/-- `w` 里没有 `s`。 -/
theorem rep_w_ne_s' (n : ℕ) : ∀ c ∈ List.replicate n w, c ≠ s := by
  intro c hc
  rw [(List.mem_replicate.mp hc).2]
  decide

/-- `w` 里没有 `x`。 -/
theorem rep_w_ne_x' (n : ℕ) : ∀ c ∈ List.replicate n w, c ≠ x := by
  intro c hc
  rw [(List.mem_replicate.mp hc).2]
  decide

/-- `o` 里没有 `s`。 -/
theorem rep_o_ne_s' (n : ℕ) : ∀ c ∈ List.replicate n o, c ≠ s := by
  intro c hc
  rw [(List.mem_replicate.mp hc).2]
  decide

/-- `o ≠ x`。 -/
theorem g_o_ne_x : (o : ΓL) ≠ x := by decide

/-- 定宽格子里没有 `x`。 -/
theorem encCellW_ne_x' (W v : ℕ) : ∀ c ∈ encCellW W v, c ≠ x := by
  intro c hc
  simp only [encCellW, List.mem_append, List.mem_cons] at hc
  rcases hc with h | h | h
  · rw [(List.mem_replicate.mp h).2]; decide
  · rw [h]; decide
  · rw [(List.mem_replicate.mp h).2]; decide

/-- 定宽格子里没有 `s`。 -/
theorem encCellW_ne_s' (W v : ℕ) : ∀ c ∈ encCellW W v, c ≠ s := by
  intro c hc
  simp only [encCellW, List.mem_append, List.mem_cons] at hc
  rcases hc with h | h | h
  · rw [(List.mem_replicate.mp h).2]; decide
  · rw [h]; decide
  · rw [(List.mem_replicate.mp h).2]; decide

/-- 头格里没有 `s`。 -/
theorem encHeadW_ne_s' (W v : ℕ) : ∀ c ∈ encHeadW W v, c ≠ s := by
  intro c hc
  simp only [encHeadW, List.mem_append, List.mem_cons] at hc
  rcases hc with h | h | h
  · rw [(List.mem_replicate.mp h).2]; decide
  · rw [h]; decide
  · rw [(List.mem_replicate.mp h).2]; decide

/-- 格区里没有 `s`。 -/
theorem encCellsW_ne_s' (W : ℕ) : ∀ (vs : List (ℕ × Bool)), ∀ c ∈ encCellsW W vs, c ≠ s := by
  intro vs
  induction vs with
  | nil => intro c hc; simp [encCellsW] at hc
  | cons p vs ih =>
    obtain ⟨v, b⟩ := p
    cases b
    · intro c hc
      simp only [encCellsW, Bool.false_eq_true, if_false, List.mem_append] at hc
      rcases hc with h | h
      · exact encCellW_ne_s' W v c h
      · exact ih c h
    · intro c hc
      simp only [encCellsW, if_true, List.mem_append] at hc
      rcases hc with h | h
      · exact encHeadW_ne_s' W v c h
      · exact ih c h

/-- 全 `false` 的格区里没有 `x`。 -/
theorem encCellsW_ne_x_false (W : ℕ) (vs : List (ℕ × Bool)) (hv : ∀ p ∈ vs, p.2 = false) :
    ∀ c ∈ encCellsW W vs, c ≠ x := by
  induction vs with
  | nil => intro c hc; simp [encCellsW] at hc
  | cons p vs ih =>
    obtain ⟨v, b⟩ := p
    cases b
    · intro c hc
      simp only [encCellsW, Bool.false_eq_true, if_false, List.mem_append] at hc
      rcases hc with h | h
      · exact encCellW_ne_x' W v c h
      · exact ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)) c h
    · intro c hc
      have hbad : ((v, true) : ℕ × Bool).2 = false := hv _ (by simp)
      exact absurd hbad (by simp)

/-- 拼接保「没有 `x`」。 -/
theorem app_ne_x {l1 l2 : List ΓL} (h1 : ∀ c ∈ l1, c ≠ x) (h2 : ∀ c ∈ l2, c ≠ x) :
    ∀ c ∈ l1 ++ l2, c ≠ x := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h1 c h
  · exact h2 c h

/-- `::` 保「没有 `x`」。 -/
theorem cons_ne_x {a : ΓL} {l : List ΓL} (ha : a ≠ x) (h : ∀ c ∈ l, c ≠ x) :
    ∀ c ∈ a :: l, c ≠ x := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ha
  · exact h c hc

/-- `brY1` 里没有 `x`（`A` 全 `false`、状态格/头格都是 `encCellW`）。 -/
theorem brY1_ne_x (W m k a : ℕ) (A : List (ℕ × Bool)) (hA : ∀ p ∈ A, p.2 = false) :
    ∀ c ∈ brY1 W m k a A, c ≠ x := by
  have h1 : ∀ c ∈ (encCellW W m).tail, c ≠ x :=
    fun c hc => encCellW_ne_x' W m c (List.mem_of_mem_tail hc)
  have h2 : ∀ c ∈ (encCellW W m ++ encCellsW W A ++ encCellW W a), c ≠ x :=
    app_ne_x (app_ne_x (encCellW_ne_x' W m) (encCellsW_ne_x_false W A hA))
      (encCellW_ne_x' W a)
  have h3 : ∀ c ∈ List.replicate k o, c ≠ x := rep_o_ne_x k
  have h4 : ∀ c ∈ s :: ((encCellW W m ++ encCellsW W A ++ encCellW W a) ++ List.replicate k o),
      c ≠ x := cons_ne_x g_s_ne_x (app_ne_x h2 h3)
  exact app_ne_x h1 h4

/-- **桥第 1 段**（`toX`）：把最后一格的 `x` 收成 `z`。 -/
theorem brP1 (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hA : ∀ p ∈ A, p.2 = false) :
    toX.run ((brY1 W m k a A).length + 3) ⟨(0 : Fin 3), s :: L, o, brRin W m k a A R6⟩
      = ⟨(1 : Fin 3), (brY1 W m k a A).reverse ++ o :: (s :: L), o, z :: brR1 W k R6⟩ :=
  toX_run (brY1 W m k a A) (brY1_ne_x W m k a A hA) o (by decide) (s :: L) o (by decide)
    (brR1 W k R6)


/-! ### 7.2 第 2 段：`toZ` 补回 `(a,·)` 格的 `x` -/

/-- 第 2 段要扫过的 `Ys`（从新头往左到 `(a,·)` 格标记位之间）：`o^k ++ w^(W-a-2)`。 -/
def brY2 (W k a : ℕ) : List ΓL :=
  List.replicate k o ++ List.replicate (W - (a + 2)) w

/-- 第 3 段入口左文里第一处 `s` 之前那一段。 -/
def brX3 (W m a : ℕ) (A : List (ℕ × Bool)) : List ΓL :=
  List.replicate a o ++ (encCellsW W A).reverse ++ (encCellW W m).reverse

/-- 第 2 段出口 (= 第 3 段入口) 的左文。 -/
def brL2 (W m a : ℕ) (A : List (ℕ × Bool)) (L : List ΓL) : List ΓL :=
  brX3 W m a A ++ s :: ((encCellW W m).tail.reverse ++ o :: (s :: L))

/-- 第 2 段出口 (= 第 3 段入口) 的右文（`toZ_run` 的落点形，`x` 打头）。 -/
def brR2 (W k a : ℕ) (R6 : List ΓL) : List ΓL :=
  x :: ((brY2 W k a).reverse ++ o :: (z :: brR1 W k R6))

/-- 拼接保「没有 `s`」。 -/
theorem app_ne_s {l1 l2 : List ΓL} (h1 : ∀ c ∈ l1, c ≠ s) (h2 : ∀ c ∈ l2, c ≠ s) :
    ∀ c ∈ l1 ++ l2, c ≠ s := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h1 c h
  · exact h2 c h

/-- 拼接保「没有 `z`」。 -/
theorem app_ne_z {l1 l2 : List ΓL} (h1 : ∀ c ∈ l1, c ≠ z) (h2 : ∀ c ∈ l2, c ≠ z) :
    ∀ c ∈ l1 ++ l2, c ≠ z := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h1 c h
  · exact h2 c h

/-- **反转后的入口左文**：`brY1.reverse ++ o :: (s :: L)` 正好拆成
`brY2 ++ z :: (o :: brL2)`（第一个 `z` 就是 `(a,·)` 格标记位）。 -/
theorem brY1_reverse_eq (W m k a : ℕ) (A : List (ℕ × Bool)) (L : List ΓL) :
    (brY1 W m k a A).reverse ++ o :: (s :: L)
      = brY2 W k a ++ z :: (o :: brL2 W m a A L) := by
  simp only [brY1, brY2, brL2, brX3, List.reverse_append, List.reverse_cons,
    List.reverse_replicate,
    List.singleton_append, List.append_assoc, encCellW_reverse W a, replicate_o_succ a]
  rfl

/-- **桥第 2 段**（`toZ`）：把 `(a,·)` 格标记位从 `z` 补成 `x`。 -/
theorem brP2 (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    toZ.run ((brY2 W k a).length + 2)
        ⟨(0 : Fin 3), (brY1 W m k a A).reverse ++ o :: (s :: L), o, z :: brR1 W k R6⟩
      = ⟨(1 : Fin 3), brL2 W m a A L, o, brR2 W k a R6⟩ := by
  have hnoZ : ∀ c ∈ brY2 W k a, c ≠ z :=
    app_ne_z (rep_o_ne_z k) (rep_w_ne_z (W - (a + 2)))
  rw [brY1_reverse_eq]
  rw [toZ_run (brY2 W k a) hnoZ o (brL2 W m a A L) o (by decide) (z :: brR1 W k R6)]
  rfl


/-! ### 7.3 第 3 / 4 段：`navLpass`（跳过第一处 `s`）→ `navLthenR`（找到第二处 `s` 再右一步） -/

/-- `brX3` 里没有 `s`。 -/
theorem brX3_ne_s (W m a : ℕ) (A : List (ℕ × Bool)) : ∀ c ∈ brX3 W m a A, c ≠ s :=
  app_ne_s (app_ne_s (rep_o_ne_s' a)
    (fun c hc => encCellsW_ne_s' W A c (List.mem_reverse.mp hc)))
    (fun c hc => encCellW_ne_s' W m c (List.mem_reverse.mp hc))

/-- **桥第 3 段**（`navLpass`）：左走撞第一处 `s`（状态格与镜像格之间）再左一步。

`hy` 把镜像格的倒序拆成 `y :: Ys₃`（`y` = 状态格最后一格的符号）。 -/
theorem brP3 (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) (y : ΓL)
    (Ys₃ : List ΓL) (hy : (encCellW W m).tail.reverse = y :: Ys₃)
    (hYs : ∀ c ∈ Ys₃, c ≠ s) (hyne : y ≠ s) :
    navLpass.run ((brX3 W m a A).length + 2)
        ⟨(0 : Fin 3), brL2 W m a A L, o, brR2 W k a R6⟩
      = ⟨(1 : Fin 3), Ys₃ ++ o :: (s :: L), y,
          s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩ := by
  have hL : brL2 W m a A L = brX3 W m a A ++ s :: (y :: (Ys₃ ++ o :: (s :: L))) := by
    simp only [brL2, hy, List.cons_append]
  rw [hL]
  exact navLpass_run (brX3 W m a A) (brX3_ne_s W m a A) (Ys₃ ++ o :: (s :: L)) y o (by decide)
    (brR2 W k a R6)

/-- **桥第 4 段**（`navLthenR`）：左走撞第二处 `s`（配置左文那一格）再右一步，
头落回状态格第 0 格，左文复原成 `s :: L`。 -/
theorem brP4 (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) (y : ΓL)
    (Ys₃ : List ΓL) (hy : (encCellW W m).tail.reverse = y :: Ys₃)
    (hYs : ∀ c ∈ Ys₃, c ≠ s) (hyne : y ≠ s) :
    navLthenR.run (Ys₃.length + 3)
        ⟨(0 : Fin 3), Ys₃ ++ o :: (s :: L), y,
          s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩
      = ⟨(1 : Fin 3), s :: L, o,
          (encCellW W m).tail ++ s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩ := by
  have hrun := navLthenR_run Ys₃ hYs o (by decide) L y hyne
    (s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6))
  rw [hrun]
  congr 1
  have hrev : Ys₃.reverse ++ [y] = (encCellW W m).tail := by
    have h1 := congrArg List.reverse hy
    rw [List.reverse_cons, List.reverse_reverse] at h1
    rw [← h1]
  rw [show Ys₃.reverse ++ y :: (s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6))
      = (Ys₃.reverse ++ [y]) ++ (s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)) from by
    simp only [List.append_assoc, List.singleton_append], hrev]


/-! ### 7.4 出口整形的几条小等式 -/

/-- `brX3` 的倒序：`(o^a ++ cA.rev ++ 状态格.rev).reverse = 状态格 ++ cA ++ o^a`。 -/
theorem brX3_reverse (W m a : ℕ) (A : List (ℕ × Bool)) :
    (brX3 W m a A).reverse
      = encCellW W m ++ encCellsW W A ++ List.replicate a o := by
  simp only [brX3, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
    List.append_assoc]

/-- `o^k ++ o :: X = o^(k+1) ++ X`。 -/
theorem rep_o_append_cons (k : ℕ) (X : List ΓL) :
    List.replicate k o ++ o :: X = List.replicate (k + 1) o ++ X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ (n := k) (a := o), List.cons_append,
      List.replicate_succ (n := k + 1) (a := o), List.cons_append, ih]

/-- `brR2` 里 `x` 之后的尾巴：`w^(W-a-2) ++ o^(k+1) ++ z :: brR1`
就是 `encHeadW W a` 的尾巴接 `encCellW W k` 的尾巴。 -/
theorem brR2_tail (W k a : ℕ) (R6 : List ΓL) :
    List.replicate a o ++ o :: brR2 W k a R6
      = encHeadW W a ++ encCellW W k ++ s :: (List.replicate (k + 1) o ++ z :: R6) := by
  simp only [brR2, brY2, encHeadW, encCellW, brR1, List.reverse_append, List.reverse_replicate,
    List.append_assoc, rep_o_append_cons]
  rfl

/-- 第 4 段出口 = 桥出口（`brRout`）。 -/
theorem brP4_out (W m k a : ℕ) (A : List (ℕ × Bool)) (R6 : List ΓL) :
    (encCellW W m).tail ++ s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)
      = brRout W m k a A R6 := by
  rw [brX3_reverse]
  simp only [List.append_assoc]
  rw [brR2_tail]
  simp only [brRout, List.append_assoc]



/-! ### 7.5 主定理：`bridge_run`（四段串联 + 全程不停机） -/

/-- 第 1 段步数（`toX`）。 -/
def brT1 (W m k a : ℕ) (A : List (ℕ × Bool)) : ℕ := (brY1 W m k a A).length + 3

/-- 第 2 段步数（`toZ`）。 -/
def brT2 (W k a : ℕ) : ℕ := (brY2 W k a).length + 2

/-- 第 3 段步数（`navLpass`）。 -/
def brT3 (W m a : ℕ) (A : List (ℕ × Bool)) : ℕ := (brX3 W m a A).length + 2

/-- 第 4 段步数（`navLthenR`）。 -/
def brT4 (Ys₃ : List ΓL) : ℕ := Ys₃.length + 3

/-- 桥的总步数（四段 + 三个缝各 1 步）。 -/
def brT (W m k a : ℕ) (A : List (ℕ × Bool)) (Ys₃ : List ΓL) : ℕ :=
  ((brT1 W m k a A + 1 + brT2 W k a) + 1 + brT3 W m a A) + 1 + brT4 Ys₃

/-- **`bridge_run_full`**：`toX ▸ toZ ▸ navLpass ▸ navLthenR` 四段串起来 ——
落点逐字 = `bridgeOut`（`oneStepIn` 的带形），且**全程不停机**。 -/
theorem bridge_run_full (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) (y : ΓL)
    (Ys₃ : List ΓL) (hA : ∀ p ∈ A, p.2 = false)
    (hy : (encCellW W m).tail.reverse = y :: Ys₃)
    (hYs : ∀ c ∈ Ys₃, c ≠ s) (hyne : y ≠ s) :
    bridge.run (brT W m k a A Ys₃) (bridgeIn W m k a A L R6)
        = bridgeOut W m k a A L R6 ∧
      ∀ i < brT W m k a A Ys₃,
        (bridge.run i (bridgeIn W m k a A L R6)).state ≠ bridge.accept ∧
        (bridge.run i (bridgeIn W m k a A L R6)).state ≠ bridge.reject := by
  -- 第 1 段（`toX`）
  have h1run : toX.run ((brY1 W m k a A).length + 3)
      ⟨(0 : Fin 3), s :: L, o, brRin W m k a A R6⟩
      = ⟨(1 : Fin 3), (brY1 W m k a A).reverse ++ o :: (s :: L), o, z :: brR1 W k R6⟩ :=
    brP1 W m k a A L R6 hA
  have h1safe : ∀ i < (brY1 W m k a A).length + 3,
      (toX.run i ⟨(0 : Fin 3), s :: L, o, brRin W m k a A R6⟩).state ≠ (1 : Fin 3) ∧
      (toX.run i ⟨(0 : Fin 3), s :: L, o, brRin W m k a A R6⟩).state ≠ (2 : Fin 3) :=
    fun i hi => toX_run_state (brY1 W m k a A) (brY1_ne_x W m k a A hA) o (by decide)
      (s :: L) o (by decide) (brR1 W k R6) i hi
  -- 第 2 段（`toZ`）
  have hnoZ : ∀ c ∈ brY2 W k a, c ≠ z :=
    app_ne_z (rep_o_ne_z k) (rep_w_ne_z (W - (a + 2)))
  have h2run : toZ.run ((brY2 W k a).length + 2)
      ⟨(0 : Fin 3), (brY1 W m k a A).reverse ++ o :: (s :: L), o, z :: brR1 W k R6⟩
      = ⟨(1 : Fin 3), brL2 W m a A L, o, brR2 W k a R6⟩ := brP2 W m k a A L R6
  have h2safe : ∀ i < (brY2 W k a).length + 2,
      (toZ.run i ⟨(0 : Fin 3), (brY1 W m k a A).reverse ++ o :: (s :: L), o,
        z :: brR1 W k R6⟩).state ≠ (1 : Fin 3) ∧
      (toZ.run i ⟨(0 : Fin 3), (brY1 W m k a A).reverse ++ o :: (s :: L), o,
        z :: brR1 W k R6⟩).state ≠ (2 : Fin 3) := by
    intro i hi
    rw [brY1_reverse_eq]
    exact toZ_run_state (brY2 W k a) hnoZ o (brL2 W m a A L) o (by decide)
      (z :: brR1 W k R6) i hi
  obtain ⟨h12run, h12safe⟩ := seq_round toX toZ (show toX.blank = toZ.blank from rfl)
    ⟨(0 : Fin 3), s :: L, o, brRin W m k a A R6⟩ ((brY1 W m k a A).length + 3)
    ⟨(1 : Fin 3), (brY1 W m k a A).reverse ++ o :: (s :: L), o, z :: brR1 W k R6⟩
    h1run h1safe rfl ((brY2 W k a).length + 2)
    ⟨(1 : Fin 3), brL2 W m a A L, o, brR2 W k a R6⟩ h2run h2safe
  -- 第 3 段（`navLpass`）
  have hL3 : brL2 W m a A L = brX3 W m a A ++ s :: (y :: (Ys₃ ++ o :: (s :: L))) := by
    simp only [brL2, hy, List.cons_append]
  have h3run : navLpass.run ((brX3 W m a A).length + 2)
      ⟨(0 : Fin 3), brL2 W m a A L, o, brR2 W k a R6⟩
      = ⟨(1 : Fin 3), Ys₃ ++ o :: (s :: L), y,
          s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩ :=
    brP3 W m k a A L R6 y Ys₃ hy hYs hyne
  have h3safe : ∀ i < (brX3 W m a A).length + 2,
      (navLpass.run i ⟨(0 : Fin 3), brL2 W m a A L, o, brR2 W k a R6⟩).state ≠ (1 : Fin 3) ∧
      (navLpass.run i ⟨(0 : Fin 3), brL2 W m a A L, o, brR2 W k a R6⟩).state ≠ (2 : Fin 3) := by
    intro i hi
    rw [hL3]
    exact navLpass_run_state (brX3 W m a A) (brX3_ne_s W m a A) (Ys₃ ++ o :: (s :: L)) y o
      (by decide) (brR2 W k a R6) i hi
  obtain ⟨h123run, h123safe⟩ := seq_round (toX.seq toZ) navLpass
    (show (toX.seq toZ).blank = navLpass.blank from rfl)
    ⟨Sum.inl (0 : Fin 3), s :: L, o, brRin W m k a A R6⟩
    (((brY1 W m k a A).length + 3) + 1 + ((brY2 W k a).length + 2))
    ⟨Sum.inr (1 : Fin 3), brL2 W m a A L, o, brR2 W k a R6⟩
    h12run h12safe rfl ((brX3 W m a A).length + 2)
    ⟨(1 : Fin 3), Ys₃ ++ o :: (s :: L), y,
      s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩ h3run h3safe
  -- 第 4 段（`navLthenR`）
  have h4run : navLthenR.run (Ys₃.length + 3)
      ⟨(0 : Fin 3), Ys₃ ++ o :: (s :: L), y,
        s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩
      = ⟨(1 : Fin 3), s :: L, o,
          (encCellW W m).tail ++ s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩ :=
    brP4 W m k a A L R6 y Ys₃ hy hYs hyne
  have h4safe : ∀ i < Ys₃.length + 3,
      (navLthenR.run i ⟨(0 : Fin 3), Ys₃ ++ o :: (s :: L), y,
        s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩).state ≠ (1 : Fin 3) ∧
      (navLthenR.run i ⟨(0 : Fin 3), Ys₃ ++ o :: (s :: L), y,
        s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩).state ≠ (2 : Fin 3) :=
    fun i hi => navLthenR_run_state Ys₃ hYs o (by decide) L y hyne
      (s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)) i hi
  obtain ⟨hfin, hsafe⟩ := seq_round ((toX.seq toZ).seq navLpass) navLthenR
    (show ((toX.seq toZ).seq navLpass).blank = navLthenR.blank from rfl)
    ⟨Sum.inl (Sum.inl (0 : Fin 3)), s :: L, o, brRin W m k a A R6⟩
    ((brT1 W m k a A + 1 + brT2 W k a) + 1 + brT3 W m a A)
    ⟨Sum.inr (1 : Fin 3), Ys₃ ++ o :: (s :: L), y,
      s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩
    h123run h123safe rfl (Ys₃.length + 3)
    ⟨(1 : Fin 3), s :: L, o,
      (encCellW W m).tail ++ s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩
    h4run h4safe
  have hstep : (⟨Sum.inr (1 : Fin 3), s :: L, o,
      (encCellW W m).tail ++ s :: ((brX3 W m a A).reverse ++ o :: brR2 W k a R6)⟩
      : Cfg Qbr ΓL) = bridgeOut W m k a A L R6 := by
    simp only [bridgeOut, brP4_out]
  rw [hstep] at hfin
  exact ⟨hfin, hsafe⟩

/-- **`bridge_run`**：桥的落点定理（逐字 + 步数 `brT`）。 -/
theorem bridge_run (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) (y : ΓL)
    (Ys₃ : List ΓL) (hA : ∀ p ∈ A, p.2 = false)
    (hy : (encCellW W m).tail.reverse = y :: Ys₃)
    (hYs : ∀ c ∈ Ys₃, c ≠ s) (hyne : y ≠ s) :
    bridge.run (brT W m k a A Ys₃) (bridgeIn W m k a A L R6)
      = bridgeOut W m k a A L R6 :=
  (bridge_run_full W m k a A L R6 y Ys₃ hA hy hYs hyne).1

/-- **`bridge_noHalt`**：桥在自己跑完之前绝不停机。 -/
theorem bridge_noHalt (W m k a : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) (y : ΓL)
    (Ys₃ : List ΓL) (hA : ∀ p ∈ A, p.2 = false)
    (hy : (encCellW W m).tail.reverse = y :: Ys₃)
    (hYs : ∀ c ∈ Ys₃, c ≠ s) (hyne : y ≠ s) (i : ℕ) (hi : i < brT W m k a A Ys₃) :
    (bridge.run i (bridgeIn W m k a A L R6)).state ≠ bridge.accept ∧
    (bridge.run i (bridgeIn W m k a A L R6)).state ≠ bridge.reject :=
  (bridge_run_full W m k a A L R6 y Ys₃ hA hy hYs hyne).2 i hi


/-! ### 7.6 步数闭式与小实例 -/

/-- 格区的长度：`W * |vs|`（每格都是 `W` 宽的前提）。 -/
theorem encCellsW_length' (W : ℕ) (vs : List (ℕ × Bool))
    (hv : ∀ p ∈ vs, p.1 + 2 ≤ W) : (encCellsW W vs).length = W * vs.length := by
  induction vs with
  | nil => simp [encCellsW]
  | cons p vs ih =>
    obtain ⟨v, b⟩ := p
    have hv1 : v + 2 ≤ W := hv (v, b) (by simp)
    have hv' : ∀ q ∈ vs, q.1 + 2 ≤ W := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    cases b
    · simp only [encCellsW, Bool.false_eq_true, if_false, List.length_append, List.length_cons,
        encCellW_length W v hv1, ih hv']
      ring
    · simp only [encCellsW, if_true, List.length_append, List.length_cons,
        encHeadW_length W v hv1, ih hv']
      ring

/-- `brY1` 的长度：`3W + W|A| + k`。 -/
theorem brY1_length (W m k a : ℕ) (A : List (ℕ × Bool)) (hm : m + 2 ≤ W)
    (ha : a + 2 ≤ W) (hA' : ∀ p ∈ A, p.1 + 2 ≤ W) :
    (brY1 W m k a A).length = 3 * W + W * A.length + k := by
  have hSW : (encCellW W m).length = W := encCellW_length W m hm
  have htail : (encCellW W m).tail.length = W - 1 := by
    rw [List.length_tail, hSW]
  have hA2 : (encCellsW W A).length = W * A.length := encCellsW_length' W A hA'
  have haW : (encCellW W a).length = W := encCellW_length W a ha
  simp only [brY1, List.length_append, List.length_cons, List.length_replicate]
  rw [hSW, htail, hA2, haW]
  generalize W * A.length = wa at *
  omega

/-- `brX3` 的长度：`a + W|A| + W`。 -/
theorem brX3_length (W m a : ℕ) (A : List (ℕ × Bool)) (hm : m + 2 ≤ W)
    (hA' : ∀ p ∈ A, p.1 + 2 ≤ W) :
    (brX3 W m a A).length = a + W * A.length + W := by
  have hSW : (encCellW W m).length = W := encCellW_length W m hm
  have hA2 : (encCellsW W A).length = W * A.length := encCellsW_length' W A hA'
  simp only [brX3, List.length_append, List.length_replicate, List.length_reverse]
  rw [hA2, hSW]

/-- `brY2` 的长度：`k + (W - (a+2))`。 -/
theorem brY2_length (W k a : ℕ) : (brY2 W k a).length = k + (W - (a + 2)) := by
  simp only [brY2, List.length_append, List.length_replicate]

/-- **步数闭式**：桥一次跑 `6W + 2W|A| + 2k + 9` 步。 -/
theorem brT_eq (W m k a : ℕ) (A : List (ℕ × Bool)) (y : ΓL) (Ys₃ : List ΓL)
    (hy : (encCellW W m).tail.reverse = y :: Ys₃) (hm : m + 2 ≤ W) (ha : a + 2 ≤ W)
    (hA' : ∀ p ∈ A, p.1 + 2 ≤ W) :
    brT W m k a A Ys₃ = 6 * W + 2 * (W * A.length) + 2 * k + 9 := by
  have hSW : (encCellW W m).length = W := encCellW_length W m hm
  have hY4 : Ys₃.length = W - 2 := by
    have h1 : (y :: Ys₃).length = (encCellW W m).tail.length := by rw [← hy]; simp
    simp only [List.length_cons, List.length_tail, hSW] at h1
    omega
  have hW2 : 2 ≤ W := by omega
  simp only [brT, brT1, brT2, brT3, brT4, brY1_length W m k a A hm ha hA', brY2_length,
    brX3_length W m a A hm hA', hY4]
  generalize W * A.length = wa at *
  omega

/-- 小实例：`W = 3`、状态 `0`、`k = a = 0`、`A = []`，整段真跑一遍后停在接受态。 -/
example : (bridge.run 27 (bridgeIn 3 0 0 0 [] [] [])).state = bridge.accept := by decide

end StepBridge
end PvsNP
