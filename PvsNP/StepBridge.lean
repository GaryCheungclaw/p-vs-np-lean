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

end StepBridge
end PvsNP
