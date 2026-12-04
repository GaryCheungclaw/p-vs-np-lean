import PvsNP.TimeHierarchy

/-!
# 通用时间层级，第一档：`DTIME(0) ⊊ DTIME(n + 1)`

## 先说一句实话（为什么写 `n + 1` 而不是 `n`）

`DTIME(id)`（预算恰为 `|x|`）**等于 `DTIME(0)`**：输入为空串 `[]` 时预算 `0` 步，
`DecidesInTime` 要求 `haltsWithin [] 0`，即起始状态本身就是接受态或拒绝态；
若是接受态则机器接受**所有**输入（`univ`），若是拒绝态则**拒绝一切**（`∅`）。
所以 `DTIME(id) = {∅, univ} = DTIME(0)`，不存在 `DTIME(0) ⊊ DTIME(id)`。
线性档必须给一格余量：本文件证的严格包含是

`DTIME(0) ⊊ DTIME(fun n => n + 1)`。

## 这台机器（`scanTM`）

**4 状态 / 3 符号**的扫描机：

| 状态 | 含义 | 输入符号 | 空白 |
|---|---|---|---|
| `0` | 起始（还没读到符号） | → `3`，右移 | → `2`（拒绝），停 |
| `3` | 已读到符号，继续扫 | → `3`，右移 | → `1`（接受），停 |
| `1` | 接受（停机） | — | — |
| `2` | 拒绝（停机） | — | — |

对 `|x| = n ≥ 1` 的输入，它走满 `n` 格、第 `n + 1` 步**在末尾空白格上**接受；
对 `[]`，第 `1` 步就拒绝。语言 `Lnonempty = {x | x ≠ []}`。

> 注：任务书写「2 个状态（走 + 停机）」，但 2 个状态在数学上做不到「读满输入再接受」：
> 起始态不能是停机态（否则一步都不走），而「还没读到符号」与「已读到符号」在
> 空白格上行为不同（拒绝 vs 接受），必须是两个不同的非停机态，再加接受/拒绝两态，
> 最少 **4** 个。下面按 4 状态给，行为与任务书要求（读满 `|x| + 1` 步）一致。

## 内容

* `scanTM`：4 状态 / 3 符号扫描机。
* `scanTM_run3`：状态 `3` 从「当前格非空白」出发，走 `剩余长度 + 2` 步停在接受态。
* `scanTM_run_cons`：非空输入走 `|x| + 1` 步停在接受态。
* `scanTM_decides`：`scanTM` 以 `fun n => n + 1` 的预算判定 `Lnonempty`。
* `Lnonempty_not_mem_dtime_zero`：`Lnonempty ∉ DTIME(0)`（用 `dtime_zero_eq_empty_or_univ`）。
* `dtime_zero_ssubset_dtime_lin`：**`DTIME(0) ⊊ DTIME(fun n => n + 1)`**（无条件）。

零 `sorry` / 零 `admit` / 零新增 `axiom`（文末 `#print axioms`）。
-/

namespace PvsNP

open TM

/-! ## §1 机器 -/

/-- 4 状态 / 3 符号扫描机：读满输入后停在带尾，空串直接拒绝。

状态：`0` 起始、`3` 扫描中、`1` 接受、`2` 拒绝；符号：`0` 空白、`1` 假、`2` 真。 -/
def scanTM : TM (Fin 4) (Fin 3) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 2 else 1
  δ := fun q a =>
    if q = 0 then
      (if a = 0 then (2, 0, .stay) else (3, a, .right))
    else if q = 3 then
      (if a = 0 then (1, 0, .stay) else (3, a, .right))
    else (q, a, .stay)

/-- 输入符号永远不是空白（`inp` 的像在 `{1, 2}`）。 -/
theorem scanTM_inp_ne_zero (b : Bool) : scanTM.inp b ≠ 0 := by
  cases b <;> decide

/-! ## §2 状态 `3` 的扫描引理 -/

/-- **扫描中**：状态 `3`、当前格符号 `a ≠ 0`、右侧还剩 `bs`，
走 `bs.length + 2` 步停在接受态 `1`（吃掉 `a`，吃掉 `bs`，再一步落在空白上）。 -/
theorem scanTM_run3 (a : Fin 3) (ha : a ≠ 0) (bs : List Bool) (l : List (Fin 3)) :
    (scanTM.run (bs.length + 2) ⟨3, l, a, bs.map scanTM.inp⟩).state = 1 := by
  induction bs generalizing a l with
  | nil =>
    have h1 : scanTM.run 1 (⟨3, l, a, []⟩ : Cfg (Fin 4) (Fin 3)) = ⟨3, a :: l, 0, []⟩ := by
      simp [TM.run, TM.step, TM.halted, TM.move, scanTM, ha]
    have h2 : (scanTM.run 1 (⟨3, a :: l, 0, []⟩ : Cfg (Fin 4) (Fin 3))).state = 1 := by
      simp [TM.run, TM.step, TM.halted, TM.move, scanTM]
    simp only [List.map_nil]
    rw [show ([] : List Bool).length + 2 = 1 + 1 by rfl, TM.run_add, h1]
    exact h2
  | cons b bs ih =>
    have hstep : scanTM.run 1 (⟨3, l, a, (b :: bs).map scanTM.inp⟩ : Cfg (Fin 4) (Fin 3))
        = ⟨3, a :: l, scanTM.inp b, bs.map scanTM.inp⟩ := by
      simp [TM.run, TM.step, TM.halted, TM.move, scanTM, ha]
    rw [show (b :: bs).length + 2 = 1 + (bs.length + 2) by
          simp only [List.length_cons]; omega, TM.run_add, hstep]
    exact ih (scanTM.inp b) (scanTM_inp_ne_zero b) (a :: l)

/-! ## §3 非空输入：`|x| + 1` 步后接受 -/

/-- 非空输入 `b :: bs`：走 `bs.length + 2 = |b :: bs| + 1` 步停在接受态。 -/
theorem scanTM_run_cons (b : Bool) (bs : List Bool) :
    (scanTM.run (bs.length + 2) (scanTM.init (b :: bs))).state = 1 := by
  cases bs with
  | nil =>
    cases b <;> decide
  | cons b' bs' =>
    have hstep : scanTM.run 1 (scanTM.init (b :: b' :: bs'))
        = ⟨3, [scanTM.inp b], scanTM.inp b', bs'.map scanTM.inp⟩ := by
      cases b <;> simp [TM.run, TM.step, TM.halted, TM.init, TM.move, scanTM]
    rw [show (b' :: bs').length + 2 = 1 + (bs'.length + 2) by
          simp only [List.length_cons]; omega, TM.run_add, hstep]
    exact scanTM_run3 (scanTM.inp b') (scanTM_inp_ne_zero b') bs' [scanTM.inp b]

/-- 空输入：`1` 步停在拒绝态 `2`。 -/
theorem scanTM_run_nil : (scanTM.run 1 (scanTM.init ([] : List Bool))).state = 2 := by
  decide

/-! ## §4 判定与分离 -/

/-- 非空串（语言 `{x | x ≠ []}`）。 -/
def Lnonempty : Language := {x | x ≠ []}

/-- `scanTM` 以预算 `fun n => n + 1` 判定 `Lnonempty`。 -/
theorem scanTM_decides : DecidesInTime scanTM Lnonempty (fun n => n + 1) := by
  intro x
  cases x with
  | nil =>
    have hstate := scanTM_run_nil
    constructor
    · rw [TM.haltsWithin, TM.halted]
      right
      exact hstate
    · rw [TM.acceptsAt]
      show (scanTM.run 1 (scanTM.init [])).state = scanTM.accept ↔ [] ∈ Lnonempty
      rw [hstate]
      simp [scanTM, Lnonempty]
  | cons b bs =>
    have hstate := scanTM_run_cons b bs
    constructor
    · rw [TM.haltsWithin, TM.halted]
      left
      exact hstate
    · rw [TM.acceptsAt]
      show (scanTM.run ((b :: bs).length + 1) (scanTM.init (b :: bs))).state = scanTM.accept
        ↔ (b :: bs) ∈ Lnonempty
      rw [show (b :: bs).length + 1 = bs.length + 2 by simp [List.length_cons], hstate]
      simp [scanTM, Lnonempty]

/-- `Lnonempty ∉ DTIME(0)`：`DTIME(0)` 只有 `∅` 与全集，而 `Lnonempty` 两者都不是。 -/
theorem Lnonempty_not_mem_dtime_zero : Lnonempty ∉ DTIME (fun _ => 0) := by
  intro h
  rcases dtime_zero_eq_empty_or_univ h with h | h
  · have hmem : ([] : List Bool) ∈ Lnonempty := by
      rw [h]; exact Set.mem_univ _
    simp [Lnonempty] at hmem
  · have hmem : ([true] : List Bool) ∈ Lnonempty := by
      simp [Lnonempty]
    rw [h] at hmem
    simp at hmem

/-- **第一档：`DTIME(0) ⊊ DTIME(fun n => n + 1)`**（无条件）。 -/
theorem dtime_zero_ssubset_dtime_lin :
    DTIME (fun _ => 0) ⊂ DTIME (fun n => n + 1) := by
  have hsub : DTIME (fun _ => 0) ⊆ DTIME (fun n => n + 1) :=
    DTIME_mono (fun n => Nat.zero_le (n + 1))
  exact (Set.ssubset_iff_of_subset hsub).2
    ⟨Lnonempty,
      ⟨Fin 4, Fin 3, inferInstance, inferInstance, inferInstance, scanTM, scanTM_decides⟩,
      Lnonempty_not_mem_dtime_zero⟩

/-! ## §5 实例（`#eval` 实测步数与出口） -/

-- 输入 `[true,false,true]`（长度 3）：读满 3 格 + 1 步 → 接受态 `1`
#eval (scanTM.run 4 (scanTM.init [true, false, true])).state
-- 输入 `[]`：1 步 → 拒绝态 `2`
#eval (scanTM.run 1 (scanTM.init ([] : List Bool))).state
-- 输入 `[false]`：2 步 → 接受态 `1`
#eval (scanTM.run 2 (scanTM.init [false])).state

/-! ## §6 公理检查 -/

#print axioms dtime_zero_ssubset_dtime_lin
#print axioms scanTM_decides
#print axioms Lnonempty_not_mem_dtime_zero

end PvsNP
