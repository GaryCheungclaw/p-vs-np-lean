/-
# E8 · `copyRun` 的「干净收尾」：`cleanUp`（把出口擦成定宽格 `encCellW W v`）

E7（`PvsNP/WriteBack.lean`）的 `writeBack = navL ▸ copyRun` 出口**不是**定宽格：

```
⟨8, o^(k+1) ++ (s :: (w^(W-k-2) ++ (x :: (o^(k+1) ++ L)))), z, R⟩
```
即带上读作 `… o^(k+1) x w^(W-k-2) | s | o^(k+1) | z(head) …`
—— 比定宽格多一个 `s`，源块还留一份（`s o^(k+1)`），且格首是 `x` 不是 `z`。

本文件**不改 `StepCopy2.lean`**，另起一台 3 状态的收尾机 `cleanUp`：

| 状态 | 读符号 | 动作 |
|---|---|---|
| `0` | `o` / `z` | 写 `z`，左移（擦掉源块残留、跨过入口的 `z`）|
| `0` | `s` | 写 `z`，左移，进 `1`（擦掉分隔）|
| `1` | `w` | 写 `w`，左移（跳过垫片，垫片原样留着）|
| `1` | `x` | 写 `z`，**接受**（stay）：`x` 就是定宽格的终止符 `z` |

出口：`… o^(k+1) z w^(W-k-2) | z z z … |`
—— 前 `W` 个符号正好是 `encCellW W k`，头停在格的 `z` 上，后面是空白。

* `copyClean_run`：逐字（`W`、`k` 任意，`k+2 ≤ W-1`），步数 `W+2`（**对 `W` 线性**，
  机器里没有计数器）；
* `copyClean_cell`：把同一个结论写成 `encCellW W k` 形（接 `decodeCell`）；
* `copyClean_noHalt`：`W+1` 步内不撞两个出口；
* `decide` 小例 2 个（`W=4,k=1` 6 步；`W=3,k=0` 5 步）。

§5 把 `writeBack` 重接到干净版：`writeBackClean_run`（入口同 E7）与**只差 1 条非停机假设**的形状，
§6 给无条件的分段接口。
-/

import PvsNP.WriteBack

namespace PvsNP
namespace CopyFinish

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.WriteBack

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## 1. 收尾机 `cleanUp` -/

/-- **`cleanUp`**：把 `copyRun` 出口擦成定宽格。状态：`0` 擦残留 / `1` 跳垫片找 `x` /
`2` 接受 / `3` 拒绝。 -/
def cleanUp : TM (Fin 4) ΓL where
  start := 0
  accept := 2
  reject := 3
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 4) then
      (if g = o ∨ g = z then ((0 : Fin 4), z, Dir.left)
       else if g = s then ((1 : Fin 4), z, Dir.left)
       else ((3 : Fin 4), g, Dir.stay))
    else if q = (1 : Fin 4) then
      (if g = w then ((1 : Fin 4), w, Dir.left)
       else if g = x then ((2 : Fin 4), z, Dir.stay)
       else ((3 : Fin 4), g, Dir.stay))
    else (q, g, Dir.stay)

/-! ## 2. 单步引理 -/

theorem s_ne_o : s ≠ o := by decide

theorem s_ne_z : s ≠ z := by decide

theorem x_ne_w : x ≠ w := by decide

theorem o_ne_s : o ≠ s := by decide

theorem z_ne_s : z ≠ s := by decide

theorem w_ne_x : w ≠ x := by decide

theorem run1_z (L : List ΓL) (c : ΓL) (R : List ΓL) :
    cleanUp.run 1 ⟨(0 : Fin 4), c :: L, z, R⟩ = ⟨(0 : Fin 4), L, c, z :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, TM.move, cleanUp]

theorem run1_o (L : List ΓL) (c : ΓL) (R : List ΓL) :
    cleanUp.run 1 ⟨(0 : Fin 4), c :: L, o, R⟩ = ⟨(0 : Fin 4), L, c, z :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, TM.move, cleanUp]

theorem run1_s (L : List ΓL) (c : ΓL) (R : List ΓL) :
    cleanUp.run 1 ⟨(0 : Fin 4), c :: L, s, R⟩ = ⟨(1 : Fin 4), L, c, z :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, TM.move, cleanUp, s_ne_o, s_ne_z]

theorem run1_w (L : List ΓL) (c : ΓL) (R : List ΓL) :
    cleanUp.run 1 ⟨(1 : Fin 4), c :: L, w, R⟩ = ⟨(1 : Fin 4), L, c, w :: R⟩ := by
  simp [TM.run, TM.step, TM.halted, TM.move, cleanUp]

theorem run1_x (L : List ΓL) (R : List ΓL) :
    cleanUp.run 1 ⟨(1 : Fin 4), L, x, R⟩ = ⟨(2 : Fin 4), L, z, R⟩ := by
  simp [TM.run, TM.step, TM.halted, TM.move, cleanUp, x_ne_w]

/-- 空白块加一格的挪位。 -/
theorem rep_cons (n : ℕ) (R : List ΓL) :
    List.replicate n z ++ (z :: R) = List.replicate (n + 1) z ++ R := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

/-- 收尾处 `z` 段的对齐（`1 + n` 形的挪位）。 -/
theorem rep_cons1 (n : ℕ) (R : List ΓL) :
    List.replicate n z ++ (z :: R) = List.replicate (1 + n) z ++ R := by
  rw [show (1 : ℕ) + n = n + 1 from by omega, rep_cons n R]

/-- 收尾处 `z` 段的对齐：`z :: z^(k+1) ++ z :: R = z^(k+3) ++ R`。 -/
theorem rep_z3 (k : ℕ) (R : List ΓL) :
    z :: (List.replicate (k + 1) z ++ (z :: R)) = List.replicate (k + 3) z ++ R := by
  rw [show z :: (List.replicate (k + 1) z ++ (z :: R))
      = (z :: List.replicate (k + 1) z) ++ (z :: R) from rfl,
    show z :: List.replicate (k + 1) z = List.replicate (k + 2) z from
      (List.replicate_succ (n := k + 1) (a := z)).symm,
    rep_cons (k + 2) R]

/-! ## 3. 段走：状态 0 擦 `o`、状态 1 跳 `w` -/

/-- 状态 `0`：脚下是 `o`、左手 `n` 个 `o`、再往左是 `c`；`n+1` 步后停在 `c` 上，`n+1` 个 `z`。 -/
theorem walk0 : ∀ (n : ℕ) (c : ΓL) (L R : List ΓL),
    cleanUp.run (n + 1) ⟨(0 : Fin 4), List.replicate n o ++ (c :: L), o, R⟩
      = ⟨(0 : Fin 4), L, c, List.replicate (n + 1) z ++ R⟩
  | 0, c, L, R => by
    show cleanUp.run 1 ⟨(0 : Fin 4), c :: L, o, R⟩ = ⟨(0 : Fin 4), L, c, z :: R⟩
    exact run1_o L c R
  | n + 1, c, L, R => by
    rw [show n + 1 + 1 = 1 + (n + 1) from by omega, TM.run_add, List.replicate_succ,
      List.cons_append, run1_o (List.replicate n o ++ (c :: L)) o R, walk0 n c L (z :: R),
      rep_cons1 (n + 1) R]

/-- 状态 `1`：脚下是 `w`、左手 `n` 个 `w`、再往左是 `c`；`n+1` 步后停在 `c` 上，垫片原样留着。 -/
theorem walk1 : ∀ (n : ℕ) (c : ΓL) (L R : List ΓL),
    cleanUp.run (n + 1) ⟨(1 : Fin 4), List.replicate n w ++ (c :: L), w, R⟩
      = ⟨(1 : Fin 4), L, c, List.replicate (n + 1) w ++ R⟩
  | 0, c, L, R => by
    show cleanUp.run 1 ⟨(1 : Fin 4), c :: L, w, R⟩ = ⟨(1 : Fin 4), L, c, w :: R⟩
    exact run1_w L c R
  | n + 1, c, L, R => by
    rw [show n + 1 + 1 = 1 + (n + 1) from by omega, TM.run_add, List.replicate_succ,
      List.cons_append, run1_w (List.replicate n w ++ (c :: L)) w R, walk1 n c L (w :: R),
      show List.replicate (n + 1) w ++ (w :: R) = List.replicate (1 + (n + 1)) w ++ R from by
        rw [show w :: R = [w] ++ R from rfl, ← List.append_assoc,
          show List.replicate (n + 1) w ++ [w] = List.replicate (n + 1 + 1) w from
            (List.replicate_succ' (n := n + 1) (a := w)).symm,
          show n + 1 + 1 = 1 + (n + 1) from by omega]]

/-! ## 4. 主定理：`copyClean_run` -/

/-- **`copyClean_run`**：`copyRun` 的出口 `o^(k+1) s w^(W-k-2) x o^(k+1) | z` 经 `W+2` 步
变成定宽格 `o^(k+1) z w^(W-k-2)`，头停在格的 `z` 上，格后是 `z^(k+3)`。
步数 `W+2`：`1`（入口 `z`）+ `k+1`（擦残留）+ `1`（擦 `s`）+ `W-k-2`（跳垫片）+ `1`（`x → z`）。 -/
theorem copyClean_run (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL) :
    cleanUp.run (W + 2)
      ⟨(0 : Fin 4),
        List.replicate (k + 1) o ++ (s :: (List.replicate (W - k - 2) w
          ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩
      = ⟨(2 : Fin 4), List.replicate (k + 1) o ++ L, z,
          List.replicate (W - k - 2) w ++ List.replicate (k + 3) z ++ R⟩ := by
  obtain ⟨m, hm⟩ : ∃ m, W - k - 2 = m + 1 := ⟨W - k - 3, by omega⟩
  have hWk : W + 2 = k + m + 5 := by omega
  rw [hm, hWk,
    show k + m + 5 = 1 + (k + 1 + (1 + (m + 1 + 1))) from by omega, TM.run_add,
    show List.replicate (k + 1) o ++ (s :: (List.replicate (m + 1) w
        ++ (x :: (List.replicate (k + 1) o ++ L))))
      = o :: (List.replicate k o ++ (s :: (List.replicate (m + 1) w
        ++ (x :: (List.replicate (k + 1) o ++ L))))) from by
      rw [List.replicate_succ, List.cons_append],
    run1_z (List.replicate k o ++ (s :: (List.replicate (m + 1) w
      ++ (x :: (List.replicate (k + 1) o ++ L))))) o R,
    show k + 1 + (1 + (m + 1 + 1)) = (k + 1) + (1 + (m + 1 + 1)) from rfl, TM.run_add,
    walk0 k s (List.replicate (m + 1) w ++ (x :: (List.replicate (k + 1) o ++ L))) (z :: R),
    show 1 + (m + 1 + 1) = 1 + ((m + 1) + 1) from rfl, TM.run_add,
    show List.replicate (m + 1) w ++ (x :: (List.replicate (k + 1) o ++ L))
      = w :: (List.replicate m w ++ (x :: (List.replicate (k + 1) o ++ L))) from by
      rw [List.replicate_succ, List.cons_append],
    run1_s (List.replicate m w ++ (x :: (List.replicate (k + 1) o ++ L))) w
      (List.replicate (k + 1) z ++ (z :: R)),
    show (m + 1) + 1 = (m + 1) + 1 from rfl, TM.run_add,
    walk1 m x (List.replicate (k + 1) o ++ L)
      (z :: (List.replicate (k + 1) z ++ (z :: R))),
    run1_x (List.replicate (k + 1) o ++ L)
      (List.replicate (m + 1) w ++ (z :: (List.replicate (k + 1) z ++ (z :: R)))),
    rep_z3 k R, List.append_assoc]

#print axioms PvsNP.CopyFinish.copyClean_run

/-- **`copyClean_cell`**：同一个出口写成定宽格形 —— 带上从格首读是
`encCellW W k ++ z^(k+3) ++ R`，头停在格的 `z` 上。 -/
theorem copyClean_cell (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL) :
    (cleanUp.run (W + 2)
      ⟨(0 : Fin 4),
        List.replicate (k + 1) o ++ (s :: (List.replicate (W - k - 2) w
          ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩).left.reverse
      ++ (cleanUp.run (W + 2)
        ⟨(0 : Fin 4),
          List.replicate (k + 1) o ++ (s :: (List.replicate (W - k - 2) w
            ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩).head ::
        (cleanUp.run (W + 2)
          ⟨(0 : Fin 4),
            List.replicate (k + 1) o ++ (s :: (List.replicate (W - k - 2) w
              ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩).right
      = L.reverse ++ (encCellW W k ++ (List.replicate (k + 3) z ++ R)) := by
  rw [copyClean_run W k hW L R]
  simp only [List.reverse_append, List.reverse_replicate, List.append_assoc, encCellW]
  rfl

/-- **`copyClean_decode`**：干净格能被 `decodeCell` 读回来（值 `k`）。 -/
theorem copyClean_decode (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL) :
    Lookup.CfgCodec.decCell ((encCellW W k) ++ (List.replicate (k + 3) z ++ R))
      = some (k, false, List.replicate (W - (k + 2)) w ++ (List.replicate (k + 3) z ++ R)) :=
  decCellW_encCellW W k (by omega) _

/-! ## 5. 不停机 -/

/-- 状态 `0` 的段走里状态恒 `0`（含终点）。 -/
theorem walk0_state : ∀ (n : ℕ) (c : ΓL) (L R : List ΓL) (i : ℕ), i ≤ n + 1 →
    (cleanUp.run i ⟨(0 : Fin 4), List.replicate n o ++ (c :: L), o, R⟩).state = (0 : Fin 4)
  | 0, c, L, R, i, hi => by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · show (cleanUp.run 1 ⟨(0 : Fin 4), c :: L, o, R⟩).state = (0 : Fin 4)
      rw [run1_o L c R]
  | n + 1, c, L, R, i, hi => by
    cases i with
    | zero => rfl
    | succ j =>
      rw [show j + 1 = 1 + j from by omega, TM.run_add, List.replicate_succ,
        List.cons_append, run1_o (List.replicate n o ++ (c :: L)) o R]
      exact walk0_state n c L (z :: R) j (by omega)

/-- 状态 `1` 的段走里状态恒 `1`（含终点）。 -/
theorem walk1_state : ∀ (n : ℕ) (c : ΓL) (L R : List ΓL) (i : ℕ), i ≤ n + 1 →
    (cleanUp.run i ⟨(1 : Fin 4), List.replicate n w ++ (c :: L), w, R⟩).state = (1 : Fin 4)
  | 0, c, L, R, i, hi => by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · show (cleanUp.run 1 ⟨(1 : Fin 4), c :: L, w, R⟩).state = (1 : Fin 4)
      rw [run1_w L c R]
  | n + 1, c, L, R, i, hi => by
    cases i with
    | zero => rfl
    | succ j =>
      rw [show j + 1 = 1 + j from by omega, TM.run_add, List.replicate_succ,
        List.cons_append, run1_w (List.replicate n w ++ (c :: L)) w R]
      exact walk1_state n c L (w :: R) j (by omega)

/-- **`copyClean_noHalt`**：接受前 `W+1` 步内状态只在 `{0,1}`（不撞 `2`/`3`）。 -/
theorem copyClean_noHalt (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL) :
    ∀ i, i < W + 2 →
      (cleanUp.run i ⟨(0 : Fin 4),
        List.replicate (k + 1) o ++ (s :: (List.replicate (W - k - 2) w
          ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩).state ≠ (2 : Fin 4)
      ∧ (cleanUp.run i ⟨(0 : Fin 4),
        List.replicate (k + 1) o ++ (s :: (List.replicate (W - k - 2) w
          ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩).state ≠ (3 : Fin 4) := by
  obtain ⟨m, hW3⟩ : ∃ m, W = k + m + 3 := ⟨W - k - 3, by omega⟩
  have hm : W - k - 2 = m + 1 := by omega
  intro i hi
  set Q : List ΓL := List.replicate (k + 1) o ++ L with hQ
  set W1 : List ΓL := List.replicate (m + 1) w ++ (x :: Q) with hW1
  have hC0 : (⟨(0 : Fin 4), List.replicate (k + 1) o ++ (s :: (List.replicate (W - k - 2) w
      ++ (x :: Q))), z, R⟩ : Cfg (Fin 4) ΓL)
      = ⟨(0 : Fin 4), o :: (List.replicate k o ++ (s :: W1)), z, R⟩ := by
    rw [hm, List.replicate_succ, List.cons_append]
  have h0 : ∀ j, j ≤ k + 1 →
      (cleanUp.run (1 + j) ⟨(0 : Fin 4), o :: (List.replicate k o ++ (s :: W1)), z, R⟩).state
        = (0 : Fin 4) := by
    intro j hj
    rw [TM.run_add, run1_z]
    exact walk0_state k s W1 (z :: R) j hj
  have hC2 : cleanUp.run (k + 3) ⟨(0 : Fin 4), o :: (List.replicate k o ++ (s :: W1)), z, R⟩
      = ⟨(1 : Fin 4), List.replicate m w ++ (x :: Q), w,
          z :: (List.replicate (k + 1) z ++ (z :: R))⟩ := by
    rw [show k + 3 = 1 + ((k + 1) + 1) from by omega, TM.run_add, run1_z, TM.run_add,
      walk0 k s W1 (z :: R),
      show W1 = w :: (List.replicate m w ++ (x :: Q)) from by
        rw [hW1, List.replicate_succ, List.cons_append],
      run1_s (List.replicate m w ++ (x :: Q)) w (List.replicate (k + 1) z ++ (z :: R))]
  have h1 : ∀ j, j ≤ m + 1 →
      (cleanUp.run (k + 3 + j) ⟨(0 : Fin 4), o :: (List.replicate k o ++ (s :: W1)), z, R⟩).state
        = (1 : Fin 4) := by
    intro j hj
    rw [TM.run_add, hC2]
    exact walk1_state m x Q _ j hj
  have hWk : W + 2 = k + m + 5 := by omega
  have hi2 : i < k + m + 5 := by omega
  rw [hC0]
  rcases Nat.eq_zero_or_pos i with hz | hpos
  · rw [hz]
    show (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3
    exact ⟨by decide, by decide⟩
  · by_cases hle : i ≤ k + 2
    · obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
      rw [h0 j (by omega)]
      exact ⟨by decide, by decide⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = k + 3 + j := ⟨i - (k + 3), by omega⟩
      rw [h1 j (by omega)]
      exact ⟨by decide, by decide⟩

#print axioms PvsNP.CopyFinish.copyClean_noHalt

/-! ## 6. 具体实例验算 -/

-- `W = 4, k = 1`：6 步。带上：`o o x w | s | o o | z(head)` → `o o z w | z z z z`
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
example : cleanUp.run 6 ⟨(0 : Fin 4), [o, o, s, w, x, o, o], z, []⟩
    = ⟨(2 : Fin 4), [o, o], z, [w, z, z, z, z]⟩ := by decide

-- `W = 3, k = 0`：5 步。
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
example : cleanUp.run 5 ⟨(0 : Fin 4), [o, s, w, x, o], z, []⟩
    = ⟨(2 : Fin 4), [o], z, [w, z, z, z]⟩ := by decide


/-! ## 7. 重接到 `writeBack`：两段真跑 + 接口

E7 的 `writeBack_run` 给出 copyRun 的出口（定宽格**不干净**：多 `s`、源块留一份），
本节把 `cleanUp` 接在后面。

* §7.1 `writeBackClean_handover`：**无条件**。入口 = `writeBack_run` 的出口，
  `1` 步交接 + `cleanUp` 的 `W+2` 步 = 干净定宽格。
* §7.2 `writeBackClean_run`：整趟（入口 = E7 `writeBack_run` 的入口）。差**一格**
  `hSafe`：`writeBack` 在自己那 `writeBackSteps` 步里不停（见 NOTES §2）。
-/

/-- `navL ▸ copyRun ▸ cleanUp`。 -/
def writeBackClean : TM ((Fin 4 ⊕ Fin 10) ⊕ Fin 4) ΓL := writeBack.seq cleanUp

/-- **接口（无条件）**：`writeBack` 已经停在自己的接受态时，复合机
`1` 步交接 + `W+2` 步收尾 = 干净定宽格 `encCellW W k`（头在格的 `z` 上）。 -/
theorem writeBackClean_handover (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL) :
    writeBackClean.run (1 + (W + 2))
      ⟨Sum.inl writeBack.accept,
        List.replicate (k + 1) o ++ (s :: (List.replicate ((W - 1) - (k + 1)) w
          ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩
      = ⟨Sum.inr (2 : Fin 4), List.replicate (k + 1) o ++ L, z,
          List.replicate (W - k - 2) w ++ List.replicate (k + 3) z ++ R⟩ := by
  have hstep : writeBackClean.run 1
      ⟨Sum.inl writeBack.accept,
        List.replicate (k + 1) o ++ (s :: (List.replicate ((W - 1) - (k + 1)) w
          ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩
      = ⟨Sum.inr (0 : Fin 4),
        List.replicate (k + 1) o ++ (s :: (List.replicate ((W - 1) - (k + 1)) w
          ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩ := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, WriteBack.run_succ_eq, TM.run]
    exact TM.seq_step_accept (M := writeBack) (N := cleanUp) _ z R
  refine (TM.run_add (M := writeBackClean) 1 (W + 2) _).trans ?_
  rw [hstep]
  refine (PvsNP.EnumLoop.seq_run_inr_any (M := writeBack) (N := cleanUp) (by rfl)
    (⟨(0 : Fin 4), List.replicate (k + 1) o ++ (s :: (List.replicate ((W - 1) - (k + 1)) w
      ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩ : Cfg (Fin 4) ΓL) (W + 2)).trans ?_
  rw [show (W - 1) - (k + 1) = W - k - 2 from by omega, copyClean_run W k hW L R]

#print axioms PvsNP.CopyFinish.writeBackClean_handover

/-- **`writeBackClean_run`**（入口 = E7 `writeBack_run` 的入口）：`navL ▸ copyRun ▸ cleanUp`。
前提 `hSafe` 是唯一没自动化的那一格（writeBack 自己不停机；见 NOTES §2）。 -/
theorem writeBackClean_run (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL)
    (hSafe : ∀ i < writeBackSteps W k,
      (writeBack.run i ⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩).state ≠ writeBack.accept
      ∧ (writeBack.run i ⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩).state ≠ writeBack.reject) :
    writeBackClean.run (writeBackSteps W k + 1 + (W + 2))
      ⟨writeBackClean.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩
      = ⟨Sum.inr (2 : Fin 4), List.replicate (k + 1) o ++ (s :: L), z,
          List.replicate (W - k - 2) w ++ List.replicate (k + 3) z ++ R⟩ := by
  rw [show writeBackSteps W k + 1 + (W + 2) = writeBackSteps W k + (1 + (W + 2)) from by omega]
  have hA : writeBackClean.run (writeBackSteps W k)
      ⟨writeBackClean.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩
      = ⟨Sum.inl (writeBack.run (writeBackSteps W k)
          ⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
            List.replicate k o ++ (z :: R)⟩).state,
        (writeBack.run (writeBackSteps W k)
          ⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
            List.replicate k o ++ (z :: R)⟩).left,
        (writeBack.run (writeBackSteps W k)
          ⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
            List.replicate k o ++ (z :: R)⟩).head,
        (writeBack.run (writeBackSteps W k)
          ⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
            List.replicate k o ++ (z :: R)⟩).right⟩ :=
    TM.seq_run_inl_from (M := writeBack) (N := cleanUp)
      (⟨writeBack.start, s :: (List.replicate (W - 1) w ++ x :: s :: L), o,
        List.replicate k o ++ (z :: R)⟩ : Cfg (Fin 4 ⊕ Fin 10) ΓL) (writeBackSteps W k) hSafe
  refine (TM.run_add (M := writeBackClean) (writeBackSteps W k) (1 + (W + 2)) _).trans ?_
  rw [hA, writeBack_run W k hW L R]
  show writeBackClean.run (1 + (W + 2))
      ⟨Sum.inl writeBack.accept, List.replicate (k + 1) o ++ (s :: (List.replicate ((W - 1) - (k + 1)) w
        ++ (x :: (List.replicate (k + 1) o ++ (s :: L))))), z, R⟩
      = ⟨Sum.inr (2 : Fin 4), List.replicate (k + 1) o ++ (s :: L), z,
          List.replicate (W - k - 2) w ++ List.replicate (k + 3) z ++ R⟩
  exact writeBackClean_handover W k hW (s :: L) R

#print axioms PvsNP.CopyFinish.writeBackClean_run

end CopyFinish
end PvsNP
