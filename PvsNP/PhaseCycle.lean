import PvsNP.PhaseRearm

/-!
# S2 阶段机（第四层）：一个完整周期的两段 —— `Q-1` 回合 + 回充

单带头不能把带子收缩，所以「消费完整个计数器」会在带子左端留下一个空白格（`decCtr` 的
`dc4_hw_nil`）。本层因此让阶段只跑 **`Q-1` 回合**（全部走 `decCtr_spec` 的「继续」路径，
带子长度不变），再由 `rearmTM` 把 `ctxA^(Q-1) ++ [hw]` 充回 `hw^Q`。于是周期闭合：

```
InvR n Q 0 reg0
  --loopTM, TS 步-->        InvR n Q (Q-1) reg0        （停在阶段起点态，非停机）
  --rearmTM, rearmCost 步-->  带子 = InvR n Q 0 (reg0 ++ regOf n (Q-1)) 的带子
```

最后那条「带子等于下一周期的入口带子」就是「停机时停在可继续的形态」的严格版本。

* `TS` / `loop_short`：`Q-1` 回合的步数与 run 引理（任意已有副本区）；
* `cycle_loop` / `cycle_rearm` / `cycle_handoff`：一个周期的两段与交接；
* `cycle_bound`：周期步数收成 `C_表 + O(S) + O(|Q|)`。

判据：零 sorry、零 admit、无新 axiom。
-/

namespace PvsNP
namespace PhaseLoop

open PvsNP HeadTM3 HoldCfgH RoundCtx RoundCopy DecCtr LoopS1b

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-! ## 1. `Q-1` 回合的步数 -/

/-- `r` 个「继续」路径回合的步数（`L0` = 已有副本区长度，周期内不变）。 -/
def TS (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, i, L0 => pCost n i + (2 * n + 2) * L0
  | (r + 2), i, L0 => (pCost n i + (2 * n + 2) * L0) + TS n (r + 1) (i + 1) L0

/-- `TS` 是 `T` 加 `1` 再加一个线性项（`T` 的基例是 `pLast = pCost - 1`）。 -/
theorem TS_eq (n : ℕ) : ∀ r i L0, 1 ≤ r →
    TS n r i L0 = T n r i + 1 + r * (2 * n + 2) * L0
  | 0, i, L0, hr => by omega
  | 1, i, L0, _ => by
    rw [show TS n 1 i L0 = pCost n i + (2 * n + 2) * L0 from rfl,
      show T n 1 i = pLast n i from rfl, pLast_add_one]
    ring
  | (r + 2), i, L0, _ => by
    have ih := TS_eq n (r + 1) (i + 1) L0 (by omega)
    rw [show TS n (r + 2) i L0
        = (pCost n i + (2 * n + 2) * L0) + TS n (r + 1) (i + 1) L0 from rfl, ih,
      show T n (r + 2) i = pCost n i + T n (r + 1) (i + 1) from rfl]
    ring

/-- **`Q-1` 回合**：`InvR i → InvR (i+r)`，只要 `i + r ≤ Q-1`（不碰最后那一格）。 -/
theorem loop_short (n Q : ℕ) (hn : 1 ≤ n) (reg0 : List ΓH)
    (hpass0 : ∀ x ∈ reg0, PassThru x) :
    ∀ r i, i + r ≤ Q - 1 →
      loopTM.run (TS n r i reg0.length) (InvR n Q i reg0) = InvR n Q (i + r) reg0
  | 0, i, _ => by
    show loopTM.run 0 (InvR n Q i reg0) = InvR n Q (i + 0) reg0
    rw [show i + 0 = i from by omega]
    rfl
  | 1, i, h => by
    have hir : i + 1 < Q := by omega
    rw [show TS n 1 i reg0.length = pCost n i + (2 * n + 2) * reg0.length from rfl,
      iter_run_R n Q i hn hir reg0 hpass0,
      show i + 1 = i + 1 from rfl]
  | (r + 2), i, h => by
    have hir : i + 1 < Q := by omega
    rw [show TS n (r + 2) i reg0.length
        = (pCost n i + (2 * n + 2) * reg0.length) + TS n (r + 1) (i + 1) reg0.length from rfl,
      TM.run_add, iter_run_R n Q i hn hir reg0 hpass0,
      show i + (r + 2) = (i + 1) + (r + 1) from by omega]
    exact loop_short n Q hn reg0 hpass0 (r + 1) (i + 1) (by omega)

/-- `Q-1` 回合全程不停机（终点是阶段起点态）。 -/
theorem loop_short_safe (n Q : ℕ) (hn : 1 ≤ n) (reg0 : List ΓH)
    (hpass0 : ∀ x ∈ reg0, PassThru x) (_hQ : 1 ≤ Q) :
    ∀ j < TS n (Q - 1) 0 reg0.length,
      (loopTM.run j (InvR n Q 0 reg0)).state ≠ loopTM.accept
      ∧ (loopTM.run j (InvR n Q 0 reg0)).state ≠ loopTM.reject := by
  have hrun := loop_short n Q hn reg0 hpass0 (Q - 1) 0 (by omega)
  have hacc : (InvR n Q (0 + (Q - 1)) reg0).state ≠ loopTM.accept := by
    simp only [InvR, loopTM_accept]
    simp
  have hrej : (InvR n Q (0 + (Q - 1)) reg0).state ≠ loopTM.reject := by
    simp only [InvR]
    rw [show loopTM.reject = (Sum.inr 3 : LoopQ) from rfl]
    simp
  exact seg_safe hrun hacc hrej

/-! ## 2. 周期的两段 -/

/-- 周期第一段：`Q-1` 回合，停在阶段起点态（可继续）。 -/
theorem cycle_loop (n Q : ℕ) (hn : 1 ≤ n) (_hQ : 1 ≤ Q) (reg0 : List ΓH)
    (hpass0 : ∀ x ∈ reg0, PassThru x) :
    loopTM.run (TS n (Q - 1) 0 reg0.length) (InvR n Q 0 reg0) = InvR n Q (Q - 1) reg0 := by
  have h := loop_short n Q hn reg0 hpass0 (Q - 1) 0 (by omega)
  rw [show 0 + (Q - 1) = Q - 1 from by omega] at h
  exact h

/-- 周期第二段：计数器回充，读头回到第二道墙。 -/
theorem cycle_rearm (n Q : ℕ) (hn : 1 ≤ n) (hQ : 2 ≤ Q) (reg0 : List ΓH) :
    rearmTM.run (rearmCost n Q)
      ⟨2, List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs,
        reg0 ++ regOf n (Q - 1)⟩
    = ⟨0, List.replicate n hw ++ (hs :: List.replicate Q hw), hs,
        reg0 ++ regOf n (Q - 1)⟩ :=
  rearm_run n Q hn hQ _

/-- **交接**：回充后的带子 = 下一周期入口 `InvR n Q 0 (reg0 ++ regOf n (Q-1))` 的带子。 -/
theorem cycle_handoff (n Q : ℕ) (reg0 : List ΓH) :
    ((List.replicate n hw ++ (hs :: List.replicate Q hw), hs, reg0 ++ regOf n (Q - 1))
      : List ΓH × ΓH × List ΓH)
      = ((InvR n Q 0 (reg0 ++ regOf n (Q - 1))).left,
          (InvR n Q 0 (reg0 ++ regOf n (Q - 1))).head,
          (InvR n Q 0 (reg0 ++ regOf n (Q - 1))).right) := by
  simp [InvR, regOf]

/-! ## 3. 周期步数与形状 -/

/-- 一个完整周期的步数。 -/
def cycCost (n Q L0 : ℕ) : ℕ := TS n (Q - 1) 0 L0 + rearmCost n Q

/-- **周期步数界**（`C_表 + O(S) + O(|Q|)` 形状）：
前半是表常数（`n` = 表宽、`Q` = 表行数），副本区长度那一项斜率 `(Q-1)(2n+2)`,
回充是 `O(Q + n)`。 -/
theorem cycle_bound (n Q L0 : ℕ) (hQ : 2 ≤ Q) :
    cycCost n Q L0
      ≤ ((Q - 1) * (2 * n ^ 2 + 10 * n + 20)
          + (2 * n ^ 2 + 4 * n + 4) * ((Q - 1) * (Q - 1)))
        + (Q - 1) * (2 * n + 2) * L0
        + (2 * Q + 2 * n + 3) := by
  have hQ1 : 1 ≤ Q - 1 := by omega
  have hTS := TS_eq n (Q - 1) 0 L0 hQ1
  have hdiv : (Q - 1) * (Q - 1 - 1) / 2 ≤ (Q - 1) * (Q - 1) := by
    refine le_trans (Nat.div_le_self _ _) ?_
    exact Nat.mul_le_mul_left (Q - 1) (Nat.sub_le (Q - 1) 1)
  have hm : (2 * n ^ 2 + 4 * n + 4) * ((Q - 1) * (Q - 1 - 1) / 2)
      ≤ (2 * n ^ 2 + 4 * n + 4) * ((Q - 1) * (Q - 1)) := Nat.mul_le_mul_left _ hdiv
  have hkey : T n (Q - 1) 0 + 1
      = (Q - 1) * (2 * n ^ 2 + 10 * n + 20)
        + (2 * n ^ 2 + 4 * n + 4) * ((Q - 1) * (Q - 1 - 1) / 2) := by
    have hT := T_closed n (Q - 1) hQ1
    have hpos : 0 < (Q - 1) * (2 * n ^ 2 + 10 * n + 20) :=
      Nat.mul_pos (by omega) (by positivity)
    generalize (Q - 1) * (2 * n ^ 2 + 10 * n + 20) = A at hT hpos ⊢
    generalize (2 * n ^ 2 + 4 * n + 4) * ((Q - 1) * (Q - 1 - 1) / 2) = Y at hT ⊢
    omega
  rw [show cycCost n Q L0 = (T n (Q - 1) 0 + 1 + (Q - 1) * (2 * n + 2) * L0)
      + (2 * Q + 2 * n + 3) from by rw [cycCost, hTS, rearmCost], hkey]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left hm ((Q - 1) * (2 * n ^ 2 + 10 * n + 20))) _) _

/-! ## 4. 实测 -/

/-- `n = 1, Q = 2`：周期前半 1 回合（`pCost 1 0 = 32` 步）。 -/
example : TS 1 1 0 0 = 32 := by decide

/-- 整周期 = `32 + rearmCost 1 2 = 32 + 9 = 41`。 -/
example : cycCost 1 2 0 = 41 := by decide

/-- 有已有副本区（`L0 = 4`）时线性项生效：`32 + 1·4·4 + 9 = 57`。 -/
example : cycCost 1 2 4 = 57 := by decide

end PhaseLoop
end PvsNP
