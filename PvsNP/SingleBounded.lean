/-
# D33：有界 `hsafe`（相内不误停）—— 通用拼装件 + `addU` 全证

`SingleChain.run_shift2_upto` 要把相 `M` 的 `k` 步搬进 `singleTM2`，前提是
`hsafe : ∀ j ≤ k, o + (M.run j c).state < bnd ∧ …`。本文件给：

1. **通用拼装件**（机器无关）：
   * `not_halted_of_ne`：`state ≠ accept ∧ ≠ reject → ¬ halted`；
   * `hsafe_add` — 两段 `hsafe` 用 `run_add` 拼成一整段的 `hsafe`
     （「首次到 accept 的步数」= 两段和，只要两段各自没到）；
   * `hsafe_shift`：`hsafe` 在左加常数的步数上弱化（`j < k → j < k + t`）。
2. **状态停滞引理**（`walkR_state` / `walkL_state`）：`addU` 的两条走带
   （`state = 1` 右行、`state = 2` 左行）在整段行走中**状态恒为 q**，
   故 `j ≤ n` 内都不落 `accept = 9`。
3. **`addU_hsafe`**：`1 ≤ p, 1 ≤ q` 时，`addU` 从入口跑 `addSteps p q` 步之内
   （`j < addSteps p q`）状态恒 `≠ 9`（且 `≠ 99`）——「首次到 accept 在最后一步」。

零 sorry / 零 admit；不改任何已有 `.lean`。
-/
import PvsNP.CrossR
import PvsNP.AddU

namespace PvsNP
namespace SingleBounded

open PvsNP.HeadTM3
open PvsNP.AddU

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

/-! ## 1. 通用拼装件（机器无关） -/

/-- `state` 不是停机态 ⟹ 未停机。 -/
theorem not_halted_of_ne (M : TM ℕ ΓH) (c : Cfg ℕ ΓH)
    (h1 : c.state ≠ M.accept) (h2 : c.state ≠ M.reject) : ¬ M.halted c := by
  rintro (h | h)
  · exact h1 h
  · exact h2 h

/-- **`hsafe` 拼接**：前 `k` 步没停、第 `k` 步也没停、后 `m` 步没停 ⟹ 前 `k+m` 步都没停。 -/
theorem hsafe_add (M : TM ℕ ΓH) (c : Cfg ℕ ΓH) (k m : ℕ)
    (h1 : ∀ j, j < k → ¬ M.halted (M.run j c))
    (hk : ¬ M.halted (M.run k c))
    (h2 : ∀ j, j < m → ¬ M.halted (M.run j (M.run k c))) :
    ∀ j, j < k + m → ¬ M.halted (M.run j c) := by
  intro j hj
  rcases Nat.lt_or_ge j k with hjk | hjk
  · exact h1 j hjk
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
    rw [TM.run_add (m := k) (n := t)]
    exact h2 t (by omega)

/-- 段内的 `hsafe` 可弱化到更短的窗口（多出来的步数不管）。 -/
theorem hsafe_le (M : TM ℕ ΓH) (c : Cfg ℕ ΓH) (k n : ℕ) (hkn : n ≤ k)
    (h : ∀ j, j < k → ¬ M.halted (M.run j c)) :
    ∀ j, j < n → ¬ M.halted (M.run j c) :=
  fun j hj => h j (by omega)

/-! ## 2. `addU` 走带时状态恒定 -/

/-- **右行走带（`state = q` 恒定）**：从 `cfH q L (x^n ++ R)` 走 `j ≤ n` 步，状态还是 `q`。
（与 `addU.walkR_rep` 同归纳结构，只多带一条「状态」不变量。） -/
theorem walkR_state (q : ℕ) (hq : q ≠ 9) (hq' : q ≠ 99) (x : ΓH)
    (hdx : addU.δ q x = (q, x, Dir.right)) :
    ∀ (n : ℕ) (L R : List ΓH), ∀ j ≤ n,
      (addU.run j (cfH q L (List.replicate n x ++ R))).state = q
  | 0, L, R => by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    change (cfH q L (List.replicate 0 x ++ R)).state = q
    rw [List.replicate_zero, List.nil_append]
    cases R <;> rfl
  | (n + 1), L, R => by
    intro j hj
    rw [List.replicate_succ, List.cons_append]
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0; rfl
    · have hstep : addU.step (cfH q L (x :: (List.replicate n x ++ R)))
          = cfH q (x :: L) (List.replicate n x ++ R) :=
        step_right q q x x hq hq' hdx L (List.replicate n x ++ R)
      rw [show j = 1 + (j - 1) from by omega, TM.run_add (m := 1),
        show addU.run 1 (cfH q L (x :: (List.replicate n x ++ R)))
          = addU.step (cfH q L (x :: (List.replicate n x ++ R))) from rfl, hstep]
      exact walkR_state q hq hq' x hdx n (x :: L) R (j - 1) (by omega)

/-- **左行走带（`state = 2` 恒定）**：从 `cfH 2 (hw^n ++ L') (hw :: R)` 走 `j ≤ n` 步，状态恒 `2`。 -/
theorem walkL_state :
    ∀ (n : ℕ) (L' : List ΓH) (R : List ΓH), ∀ j ≤ n,
      (addU.run j (cfH 2 (List.replicate n hw ++ L') (hw :: R))).state = 2
  | 0, L', R => by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | (n + 1), L', R => by
    intro j hj
    rw [List.replicate_succ, List.cons_append]
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0; rfl
    · have hstep : addU.step (cfH 2 (hw :: (List.replicate n hw ++ L')) (hw :: R))
          = cfH 2 (List.replicate n hw ++ L') (hw :: (hw :: R)) := by
        simpa using step_left 2 2 hw hw (by decide) (by decide) d2_hw hw
          (List.replicate n hw ++ L') R
      rw [show j = 1 + (j - 1) from by omega, TM.run_add (m := 1),
        show addU.run 1 (cfH 2 (hw :: (List.replicate n hw ++ L')) (hw :: R))
          = addU.step (cfH 2 (hw :: (List.replicate n hw ++ L')) (hw :: R)) from rfl, hstep]
      exact walkL_state n L' (hw :: R) (j - 1) (by omega)

/-! ## 3. `addU_hsafe`：相内不误停 -/

/-- `cfH 0/1/2` 形配置未停机（`accept = 9`、`reject = 99`）。 -/
theorem nh_cfH0 (L r : List ΓH) : ¬ addU.halted (cfH 0 L r) := by
  cases r <;> simp [TM.halted, cfH, addU]

theorem nh_cfH1 (L r : List ΓH) : ¬ addU.halted (cfH 1 L r) := by
  cases r <;> simp [TM.halted, cfH, addU]

theorem nh_cfH2 (L r : List ΓH) : ¬ addU.halted (cfH 2 L r) := by
  cases r <;> simp [TM.halted, cfH, addU]

/-- 状态已知为 `q`（`q ∈ {0,1,2}`）的配置未停机。 -/
theorem nh_of_state1 {c : Cfg ℕ ΓH} (h : c.state = 1) : ¬ addU.halted c :=
  not_halted_of_ne addU c (by rw [h]; simp [addU]) (by rw [h]; simp [addU])

theorem nh_of_state2 {c : Cfg ℕ ΓH} (h : c.state = 2) : ¬ addU.halted c :=
  not_halted_of_ne addU c (by rw [h]; simp [addU]) (by rw [h]; simp [addU])

/-- **`addU_hsafe`**（`p, q ≥ 1`）：`addU` 从入口跑 `addSteps p q` 步，
`j < addSteps p q` 内从未停机（「首次到 accept」正是第 `addSteps p q` 步）。 -/
theorem addU_hsafe (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (L : List ΓH) :
    ∀ j, j < addSteps p q → ¬ addU.halted
      (addU.run j (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  -- 入口 = `hw :: (hw^p' ++ hx :: …)`
  have hc0 : cfH 0 L (List.replicate (p' + 1) hw ++ (hx :: (List.replicate q hw ++ [hz])))
      = cfH 0 L (hw :: (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz])))) := by
    rw [List.replicate_succ, List.cons_append]
  -- 第 1 步（吃掉块首 `hw`）→ 状态 1 的尾巴口 `A1`
  have h1c : addU.run 1
        (cfH 0 L (hw :: (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz])))))
      = cfH 1 (hz :: L) (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz]))) := by
    rw [run_one]
    exact step_right 0 1 hw hz (by decide) (by decide) d0_hw L
      (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz])))
  -- 尾巴（状态 1）三截的等式：`p'` 步右行 → 1 步吃 `hx` → `q` 步右行
  have hwA : addU.run p' (cfH 1 (hz :: L) (List.replicate p' hw
        ++ (hx :: (List.replicate q hw ++ [hz]))))
      = cfH 1 (List.replicate p' hw ++ hz :: L) (hx :: (List.replicate q hw ++ [hz])) :=
    walkR_rep 1 (by decide) (by decide) hw d1_hw p' (hz :: L)
      (hx :: (List.replicate q hw ++ [hz]))
  have hwB : addU.run 1 (cfH 1 (List.replicate p' hw ++ hz :: L)
        (hx :: (List.replicate q hw ++ [hz])))
      = cfH 1 (hw :: (List.replicate p' hw ++ hz :: L)) (List.replicate q hw ++ [hz]) := by
    rw [run_one]
    exact step_right 1 1 hx hw (by decide) (by decide) d1_hx
      (List.replicate p' hw ++ hz :: L) (List.replicate q hw ++ [hz])
  have htwA : ∀ j, j < p' → ¬ addU.halted (addU.run j
        (cfH 1 (hz :: L) (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz]))))) := by
    intro j hj
    exact nh_of_state1 (walkR_state 1 (by decide) (by decide) hw d1_hw p' (hz :: L)
      (hx :: (List.replicate q hw ++ [hz])) j (by omega))
  have htwAk : ¬ addU.halted (addU.run p'
        (cfH 1 (hz :: L) (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz]))))) := by
    rw [hwA]; exact nh_cfH1 _ _
  have htwB1 : ∀ j, j < 1 → ¬ addU.halted (addU.run j
        (cfH 1 (List.replicate p' hw ++ hz :: L) (hx :: (List.replicate q hw ++ [hz])))) := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact nh_cfH1 _ _
  have htwBk : ¬ addU.halted (addU.run 1
        (cfH 1 (List.replicate p' hw ++ hz :: L) (hx :: (List.replicate q hw ++ [hz])))) := by
    rw [hwB]; exact nh_cfH1 _ _
  have htwB2 : ∀ j, j < q → ¬ addU.halted (addU.run j
        (cfH 1 (hw :: (List.replicate p' hw ++ hz :: L)) (List.replicate q hw ++ [hz]))) := by
    intro j hj
    exact nh_of_state1 (walkR_state 1 (by decide) (by decide) hw d1_hw q
      (hw :: (List.replicate p' hw ++ hz :: L)) [hz] j (by omega))
  -- 尾巴第二截（`1 + q` 步）
  have htailB : ∀ j, j < 1 + q → ¬ addU.halted (addU.run j
        (cfH 1 (List.replicate p' hw ++ hz :: L) (hx :: (List.replicate q hw ++ [hz])))) := by
    refine hsafe_add addU _ 1 q htwB1 htwBk ?_
    intro j hj
    rw [hwB]
    exact htwB2 j hj
  -- 尾巴整段（`p' + 1 + q` 步）
  have htw : ∀ j, j < p' + 1 + q → ¬ addU.halted (addU.run j
        (cfH 1 (hz :: L) (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz]))))) := by
    have := hsafe_add addU _ p' (1 + q) htwA htwAk (by
      intro j hj
      rw [hwA]
      exact htailB j hj)
    intro j hj
    exact this j (by omega)
  -- 相 A 整段（`1 + (p'+1+q)` 步）
  have hseg1 : ∀ j, j < 1 + (p' + 1 + q) → ¬ addU.halted (addU.run j
        (cfH 0 L (hw :: (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz])))))) := by
    refine hsafe_add addU _ 1 (p' + 1 + q) ?_ ?_ ?_
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact nh_cfH0 _ _
    · rw [h1c]; exact nh_cfH1 _ _
    · intro j hj
      rw [h1c]
      exact htw j hj
  have hksegE : addU.run (1 + (p' + 1 + q))
        (cfH 0 L (hw :: (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz])))))
      = cfH 1 (List.replicate (p' + 1 + q) hw ++ hz :: L) [hz] := by
    rw [← hc0, phaseA_p1 (p' + 1) q L (by omega)]
  have hkseg1 : ¬ addU.halted (addU.run (1 + (p' + 1 + q))
        (cfH 0 L (hw :: (List.replicate p' hw ++ (hx :: (List.replicate q hw ++ [hz])))))) := by
    rw [hksegE]; exact nh_cfH1 _ _
  -- 相 B（`s = p'+1+q`，`s+2` 步）：转身 → 左行 → 接受
  have hrep : List.replicate (p' + 1 + q) hw
      = hw :: List.replicate ((p' + 1 + q) - 1) hw := by
    conv_lhs => rw [show p' + 1 + q = ((p' + 1 + q) - 1) + 1 from by omega]
    rw [List.replicate_succ]
  have hTurnE : addU.run 1 (cfH 1 (List.replicate (p' + 1 + q) hw ++ hz :: L) [hz])
      = cfH 2 (List.replicate ((p' + 1 + q) - 1) hw ++ hz :: L) (hw :: (hz :: [])) := by
    rw [run_one, hrep, List.cons_append]
    exact step_left 1 2 hz hz (by decide) (by decide) d1_hz hw
      (List.replicate ((p' + 1 + q) - 1) hw ++ hz :: L) []
  have hTurnK : ¬ addU.halted (addU.run 1
        (cfH 1 (List.replicate (p' + 1 + q) hw ++ hz :: L) [hz])) := by
    rw [hTurnE]; exact nh_cfH2 _ _
  have hD1 : ∀ j, j < (p' + 1 + q) - 1 + 1 → ¬ addU.halted (addU.run j
        (cfH 2 (List.replicate ((p' + 1 + q) - 1) hw ++ hz :: L) (hw :: (hz :: [])))) := by
    intro j hj
    exact nh_of_state2 (walkL_state ((p' + 1 + q) - 1) (hz :: L) (hz :: []) j (by omega))
  have hDk : ¬ addU.halted (addU.run ((p' + 1 + q) - 1 + 1)
        (cfH 2 (List.replicate ((p' + 1 + q) - 1) hw ++ hz :: L) (hw :: (hz :: [])))) := by
    rw [walkL_hz L ((p' + 1 + q) - 1) (hz :: [])]
    exact nh_cfH2 _ _
  have hD2 : ∀ j, j < 1 → ¬ addU.halted (addU.run j
        (cfH 2 L (hz :: (List.replicate ((p' + 1 + q) - 1) hw ++ hw :: (hz :: []))))) := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact nh_cfH2 _ _
  have hseg2 : ∀ j, j < (p' + 1 + q) + 2 → ¬ addU.halted (addU.run j
        (cfH 1 (List.replicate (p' + 1 + q) hw ++ hz :: L) [hz])) := by
    have hTail2 : ∀ j, j < ((p' + 1 + q) - 1 + 1) + 1 → ¬ addU.halted (addU.run j
          (cfH 2 (List.replicate ((p' + 1 + q) - 1) hw ++ hz :: L) (hw :: (hz :: [])))) := by
      refine hsafe_add addU _ ((p' + 1 + q) - 1 + 1) 1 hD1 hDk ?_
      intro j hj
      rw [walkL_hz L ((p' + 1 + q) - 1) (hz :: [])]
      exact hD2 j hj
    have hTurn1 : ∀ j, j < 1 → ¬ addU.halted (addU.run j
          (cfH 1 (List.replicate (p' + 1 + q) hw ++ hz :: L) [hz])) := by
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact nh_cfH1 _ _
    have hAll : ∀ j, j < 1 + (((p' + 1 + q) - 1 + 1) + 1) → ¬ addU.halted (addU.run j
          (cfH 1 (List.replicate (p' + 1 + q) hw ++ hz :: L) [hz])) := by
      refine hsafe_add addU _ 1 (((p' + 1 + q) - 1 + 1) + 1) hTurn1 hTurnK ?_
      intro j hj
      rw [hTurnE]
      exact hTail2 j hj
    intro j hj
    exact hAll j (by omega)
  -- 总拼
  have hN : addSteps (p' + 1) q = (1 + (p' + 1 + q)) + ((p' + 1 + q) + 2) := by
    unfold addSteps; omega
  rw [hc0, hN]
  refine hsafe_add addU _ (1 + (p' + 1 + q)) ((p' + 1 + q) + 2) hseg1 hkseg1 ?_
  intro j hj
  rw [hksegE]
  exact hseg2 j hj

end SingleBounded
end PvsNP
