/-
T3 阶段 4b（续）：`copyRun` 主循环。

主循环在 `j = 0 .. k+1` 上跑 `k+1` 轮；每轮 `2*pad+8` 步：
  去源段消费一个 `o`（记成 `y`） → 回到 `x` → 写一个 `o`（`x` 右推一格）。
收尾：走过剩下的 `y` 段，回到 `s`，再把 `y` 全改回 `o`，进接受态。

判据：零报错、零 sorry、无新 axiom。
-/
import PvsNP.StepCopy

set_option autoImplicit false

open PvsNP Lookup Lookup.CfgCodec

namespace PvsNP
namespace StepWrite

/-- 单轮（对 `j` 分类：`j = 0` 用 `round_zero`，`j > 0` 用 `round_pos`）。 -/
theorem round_run (pad k j : ℕ) (L R : List ΓL) (hjk : j ≤ k) (hpad : j + 1 ≤ pad) :
    copyRun.run (2 * pad + 8) (phaseA pad k j L R) = phaseA pad k (j + 1) L R := by
  cases j with
  | zero => exact round_zero pad k L R (by omega)
  | succ j' => exact round_pos pad k (j' + 1) L R hjk hpad (by omega)

#print axioms PvsNP.StepWrite.round_run

/-- `m` 轮连跑（从第 `j` 轮开始）。 -/
theorem fold (pad k : ℕ) (L R : List ΓL) (hpad : k + 2 ≤ pad) :
    ∀ (m j : ℕ), j + m ≤ k + 1 →
      copyRun.run (m * (2 * pad + 8)) (phaseA pad k j L R) = phaseA pad k (j + m) L R
  | 0, j, _ => by
    show copyRun.run (0 * (2 * pad + 8)) (phaseA pad k j L R) = phaseA pad k (j + 0) L R
    rw [Nat.zero_mul]
    rfl
  | m + 1, j, hj => by
    rw [show (m + 1) * (2 * pad + 8) = (2 * pad + 8) + m * (2 * pad + 8) by ring]
    rw [TM.run_add]
    rw [round_run pad k j L R (by omega) (by omega)]
    rw [fold pad k L R hpad m (j + 1) (by omega)]
    rw [show j + 1 + m = j + (m + 1) by omega]

#print axioms PvsNP.StepWrite.fold

/-- 收尾：源段全空之后，走过剩下的 `y` 段回到 `s`，再把 `y` 全改回 `o`，进接受态。 -/
theorem finish_run (pad k : ℕ) (L R : List ΓL) (hpad : k + 1 ≤ pad) :
    copyRun.run (pad + 2 * k + 8) (phaseA pad k (k + 1) L R)
      = ⟨8, List.replicate (k + 1) o
            ++ (s :: (List.replicate (pad - (k + 1)) w
              ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩ := by
  have e : phaseA pad k (k + 1) L R
      = ⟨0, List.replicate (k + 1) o ++ L, x,
          List.replicate (pad - (k + 1)) w
            ++ (s :: (List.replicate (k + 1) y ++ (z :: R)))⟩ := by
    rw [show phaseA pad k (k + 1) L R
        = ⟨0, List.replicate (k + 1) o ++ L, x,
            List.replicate (pad - (k + 1)) w
              ++ (s :: (List.replicate (k + 1) y
                ++ (List.replicate (k + 1 - (k + 1)) o ++ (z :: R))))⟩ from rfl]
    rw [show k + 1 - (k + 1) = 0 from by omega]
    rfl
  have f1 : copyRun.run (pad - k)
      ⟨0, List.replicate (k + 1) o ++ L, x,
        List.replicate (pad - (k + 1)) w
          ++ (s :: (List.replicate (k + 1) y ++ (z :: R)))⟩
      = ⟨0, List.replicate (pad - (k + 1)) w
            ++ (x :: (List.replicate (k + 1) o ++ L)), s,
          List.replicate (k + 1) y ++ (z :: R)⟩ := by
    have h := toSep (pad - (k + 1)) (List.replicate (k + 1) o ++ L)
      (List.replicate (k + 1) y ++ (z :: R)) x (by decide)
    rw [show pad - (k + 1) + 1 = pad - k from by omega] at h
    exact h
  have f2 : copyRun.run 1
      ⟨0, List.replicate (pad - (k + 1)) w
            ++ (x :: (List.replicate (k + 1) o ++ L)), s,
          List.replicate (k + 1) y ++ (z :: R)⟩
      = ⟨1, s :: (List.replicate (pad - (k + 1)) w
            ++ (x :: (List.replicate (k + 1) o ++ L))), y,
          List.replicate k y ++ (z :: R)⟩ :=
    step_enter (List.replicate (pad - (k + 1)) w
      ++ (x :: (List.replicate (k + 1) o ++ L)))
      y (List.replicate k y ++ (z :: R))
  have f3 : copyRun.run (k + 2)
      ⟨1, s :: (List.replicate (pad - (k + 1)) w
            ++ (x :: (List.replicate (k + 1) o ++ L))), y,
          List.replicate k y ++ (z :: R)⟩
      = ⟨5, List.replicate (k + 1) y
            ++ (s :: (List.replicate (pad - (k + 1)) w
              ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩ := by
    have h := skipToZ k (s :: (List.replicate (pad - (k + 1)) w
        ++ (x :: (List.replicate (k + 1) o ++ L)))) R
    rw [StepErase.rep_shift k y (s :: (List.replicate (pad - (k + 1)) w
      ++ (x :: (List.replicate (k + 1) o ++ L))))] at h
    exact h
  have f4 : copyRun.run (k + 1 + 1)
      ⟨5, List.replicate (k + 1) y
            ++ (s :: (List.replicate (pad - (k + 1)) w
              ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩
      = ⟨5, List.replicate (pad - (k + 1)) w
            ++ (x :: (List.replicate (k + 1) o ++ L)), s,
          List.replicate (k + 1) y ++ (z :: R)⟩ :=
    leftOverY (k + 1) (List.replicate (pad - (k + 1)) w
      ++ (x :: (List.replicate (k + 1) o ++ L))) z R (Or.inr rfl)
  have f5 : copyRun.run 1
      ⟨5, List.replicate (pad - (k + 1)) w
            ++ (x :: (List.replicate (k + 1) o ++ L)), s,
          List.replicate (k + 1) y ++ (z :: R)⟩
      = ⟨7, s :: (List.replicate (pad - (k + 1)) w
            ++ (x :: (List.replicate (k + 1) o ++ L))), y,
          List.replicate k y ++ (z :: R)⟩ :=
    step_atS5 (List.replicate (pad - (k + 1)) w
      ++ (x :: (List.replicate (k + 1) o ++ L))) y (List.replicate k y ++ (z :: R))
  have f6 : copyRun.run (k + 2)
      ⟨7, s :: (List.replicate (pad - (k + 1)) w
            ++ (x :: (List.replicate (k + 1) o ++ L))), y,
          List.replicate k y ++ (z :: R)⟩
      = ⟨8, List.replicate (k + 1) o
            ++ (s :: (List.replicate (pad - (k + 1)) w
              ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩ := by
    have h := copy_restore k (s :: (List.replicate (pad - (k + 1)) w
      ++ (x :: (List.replicate (k + 1) o ++ L)))) R
    rw [StepErase.rep_shift k o (s :: (List.replicate (pad - (k + 1)) w
      ++ (x :: (List.replicate (k + 1) o ++ L))))] at h
    exact h
  have h := glue (glue (glue (glue (glue f1 f2) f3) f4) f5) f6
  rw [show pad - k + 1 + (k + 2) + (k + 1 + 1) + 1 + (k + 2) = pad + 2 * k + 8 from by omega] at h
  rw [← e] at h
  exact h

#print axioms PvsNP.StepWrite.finish_run

/-- **主定理**：`copyRun` 把「源段 `o^(k+1)`」抄成「格内 `o^(k+1)`」，源段变成 `y` 再复原成 `o`。 -/
theorem copyRun_run (k pad : ℕ) (L R : List ΓL) (hpad : k + 2 ≤ pad) :
    copyRun.run ((k + 1) * (2 * pad + 8) + (pad + 2 * k + 8))
      ⟨0, L, x, List.replicate pad w ++ (s :: (List.replicate (k + 1) o ++ (z :: R)))⟩
      = ⟨8, List.replicate (k + 1) o
            ++ (s :: (List.replicate (pad - (k + 1)) w
              ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩ := by
  have e0 : phaseA pad k 0 L R
      = ⟨0, L, x, List.replicate pad w
          ++ (s :: (List.replicate (k + 1) o ++ (z :: R)))⟩ := rfl
  have h1 := fold pad k L R hpad (k + 1) 0 (by omega)
  have h2 := finish_run pad k L R (by omega)
  rw [TM.run_add]
  rw [← e0]
  rw [h1]
  rw [show (0 + (k + 1)) = (k + 1) from by omega]
  exact h2

#print axioms PvsNP.StepWrite.copyRun_run

/-! ## 具体实例验算 -/

-- `k = 1, pad = 3`：`41` 步
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
example : copyRun.run 41 ⟨0, [], x, [w, w, w, s, o, o, z]⟩
    = ⟨8, [o, o, s, w, x, o, o], z, []⟩ := by decide

-- `k = 0, pad = 2`：`22` 步
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
example : copyRun.run 22 ⟨0, [], x, [w, w, s, o, z]⟩
    = ⟨8, [o, s, w, x, o], z, []⟩ := by decide

end StepWrite
end PvsNP
