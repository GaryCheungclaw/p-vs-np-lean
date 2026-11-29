import PvsNP.SingleClosed
import PvsNP.InitBridgeWire

/-!
# D47：K 拍 · **单机版**步数账（`singleTM5` 一台机器跑完 K 拍）

## 结论

* `runKSingle`：K 拍单机串联（每拍 `iterStepS`，acc 逐拍 `a ↦ a*n+c`）。
* `iterStepsSingle`：K 拍单机总步数（每拍 `roundSteps5`）。
* `runKSingle_eq_runKP`：单机 K 拍与三段两台 K 拍（`runKP`）**落点函数逐字相等**
  （用无条件的 `iterStep_single'` + `iterStepP_run`）。
* `iterStepsSingle_run`：单机 K 拍落点 = 名义 `runK_run` 的终点（逐字相同）。
* `iterStepsSingle_eq`：`iterStepsSingle = iterStepsKP + K`（相六合并每拍多 1 步）。
* `iterStepsSingle_le`：常数界 `≤ K * (Cs+1)`（`roundSteps ≤ Cs` 时；用
  `iterStepsKP_le_uniform` + `roundSteps5_eq`）。
* `iterStepsSingle_le'`：直接界 `≤ K * Cs`（`roundSteps5 ≤ Cs` 时）。

零 sorry、零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace IterSingle

open PvsNP.HeadTM3

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

/-- `K` 拍**单机**串联（每拍 `iterStepS`，acc 逐拍 `a ↦ a*n+c`）。 -/
def runKSingle (n c : ℕ) : ℕ → ℕ → Cfg ℕ ΓH → Cfg ℕ ΓH
  | 0, _, X => X
  | k+1, a, X => runKSingle n c k (a*n+c) (PvsNP.SingleFull5.iterStepS a n c X)

/-- `K` 拍单机总步数（每拍 `roundSteps5`，acc 逐拍更新）。 -/
def iterStepsSingle (n c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => PvsNP.SingleFull5.roundSteps5 a n c + iterStepsSingle n c k (a*n+c)

/-- **`runKSingle_eq_runKP`**：单机 K 拍与三段两台 K 拍（`runKP`）落点函数逐字相等。 -/
theorem runKSingle_eq_runKP (K a n c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    runKSingle n c K a (PvsNP.HornerPoly.roundIn a n L)
      = PvsNP.IterPhysical.runKP n c K a (PvsNP.HornerPoly.roundIn a n L) := by
  induction K generalizing a L with
  | zero => simp [runKSingle, PvsNP.IterPhysical.runKP]
  | succ k ih =>
    have hac : 1 ≤ a*n + c := by
      have : 1 ≤ a*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      omega
    simp only [runKSingle, PvsNP.IterPhysical.runKP]
    rw [PvsNP.SingleClosed.iterStep_single' (n := n) (c := c) (a := a) ha hc hn L]
    rw [PvsNP.IterPhysical.iterStepP_run a n c ha hc hn L]
    rw [ih (a*n + c) hac (hz :: hz :: (List.replicate (a+n) hz ++ L))]

/-- **`iterStepsSingle_run`**：K 拍单机落点 = 名义 `runK` 的终点（逐字相同）。 -/
theorem iterStepsSingle_run (K a n c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    runKSingle n c K a (PvsNP.HornerPoly.roundIn a n L)
      = PvsNP.HornerIter.runK n c K a (PvsNP.HornerPoly.roundIn a n L) := by
  rw [runKSingle_eq_runKP K a n c ha hc hn L]
  rw [PvsNP.IterPhysical.runKP_run K a n c ha hc hn L]
  exact (PvsNP.HornerIter.runK_run K a n c L).symm

/-- **`iterStepsSingle_eq`**：单机总步数 = 三段两台的账 + 每拍多出的 1 步。 -/
theorem iterStepsSingle_eq (K a n c : ℕ) :
    iterStepsSingle n c K a = PvsNP.IterPhysical.iterStepsKP n c K a + K := by
  induction K generalizing a with
  | zero => simp [iterStepsSingle, PvsNP.IterPhysical.iterStepsKP]
  | succ k ih =>
    simp only [iterStepsSingle, PvsNP.IterPhysical.iterStepsKP]
    rw [ih (a*n + c), PvsNP.SingleClosed.roundSteps5_eq a n c]
    omega

/-- **`iterStepsSingle_le`**：常数界（`roundSteps ≤ Cs` ⟹ 每拍 ≤ `Cs+1`，共 `K` 拍）。 -/
theorem iterStepsSingle_le (K a n c Cs : ℕ)
    (hCs : ∀ x, PvsNP.IterPhysical.roundSteps x n c ≤ Cs) :
    iterStepsSingle n c K a ≤ K * (Cs + 1) := by
  rw [iterStepsSingle_eq K a n c]
  have h : PvsNP.IterPhysical.iterStepsKP n c K a ≤ K * Cs :=
    PvsNP.InitBridgeWire.iterStepsKP_le_uniform n c K a Cs hCs
  calc PvsNP.IterPhysical.iterStepsKP n c K a + K ≤ K * Cs + K := Nat.add_le_add_right h K
    _ = K * (Cs + 1) := by ring

/-- **`iterStepsSingle_le'`**：紧界（`roundSteps5 ≤ Cs` 时，单机总步数 ≤ `K*Cs`）。 -/
theorem iterStepsSingle_le' (K a n c Cs : ℕ)
    (hCs : ∀ x, PvsNP.SingleFull5.roundSteps5 x n c ≤ Cs) :
    iterStepsSingle n c K a ≤ K * Cs := by
  induction K generalizing a with
  | zero => simp [iterStepsSingle]
  | succ k ih =>
    have h1 : PvsNP.SingleFull5.roundSteps5 a n c ≤ Cs := hCs a
    have h2 : iterStepsSingle n c k (a*n+c) ≤ k * Cs := ih (a*n+c)
    simp only [iterStepsSingle]
    calc PvsNP.SingleFull5.roundSteps5 a n c + iterStepsSingle n c k (a*n+c)
        ≤ Cs + k * Cs := Nat.add_le_add h1 h2
      _ = (k+1) * Cs := by ring

end IterSingle
end PvsNP
