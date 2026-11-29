import PvsNP.LiteralD16
import PvsNP.MulStepsClosed

/-!
# D18：把 `mulSteps_eq` 代进 `cycleSteps / cycleKSteps`（单一多项式，无 `mulSteps` 字样）

D17 给了 `mulSteps a b = a²b²+2a²b+2ab²+8ab+3a+4b+6`（`a,b ≥ 1`）。
D16 的步数闭式里 `mulSteps` 是唯一残留的原子。本文件一步 `rw` 把它消掉：

```
iterStepSteps a n c = a²n² + 2a²n + 2an² + 14an + 3a + 6n + 6c + 17
cycleSteps    a n c = a²n² + 2a²n + 2an² + 18an + 3a + 10n + 10c + 29
cycleKSteps   n c K a = Σ_{j<K} F(accK n c j a) + 3·accK n c K a + 3n + 8
                        （F(x) = x²n² + 2x²n + 2xn² + 14xn + 3x + 6n + 6c + 17）
```

`K` 拍那一支一次求和没法摊平成一个 `K` 的显式式子（`accK` 是 `a·n^j + c·…`，
自然形式是几何和），所以给的是「求和形 + 每项单体多项式」；`K = 0,1,2` 再给完全摊平版。
零 sorry、零 admit；未改任何已有 `.lean`。
-/

namespace PvsNP
namespace PolyD18

open PvsNP.HornerIter (iterStepSteps iterStepsK accK)

set_option maxHeartbeats 1000000

open scoped BigOperators

/-- 一拍的**单体**多项式（`mulSteps` 已消）。 -/
def oneStepPoly (a n c : ℕ) : ℕ :=
  a*a*n*n + 2*(a*a)*n + 2*a*(n*n) + 14*(a*n) + 3*a + 6*n + 6*c + 17

/-- **`iterStepSteps_poly`**：一拍四段和，纯多项式（`a, n ≥ 1`）。 -/
theorem iterStepSteps_poly (a n c : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    iterStepSteps a n c = oneStepPoly a n c := by
  rw [LiteralD16.iterStepSteps_eq, MulU.mulSteps_eq a n ha hn]
  simp only [oneStepPoly]
  ring

/-- **`cycleSteps_poly`**（乘法形）：直接代入版。 -/
theorem cycleSteps_poly_mul (a n c : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    Unflat.cycleSteps a n c
      = a*a*n*n + 2*(a*a)*n + 2*a*(n*n) + 8*(a*n) + 3*a + 4*n + 6
        + 10 * (a * n + c) + 6 * n + 23 := by
  rw [LiteralD16.cycleSteps_eq, MulU.mulSteps_eq a n ha hn]

/-- **`cycleSteps_poly`**：拍环的单一多项式（`a, n ≥ 1`）。 -/
theorem cycleSteps_poly (a n c : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    Unflat.cycleSteps a n c
      = a*a*n*n + 2*(a*a)*n + 2*a*(n*n) + 18*(a*n) + 3*a + 10*n + 10*c + 29 := by
  rw [cycleSteps_poly_mul a n c ha hn]
  ring

/-! ## `K` 拍：求和形 + 每项单体 -/

/-- `accK` 保持正（`n, a ≥ 1`）。 -/
theorem accK_pos (n c k a : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) : 1 ≤ accK n c k a := by
  induction k generalizing a with
  | zero => simpa [accK] using ha
  | succ k ih => exact ih (a * n + c) (by nlinarith)

/-- **`iterStepsK_poly`**：`K` 拍名义步数 = 逐拍单体多项式之和（`accK` 串起来）。 -/
theorem iterStepsK_poly (n c K a : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    iterStepsK n c K a
      = ∑ j ∈ Finset.range K, oneStepPoly (accK n c j a) n c := by
  induction K generalizing a with
  | zero => simp [iterStepsK]
  | succ K ih =>
    rw [LiteralD16.iterStepsK_succ, ih (a * n + c) (by nlinarith)]
    rw [MulU.mulSteps_eq a n ha hn]
    rw [Finset.sum_range_succ']
    have hshift : (∑ j ∈ Finset.range K, oneStepPoly (accK n c (j + 1) a) n c)
        = ∑ j ∈ Finset.range K, oneStepPoly (accK n c j (a * n + c)) n c := rfl
    rw [hshift]
    simp only [accK, oneStepPoly]
    ring_nf

/-- **`cycleKSteps_poly`**：`K` 拍闭环步数的单一（求和）形，`mulSteps` 已消。 -/
theorem cycleKSteps_poly (n c K a : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    Unflat.cycleKSteps n c K a
      = (∑ j ∈ Finset.range K, oneStepPoly (accK n c j a) n c)
        + 3 * accK n c K a + 3 * n + 8 := by
  rw [LiteralD16.cycleKSteps_eq, iterStepsK_poly n c K a hn ha]

/-! ## 小 `K` 完全摊平 -/

theorem cycleKSteps_poly_zero (n c a : ℕ) :
    Unflat.cycleKSteps n c 0 a = 3 * a + 3 * n + 8 := by
  rw [LiteralD16.cycleKSteps_eq]
  simp [iterStepsK, accK]

theorem cycleKSteps_poly_one (n c a : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    Unflat.cycleKSteps n c 1 a
      = a*a*n*n + 2*(a*a)*n + 2*a*(n*n) + 17*(a*n) + 3*a + 9*n + 9*c + 25 := by
  rw [LiteralD16.cycleKSteps_eq]
  simp only [iterStepsK, accK]
  rw [LiteralD16.iterStepSteps_eq, MulU.mulSteps_eq a n ha hn]
  ring

theorem cycleKSteps_poly_two (n c a : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    Unflat.cycleKSteps n c 2 a
      = oneStepPoly a n c + oneStepPoly (a * n + c) n c
        + 3 * ((a * n + c) * n + c) + 3 * n + 8 := by
  rw [cycleKSteps_poly n c 2 a hn ha]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [accK]

/-! ## `decide` 抽查：新式 = 旧式（真跑 `mulSteps` 数值） -/

example : Unflat.cycleSteps 2 3 1 = 279 := by decide

example : Unflat.cycleSteps 2 3 1
    = 2*2*3*3 + 2*(2*2)*3 + 2*2*(3*3) + 18*(2*3) + 3*2 + 10*3 + 10*1 + 29 := by
  rw [cycleSteps_poly 2 3 1 (by norm_num) (by norm_num)]

example : Unflat.cycleKSteps 3 2 2 1 = 930 := by decide

example : Unflat.cycleKSteps 3 2 2 1
    = oneStepPoly 1 3 2 + oneStepPoly (1 * 3 + 2) 3 2
      + 3 * ((1 * 3 + 2) * 3 + 2) + 3 * 3 + 8 := by
  rw [cycleKSteps_poly_two 3 2 1 (by norm_num) (by norm_num)]

example : Unflat.cycleKSteps 3 2 1 1 = 125 + 3 * 5 + 3 * 3 + 8 := by decide

#print axioms cycleSteps_poly
#print axioms cycleKSteps_poly
#print axioms iterStepsK_poly

end PolyD18
end PvsNP
