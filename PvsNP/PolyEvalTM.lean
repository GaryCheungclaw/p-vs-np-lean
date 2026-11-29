import PvsNP.HornerIter
import PvsNP.EvalPolyTM

/-!
# D11：把 Horner 迭代骨架接成真 `polyEval`

D10 的 `runK n c K a` 里 `c` 是**常量**；真多项式求值要的是逐项系数
`c_{d-1}, …, c_0`。本文件把「常量 `c` 的 `K` 轮接口」换成「系数表 `cs`
的逐拍接口」，并把它和 `polyEval` 的 `foldr` 对齐。

## 核心（纯算术，不涉及机器）

`polyEval` 是 `foldr`：`polyEval (c :: cs) n = polyEval cs n * n + c`。
逐拍累加 `<shift> a c = a*n + c` 沿**反转系数表** `coeffs.reverse`
跑一遍 `foldl` 正好等于 `polyEval`：

```
accS_reverse_zero : accS n coeffs.reverse 0 = polyEval coeffs n
```

这条是主定理的算术内核（`polyEval_eq_foldl_reverse` 的逐字搬运）。

## 机器

`runKs n cs a X` 把 D10 的 `iterStep`（一拍 = `mulU→roundMove→addU→tmplReemit`）
按系数表串起来，每拍 `c` 换成表里的下一个系数：

```
runKs_eq : runKs n cs a (roundIn a n L)
             = roundIn (accS n cs a) n (pfxS n cs a ++ L)
```

主定理 `polyEval_run` 取 `cs = coeffs.reverse`、`a = 0`。

## 判据

零 sorry、零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`
（`hornerIterStep_run` 沿用 `mulU_run` 的 `Classical.choice`）。
-/

namespace PvsNP
namespace PolyEvalTM

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn roundOut)
open PvsNP.EvalPolyTM (polyEval polyEval_eq_foldl_reverse)

set_option maxHeartbeats 1000000

/-! ## 1. 逐拍累加（`foldl` 形）与左带前缀 -/

/-- 沿系数表逐拍累加：`a ↦ a*n + c`。 -/
def accS (n : ℕ) : List ℕ → ℕ → ℕ
  | [], a => a
  | c :: cs, a => accS n cs (a*n + c)

/-- 第 `k` 拍之后累积在左带的 `hz`（最近一拍层最外层，与 `hzPrefixK` 同构）。 -/
def pfxS (n : ℕ) : List ℕ → ℕ → List ΓH
  | [], _ => []
  | c :: cs, a => pfxS n cs (a*n + c) ++ (hz :: List.replicate (a+n+1) hz)

/-- 系数表逐拍串联（`c` 逐项取表里的）。 -/
def runKs (n : ℕ) : List ℕ → ℕ → Cfg ℕ ΓH → Cfg ℕ ΓH
  | [], _, X => X
  | c :: cs, a, X => runKs n cs (a*n + c) (HornerIter.iterStep a n c X)

/-- 名义总步数（递归值；量级 `O(d · (n^d)²)`，见文件末）。 -/
def iterStepsS (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => HornerIter.iterStepSteps a n c + iterStepsS n cs (a*n + c)

theorem iterStepsS_nil (n a : ℕ) : iterStepsS n [] a = 0 := rfl

/-! ## 2. 算术内核：`accS n coeffs.reverse 0 = polyEval coeffs n` -/

theorem accS_eq_foldl (n : ℕ) : ∀ (cs : List ℕ) (a : ℕ),
    accS n cs a = cs.foldl (fun a c => a*n + c) a
  | [], _ => rfl
  | c :: cs, a => accS_eq_foldl n cs (a*n + c)

/-- **算术内核**：逐拍累加沿反转系数表从 `0` 出发 = `polyEval`。 -/
theorem accS_reverse_zero (n : ℕ) (coeffs : List ℕ) :
    accS n coeffs.reverse 0 = polyEval coeffs n := by
  rw [accS_eq_foldl]
  exact (polyEval_eq_foldl_reverse coeffs n).symm

/-! ## 3. 机器：`runKs` 的形状定理 -/

/-- **`runKs_eq`**：从 `roundIn a n L` 出发，按系数表 `cs` 走完，落在
`roundIn (accS n cs a) n (pfxS n cs a ++ L)`。 -/
theorem runKs_eq (n : ℕ) : ∀ (cs : List ℕ) (a : ℕ) (L : List ΓH),
    runKs n cs a (roundIn a n L)
      = roundIn (accS n cs a) n (pfxS n cs a ++ L)
  | [], a, L => by simp [runKs, accS, pfxS]
  | c :: cs, a, L => by
    show runKs n cs (a*n+c) (HornerIter.iterStep a n c (roundIn a n L))
      = roundIn (accS n (c :: cs) a) n (pfxS n (c :: cs) a ++ L)
    rw [HornerIter.hornerIterStep_run]
    rw [runKs_eq n cs (a*n+c) (hz :: (List.replicate (a+n+1) hz ++ L))]
    simp only [accS, pfxS, List.cons_append, List.append_assoc]

/-! ## 4. 主定理：真 `polyEval` -/

/-- **主定理 `polyEval_run`**：从 `roundIn 0 n L` 出发，按反转系数表逐拍走，
出口累加值 = `polyEval coeffs n`，左带多出 `pfxS n coeffs.reverse 0`。

步数为 `iterStepsS n coeffs.reverse 0`（`runKs` 的逐拍串联；量级见文件末）。 -/
theorem polyEval_run (coeffs : List ℕ) (n : ℕ) (L : List ΓH) :
    runKs n coeffs.reverse 0 (roundIn 0 n L)
      = roundIn (polyEval coeffs n) n (pfxS n coeffs.reverse 0 ++ L) := by
  rw [runKs_eq, accS_reverse_zero]

/-! ## 5. `decide` 小例：`coeffs = [1,2,3]`、`n = 2` → `hw^17` -/

/-- `polyEval [1,2,3] 2 = 1 + 2*2 + 3*4 = 17`，机器真跑一遍。 -/
theorem polyEval_run_demo :
    runKs 2 [1,2,3].reverse 0 (roundIn 0 2 [])
      = cfH 0 (pfxS 2 [3,2,1] 0)
          (List.replicate 17 hw ++ (hx :: (List.replicate 2 hw ++ [hz]))) := by
  rw [polyEval_run]
  decide

end PolyEvalTM
end PvsNP
