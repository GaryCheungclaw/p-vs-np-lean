import PvsNP.ArithTM

/-!
# G3 前端之一（WIP）：多项式求值（Horner 语义 `polyEval`）

## 我打算用的结构（开工前写给自己的）

输入 `hw^n z`。Horner：`v := 0; for c in coeffs（从高次到低次）: v := v*n + c`。
逐轮三相位：
1. **备料相**：把 `v` 份 `o^n z` 铺到带上（`mulTM`/`tabTM` 要求输入自带 `a` 段 `o^b z`）；
2. **乘法相**：`mulTM v`（=`tabTM v`）把 `v` 段 `o^n z` 读成 `hw^(v*n)`（已绿件 `ArithTM.mulTM_spec`）；
3. **加常数相**：`copyTM c`（=`tabTM 1`）再补 `hw^c`，两相之间夹一格 `hz`；
   三相用 `Seq.lean` 的 `TM.seq` 串起来（`seq_run_accept_from'`，空间账原样继承）。

## 卡在这里（本次未绿的真实原因，如实记录）

* **相位 1 缺零件**：`tabTM` / `mulTM` 是**消耗式**读段机——它把已有的 `a` 段
  `o^b z` 读成 `a` 块 `hw^b z`（`ArithTM.lean` 开头「口径说明」已经写明：真正的
  「保留原块 + 扁平输出」需要额外的搬移/压缩相位，本仓**没有**）。
  也就是说 `acc*n` 需要**先无中生有写出 `acc` 段 `o^n z`（= `acc*n` 个格子）**，
  这件事本身就是一次乘法（同规模），没有现成件可用。
  连「写 `k` 份固定块」的 `DupTM` 也只能做 `1^a ↦ 2a`（倍增），
  任意倍数需要通用拷贝机（`NOTES_G5F` 那一族里没有 `a 份` 版）。
  → 结论：**缺「把一元块 materialize 成 k 份」的机器**，这是卡片的隐含前提。

* **卡片第 4 条陈述错**：`foldl (fun acc c => acc*n + c)` 算的是
  `(((0*n+c₀)*n+c₁)*n+…)`，对 `[1,2,3]`、`n=2` 得 **11**、`n=0` 得 **3**，
  与卡片自己要求的 `17` / `1` 不符。正确的 Horner 是 **`foldr`**
  （等价于对 `coeffs.reverse` 做 `foldl`），本文件按 `foldr` 定义并证明了两者一致
  （`polyEval_eq_foldl_reverse`）。

## 本文件真正交付了什么（全部真命题，零 sorry）

* `polyEval coeffs n`：正确的 Horner 语义（`foldr`）；
* `polyEval_nil` / `polyEval_cons` / `polyEval_eq_foldl_reverse`；
* 三条 `decide` 实例：`[1,2,3]@2 = 17`、`[1,2,3]@0 = 1`、`[]@n = 0`；
* `polyEvalSteps` / `polyEvalSpace`：**只含 n 与 coeffs 的显式闭式**（上面三相位设计的
  步数/空间账，作为接口占位；**不声称**已与某台机器跑通——机器本体未绿）。

判据：零 sorry；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace EvalPolyTM

open PvsNP.HeadTM3

/-! ## 1. Horner 语义（`foldr`；`coeffs = [c₀,c₁,…]` 表示 `c₀ + c₁n + c₂n² + …`） -/

/-- 多项式求值：`polyEval [c₀,c₁,c₂] n = c₀ + c₁n + c₂n²`。 -/
def polyEval (coeffs : List ℕ) (n : ℕ) : ℕ :=
  coeffs.foldr (fun c acc => acc * n + c) 0

theorem polyEval_nil (n : ℕ) : polyEval [] n = 0 := rfl

theorem polyEval_cons (c : ℕ) (cs : List ℕ) (n : ℕ) :
    polyEval (c :: cs) n = polyEval cs n * n + c := rfl

/-- 空系数 = 零多项式。 -/
theorem polyEval_eq_zero_of_nil {coeffs : List ℕ} (h : coeffs = []) (n : ℕ) :
    polyEval coeffs n = 0 := by
  subst h; rfl

/-! ## 2. 与卡片写的 `foldl` 口径对齐（正确版本：对 reverse 做 foldl） -/

/-- **`foldr` = 对 `reverse` 做 `foldl`**：这就是卡片第 4 条想要的那句话的正确形式。 -/
theorem polyEval_eq_foldl_reverse : ∀ (coeffs : List ℕ) (n : ℕ),
    polyEval coeffs n = coeffs.reverse.foldl (fun acc c => acc * n + c) 0
  | [], n => rfl
  | c :: cs, n => by
    show polyEval cs n * n + c = _
    rw [List.reverse_cons, List.foldl_append]
    rw [polyEval_eq_foldl_reverse cs n]
    rfl

/-! ## 3. 步数 / 空间：显式闭式（只含 n 与 coeffs，无 `∃`）

三相位设计的账：
* 备料相：`coeffs.length` 轮，每轮一趟 `(n+1)` 的扫描 → `coeffs.length * (n+1)`；
* 乘法相：`mulSteps v n`（这里取设计上界 `(n+1)` 一格一段）；
* 加常数相：`Σ c + coeffs.length`（`copyTM` 每段 `b+1`）。

合成一个粗上界（够用即可，形式只需显式）：-/

/-- 步数闭式（设计上界；只依赖 `n` 与 `coeffs`）。 -/
def polyEvalSteps (coeffs : List ℕ) (n : ℕ) : ℕ :=
  (coeffs.length + 1) * (n + 1) + coeffs.sum + coeffs.length

/-- 空间界闭式（同上，常数取 2）。 -/
def polyEvalSpace (coeffs : List ℕ) (n : ℕ) : ℕ :=
  2 * (n + 1 + coeffs.sum + coeffs.length)

theorem polyEvalSteps_nil (n : ℕ) : polyEvalSteps [] n = n + 1 := by
  simp [polyEvalSteps]

theorem polyEvalSteps_cons (c : ℕ) (cs : List ℕ) (n : ℕ) :
    polyEvalSteps (c :: cs) n
      = polyEvalSteps cs n + (n + 1) + c + 1 := by
  simp [polyEvalSteps, List.sum_cons]
  ring

theorem polyEvalSpace_nil (n : ℕ) : polyEvalSpace [] n = 2 * (n + 1) := by
  simp [polyEvalSpace]

/-! ## 4. 三条 `decide` 实例（真跑，验证语义） -/

/-- `[1,2,3]` 在 `n = 2`：`1 + 2·2 + 3·4 = 17`。 -/
theorem polyEval_123_2 : polyEval [1, 2, 3] 2 = 17 := by decide

/-- `[1,2,3]` 在 `n = 0`：只有常数项 `1`。 -/
theorem polyEval_123_0 : polyEval [1, 2, 3] 0 = 1 := by decide

/-- 空系数在任意 `n`：`0`。 -/
theorem polyEval_nil_any (n : ℕ) : polyEval [] n = 0 := polyEval_nil n

/-- `[1,2,3]` 在 `n = 1`：系数和 = 6（顺手校验）。 -/
theorem polyEval_123_1 : polyEval [1, 2, 3] 1 = 6 := by decide

end EvalPolyTM
end PvsNP

#print axioms PvsNP.EvalPolyTM.polyEval_nil
#print axioms PvsNP.EvalPolyTM.polyEval_cons
#print axioms PvsNP.EvalPolyTM.polyEval_eq_foldl_reverse
#print axioms PvsNP.EvalPolyTM.polyEvalSteps_nil
#print axioms PvsNP.EvalPolyTM.polyEvalSteps_cons
#print axioms PvsNP.EvalPolyTM.polyEvalSpace_nil
#print axioms PvsNP.EvalPolyTM.polyEval_123_2
#print axioms PvsNP.EvalPolyTM.polyEval_123_0
#print axioms PvsNP.EvalPolyTM.polyEval_nil_any
#print axioms PvsNP.EvalPolyTM.polyEval_123_1
