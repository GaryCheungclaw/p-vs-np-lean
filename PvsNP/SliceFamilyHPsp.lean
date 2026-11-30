/-
# L116 · `hPsp` 这条槽：**证否**（不是「还没填」）

## 结论（先说）

`SliceFamilyCspHalt.hspace_normE_filled` 里的 `hPsp` 槽

```
((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
  ((frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ e + e
```

**不能**从该定理现有的假设（`Station` 两条 + 算术）推出来 —— 它对 `e = 1` 是**假命题**。
本文件给出机检的证否，并说清「差什么」。

## 账（逐字对 Lean）

`Station`（`SliceFamilyFront.lean:76`）的四个字段是

* `blank_none`、`exit`（跑 `p n` 步到接受态，出口带是 `Out n` 的**远端空白加宽版**）、
* `safe`（`j < p n` 时既不在接受也不在拒绝态）。

**没有一条提到用了多少格。** 于是从 `Station` 只能拿步数 `p n`，拿不到空间。
而「空间 ≤ 起点格数 + 步数」（`SpaceBoundTM.run_space_le_add`）是**步数形状**的界：
`frontSteps` 里含 `ctsteps (polyEval coeffs |x|)` 与 `hsteps |x|`，两者都是**自由参数**，
可以任意大 ⇒ 这条界给不出 `|x|^e + e`（`SpaceBoundTM.lean` §0 明说了这件事）。

`mv_run`（`SliceFamilyMv.lean:2364`）同理：它给的是 `mvTM` 的**精确步数 + 精确终格局**，
是「乘法子程序跑完长什么样」，**不是**「前端整机在 `frontSteps` 步时装进 `|x|^e`」。
`mvTM` 只是 `unaryTM ▸ (H ▸ CT)` 里 `H` 的**内部零件**，而 `hPsp` 的 `H` 是**任意**
`Hof (coeffsOf q)`（`QH` 全自由）。所以 `mv_run` 不能充当 `hPsp` 的证据。

## 证否的构造（`e = 1`）

取

* `H := trivTM`（`start = accept`，立刻停机）⇒ `hsteps := fun _ => 0`，`Station` 成立
  （`trivTM_station`，只要 `polyEval coeffs n = n`，例如 `q = X`、`coeffs = [0,1]`）；
* `ctsteps := fun _ => 0`（`CT` 的空间在这条界里根本没被用到 —— 见下）；
* `x` 任意、`|x| ≥ 1`。

`frontSteps coeffs (fun _ => 0) (fun _ => 0) x = unarySteps x + 2`（`frontSteps_zero`），
而 `space` 沿时间单调不降（`SpaceBoundTM.run_space_le_run`），故在 `frontSteps` 时刻

```
space ≥ space(unarySteps x 时刻) = |x| + 2      -- unaryTM_run 的终带 `⟨4,[],0,1^|x|+[none]⟩`
```

（`seq_space_run_inl`：`frontTM = unaryTM ▸ (H ▸ CT)`，第一阶段带子与 `unaryTM` 逐格相同。）
于是 `|x| + 2 ≤ |x|^1 + 1 = |x| + 1`，矛盾 —— `not_hPsp_e_one`。

**注意 `CT` 在证否里是任意机器**：界右端 `|x|^e + e` 只由 `e` 与 `|x|` 决定，
`unaryTM` 一段就已撑破 `e = 1`，后面的段只会更大（单调）。

## 差什么（要填这条槽，必须补的不是步数而是空间）

一个**可证**的替代假设（L66 `SliceFamilyPsp.hPsp` 就是它的具体版）是：

* `H` 从 `oneEntry n` 起步、`≤ hsteps n` 步内，空间 `≤ hB n`；
* `CT` 从（`H` 出口的加宽带）起步、`≤ ctsteps m` 步内，空间 `≤ cB m`；
* 两段的「远端空白加宽量」有统一界（`Station.exit` 只给存在性，逐 `n` 可能无界）。

三条都落实后，`frontTM` 在 `frontSteps` 步的空间 `≤ max(hB, cB) + 步数开销`，
再取 `e` 足够大即可（L66：`e = PspE c0 c1 csp ksp`）。**只给 `Station` 是不够的**。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyCspHalt
import PvsNP.SpaceBoundTM

namespace PvsNP
namespace SliceFamilyHPsp

open PvsNP.SliceFamilyFront (frontTM frontSteps oneEntry Station)
open PvsNP.ChainFrontUnary (unaryTM unarySteps unaryTM_run unaryTM_noHalt)
open PvsNP.EnumChainFull (Triple ofTap PaddedTape)
open PvsNP.EvalPolyTM (polyEval)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-! ## 1. 平凡接受机：`Station` 假设类非空（`p = 0` 的极端例子） -/

/-- 平凡接受机：`start = accept = reject`，任何输入上立刻停机。 -/
def trivTM : TM PUnit (Option Bool) where
  start := PUnit.unit
  accept := PUnit.unit
  reject := PUnit.unit
  blank := none
  inp := fun b => some b
  δ := fun _ _ => (PUnit.unit, none, Dir.stay)

theorem trivTM_blank : trivTM.blank = none := rfl

/-- **`Station` 实例**：只要 `polyEval coeffs n = n`（例如 `coeffs = [0,1]`），
平凡机就是 `oneEntry n → oneEntry n` 的合法「前端段」，步数 `0`。
这条说明 `hspace_normE_filled` 的 `Station` 假设**能被平凡满足** —— 见 §3 的证否。 -/
theorem trivTM_station (coeffs : List ℕ) (hfix : ∀ n : ℕ, polyEval coeffs n = n) :
    Station trivTM (fun n => oneEntry n) (fun n => oneEntry (polyEval coeffs n))
      (fun _ => 0) where
  blank_none := rfl
  exit := by
    intro n
    refine ⟨[], some false, List.replicate n (some true) ++ [none], ?_, ?_⟩
    · rfl
    · rw [hfix n]
      exact SliceFamilyFront.pad_refl (oneEntry n)
  safe := by
    intro n j hj
    omega

/-! ## 2. 步数小账：`hsteps = ctsteps = 0` 时 `frontSteps = unarySteps + 2` -/

theorem frontSteps_zero (coeffs : List ℕ) (x : List Bool) :
    frontSteps coeffs (fun _ => 0) (fun _ => 0) x = unarySteps x + 2 := by
  simp only [frontSteps]

/-! ## 3. 主证否：`hPsp` 在 `e = 1` 上是假命题（`CT` 任意） -/

/-- **`hPsp` 对 `e = 1` 假**。`H = trivTM`、`hsteps = ctsteps = 0`、`|x| ≥ 1` 时，
前端整机在 `frontSteps` 时刻的带子至少 `|x| + 2` 格（`unaryTM` 那一趟已经造出
`⟨[], 0, 1^|x| ++ [none]⟩`，`space = 0 + 1 + (|x|+1) = |x|+2`，而 `space` 单调不降），
撑破 `|x|^1 + 1 = |x| + 1`。

因此 `SliceFamilyCspHalt.hspace_normE_filled` 的 `hPsp` 槽**不是「未证」而是「不可从
`Station` 假设推出」**：存在满足 `Station` 的实例使其结论为假。 -/
theorem not_hPsp_e_one {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool))
    (x : List Bool) (hx : 1 ≤ x.length) :
    ¬ (((frontTM trivTM CT).run (frontSteps [0, 1] (fun _ => 0) (fun _ => 0) x)
        ((frontTM trivTM CT).init x)).space ≤ x.length ^ 1 + 1) := by
  intro hle
  -- ① 单调：`unarySteps x ≤ frontSteps`（= `unarySteps + 2`）
  have hsteps_le : unarySteps x ≤ frontSteps [0, 1] (fun _ => 0) (fun _ => 0) x := by
    rw [frontSteps_zero]; omega
  have hmono := run_space_le_run (frontTM trivTM CT)
    ((frontTM trivTM CT).init x) hsteps_le
  -- ② `unarySteps x` 时刻的带子 = `unaryTM` 的终带，`space = |x| + 2`
  have hspace_unary :
      ((frontTM trivTM CT).run (unarySteps x) ((frontTM trivTM CT).init x)).space
        = x.length + 2 := by
    have hnoHalt : ∀ i < unarySteps x,
        (unaryTM.run i (unaryTM.init x)).state ≠ unaryTM.accept ∧
          (unaryTM.run i (unaryTM.init x)).state ≠ unaryTM.reject := by
      intro i hi
      exact ⟨(unaryTM_noHalt x i hi).1, (unaryTM_noHalt x i hi).2⟩
    have h1 : ((frontTM trivTM CT).run (unarySteps x) ((frontTM trivTM CT).init x)).space
        = (unaryTM.run (unarySteps x) (unaryTM.init x)).space :=
      TM.seq_space_run_inl (M := unaryTM) (N := trivTM.seq CT) x (unarySteps x) hnoHalt
    rw [h1, unaryTM_run x]
    simp only [Cfg.space, List.length_nil, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  -- ③ 收口：`|x| + 2 ≤ |x| + 1`
  have : x.length + 2 ≤ x.length ^ 1 + 1 := by
    calc x.length + 2
        = ((frontTM trivTM CT).run (unarySteps x) ((frontTM trivTM CT).init x)).space :=
          hspace_unary.symm
      _ ≤ ((frontTM trivTM CT).run
            (frontSteps [0, 1] (fun _ => 0) (fun _ => 0) x)
            ((frontTM trivTM CT).init x)).space := hmono
      _ ≤ x.length ^ 1 + 1 := hle
  simp only [pow_one] at this
  omega

/-! ## 4. 公理审计 -/

#print axioms PvsNP.SliceFamilyHPsp.trivTM_station
#print axioms PvsNP.SliceFamilyHPsp.frontSteps_zero
#print axioms PvsNP.SliceFamilyHPsp.not_hPsp_e_one

end SliceFamilyHPsp
end PvsNP
