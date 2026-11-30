import PvsNP.EnumChainTM

/-!
# L128 · `m = 0` 的链空间引理：`chainTM` 在 `encInput 0 tab []` 上 `space ≤ K + 2 + t`

`SliceFamilyZeroMNum.lean`（L123）把零预算 `hzeroM` 的**空间账**算成了一个纯算术义务
`space_fix {K t b d} (hK : K + 2 ≤ d) (ht : t ≤ b) : t + K + 2 ≤ d + b`，
但它的输入是一条**机器引理**：`chainTM` 在空输入 `encInput 0 tab []` 上跑 `t` 步时
`space ≤ K + 2 + t`（`K = 1 + (l.sum + l.length)`）。仓库里的 `chainTM_space_*`
（`EnumChainTM.chainTM_space_le` 等）**全带 `hm : 1 ≤ m`**，这条 `m = 0` 版当时缺。

本文件补上它，并且**比预期更省**：`m = 0` 时不需要重做 strip 相 / loop 相分析，
因为 `encInput 0 tab []` 本身就短（长度 `1 + |tab|`），而任何 TM 每步最多涨一格空间
（`SpaceBoundTM.init_run_space_le_linear`）。于是 `space ≤ |input| + 1 + t`，一夹就够。

结论：`chainTM_space_zero` 无条件成立（`t` 任意大也行），`K` 的真值是
`1 + (l.sum + l.length)`（`= 1 + |表|`，因为 `|表| = Σl + |l|`）。

零 sorry / 零假定理；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace EnumChainM0

open PvsNP.EnumLoop
open PvsNP.Count
open PvsNP.EnumChain

variable {Qb : Type} [DecidableEq Qb]

/-- **`m = 0` 的输入长**：`encInput 0 tab []` 的长度正好是 `1 + |tab|`
（`m + 1 + |tab| + |[]|`，`m = 0`）。 -/
theorem encInput_zero_length (tab : List Bool) :
    (encInput 0 tab []).length = 1 + tab.length := by
  rw [encInput_length]
  simp

/-- **链空间（`m = 0`，原始形，`T` 任意）**：`chainTM B T` 在空输入
`encInput 0 tab []` 上跑 `t` 步，任一步（`i ≤ t`）空间都 `≤ |input| + 1 + t`。

只用「每步最多涨一格」（`init_run_space_le_linear`）+ 终点单调（`run_space_le_of_final`），
**不需要** strip / loop 相的逐格分析，也不要求 `1 ≤ m`。 -/
theorem chainTM_space_zero_init (B : TM Qb (Option Bool)) (T : ℕ) (tab : List Bool)
    (t : ℕ) :
    ∀ i ≤ t,
      ((chainTM B T).run i ((chainTM B T).init (encInput 0 tab []))).space
        ≤ (encInput 0 tab []).length + 1 + t := by
  have hfin : ((chainTM B T).run t ((chainTM B T).init (encInput 0 tab []))).space
      ≤ (encInput 0 tab []).length + 1 + t :=
    init_run_space_le_linear (chainTM B T) (encInput 0 tab []) t
  exact run_space_le_of_final (chainTM B T) ((chainTM B T).init (encInput 0 tab [])) hfin

/-- **链空间（`m = 0`，落地形）**：表段取自 `l`（`tab = l.flatMap CodeBits.unary`，
`T = l.length`）。`chainTM` 在 `encInput 0 (l.flatMap CodeBits.unary) []` 上跑 `t` 步，
任一步空间 `≤ K + 2 + t`，其中 `K = 1 + (l.sum + l.length)`。

这正是 `SliceFamilyZeroMNum.space_fix` 要的机器前提（配合 `ht : t ≤ b`、`hK : K + 2 ≤ d`
即得 `space ≤ d + b`）。 -/
theorem chainTM_space_zero (B : TM Qb (Option Bool)) (l : List ℕ) (t : ℕ) :
    ∀ i ≤ t,
      ((chainTM B l.length).run i
          ((chainTM B l.length).init (encInput 0 (l.flatMap CodeBits.unary) []))).space
        ≤ (1 + (l.sum + l.length)) + 2 + t := by
  have h0 := chainTM_space_zero_init B l.length (l.flatMap CodeBits.unary) t
  have hlen : (encInput 0 (l.flatMap CodeBits.unary) []).length = 1 + (l.sum + l.length) := by
    rw [encInput_zero_length]
    have htab' : (l.flatMap CodeBits.unary).length = l.sum + l.length := by
      rw [← encNats_eq_flatMap]
      exact encNats_length l
    omega
  intro i hi
  have h := h0 i hi
  rw [hlen] at h
  omega

/-- **`chainTM_space_zero` 的「带 `b` 预算」形**（直接对 `SliceFamilyZeroMNum.space_fix` 的口）：
给定内层停机界 `t ≤ b` 与预算 `K + 2 ≤ d`，`chainTM` 在空输入上 `t` 步内空间 `≤ d + b`。 -/
theorem chainTM_space_zero_budget (B : TM Qb (Option Bool)) (l : List ℕ)
    {t b d : ℕ} (ht : t ≤ b) (hK : (1 + (l.sum + l.length)) + 2 ≤ d) :
    ∀ i ≤ t,
      ((chainTM B l.length).run i
          ((chainTM B l.length).init (encInput 0 (l.flatMap CodeBits.unary) []))).space
        ≤ d + b := by
  have h0 := chainTM_space_zero B l t
  intro i hi
  have h := h0 i hi
  omega

end EnumChainM0
end PvsNP

#print axioms PvsNP.EnumChainM0.encInput_zero_length
#print axioms PvsNP.EnumChainM0.chainTM_space_zero_init
#print axioms PvsNP.EnumChainM0.chainTM_space_zero
#print axioms PvsNP.EnumChainM0.chainTM_space_zero_budget
