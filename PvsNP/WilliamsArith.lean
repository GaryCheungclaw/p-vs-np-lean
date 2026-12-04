/-
  PvsNP/WilliamsArith.lean — M1e：主定理假设表里的两条算术条件，逐条清算

  ## 这张卡回答什么

  `WilliamsConcrete.williams_acc0_concrete` 有两条纯算术假设：

      hSize : ∀ n, Sr n ≤ hAlg.sizeLimit (n ^ c)
      hFits : ∀ n, n + Sew n ≤ hAlg.time (n ^ c)

  本轮做三件事，全部机器检验：

  1. **`hSize` 是可真可假的真约束**，不是恒真式：给出三个满足它的具体实例
     （常数 0、线性、`n^3` 装进 `n^4` 门槛），再给一个反例证明它**不**对任意
     函数成立（所以它不是被偷偷弱化成 `True` 的假设）。
  2. **`hFits` 的逐点版（`∀ n`，含 `n = 1`）是不可满足的**，因此
     `williams_acc0_concrete` 是空真的。这里把 `WilliamsEngine.williams_acc0_hFits_unsat`
     搬到具体电路接口 `ConcreteACCSATAlgorithm` 上，并给出显式的
     `williams_acc0_concrete_vacuous : ... → False`。根因是一行算术：
     `time_spec 1` 强制 `time 1 ≤ 2/3^saving = 0`，于是 `n = 1` 处
     `1 + Sew 1 ≤ 0` 不可能。
  3. **修好的表（`N₀ ≤ n` 口径，N₀ = 8）是非空真的**：给出具体的
     `ArithTable` 见证（`c = 1`、`Sew n = Sr n = n^3`、`sizeLimit m = time m = ...`），
     其中 `hFits` 正好是 `WilliamsTHR.fits_linear`，`time_admissible` 是 `rfl`。
     另给 `hFits_time_implies_pure`：把 `hAlg.time` 口径的 `hFits` 化到引擎用的
     `2^(n^c)/n^c` 纯口径（`time_spec` + `two_pow_div_le_div`）。

  一句话：**`hSize` 证成了（有实例、有反例、有传递引理）；`hFits` 的逐点版被证伪，
  主定理因此空真；改写成 `N₀ ≤ n` 后整张表有具体见证。**

  ## 纪律
  零 `sorry` / 零 `admit` / 零新增 `axiom`。只 import 已编译模块。
  单文件编译：`lake env lean PvsNP/WilliamsArith.lean`。
-/

import PvsNP.WilliamsTHR
import PvsNP.WilliamsConcrete
import PvsNP.NTMonotone

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace WilliamsArith

open PvsNP.RouteWilliams3

/-! ## §1 `hSize`：是约束，不是恒真式

`hSize` 的原始签名（逐字抄自 `WilliamsConcrete.williams_acc0_concrete`）：

    (hSize : ∀ n : Nat, Sr n ≤ hAlg.sizeLimit (n ^ c))

把它抽成独立谓词，便于分别谈"满足"与"不满足"。 -/

/-- `hSize` 的算术骨架：归约电路规模上界 `Sr n` 落进算法在 `n^c` 处的规模门槛。 -/
def HSize (Sr sizeLimit : Nat → Nat) (c : Nat) : Prop :=
  ∀ n : Nat, Sr n ≤ sizeLimit (n ^ c)

/-- 实例 1（退化但合法）：规模 0 的归约装进规模 0 的门槛。 -/
theorem hSize_zero (c : Nat) : HSize (fun _ => 0) (fun _ => 0) c :=
  fun _ => Nat.le_refl 0

/-- 实例 2（线性）：`Sr n = n`，门槛 `m ↦ m`，`c = 1`。 -/
theorem hSize_linear : HSize (fun n => n) (fun m => m) 1 := by
  intro n
  show n ≤ n ^ 1
  rw [pow_one]

/-- 实例 3（多项式次数传递，有实质内容）：`Sr n = n^3` 装进 `c = 2` 的
    `sizeLimit m = m^2` 门槛——因为 `(n^2)^2 = n^4 ≥ n^3`。
    这正是 Williams 里「归约产出 `poly` 规模、算法门槛也是 `poly`」那一步的形状。 -/
theorem hSize_cubic_fits_quad : HSize (fun n => n ^ 3) (fun m => m ^ 2) 2 := by
  intro n
  show n ^ 3 ≤ (n ^ 2) ^ 2
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; norm_num
  · calc n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hpos (by norm_num)
      _ = (n ^ 2) ^ 2 := by ring

/-- 传递引理：先控制住 `Sr ≤ P`，再控制住 `P ≤ sizeLimit`，就得到 `hSize`。
    （把「两个多项式界比较」拆成两段，是实际写证明时最常用的形态。） -/
theorem hSize_transfer {Sr P sizeLimit : Nat → Nat} {c : Nat}
    (h1 : ∀ n, Sr n ≤ P n) (h2 : ∀ n, P n ≤ sizeLimit (n ^ c)) : HSize Sr sizeLimit c :=
  fun n => le_trans (h1 n) (h2 n)

/-- **反例**：`hSize` 不是恒真式。`Sr ≡ 1`、门槛恒 0 时在 `n = 0` 处就假。
    这条保证 §1 的实例不是「把假设弱化成 `True`」的伪装。 -/
theorem hSize_not_universal : ¬ HSize (fun _ => 1) (fun _ => 0) 0 := by
  intro h
  have h0 := h 0
  simp at h0

/-! ## §2 `hFits`：逐点版不可满足（主定理因此空真）

原始签名（逐字抄自 `WilliamsConcrete.williams_acc0_concrete`）：

    (hFits : ∀ n : Nat, n + Sew n ≤ hAlg.time (n ^ c))

`hAlg : ConcreteACCSATAlgorithm d` 自带 `time_spec : ∀ n, time n ≤ 2^n/(n+2)^saving`。
在 `n = 1` 处两式相加：`1 + Sew 1 ≤ time 1 ≤ 2/3^saving = 0`，矛盾。
`WilliamsEngine.williams_acc0_hFits_unsat` 已对抽象接口证过；这里搬到具体接口。 -/

/-- **具体电路接口上的逐点 `hFits` 不可满足**（`n = 1` 处的算术）。
    注意：结论是 `¬ ∀ n, ...`，即"没有任何 `Sew` 能使它成立"，
    与 `Sew`、`c`、`d`、算法的一切选择无关。 -/
theorem hFits_uniform_unsat (d : Nat) (A : PvsNP.WilliamsConcrete.ConcreteACCSATAlgorithm d)
    (c : Nat) (Sew : Nat → Nat) :
    ¬ (∀ n : Nat, n + Sew n ≤ A.time (n ^ c)) :=
  PvsNP.WilliamsEngine.williams_acc0_hFits_unsat A.toAbstract c Sew

/-- **主定理的逐点假设表无法同时满足**：`hAlg` 与 `hFits` 直接矛盾。
    所以 `williams_acc0_concrete` 的结论是空真的（`False → anything`），
    这正是本轮要写进档的负面结论。 -/
theorem williams_acc0_concrete_vacuous
    (d : Nat) (A : PvsNP.WilliamsConcrete.ConcreteACCSATAlgorithm d)
    (c : Nat) (Sew : Nat → Nat)
    (hFits : ∀ n : Nat, n + Sew n ≤ A.time (n ^ c)) : False :=
  hFits_uniform_unsat d A c Sew hFits

/-- 修好的口径（引擎 `WilliamsEngine.engine_of_solver` 用的形状）：
    只在 `N₀ ≤ n` 上要求「读输入 + 猜描述装进时间」，纯 `2^(n^c)/n^c` 界。 -/
def HFitsPure (Sew : Nat → Nat) (c N₀ : Nat) : Prop :=
  ∀ n : Nat, N₀ ≤ n → n + Sew n ≤ 2 ^ (n ^ c) / n ^ c

/-- **修好版 `hFits` 的非空真实例**（`c = 1`、`Sew n = n`、`N₀ = 7`）：
    就是 `WilliamsEngine.fits_linear`（`n + n ≤ 2^n / n`，`n ≥ 7`）。
    这条同时证明 §2 的负面结论不是"整条假设都写坏了"，而是差了一个 `n ≥ N₀`。 -/
theorem hFits_repaired_holds : HFitsPure (fun n => n) 1 7 := by
  intro n hn
  simpa [pow_one] using PvsNP.WilliamsEngine.fits_linear n hn

/-- 带 `(n+2)` 分母的版本（`WilliamsTHR.fits_linear`，`N₀ = 8`）：
    这正是 `ConcreteACCSATAlgorithm.time_spec` 的右端形状，`saving = 1`。 -/
theorem hFits_repaired_denominator (n : Nat) (hn : 8 ≤ n) :
    n + n ≤ 2 ^ n / (n + 2) ^ 1 :=
  PvsNP.WilliamsTHR.fits_linear n hn

/-- **桥**：`hAlg.time` 口径的 `hFits`（`N₀ ≥ 1`）蕴含引擎的纯界口径 `HFitsPure`。
    两步：`time m ≤ 2^m/(m+2)^saving ≤ 2^m/m`。 -/
theorem hFits_time_implies_pure (d : Nat)
    (A : PvsNP.WilliamsConcrete.ConcreteACCSATAlgorithm d)
    (c : Nat) (Sew : Nat → Nat) (N₀ : Nat) (hN₀ : 1 ≤ N₀)
    (hFits : ∀ n : Nat, N₀ ≤ n → n + Sew n ≤ A.time (n ^ c)) :
    HFitsPure Sew c N₀ := by
  intro n hn
  have hn1 : 1 ≤ n := le_trans hN₀ hn
  have hnc : 1 ≤ n ^ c := Nat.one_le_pow c n hn1
  refine le_trans (hFits n hn) (le_trans (A.time_spec (n ^ c)) ?_)
  exact PvsNP.WilliamsTHR.two_pow_div_le_div (n ^ c) A.saving A.saving_pos hnc

/-! ## §3 `hNTmono` 的具体实例

`hNTmono : NTMonotone NT` 不是必须在抽象里假设：`NTMonotone.lean` 已在具体
机器模型（`NondetTM` + `AcceptsWithin`）上无条件证明 `NTMonotone NTIME`。 -/

/-- `hNTmono` 的真实例：`NT := NTIME`（具体 NTM 时间类）。**无条件定理**。 -/
theorem hNTmono_concrete : PvsNP.RouteWilliams3.NTMonotone PvsNP.NTIME :=
  PvsNP.NTMonotone_concrete

/-! ## §4 修好的假设表（算术核心）+ 非空真见证

把 `ConcreteACCSATAlgorithm` 的**算术字段**（`time` + `time_spec` + `saving`）
与 `hSize` / `hFits` 打成一个结构，就能把"这张表是否可满足"变成一个
`Nonempty` 问题，并且可以**真的构造出**一个见证（不需要 `decide`/`correct`：
那两格是判定器语义，不属于算术）。 -/

/-- Williams 主定理假设表的**算术核心**（`N₀ ≤ n` 口径）。

    字段与 `williams_acc0_concrete` 的对应：
    * `saving` / `saving_pos` / `time_admissible` ≙ `hAlg.time_spec`；
    * `hSize` ≙ `hSize`（加 `N₀` 松弛，与引擎 `engine_of_solver` 一致）；
    * `hFits` ≙ `hFits`（加 `N₀` 松弛——逐点版已被 §2 证伪）。 -/
structure ArithTable where
  c : Nat
  Sew : Nat → Nat
  Sr : Nat → Nat
  N₀ : Nat
  sizeLimit : Nat → Nat
  time : Nat → Nat
  saving : Nat
  saving_pos : 1 ≤ saving
  time_admissible : ∀ m : Nat, time m ≤ 2 ^ m / (m + 2) ^ saving
  hSize : ∀ n : Nat, N₀ ≤ n → Sr n ≤ sizeLimit (n ^ c)
  hFits : ∀ n : Nat, N₀ ≤ n → n + Sew n ≤ time (n ^ c)

/-- **具体见证**：`c = 1`、`Sew n = n`、`Sr n = n^3`、`sizeLimit m = m^3`、
`time m = 2^m/(m+2)`、`saving = 1`、`N₀ = 8`。
    `hFits` 就是 `WilliamsTHR.fits_linear`，`time_admissible` 是 `rfl`。 -/
def arithTableWitness : ArithTable where
  c := 1
  Sew := fun n => n
  Sr := fun n => n ^ 3
  N₀ := 8
  sizeLimit := fun m => m ^ 3
  time := fun m => 2 ^ m / (m + 2)
  saving := 1
  saving_pos := by norm_num
  time_admissible := by intro m; rw [pow_one]
  hSize := by
    intro n _
    show n ^ 3 ≤ (n ^ 1) ^ 3
    rw [pow_one]
  hFits := by
    intro n hn
    simpa [pow_one] using PvsNP.WilliamsTHR.fits_linear n hn

/-- **修好的假设表非空**：算术假设（`time_spec` + `hSize` + `hFits`）有具体实例。
    这是本轮最重要的正面产出：这张表**不是** `False → anything`。 -/
theorem arithTable_nonempty : Nonempty ArithTable :=
  ⟨arithTableWitness⟩

/-- 三条假设各自的具体实例（打包版，逐条对应任务书的要求）：
    * `hSize`   ：`Sr n = n^3`、`sizeLimit m = m^2`、`c = 2`；
    * `hFits`   ：修好口径 `HFitsPure (fun n => n) 1 7`（逐点版见 §2 的证伪）；
    * `hNTmono` ：`NTMonotone NTIME`（具体机器模型，无条件）。 -/
theorem assumptions_are_satisfiable :
    HSize (fun n => n ^ 3) (fun m => m ^ 2) 2 ∧
    HFitsPure (fun n => n) 1 7 ∧
    PvsNP.RouteWilliams3.NTMonotone PvsNP.NTIME :=
  ⟨hSize_cubic_fits_quad, hFits_repaired_holds, hNTmono_concrete⟩

/-- 存在版（"各自有实例"的最直接读法）。 -/
theorem assumptions_satisfiable_exists :
    (∃ (Sr sizeLimit : Nat → Nat) (c : Nat), HSize Sr sizeLimit c) ∧
    (∃ (Sew : Nat → Nat) (c N₀ : Nat), HFitsPure Sew c N₀) ∧
    (∃ NT : (Nat → Nat) → BinLang → Prop, PvsNP.RouteWilliams3.NTMonotone NT) :=
  ⟨⟨_, _, _, hSize_cubic_fits_quad⟩, ⟨_, _, _, hFits_repaired_holds⟩, ⟨_, hNTmono_concrete⟩⟩

/-! ## §5 `#eval`：`n = 8..16` 的规模/时间表（与 `fits_linear` 的 ∀n 证明互为佐证）

`hSize` 侧用 §1 的次数传递实例：`Sr n = n^3`、`sizeLimit (n^2) = (n^2)^2`；
`hFits` 侧用 `Sew n = n`、`c = 1`、界 `2^n/n`。
表只是演示；真正的全称保证是 `fits_linear`（`∀ n ≥ 7`）与 `hSize_cubic_fits_quad`。 -/

/-- 规模表：`(n, Sr n = n^3, sizeLimit (n^2) = (n^2)^2, Sr n ≤ sizeLimit (n^2))`。 -/
def sizeRows : List (Nat × Nat × Nat × Bool) :=
  (List.range 9).map fun i =>
    let n := 8 + i
    let sr := n ^ 3
    let lim := (n ^ 2) ^ 2
    (n, sr, lim, decide (sr ≤ lim))

/-- 时间表：`(n, n + Sew n = 2n, 2^n/n, 2n ≤ 2^n/n)`。 -/
def timeRows : List (Nat × Nat × Nat × Bool) :=
  (List.range 9).map fun i =>
    let n := 8 + i
    let need := n + n
    let bound := 2 ^ n / n
    (n, need, bound, decide (need ≤ bound))

#eval sizeRows
#eval timeRows

/-- 单调性抽查：`2^n/n` 在 8..16 上逐点不减（数学上对 `n ≥ 1` 恒真，这里只做数值确认）。 -/
def timeMonotoneOK : Bool :=
  (List.range 8).all fun i =>
    let a := 8 + i
    let b := 9 + i
    decide (2 ^ a / a ≤ 2 ^ b / b)

#eval timeMonotoneOK
#eval (sizeRows.map (fun r => r.2.2.2), timeRows.map (fun r => r.2.2.2))

/-! ## §6 收尾审计 -/

#print axioms hSize_cubic_fits_quad
#print axioms hSize_not_universal
#print axioms hFits_uniform_unsat
#print axioms williams_acc0_concrete_vacuous
#print axioms hFits_repaired_holds
#print axioms hFits_time_implies_pure
#print axioms hNTmono_concrete
#print axioms arithTable_nonempty
#print axioms assumptions_are_satisfiable

end WilliamsArith
end PvsNP
