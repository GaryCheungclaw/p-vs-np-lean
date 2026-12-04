/-
  PvsNP/WallBruteMachine.lean — M3b：把「墙一」从列表长度升级成真实机器步数

  ## 结论（先说）

  `M2d` / `M1h` 指出的弱点：`brute_does_not_save` 里的 `2^n` 来自
  `allAssignments n` 这个**列表的长度**（`allAssignments_length`，一行 `simp` 的恒等式）。
  列表长度是**定义出来的计数**，不是机器跑出来的时间。

  本文件把墙一的**同一句话**搬到机器步数上：

  * `enum_machine_no_saving`：不存在 `k ≥ 1` 使 `costOf (enumTM n) n ≤ 2^n/(n+2)^k`
    对所有 `n` 成立。证明只用 `n = 1` 一处（`2^1/3^k = 0 < 2`），
    但 `costOf (enumTM n) n = 2^n` 是 `enumTM_steps` 用 `Nat.find`
    （第一次停机时刻）证出来的**运行事实**，不是列表长度的声明。
  * `brute_wall_machine`：把这条与 M3a 的 `WallBrute` 对齐成合取：
    墙一（列表口径）∧ 墙一（机器口径）∧ 精确成本 `2^n`。
  * `fixed_state_required`：`enumQ n = Fin (2^n+1)` 的状态数**随 n 变**
    （`enumTM_no_fixed_stateCount`）。所以「对所有 n 用同一台机器」这件事，
    卡在**固定状态数通用机**上（U1 `UniversalSimulation` / `UniversalEnum`）。
  * `UniformEnumExact → UniversalEnum`：这条把 U1 的缺口与本文件的成本壁垒
    连成一条链 —— 要做统一算法，必须先解决通用机问题。

  ## 诚实说明

  * `k = 0` 时不等式是**真**的（`2^n/1 = 2^n`，`zero_saving_vacuous`），
    所以 `enum_machine_no_saving` 必须带 `1 ≤ k`。这一点与列表口径的
    `brute_does_not_save` 不同：那里暴力时间是 `2^n * (1 + evalCost)`，
    `k = 0` 也会在 `n = 1` 处撞死（`4 > 2`）；机器成本恰好是 `2^n`，
    所以 `k = 0` 是空的一档。
  * `2^n` 本身**非多项式**这件事已在 `EnumMachine.enum_cost_not_poly` 证过，
    这里**直接引用**，不重证。

  ## 纪律

  零 sorry / 零 admit / 零新增 axiom；只新增本文件；
  依赖 `PvsNP.EnumMachine`（成本闭式）与 `PvsNP.TC0Requirements`（`WallBrute` 名字）。
-/

import PvsNP.EnumMachine
import PvsNP.TC0Requirements
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace PvsNP
namespace RefuteMachine

open PvsNP.TC0Barrier
open PvsNP.TC0Requirements

/-! ## §0 直接引用（不重证）

  `EnumMachine.lean` 里已有：
  * `enumTM_steps : stepsOf (enumTM n).M (enumTM n).halts (stdInput n) = 2^n`
  * `enum_cost : costOf (enumTM n) n = 2^n`
  * `enum_cost_not_poly`：`2^n` 非多项式
  * `enumTM_no_fixed_stateCount`：状态数不固定
  本文件只加「墙一口径」的翻译与衔接，不重复这些证明。 -/

/-- 机器成本闭式（引用 `enum_cost`，不重证）。 -/
theorem machine_cost_exact (n : Nat) : costOf (enumTM n) n = 2 ^ n :=
  enum_cost n

/-- 成本就是「第一次停机时刻」——**定义即机器步数**（`rfl`），
    而不是某个列表的长度字段。 -/
theorem cost_is_machine_steps (n : Nat) :
    costOf (enumTM n) n = stepsOf (enumTM n).M (enumTM n).halts (stdInput n) := rfl

/-- 这 `2^n` 步里机器真的**没有提前停**（引用 `enum_not_halted_lt`）：
    所以 `2^n` 是跑出来的下界，不是数出来的表长。 -/
theorem no_halt_before_pow (n t : Nat) (ht : t < 2 ^ n) :
    ¬ (enumTM n).M.halted ((enumTM n).M.run t ((enumTM n).M.init (stdInput n))) :=
  enum_not_halted_lt n t ht

/-! ## §1 `enum_machine_no_saving`：机器口径的墙一

  与 `WallBrute` 同一句式：`¬ ∃ k, ∀ n, 成本 ≤ 2^n/(n+2)^k`，
  只是把「判别器时间」换成「枚举机的第一次停机时刻」，并补上 `1 ≤ k`
  （`k = 0` 时空真，见 `zero_saving_vacuous`）。 -/

/-- `k ≥ 1` 时 `3 ≤ 3^k`。 -/
theorem three_le_three_pow {k : Nat} (hk : 1 ≤ k) : 3 ≤ 3 ^ k := by
  have h : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk
  simpa using h

/-- `k ≥ 1` 时 `2 / 3^k = 0`（`3^k ≥ 3 > 2`）。 -/
theorem two_div_three_pow {k : Nat} (hk : 1 ≤ k) : 2 / 3 ^ k = 0 := by
  apply Nat.div_eq_of_lt
  have h : 3 ≤ 3 ^ k := three_le_three_pow hk
  omega

/-- **`enum_machine_no_saving`（本轮主定理之一）**：
    不存在 `k ≥ 1` 使枚举机的**机器步数**在所有 `n` 上达到 `2^n/(n+2)^k`。

    证明：取 `n = 1`。成本是 `2`（`enum_cost`），界是 `2/3^k = 0`（`k ≥ 1`），
    矛盾。关键是左边 `2` 来自 `Nat.find` 的真停机时刻。 -/
theorem enum_machine_no_saving :
    ¬ ∃ k : Nat, 1 ≤ k ∧ ∀ n : Nat, costOf (enumTM n) n ≤ 2 ^ n / (n + 2) ^ k := by
  rintro ⟨k, hk, h⟩
  have h1 := h 1
  rw [enum_cost] at h1
  have h2 : 2 ^ (1 : Nat) / (1 + 2) ^ k = 0 := by
    simpa using two_div_three_pow hk
  rw [h2] at h1
  norm_num at h1

/-- **`k = 0` 是空的一档**：`(n+2)^0 = 1`，界就是 `2^n`，成本恰好等于它。
    这条说明为什么上面必须写 `1 ≤ k`（也与列表口径的差异记在这里）。 -/
theorem zero_saving_vacuous (n : Nat) :
    costOf (enumTM n) n ≤ 2 ^ n / (n + 2) ^ 0 := by
  rw [enum_cost, Nat.pow_zero, Nat.div_one]

/-- 非多项式那半直接引用，不重证。 -/
theorem machine_cost_not_poly :
    ¬ ∃ e : Nat, ∀ n : Nat, costOf (enumTM n) n ≤ n ^ e + e :=
  enum_cost_not_poly

/-! ## §2 `brute_wall_machine`：与 M3a 的 `WallBrute` 对齐

  `WallBrute`（列表/判别器口径）与机器口径是**同一句话的两个层面**：
  上面那条讲的是枚举机真的跑多少步，`WallBrute` 讲的是暴力判定器的时间函数
  达不到 `2^n/(n+2)^k`。两者都对，且都无条件成立。 -/

/-- **`brute_wall_machine`（对齐卡）**：三件事同时成立 ——
    (a) 机器口径的墙一（`enum_machine_no_saving`）；
    (b) 成本精确闭式 `2^n`（`enum_cost`）；
    (c) M3a 的 `WallBrute` 本身（`wall_brute`，列表/判别器口径）。 -/
theorem brute_wall_machine :
    (¬ ∃ k : Nat, 1 ≤ k ∧ ∀ n : Nat, costOf (enumTM n) n ≤ 2 ^ n / (n + 2) ^ k) ∧
    (∀ n : Nat, costOf (enumTM n) n = 2 ^ n) ∧
    WallBrute :=
  ⟨enum_machine_no_saving, enum_cost, wall_brute⟩

/-- 同一台墙的两个口径各自的否定式（一眼对照）。 -/
theorem wall_brute_two_faces :
    (¬ ∃ k : Nat, ∀ (n : Nat) (c : THRTClass.Circuit n),
        bruteTHRSAT.time n c ≤ 2 ^ n / (n + 2) ^ k) ∧
    (¬ ∃ k : Nat, 1 ≤ k ∧ ∀ n : Nat, costOf (enumTM n) n ≤ 2 ^ n / (n + 2) ^ k) :=
  ⟨brute_does_not_save, enum_machine_no_saving⟩

/-- **具体对照（`n = 1`）**：机器真跑 `2` 步，节省界 `2/3 = 0`。
    这是可在内核里核对的数值，不是「列表长度」的恒等式。 -/
theorem machine_beats_bound_at_one :
    costOf (enumTM 1) 1 = 2 ∧ 2 ^ (1 : Nat) / (1 + 2) ^ 1 = 0 := by
  constructor
  · rw [enum_cost]; norm_num
  · norm_num

/-! ## §3 `fixed_state_required`：状态数随 n 变 ⇒ 统一算法必须过通用机关

  `enumQ n = Fin (2^n + 1)`，基数 `2^n + 1`，没有单一 `K` 覆盖所有 `n`。
  所以「对所有 n 用同一台机器」不是免费的：它要求一台**固定有限控制**的
  通用机（U1 `UniversalSimulation` / `UniversalEnum`），本仓库还没有。 -/

/-- **`fixed_state_required`**：不存在固定状态数 `K` 让所有 `n` 共用
    （引用 `enumTM_no_fixed_stateCount`）。 -/
theorem fixed_state_required :
    ¬ ∃ K : Nat, ∀ n : Nat, Fintype.card (enumQ n) = K :=
  enumTM_no_fixed_stateCount

/-- 逐 `K` 的形态：任何 `K` 都会被某个 `n` 打破。 -/
theorem stateCount_hits_every_K (K : Nat) :
    ∃ n : Nat, Fintype.card (enumQ n) ≠ K := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact enumTM_no_fixed_stateCount ⟨K, h⟩

/-- **「统一算法」的精确形态**：一台固定状态数的机器，对每个 `n` 在
    `stdInput n` 上**恰好**跑 `2^n` 步。 -/
def UniformEnumExact : Prop :=
  ∃ (K G : Nat) (_ : 0 < G) (U : TM (Fin K) (Fin G))
      (hu : ∀ x : List Bool, ∃ t, U.halted (U.run t (U.init x))),
    ∀ n : Nat, stepsOf U hu (stdInput n) = 2 ^ n

/-- **统一算法 ⇒ `UniversalEnum`**：只要有一台固定状态数的统一枚举机，
    `UniversalEnum`（U1 缺口的最小具名形态）就成立。 -/
theorem uniformEnumExact_implies_universal (h : UniformEnumExact) : UniversalEnum := by
  obtain ⟨K, G, hG, U, hu, hstep⟩ := h
  exact ⟨K, G, hG, U, hu, fun n => le_of_eq (hstep n).symm⟩

/-- **`fixed_state_required_with_gap`（与 U1 的连接）**：
    (a) 枚举族的状态数不固定（`fixed_state_required`）；
    (b) 要做成一台统一机器，就落入 `UniformEnumExact`，而它蕴含
        `UniversalEnum` —— 缺口是**具名**的，不是含糊的。 -/
theorem fixed_state_required_with_gap :
    (¬ ∃ K : Nat, ∀ n : Nat, Fintype.card (enumQ n) = K) ∧
    (UniformEnumExact → UniversalEnum) :=
  ⟨fixed_state_required, uniformEnumExact_implies_universal⟩

/-- 统一算法若存在，它同时是「非多项式」的（`2^n` 步，`enum_steps_not_poly` 的直接后果）：
    固定状态数并不能把 `2^n` 变便宜。 -/
theorem uniform_still_exponential (h : UniformEnumExact) :
    ∃ (K G : Nat) (_ : 0 < G) (U : TM (Fin K) (Fin G))
        (hu : ∀ x : List Bool, ∃ t, U.halted (U.run t (U.init x))),
      ¬ ∃ e : Nat, ∀ n : Nat, stepsOf U hu (stdInput n) ≤ n ^ e + e := by
  obtain ⟨K, G, hG, U, hu, hstep⟩ := h
  exact ⟨K, G, hG, U, hu, enum_steps_not_poly U hu (fun n => le_of_eq (hstep n).symm)⟩

/-! ## §4 `#eval`：n = 1..4 的机器成本 vs 节省界 `2^n/(n+2)`

  预期：成本 `2, 4, 8, 16`；界 `0, 1, 1, 2`（全部严格更小）。 -/
#eval (costOf (enumTM 1) 1, 2 ^ 1 / (1 + 2))
#eval (costOf (enumTM 2) 2, 2 ^ 2 / (2 + 2))
#eval (costOf (enumTM 3) 3, 2 ^ 3 / (3 + 2))
#eval (costOf (enumTM 4) 4, 2 ^ 4 / (4 + 2))

/-! ## §5 结论

  **墙一现在是机器级的，不是计数级的。**

  * 列表口径：`(allAssignments n).length = 2^n` 是 `simp` 的恒等式，
    它说明的是「暴力要看 `2^n` 个赋值」，不是「机器要跑 `2^n` 步」。
    `M1h` 对这一点提过意见，`M2d` 的 `brute_does_not_save` 也因此偏软。
  * 机器口径：`enumTM_steps` 用 `Nat.find`（第一次停机时刻）证出
    `stepsOf = 2^n`，且 `enum_not_halted_lt` 保证之前一步都少不了 ——
    这是**真实的运行成本**。`enum_machine_no_saving` 在这个口径上重述墙一，
    `brute_wall_machine` 把它与 `WallBrute` 对齐。
  * 代价：`enumQ n = Fin (2^n+1)` 的状态数随 `n` 变（`fixed_state_required`）；
    想做「一台机器管所有 n」，就撞上 `UniformEnumExact → UniversalEnum`
    这条链，而 `UniversalEnum` 正是 U1 `UniversalSimulation` 的最小具名缺口。
    固定状态数也不会让 `2^n` 变便宜（`uniform_still_exponential`）。

  一句话：**墙一从「数表长」升级成「数步数」，并且升级后仍然成立；
  剩下的缺口不是墙变软了，而是「一台机器」这件事本身还没造出来。** -/

end RefuteMachine
end PvsNP
