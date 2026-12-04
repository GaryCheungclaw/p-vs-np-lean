/-
  PvsNP/TC0Requirements.lean — M3a：**TC⁰ 到底差什么**（三堵墙 + 一条判断）

  ## 这张卡干什么

  今天已经证成三条彼此独立的结论，本文件把它们的**合取**写成一份
  「必要条件清单」，并证明这份清单是自洽的（每条都引用已有定理，不重证）：

  * **墙一**（M2d，`1ed29bf`，`TC0Barrier.brute_does_not_save`）：
    暴力枚举**不满足**节省界 `2^n/(n+2)^k`（无条件；`n=1`、规模 1 的电路上
    `4 > 2` 直接反证）。
  * **墙二**（M2f，`ced3587`，`SavingDecay.depth_needs_saving` 及其算术半边
    `depth_needs_saving_arith`，加上 `OptimalDepth.towerCost_of_ge`）：
    塔每叠一层，节省指数减一；要推深度 `d` 而保住一档节省，底层必须
    `k ≥ d+1`；`k ≤ d` 时代价口径**饱和回 `2^n`**（一点节省都不剩）。
  * **墙三**（M2h，`951ed37`，`OptimalDepth.towerCost_mono` /
    `optimal_depth_is_zero`）：`towerCost n k t` 关于 `t` 单调不减
    ⇒ **复合不是捷径**：任何 `t ≥ 1` 都不比 `t = 0` 便宜，最优深度是 `t* = 0`。

  主定理 `three_walls` 就是这三条的合取；`TC0ApproachNeeds` 是它的具名形式。
  由它可读出 `approach_requires`：这条路要成功，**必须存在一台同时满足
  三个条件的算法**（`k` 档节省 + 不是暴力 + 撑得住想推的深度 `d`），
  而这三个条件每一个都由上面某一堵墙逼出来。

  ## 诚实边界（先声明，后写定理）

  * 前三条**都是定理**，无条件（`brute_does_not_save` / `towerCost_mono` /
    `depth_needs_saving_arith` 对一切参数成立）。
  * `approach_requires` 是**条件式**：它的前提 `FastTHRSATAt k`
    （= 存在 `k` 档节省的判定器）**就是 Williams 缺口本身**，是 P vs NP 级别的
    公开问题。本文件**不证明**它，也不用它推出任何「已经跨过去」的结论。
  * 最后一段 `TC0_requires_new_primitive` 是**我们的判断，不是定理**：
    「缺的是一类全新的算法原语，而不是更强的工程优化」。为了不把判断伪装成
    证明，它被登记成一个**未证**的具名 `Prop`（落点正好是 `NoFastTHRSAT`，
    见 `judgment_is_exactly_open_problem`），本文件不证、不假设、不使用它。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.TC0Barrier
import PvsNP.OptimalDepth

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace TC0Requirements

open PvsNP.TC0Barrier
open PvsNP.OptimalDepth
open PvsNP.SavingDecay.Tower

/-! ## §1 三堵墙，逐条定义（每条只做「命名 + 接上已有定理」） -/

/-- **墙一：暴力枚举不节省**（M2d 的 `brute_does_not_save`，原样搬来命名）。

    不存在任何 `k` 使暴力判定器在**所有**实例上达到 `2^n/(n+2)^k`。 -/
def WallBrute : Prop :=
  ¬ (∃ k : Nat, ∀ (n : Nat) (c : THRTClass.Circuit n),
      bruteTHRSAT.time n c ≤ 2 ^ n / (n + 2) ^ k)

/-- **墙二：深度要节省，节省要算法**（M2f 的两半 + M2h 的饱和形态）。

    前半：保住一档节省 ⇔ 底层节省指数 `k ≥ d+1`（`depth_needs_saving_arith`）。
    后半：`k ≤ d` 时代价口径饱和回 `2^n`（`towerCost_of_ge`），
          即「叠到深度 `d` 之后一点节省都不剩」。 -/
def WallDepth : Prop :=
  (∀ k d : Nat, (1 ≤ k - d ↔ d + 1 ≤ k)) ∧
  (∀ (n k d : Nat), k ≤ d → towerCost n k d = 2 ^ n)

/-- **墙三：复合不是捷径**（M2h 的单调性）。

    对一切 `n, k`：只要 `t ≥ 1`，`t` 层塔的代价口径就**不低于** `t = 0`。
    即「再多叠一层」这个动作本身从不带来好处。 -/
def WallComposition : Prop :=
  ∀ (n k t : Nat), 1 ≤ t → towerCost n k t ≥ towerCost n k 0

/-! ## §2 三条墙各自成定理（引用已有结果，不重证） -/

/-- 墙一成立：就是 `TC0Barrier.brute_does_not_save`。 -/
theorem wall_brute : WallBrute :=
  brute_does_not_save

/-- 墙二成立：算术半边来自 `depth_needs_saving_arith`，
    饱和形态来自 `towerCost_of_ge`。 -/
theorem wall_depth : WallDepth :=
  ⟨fun k d => depth_needs_saving_arith k d, fun n k d h => towerCost_of_ge n k d h⟩

/-- 墙三成立：就是 `optimal_depth_is_zero`（`t* = 0` 最优）。 -/
theorem wall_composition : WallComposition :=
  fun n k t _ => optimal_depth_is_zero n k t

/-! ## §3 主定理：三堵墙同时成立 -/

/-- **`three_walls`（本卡主定理）**：三堵墙同时成立。

    这是三条**已证**结论的合取 —— 没有新假设，没有新公理。 -/
theorem three_walls : WallBrute ∧ WallDepth ∧ WallComposition :=
  ⟨wall_brute, wall_depth, wall_composition⟩

/-- **必要条件清单**：`TC0ApproachNeeds` 就是 `three_walls` 的合取内容。 -/
def TC0ApproachNeeds : Prop :=
  WallBrute ∧ WallDepth ∧ WallComposition

/-- 清单成立（对 `three_walls` 的具名包装）。 -/
theorem tc0ApproachNeeds_holds : TC0ApproachNeeds :=
  three_walls

/-! ## §4 复合不是捷径（一般 `t`，显式形态） -/

/-- **`no_composition_shortcut`（一般 `n, k, t`）**：`t ≥ 1` 时
    `towerCost n k t ≥ towerCost n k 0`。

    **复合不是捷径**：叠层只会让代价口径不变或变差，从不会更好。 -/
theorem no_composition_shortcut (n k : Nat) :
    ∀ t : Nat, 1 ≤ t → towerCost n k t ≥ towerCost n k 0 :=
  fun t _ => optimal_depth_is_zero n k t

/-- 加强形态：`t ≥ 1` 时代价**不会严格下降**（写成 `<` 的否定更好用）。 -/
theorem composition_never_strictly_helps (n k t : Nat) (ht : 1 ≤ t) :
    ¬ towerCost n k t < towerCost n k 0 :=
  Nat.not_lt.mpr (no_composition_shortcut n k t ht)

/-- 具体点（`n = 10, k = 4`）：`t = 1..6` 全都不低于 `t = 0`（机检型验证）。 -/
theorem no_shortcut_at_10_4 :
    ∀ t : Nat, 1 ≤ t → t ≤ 6 → towerCost 10 4 t ≥ towerCost 10 4 0 :=
  fun t ht _ => no_composition_shortcut 10 4 t ht

/-! ## §5 由清单读出「需要的算法长什么样」 -/

/-- 一台「TC⁰ 够用」的算法在深度 `d` 上的完整条件清单：
    * 有 `k` 档节省（`k ≥ d+1` 才能保住一档，墙二）；
    * 时间达到 `2^n/(n+2)^k`（墙一告诉我们暴力做不到）；
    * 它的时间函数**不等于**暴力（墙一的无条件推论）。 -/
def HasTC0AlgorithmAt (d : Nat) : Prop :=
  ∃ (k : Nat) (A : THRSolver),
    d + 1 ≤ k ∧
    (∀ (n : Nat) (c : THRTClass.Circuit n), A.time n c ≤ 2 ^ n / (n + 2) ^ k) ∧
    A.time ≠ bruteTHRSAT.time

/-- **`approach_requires`**：清单成立 ⇒ 想要在深度 `d` 上走通这条路，
    必须存在一台满足三个条件的算法（`∧` 展开得干干净净）。

    诚实说明：前提 `FastTHRSATAt k` 是公开问题（Williams 缺口），
    本定理是**条件式**；它只说「若有这样一台，它必须同时满足三条」，
    不说「这样一台存在」。 -/
theorem approach_requires (hN : TC0ApproachNeeds) {k d : Nat}
    (hdk : d + 1 ≤ k) (h : FastTHRSATAt k) :
    HasTC0AlgorithmAt d := by
  obtain ⟨hb, _, _⟩ := hN
  obtain ⟨A, hA⟩ := h
  refine ⟨k, A, hdk, hA, ?_⟩
  intro heq
  -- 若 `A.time = brute.time`，暴力就达到了 `k` 档节省 —— 与墙一矛盾。
  exact hb ⟨k, fun n c => by rw [← heq]; exact hA n c⟩

/-- 反过来说（同一件事的逆否形态，方便引用）：清单成立时，
    「清单里三个条件一个都不满足的算法」不可能完成任务。 -/
theorem approach_requires_contra (hN : TC0ApproachNeeds) {k d : Nat}
    (hdk : d + 1 ≤ k) :
    ¬ (∀ (n : Nat) (c : THRTClass.Circuit n),
        bruteTHRSAT.time n c ≤ 2 ^ n / (n + 2) ^ k) := by
  obtain ⟨hb, _, _⟩ := hN
  exact fun h => hb ⟨k, h⟩

/-! ## §6 结论段：我们的判断（**不是定理**）

  ⚠️ 下面两条**没有证明**，也不该被当成已证内容：

  * `TC0RouteOpen`：这条路成功的充要形式化落点 = 存在 `k` 档节省的判定器；
  * `TC0_requires_new_primitive`：它的否定 —— 也就是「不存在这样的判定器」。

  这两个 `Prop` 与 `TC0Barrier.NoFastTHRSAT` 是**定义上同一件事**
  （`judgment_is_exactly_open_problem` 用 `rfl` 机器确认），即 P vs NP 级别的
  公开问题。我们的**判断**是：要跨过 §1 的三堵墙，需要的是一类**全新的算法
  原语**，而不是在现有原语上做更强的工程优化（常数/多项式级改写）。
  这个判断**没有**、也不可能在本文件里被证明；本文件只把它登记为具名
  `Prop`，不假设、不使用它推导任何结论。
-/

/-- 这条路成功的形式化落点（= `TC0Barrier.FastTHRSAT`）。**未证。** -/
def TC0RouteOpen : Prop :=
  FastTHRSAT

/-- **判断，非定理**：TC⁰ 这条路缺的是一类全新的算法原语，
    不是更强的工程优化。形式化落点 = 上面的否定。本文件**不证明**它。 -/
def TC0_requires_new_primitive : Prop :=
  ¬ TC0RouteOpen

/-- 机器核对：上面这条「判断」在定义上就是 `NoFastTHRSAT`（公开问题），
    因此它**不可能**在本文件里被证成定理。 -/
theorem judgment_is_exactly_open_problem :
    TC0_requires_new_primitive = NoFastTHRSAT :=
  rfl

/-- 连带核对：判断的正面（`TC0RouteOpen`）就是 `FastTHRSAT`。 -/
theorem route_open_is_fast_thrsat : TC0RouteOpen = FastTHRSAT :=
  rfl

/-! ## §7 `#eval`：三堵墙的数值对照表（`n = 10, k = 4`） -/

/-- 墙三的数值表：`t = 0..6` 的 `(t, towerCost 10 4 t, towerCost t - towerCost 0)`。
    最后一列全 `≥ 0` ⇒ 复合从不便宜。 -/
def compositionTable : List (Nat × Nat × Nat) :=
  (List.range 7).map (fun t =>
    (t, towerCost 10 4 t, towerCost 10 4 t - towerCost 10 4 0))

/-- 墙二的数值表：`(d, k - d, 是否还保得住一档节省, towerCost 10 4 d)`。 -/
def depthTable : List (Nat × Nat × Bool × Nat) :=
  (List.range 7).map (fun d =>
    (d, 4 - d, decide (1 ≤ 4 - d), towerCost 10 4 d))

#eval compositionTable
#eval depthTable
-- 墙一的数值：`n = 1`、规模 1 的电路上暴力 4 步；界 `2/3^0 = 2`、`2/3^1 = 0`。
#eval (bruteTHRSAT.time 1 unitCircuit, 2 ^ (1 : Nat) / (1 + 2) ^ 0,
        2 ^ (1 : Nat) / (1 + 2) ^ 1)

/- 实测（lean 4.35.0，2026-12-04）：
```
compositionTable = [(0, 0, 0), (1, 0, 0), (2, 7, 7), (3, 85, 85),
                    (4, 1024, 1024), (5, 1024, 1024), (6, 1024, 1024)]
depthTable = [(0, 4, true, 0), (1, 3, true, 0), (2, 2, true, 7), (3, 1, true, 85),
              (4, 0, false, 1024), (5, 0, false, 1024), (6, 0, false, 1024)]
(brute 步数, 2/3^0, 2/3^1) = (4, 2, 0)
```
即：`d = 4 = k` 起 `k - d = 0`、一档节省都保不住、代价口径饱和到 `2^10 = 1024`；
所有 `t ≥ 1` 的复合代价都不低于 `t = 0`。 -/

/-! ### 收尾审计（编译时自动跑） -/

#print axioms wall_brute
#print axioms wall_depth
#print axioms wall_composition
#print axioms three_walls
#print axioms no_composition_shortcut
#print axioms composition_never_strictly_helps
#print axioms approach_requires
#print axioms approach_requires_contra
#print axioms judgment_is_exactly_open_problem

end TC0Requirements
end PvsNP
