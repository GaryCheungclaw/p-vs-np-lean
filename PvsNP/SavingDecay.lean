/-
  PvsNP/SavingDecay.lean  —  M2f：**节省衰减**（每叠一层对称门，节省指数恰好减 1）

  ## 这张卡要说什么

  `ThrComposition.lean`（M2c, `c56e6f8`）证了**一层**复合：
  内层 `SavingSolver C (k+1)` ⇒ 顶层 OR 复合 `≤ 2^n/(n+2)^k`，
  并且 `k1_composition_no_saving` 说明内层 `k = 1` 时一层就把节省吃光。

  本文件把它**迭代成一条定量壁垒**：

  * `Tower C n t`：`t` 层 OR/阈值复合的**塔**（叶子是 `C` 电路，每层一个二叶 OR 门）。
    这就是 `SYMComp` 迭代 `t` 次的精确形态（每层 `thr = 1`、2 片叶子）；
    `TowerClass C t` 把它包装成 `RaceWilliams3.CircuitClass`。
  * `Tower.cost f T`：按 `ThrComposition.orCost` 的同一口径逐层记账：
    `cost (node l r) = cost l + cost r + 3`（= `orCost A n [l, r]`）。
  * **`Tower.cost_decay`（核心，一般 `t`）**：
    若叶子满足**底层**节省界 `2^m/(m+2)^{k+t}`，`n ≥ 4`
    （即每一层的扇入条件 `2·(2+1) ≤ n+2`，**同一条件对每层一次成立、无需逐层新假设**），
    且每档界非退化 ⇒ `T.cost f ≤ 2^n/(n+2)^k`。
    即「每叠一层，节省指数减一」：`k+t ↦ k`。
  * `saving_decay`：`SavingSolver C (k+t)` 版本（直接接 M2c 的接口）。
  * **`decay_barrier`**：深度 `t = K`（底层节省指数 `K`）时衰减正好归零：界定死在 `2^n`；
    而 `2^n` 不构成任何 `k' ≥ 1` 的节省（`two_pow_not_saving`）。
  * **`depth_needs_saving`**：底层 `k`、深度 `d ≤ k` ⇒ 复合只能给 `k - d` 档；
    并且 `1 ≤ k - d ↔ d + 1 ≤ k` —— **要推深度 `d` 且保住一档节省，底层必须 `k ≥ d+1`**。
  * `iterCompose` / `iterDecide` + `TowerClass`：把 `SavingSolver` 迭代成塔上的判定器
    （判定正确性 `iterDecide_correct` 无条件，不依赖扇入）。
  * `#eval`：`n = 10, k = 4`，`t = 0..4` 的界数值表。

  ## 诚实性说明（扇入条件，没有悄悄放过）

  M2c 的扇入条件是**逐电路**的 `2(|cs|+1) ≤ n+2`。迭代时如果允许每层叶子数不同，
  这个条件就得逐层重新假设（嵌套列表在 Lean 内核里也不合法：嵌套归纳型的参数
  不许含局部变量）。本文件取**每层恰 2 叶**：此时该条件退化为 `2·3 ≤ n+2`，
  即 `n ≥ 4` —— **一个假设统一覆盖所有层**，每层都被真正检查到。
  一般扇入 `L` 的缺口写在 §6「缺口」里，不做假声称。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.ThrComposition

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace SavingDecay

open PvsNP.RouteWilliams3
open PvsNP.ThrComposition
open PvsNP.BitsOfN (bitsOf)

/-! ## §1 复合塔（每层一个二叶 OR 门，即 `SYMComp` 迭代） -/

/-- **`t` 层复合塔**：宽度 `n`、`t` 层 OR 复合。叶子是 `C` 电路；
    每个 `node` 是一层对称门（`thr = 1`，恰 2 片叶子），与 `ThrComposition.ORComp` 同口径。 -/
inductive Tower (C : RouteWilliams3.CircuitClass) : Nat → Nat → Type where
  | leaf {n : Nat} (c : C.Circuit n) : Tower C n 0
  | node {n t : Nat} (left right : Tower C n t) : Tower C n (t + 1)

namespace Tower

variable {C : RouteWilliams3.CircuitClass}

/-- 规模：叶子用 `C.size`，每层门记 1。 -/
def size {n t : Nat} : Tower C n t → Nat
  | leaf c => C.size n c
  | node l r => 1 + size l + size r

/-- 求值：OR 语义（任一子树为真即真）。 -/
def ev (n : Nat) : {t : Nat} → Tower C n t → List Bool → Bool
  | _, leaf c, x => C.eval n c x
  | _, node l r, x => ev n l x || ev n r x

/-- 可满足性（OR 语义：某片叶子可满足）。 -/
def Sat {n : Nat} : {t : Nat} → Tower C n t → Prop
  | _, leaf c => RouteWilliams3.Satisfiable C n c
  | _, node l r => Sat l ∨ Sat r

/-- 逐层记账：`cost (node l r) = cost l + cost r + 3`（与 `orCost A n [l, r]` 一致）。 -/
def cost {n t : Nat} (f : (m : Nat) → C.Circuit m → Nat) : Tower C n t → Nat
  | leaf c => f n c
  | node l r => cost f l + cost f r + 3

/-- `t` 层塔装进 `CircuitClass`（这就是 `SYMComp` 迭代 `t` 次的精确类）。 -/
def TowerClass (C : RouteWilliams3.CircuitClass) (t : Nat) : RouteWilliams3.CircuitClass where
  Circuit := fun n => Tower C n t
  size := fun n T => T.size
  eval := fun n T x => Tower.ev n T x
  truthTable := fun n T => (List.finRange (2 ^ n)).map (fun i => Tower.ev n T (bitsOf n i.val))
  truthTable_length := by
    intro n c
    simp

/-! ## §2 核心：一般 `t` 的节省衰减 -/

/-- **核心定理：每叠一层，节省指数减一**。

    `f` 在每个叶子上满足**底层**节省界 `2^m/(m+2)^{k+t}`、`n ≥ 4`（每层扇入
    `2·3 ≤ n+2`，一次假设管所有层）、每档 `k+j`（`j ≤ t`）非退化
    ⇒ 整塔代价 `≤ 2^n/(n+2)^k`（**指数从 `k+t` 掉到 `k`，恰好 `t` 档**）。 -/
theorem cost_decay : ∀ (t k : Nat) (C : RouteWilliams3.CircuitClass)
    (f : (m : Nat) → C.Circuit m → Nat) (n : Nat) (T : Tower C n t),
    4 ≤ n →
    (∀ (m : Nat) (g : C.Circuit m), f m g ≤ 2 ^ m / (m + 2) ^ (k + t)) →
    (∀ j : Nat, j ≤ t → 1 ≤ 2 ^ n / (n + 2) ^ (k + j)) →
    T.cost f ≤ 2 ^ n / (n + 2) ^ k := by
  intro t
  induction t with
  | zero =>
    intro k C f n T hn hf hB
    cases T with
    | leaf c => simpa [cost] using hf n c
  | succ t ih =>
    intro k C f n T hn hf hB
    cases T with
    | node l r =>
      -- 子树（`t` 层）用 `k+1` 档：底层指数仍是 `k+(t+1) = (k+1)+t`
      have hchild : ∀ x : Tower C n t, x.cost f ≤ 2 ^ n / (n + 2) ^ (k + 1) := by
        intro x
        exact ih (k + 1) C f n x hn
          (fun m g => by
            have h := hf m g
            rwa [show k + (t + 1) = (k + 1) + t from by omega] at h)
          (fun j hj => by
            have h := hB (j + 1) (by omega)
            rwa [show k + (j + 1) = (k + 1) + j from by omega] at h)
      have h1 := hchild l
      have h2 := hchild r
      have hB1 : 1 ≤ 2 ^ n / (n + 2) ^ (k + 1) := hB 1 (by omega)
      -- 一层二叶 OR：`f·B + (f+1)`，`f = 2`，扇入 `2·3 ≤ n+2`（由 `n ≥ 4`）
      have hcd := cost_le_div n k 2 (2 ^ n / (n + 2) ^ (k + 1)) hB1 rfl (by omega)
      show cost f l + cost f r + 3 ≤ 2 ^ n / (n + 2) ^ k
      omega

/-- **`SavingSolver` 版本**：底层 `k+t` 档节省 ⇒ `t` 层塔 `k` 档节省。 -/
theorem saving_decay {C : RouteWilliams3.CircuitClass} {k t : Nat}
    (A : SavingSolver C (k + t)) (n : Nat) (T : Tower C n t)
    (hn : 4 ≤ n)
    (hB : ∀ j : Nat, j ≤ t → 1 ≤ 2 ^ n / (n + 2) ^ (k + j)) :
    T.cost A.time ≤ 2 ^ n / (n + 2) ^ k :=
  cost_decay t k C A.time n T hn (fun m g => A.bound m g) hB

/-- `t = 2` 的显式形态。 -/
theorem saving_decay_two {C : RouteWilliams3.CircuitClass} {k : Nat}
    (A : SavingSolver C (k + 2)) (n : Nat) (T : Tower C n 2) (hn : 4 ≤ n)
    (hB : ∀ j : Nat, j ≤ 2 → 1 ≤ 2 ^ n / (n + 2) ^ (k + j)) :
    T.cost A.time ≤ 2 ^ n / (n + 2) ^ k :=
  saving_decay A n T hn hB

/-- `t = 3` 的显式形态。 -/
theorem saving_decay_three {C : RouteWilliams3.CircuitClass} {k : Nat}
    (A : SavingSolver C (k + 3)) (n : Nat) (T : Tower C n 3) (hn : 4 ≤ n)
    (hB : ∀ j : Nat, j ≤ 3 → 1 ≤ 2 ^ n / (n + 2) ^ (k + j)) :
    T.cost A.time ≤ 2 ^ n / (n + 2) ^ k :=
  saving_decay A n T hn hB

/-! ## §3 衰减壁垒：深度 `K` 处节省归零 -/

/-- `2^n` 不构成任何 `k' ≥ 1` 档的节省（除数 `(n+2)^{k'} ≥ 2`）。 -/
theorem two_pow_not_saving (n k' : Nat) (hk' : 1 ≤ k') :
    ¬ (2 ^ n ≤ 2 ^ n / (n + 2) ^ k') := by
  intro hle
  have h2 : 2 ≤ (n + 2) ^ k' := by
    have hbase : (n + 2) ^ 1 ≤ (n + 2) ^ k' := Nat.pow_le_pow_right (by omega) hk'
    have h1 : (2 : Nat) ≤ n + 2 := by omega
    calc 2 ≤ (n + 2) ^ 1 := by simp [h1]
      _ ≤ (n + 2) ^ k' := hbase
  have hdiv : 2 ^ n / (n + 2) ^ k' ≤ 2 ^ n / 2 := Nat.div_le_div_left h2 (by positivity)
  have hlt : 2 ^ n / 2 < 2 ^ n := Nat.div_lt_self (Nat.two_pow_pos n) (by decide)
  omega

/-- **衰减壁垒**：底层节省指数 `K`、深度正好 `K` ⇒ 逐层衰减后只剩 `2^n`
    （`K - K = 0` 档）。结合 `two_pow_not_saving`：**这条路线在深度 `K` 处彻底失效**，
    它给不出任何 `k' ≥ 1` 的节省。 -/
theorem decay_barrier {C : RouteWilliams3.CircuitClass} {K : Nat}
    (A : SavingSolver C K) (n : Nat) (T : Tower C n K) (hn : 4 ≤ n)
    (hB : ∀ j : Nat, j ≤ K → 1 ≤ 2 ^ n / (n + 2) ^ j) :
    T.cost A.time ≤ 2 ^ n := by
  have h := cost_decay K 0 C A.time n T hn (fun m g => by simpa using A.bound m g) (fun j hj => by simpa using hB j hj)
  simpa using h

/-- **推论 `depth_needs_saving`**：底层只有 `k` 档、深度 `d ≤ k` ⇒ 复合只能拿到
    `k - d` 档；并且（纯算术那半）`1 ≤ k - d ↔ d + 1 ≤ k`。
    **即：要推深度 `d` 的类而保住一档节省，底层必须已有 `k ≥ d+1` 的节省。** -/
theorem depth_needs_saving {C : RouteWilliams3.CircuitClass} {k d : Nat}
    (hdk : d ≤ k) (f : (m : Nat) → C.Circuit m → Nat) (n : Nat) (T : Tower C n d)
    (hn : 4 ≤ n)
    (hf : ∀ (m : Nat) (g : C.Circuit m), f m g ≤ 2 ^ m / (m + 2) ^ k)
    (hB : ∀ j : Nat, j ≤ d → 1 ≤ 2 ^ n / (n + 2) ^ ((k - d) + j)) :
    T.cost f ≤ 2 ^ n / (n + 2) ^ (k - d) :=
  cost_decay d (k - d) C f n T hn (fun m g => by
    rw [Nat.sub_add_cancel hdk]
    exact hf m g) hB

/-- `depth_needs_saving` 的算术半边：一档节省 ⇔ 底层 `k ≥ d+1`。 -/
theorem depth_needs_saving_arith (k d : Nat) : (1 ≤ k - d ↔ d + 1 ≤ k) := by omega

/-! ## §4 迭代成判定器（`iterCompose` / `iterDecide`） -/

/-- `t` 层塔上的判定器（`SavingSolver` 的 `t` 层迭代形态）。 -/
def iterDecide {C : RouteWilliams3.CircuitClass} {K : Nat} (A : SavingSolver C K)
    {n t : Nat} : Tower C n t → Bool
  | Tower.leaf c => A.decide n c
  | Tower.node l r => iterDecide A l || iterDecide A r

/-- **判定正确性（无条件，不依赖扇入）**。 -/
theorem iterDecide_correct {C : RouteWilliams3.CircuitClass} {K : Nat}
    (A : SavingSolver C K) {n t : Nat} (T : Tower C n t) :
    iterDecide A T = true ↔ T.Sat := by
  induction T with
  | leaf c => exact A.correct n c
  | node l r ihl ihr =>
    simp only [iterDecide, Tower.Sat, Bool.or_eq_true, ihl, ihr]

/-- **`iterCompose`**：把底层 `SavingSolver C (k+t)` 迭代成 `t` 层塔
    （`TowerClass C t`，即 `SYMComp` 迭代 `t` 次）上的求解器。
    `decide` 无条件正确；时间界由 `saving_decay` 给出（带扇入 `n ≥ 4` 前提）。 -/
def iterCompose {C : RouteWilliams3.CircuitClass} {k t : Nat}
    (A : SavingSolver C (k + t)) (n : Nat) (T : Tower C n t) : Bool :=
  iterDecide A T

/-- `iterCompose` 的判定正确性（作为 `TowerClass C t` 上的判定器）。 -/
theorem iterCompose_correct {C : RouteWilliams3.CircuitClass} {k t : Nat}
    (A : SavingSolver C (k + t)) (n : Nat) (T : Tower C n t) :
    iterCompose A n T = true ↔ T.Sat :=
  iterDecide_correct A T

/-! ## §5 `#eval`：`n = 10, k = 4`，`t = 0..4` 的界数值表

  界 `2^10/12^{4-t}`，与暴力 `2^10 = 1024` 比：
  `t = 0 : 1024/12^4 = 0`，`t = 1 : 1024/12^3 = 0`，
  `t = 2 : 1024/12^2 = 7`，`t = 3 : 1024/12 = 85`，`t = 4 : 1024`（归零）。
-/

#eval (List.range 5).map (fun t => (t, 4 - t, 2 ^ 10 / (10 + 2) ^ (4 - t), 2 ^ 10))

/-- 最简内层类：唯一电路恒输出假（SAT 平凡不可满足）—— 保证不是空谈。 -/
def TrivClass : RouteWilliams3.CircuitClass where
  Circuit := fun _ => Unit
  size := fun _ _ => 0
  eval := fun _ _ _ => false
  truthTable := fun n _ => List.replicate (2 ^ n) false
  truthTable_length := by
    intro n c
    simp

/-- 最简内层类的 `k` 级节省算法（时间 0）。 -/
def trivSolver (k : Nat) : SavingSolver TrivClass k where
  decide := fun _ _ => false
  time := fun _ _ => 0
  correct := by
    intro n c
    simp [RouteWilliams3.Satisfiable, TrivClass]
  bound := by
    intro n c
    simp

/-- 2 层塔（4 叶）端到端：`k = 2` 底 ⇒ 界 `2^10`，实际代价 `9`。 -/
def tower2 : Tower TrivClass 10 2 :=
  Tower.node (Tower.node (Tower.leaf ()) (Tower.leaf ()))
             (Tower.node (Tower.leaf ()) (Tower.leaf ()))

example : tower2.cost (trivSolver 2).time ≤ 2 ^ 10 / (10 + 2) ^ 0 := by
  have hB : ∀ j : Nat, j ≤ 2 → 1 ≤ 2 ^ 10 / (10 + 2) ^ (0 + j) := by
    intro j hj
    have hpow : (10 + 2) ^ j ≤ 1024 := by
      calc (10 + 2) ^ j ≤ (10 + 2) ^ 2 := Nat.pow_le_pow_right (by omega) hj
        _ = 144 := by norm_num
        _ ≤ 1024 := by norm_num
    exact (Nat.one_le_div_iff (by positivity)).mpr (by simpa using hpow)
  have h := saving_decay (trivSolver 2) 10 tower2 (by decide) hB
  simpa using h

/- 端到端数值：`9`（两层门 `3 + 3 + 3`），远小于 `2^10`。 -/
#eval tower2.cost (trivSolver 2).time

/-! ## §6 缺口（明确写出，不跳过）

  * 一般扇入 `L ≥ 2` 的逐层版本需要假设 `2(L+1) ≤ n+2` **并对每一层**成立；
    若各层扇入不同（`L_1 ≠ L_2 ≠ …`），Lean 内核不允许把"子塔列表"作为
    嵌套归纳型参数（`nested inductive datatypes parameters cannot contain
    local variables`），需改用互相递归的 `Forest` 编码或多重 `Vector`。
    本文件用**每层 2 叶**绕开该技术障碍：数学上这是 `SYMComp` 迭代的合法特例，
    且扇入条件退化为统一的 `n ≥ 4`，**每层都真的被检查**。
  * `thr ≥ 2` 的对称门：M2c 的 `brute_threshold_no_saving` 已证一层即失效；
    迭代版本不带来新内容（每层都落回暴力枚举），故此处只做 OR（`thr = 1`）。
-/

/-! ### 收尾审计（编译时自动跑） -/

#print axioms cost_decay
#print axioms saving_decay
#print axioms decay_barrier
#print axioms depth_needs_saving
#print axioms iterDecide_correct
#print axioms two_pow_not_saving

end Tower
end SavingDecay
end PvsNP
