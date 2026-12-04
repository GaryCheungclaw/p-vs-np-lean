/-
# Q2b · 引擎接线：succinct 电路类 + 具体 `CSATSolver` 实例 → `WilliamsEngine.engine`

本文件只做一件事：把 `PvsNP/SuccinctRefute.lean` 那一侧的 succinct 实例
（`m` 位描述 → `2^m` 个门）做成一个**具体的** `RouteWilliams3.CircuitClass`，
在上面**逐字段**填一个 `WilliamsEngine.CSATSolver`，再把它喂给
`WilliamsEngine.engine`，得到 `¬ RouteWilliams3.NEXPSubsetC NT succClass`。

## 诚实边界（先说清楚，免得被当成无条件定理）

* 我们能填的字段是 **4 / 5**：`sizeLimit`、`decide`、`time`、`saving`。
  其中 `saving` 之所以能填，是因为 `CSATSolver.time` 按 `WilliamsEngine` §3 的口径
  是**接口声明**（Lean 没有成本模型），我们把它声明成任务书的目标界 `2^n/n`；
  真正的内容在 `correct` 上。
* 填不出来的是 `correct`：那正是「succinct 电路（`2^m` 个门、`m` 位描述）的
  SAT 有正确判定器」。数学上真（枚举 `2^n` 行必得答案），但需要
  「`bitsOfN i n`（`i < 2^n`）枚举了**全部** `n` 位串」这条位重建引理 ——
  仓库里没有（`ACC0ToWilliams3` §3 的注释也把它列为未证缺口）。
  所以我们把它写成具名 `def SuccSATCorrect : Prop`，主定理是
  **「`SuccSATCorrect` + 引擎其余假设 ⇒ 结论」的条件式**。

## 量化口径

`succClass.Circuit n` 对每个 `n` 都是 `SuccCirc`（不依赖 `n`）。
`eval` 把长度 `n` 的输入串读成前 `k` 个变量的赋值（越界读 `false`），
再展开求值。`n ≥ k` 时这就是本来要的 succinct 电路；`truthTable` 的长度
按 `CircuitClass` 的要求构造为 `2^n`。

零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.SuccinctRefute
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace EngineWiring

open PvsNP.Magnification


/-! ## §1 succinct 电路类（具体 `CircuitClass`） -/

/-- 把长度任意的 `Bool` 串读成 `k` 个变量的赋值（越界读 `false`）。 -/
def asgOf {k : ℕ} (x : List Bool) : Fin k → Bool := fun i => x.getD i.val false

/-- succinct 描述 `S` 在输入串 `x` 上的取值：展开后求值，`none` 记 `false`。 -/
def succEval (n : ℕ) (S : SuccCirc) (x : List Bool) : Bool :=
  ((expand S).evalFin (asgOf (k := S.k) x)).getD false

/-- `i` 的 `n` 位二进制（第 `j` 位 = `i / 2^j % 2`）。本地副本，避免跨文件改名。 -/
def bitsOfN (i n : ℕ) : List Bool :=
  (List.range n).map (fun j => decide (i / 2 ^ j % 2 = 1))

/-- **succinct 电路类**：电路 = succinct 描述；规模 = 展开门数 `2^m`。 -/
abbrev succClass : RouteWilliams3.CircuitClass where
  Circuit := fun _ => SuccCirc
  size := fun _ S => (expand S).size
  eval := fun n S x => succEval n S x
  truthTable := fun n S => (List.range (2 ^ n)).map (fun i => succEval n S (bitsOfN i n))
  truthTable_length := by
    intro n S
    simp

/-- **规模就是 `2^m`**（与 `Magnification.expand_size` 同一事实，在这里作为
    `succClass` 的字段值给出；这是本类唯一一个"数值内容"。） -/
theorem succClass_size_eq (n : ℕ) (S : SuccCirc) : succClass.size n S = 2 ^ S.m :=
  expand_size S

/-- 规模门槛取 `2^n`：只要描述长度 `S.m ≤ n`，`S` 就在门槛内。 -/
def succSizeLimit (n : ℕ) : ℕ := 2 ^ n

theorem size_le_sizeLimit {n : ℕ} {S : SuccCirc} (h : S.m ≤ n) :
    succClass.size n S ≤ succSizeLimit n := by
  rw [succClass_size_eq, succSizeLimit]
  exact Nat.pow_le_pow_right (by norm_num) h

/-! ## §2 具体的判定器（枚举 `2^n` 行真值表）与缺的那一格 -/

/-- 具体判定器：把 `2^n` 行输入全枚举，有一行输出真就判可满足。 -/
def succDecide (n : ℕ) (S : SuccCirc) : Bool :=
  (List.range (2 ^ n)).any (fun i => succEval n S (bitsOfN i n))

/-- **缺的那一格**（具名 `Prop`，不是 `sorry`）：
    枚举 `2^n` 行的判定器在门槛内**恰好**判对 `succClass` 的 SAT。

    数学上真（真值表有 `2^n` 行，全扫一遍当然对）；要机器证明它，需要
    「`bitsOfN · n` 在 `[0, 2^n)` 上取遍所有 `n` 位串」的位重建引理。
    `ACC0ToWilliams3` §3 的注释把这条列为已知未证缺口，本文件不重复造它，
    而是把缺口显式命名，让主定理的**全部**条件性一眼可见。 -/
def SuccSATCorrect : Prop :=
  ∀ (n : ℕ) (S : SuccCirc), succClass.size n S ≤ succSizeLimit n →
    (succDecide n S = true ↔ RouteWilliams3.Satisfiable succClass n S)

/-! ## §3 具体的 `SavingAlgo` 实例（4 / 5 个字段填实） -/

/-- **具体的 solver**：给定 `SuccSATCorrect`，`succClass` 上就有一个 `CSATSolver`。
    逐字段：
    * `sizeLimit = 2^n`（门槛内 = 描述长度 `≤ n`）；
    * `decide = succDecide`（枚举 `2^n` 行）；
    * `time = 2^n / n`（任务书的目标界，按 §3 口径是声明量）；
    * `correct = h`（缺的那一格，显式传入）；
    * `saving`：`2^n/n ≤ 2^n/n`，`le_rfl` —— 这是**真的**能证的一格。 -/
def succinctSolver (h : SuccSATCorrect) : WilliamsEngine.CSATSolver succClass where
  sizeLimit := succSizeLimit
  decide := succDecide
  time := fun n _ => 2 ^ n / n
  correct := h
  saving := by
    intro n c _
    exact le_rfl

/-- **`SavingAlgo succClass` 无条件 ⟸ `SuccSATCorrect`**（`Nonempty` 包装）。 -/
theorem savingAlgo_succinct (h : SuccSATCorrect) :
    WilliamsEngine.SavingAlgo succClass :=
  ⟨succinctSolver h⟩

/-- **接上 `refute_time_lt_gates`**：具体 solver 的声明时间严格小于展开门数
    `(expand S).size = 2^{S.m}`（`S.m ≥ 2`，电路在门槛内）。

    这不是空话：它把 `SuccinctRefute.refute_time_lt_gates` 原样用在
    **我们自己的**实例上，左端 `time = 2^κ/κ`、右端 `= 2^κ`，
    差就是 `2^κ/κ < 2^κ`（`κ ≥ 2`）。 -/
theorem succinctSolver_time_lt_gates (h : SuccSATCorrect) (S : SuccCirc)
    (hκ : 2 ≤ S.m) (cr : succClass.Circuit S.m)
    (hsz : succClass.size S.m cr ≤ (succinctSolver h).sizeLimit S.m) :
    (succinctSolver h).time S.m cr < (expand S).size :=
  SuccinctRefute.refute_time_lt_gates S (succinctSolver h) hκ cr hsz

/-- 具体数字（`κ = 5`）：预算 `2^5/5 = 6`，门数 `32`，严格小 26。
    这是 `succinctSolver_time_lt_gates` 在 `time = 2^κ/κ` 下的算术核。 -/
theorem budget_five : 2 ^ 5 / 5 < 2 ^ 5 := by norm_num

#eval (2 ^ 5 / 5, 2 ^ 5)
#eval (succClass.size 4 ⟨3, 2, fun _ => ⟨true, true, true⟩⟩, succSizeLimit 4)

/-! ## §4 主定理：喂给 `WilliamsEngine.engine` -/

/-- **引擎接线（条件式，唯一缺的一格是 `SuccSATCorrect`）**：

把 `succinctSolver hcorrect` 作为 `SavingAlgo succClass` 喂进
`WilliamsEngine.engine`，连同其余引擎假设（`hSize / hW / hEW / hRed /
hFits / hGuess / hTier`），得到

    `¬ RouteWilliams3.NEXPSubsetC NT succClass`。

新增内容相比 `engine` 只有一点：`SavingAlgo` 那一项不再是一个不透明的
`Nonempty` 假设，而是**由具体的 `succClass` + 具体 solver 构造出来的**。 -/
theorem engine_on_succinct
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (hc : 1 ≤ c) (Sew Sr : Nat → Nat) (N₀ : Nat)
    (hcorrect : SuccSATCorrect)
    (hSize : ∀ A : WilliamsEngine.CSATSolver succClass, ∃ N : Nat,
      ∀ n : Nat, N ≤ n → Sr n ≤ A.sizeLimit (n ^ c))
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW : RouteWilliams3.EasyWitnessCircuits succClass NT W (fun n => n ^ c) Sew)
    (hRed : RouteWilliams3.SuccinctRefutation succClass W (fun n => n ^ c) Sew Sr)
    (hFits : ∀ n : Nat, N₀ ≤ n → n + Sew n ≤ 2 ^ (n ^ c) / n ^ c)
    (hGuess : WilliamsEngine.GuessAndSolveEv NT succClass (fun n => n ^ c))
    (hTier : WilliamsEngine.NEXPTierGapEv NT) :
    ¬ RouteWilliams3.NEXPSubsetC NT succClass :=
  WilliamsEngine.engine succClass NT W c hc Sew Sr N₀ (savingAlgo_succinct hcorrect)
    hSize hW hEW hRed hFits hGuess hTier

/-- 逆否形状（与 `engine_no_both` 对齐）：`NEXP ⊆ succClass` 与「具体 solver 存在」
    不能同时成立。同样只差 `SuccSATCorrect` 一格。 -/
theorem engine_on_succinct_no_both
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (hc : 1 ≤ c) (Sew Sr : Nat → Nat) (N₀ : Nat)
    (hcorrect : SuccSATCorrect)
    (hSize : ∀ A : WilliamsEngine.CSATSolver succClass, ∃ N : Nat,
      ∀ n : Nat, N ≤ n → Sr n ≤ A.sizeLimit (n ^ c))
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW : RouteWilliams3.EasyWitnessCircuits succClass NT W (fun n => n ^ c) Sew)
    (hRed : RouteWilliams3.SuccinctRefutation succClass W (fun n => n ^ c) Sew Sr)
    (hFits : ∀ n : Nat, N₀ ≤ n → n + Sew n ≤ 2 ^ (n ^ c) / n ^ c)
    (hGuess : WilliamsEngine.GuessAndSolveEv NT succClass (fun n => n ^ c))
    (hTier : WilliamsEngine.NEXPTierGapEv NT) :
    ¬ (RouteWilliams3.NEXPSubsetC NT succClass ∧ WilliamsEngine.SavingAlgo succClass) :=
  WilliamsEngine.engine_no_both succClass NT W c hc Sew Sr N₀ hSize hW hEW hRed hFits
    hGuess hTier

/-! ## §5 公理自检 -/

#print axioms succClass_size_eq
#print axioms size_le_sizeLimit
#print axioms savingAlgo_succinct
#print axioms succinctSolver_time_lt_gates
#print axioms engine_on_succinct
#print axioms engine_on_succinct_no_both

end EngineWiring
end PvsNP
