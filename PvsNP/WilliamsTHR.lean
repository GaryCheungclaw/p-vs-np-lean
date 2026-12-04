/-
  PvsNP/WilliamsTHR.lean  —  W2：「Williams 定理的下一个真缺口」的精确陈述

  ## 这张卡要回答的问题

  Williams 2011 证的是 `NEXP ⊄ ACC⁰`；Ren–Williams 2024 把它推到
  `NEXP ⊄ ACC⁰∘THR`（ACC⁰ 电路上加阈值门）。**再往下一步（一般 THR/TC⁰ 电路）
  至今没人做到**，卡点非常具体：

  > 缺一个比暴力 `2^n` 更快的算法，来判定**带阈值门的电路**是否可满足
  > （`THR-SAT ∈ TIME(2^n / (n+2)^k)`，`k ≥ 1`）。

  本文件不去「证明它」（那等于解决这个公开问题），而是把「缺的到底是什么」
  写成一条**命名清楚的 Lean 命题** `FastTHRSAT`，并**证明它是充分的**：

      fast_thr_sat_implies_separation :
          FastTHRSAT（在给定规模门槛与节省指数下）⇒ ¬ NEXP ⊆ THR

  这样「下一个缺口」就不再是一句口头描述，而是一条机器可检验的充分条件：
  谁给出 `FastTHRSAT` 的具体实例（外加 Williams 路线既有的几条标准接口），
  谁就得到 `NEXP ⊄ THR`。

  ## 文件结构

  §1 带阈值门的电路语法（按层、按索引引用；不重做 W1 `ACC0Concrete` 的语法，
     而是逐门复用它：`mapGate` 把 ACC⁰ 门映成 THR 门）
  §2 `ACC⁰ ⊆ THR`（真证明：逐门嵌入，`eval`/`size` 都保持）
     + 反方向不成立（注释 + 有限 `#eval` 演示；渐近事实是 Razborov–Smolensky，
       本文件不形式化）
  §3 `FastTHRSAT`：用现成的 `WilliamsEngine.CSATSolver` 表达的核心命题
  §4 主定理：`FastTHRSAT → ¬ NEXPSubsetC NT THRClass`
  §5 非空真检查：阈值门真值表、`hFits` 的具体数值实例

  ## 不是什么（先说清楚）

  * **没有证 `NEXP ⊄ THR`**，更没有证 `P ≠ NP`。结论是条件式。
  * THR 门的**扇入固定为 3**（`thrG k [a,b,c]` 读三个已算出的值）；
    真实 TC⁰ 允许任意扇入。这是最小语法，够表达 3 输入多数门与 §2 的嵌入。
  * 运行时间是**接口声明**，不是从 `decide` 的定义里算出来的东西
    （Lean 没有成本模型）。阈值 SAT 的速度只以「声明上界」的形式进入定理，
    具体见 §4 的说明。
  * 定理参数里的 `hW / hEW / hRed / hGuess / hTier` 全部是 Williams 路线
    既有的显式接口（`RouteWilliams3` / `WilliamsEngine`），不是新 axiom；
    `hSize / hFits` 是两条标准的技术性边条件（归约电路装得进算法的规模门槛；
    读输入 + 猜描述装得进算法的运行时间），也都以**定理参数**出现。

  ## 纪律

  零 `sorry` / 零 `admit` / 零新增 `axiom`。只 import 两个已编译模块。
  单文件编译：`lake env lean PvsNP/WilliamsTHR.lean`。
-/

import PvsNP.ACC0Concrete
import PvsNP.WilliamsEngine

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace WilliamsTHR

open PvsNP.RouteWilliams3
open PvsNP.BitsOfN (bitsOf)

/-! ## §1 带阈值门的电路语法（按层、按索引引用）

  和 W1 的 `ACC0Concrete` 同一套约定：
  * `layers : List (List gate)`：逐层；层内按列表顺序求值，门用**下标**
    引用此前已算出的值（拓扑序累积，越界读 `false`）；
  * 输出 = 最后一个门的值；空电路输出 `false`；
  * 新增的唯一构造子是 `thrG k args`：「`args` 里至少 `k` 个为真」。

  唯一的语法差别就是多了 `thrG`；其余五类门与 `ACC0Concrete.Gate` 一一对应
  （`mapGate` 在 §2 里把后者映成前者，语义逐字相同）。 -/

/-- 带阈值门的门类型（`n` 个输入；所有操作数都是「已算出值」的下标）。 -/
inductive ThrGate (n : Nat) : Type
  /-- 直接读输入第 `i` 位。 -/
  | inpG (i : Fin n)
  /-- 与：第 `a`、`b` 个已算出值。 -/
  | andG (a b : Nat)
  /-- 或。 -/
  | orG (a b : Nat)
  /-- 非。 -/
  | notG (a : Nat)
  /-- 模门：`args` 里真值个数 ≡ 0 (mod m)，`m ≥ 2`（与 W1 的 ACC⁰ 模门同语义）。 -/
  | modG (m : Nat) (hm : 2 ≤ m) (args : List Nat)
  /-- **阈值门**：`args` 里真值个数 ≥ `k`。`thrG 2 [a,b,c]` 就是 3 输入多数门。 -/
  | thrG (k : Nat) (args : List Nat)

namespace ThrGate

/-- 取下标 `k` 处的值（越界读 `false`）。 -/
def bit (vals : List Bool) (k : Nat) : Bool := vals.getD k false

/-- 单个门的求值：`x` 是输入串，`vals` 是此前已算出的值表（下标 = 节点编号）。 -/
def eval {n : Nat} (x vals : List Bool) : ThrGate n → Bool
  | inpG i => x.getD i.val false
  | andG a b => bit vals a && bit vals b
  | orG a b => bit vals a || bit vals b
  | notG a => !bit vals a
  | modG m _ args =>
      decide ((args.map (fun i => if bit vals i then 1 else 0)).sum % m = 0)
  | thrG k args =>
      decide (k ≤ (args.map (fun i => if bit vals i then 1 else 0)).sum)

end ThrGate

/-- 一个 `n` 输入的 THR 电路：逐层的门表。 -/
structure ThrCircuit (n : Nat) where
  layers : List (List (ThrGate n))

namespace ThrCircuit

/-- 规模：门的总数。 -/
def size {n : Nat} (c : ThrCircuit n) : Nat :=
  (c.layers.map (fun l => l.length)).sum

/-- 实际层数（= 深度）。 -/
def depth {n : Nat} (c : ThrCircuit n) : Nat := c.layers.length

/-- 逐层折出值表：每层内从左到右累积（门可引用本层更早的门）。 -/
def foldLayers {n : Nat} (x : List Bool) :
    List (List (ThrGate n)) → List Bool → List Bool
  | [], vals => vals
  | layer :: rest, vals =>
      foldLayers x rest (layer.foldl (fun acc g => acc ++ [ThrGate.eval x acc g]) vals)

/-- 电路求值：最后一层的最后一个门；空电路为 `false`。 -/
def eval {n : Nat} (c : ThrCircuit n) (x : List Bool) : Bool :=
  (foldLayers x c.layers []).getLastD false

/-- 真值表：第 `i` 项 = 在 `bitsOf n i`（LSB 在前）这个输入上的取值。 -/
def truthTable {n : Nat} (c : ThrCircuit n) : List Bool :=
  (List.finRange (2 ^ n)).map (fun i => eval c (bitsOf n i.val))

/-- 真值表长度恰为 `2^n`（`CircuitClass` 的唯一绑定字段）。 -/
theorem truthTable_length {n : Nat} (c : ThrCircuit n) :
    (truthTable c).length = 2 ^ n := by
  simp [truthTable]

end ThrCircuit

/-- **THR 类**：把 §1 的具体语法装进 `RouteWilliams3.CircuitClass`。 -/
def THRClass : RouteWilliams3.CircuitClass where
  Circuit := fun n => ThrCircuit n
  size := fun _ c => c.size
  eval := fun _ c x => c.eval x
  truthTable := fun _ c => c.truthTable
  truthTable_length := fun _ c => ThrCircuit.truthTable_length c

/-! ## §2 `ACC⁰ ⊆ THR`（逐门嵌入，真证明）

  复用 W1 的 `ACC0Concrete.Gate / Circuit`：`mapGate` 把每个 ACC⁰ 门映成
  同名的 THR 门（`thrG` 不出现在像里），于是电路求值逐层相同。

  注意方向（这条经常被写反）：包含关系 `ACC⁰ ⊆ THR` 给出的是

      ¬(L ∈ THR) ⇒ ¬(L ∈ ACC⁰)

  即 **THR 的下界比 ACC⁰ 的下界强**。所以 Williams 2011 的 `NEXP ⊄ ACC⁰`
  **不能**自动推出 `NEXP ⊄ THR` —— 这正是 Ren–Williams 2024 要重新做一遍的原因。 -/

/-- 把 W1 的 ACC⁰ 门逐构造子映成 THR 门（唯一没用到的是 `thrG`）。 -/
def mapGate {n d : Nat} : ACC0Concrete.Gate n d → ThrGate n
  | .andG a b => .andG a b
  | .orG a b => .orG a b
  | .notG a => .notG a
  | .modG m hm args => .modG m hm args
  | .inpG i => .inpG i

/-- 逐门求值一致：映射不改语义。 -/
theorem mapGate_eval {n d : Nat} (g : ACC0Concrete.Gate n d) (x vals : List Bool) :
    ThrGate.eval x vals (mapGate g) = ACC0Concrete.Gate.eval x vals g := by
  cases g <;> rfl

/-- 层内累积一致（对任意初始值表）。 -/
theorem foldl_map {n d : Nat} (x : List Bool)
    (gs : List (ACC0Concrete.Gate n d)) (vals : List Bool) :
    (gs.map mapGate).foldl (fun acc g => acc ++ [ThrGate.eval x acc g]) vals
      = gs.foldl (fun acc g => acc ++ [ACC0Concrete.Gate.eval x acc g]) vals := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [mapGate_eval]
    exact ih _

/-- 逐层折出一致。 -/
theorem foldLayers_map {n d : Nat} (x : List Bool)
    (ls : List (List (ACC0Concrete.Gate n d))) (vals : List Bool) :
    ThrCircuit.foldLayers x (ls.map (List.map mapGate)) vals
      = ACC0Concrete.Circuit.foldLayers x ls vals := by
  induction ls generalizing vals with
  | nil => rfl
  | cons layer rest ih =>
    simp only [List.map_cons, ThrCircuit.foldLayers, ACC0Concrete.Circuit.foldLayers]
    rw [foldl_map]
    exact ih _

/-- 把 W1 的 ACC⁰ 电路整体搬进 THR 语法。 -/
def toThr {n d : Nat} (c : ACC0Concrete.Circuit n d) : ThrCircuit n where
  layers := c.layers.map (List.map mapGate)

/-- 嵌入保持求值。 -/
theorem toThr_eval {n d : Nat} (c : ACC0Concrete.Circuit n d) (x : List Bool) :
    (toThr c).eval x = c.eval x := by
  show (ThrCircuit.foldLayers x (c.layers.map (List.map mapGate)) []).getLastD false
      = (ACC0Concrete.Circuit.foldLayers x c.layers []).getLastD false
  rw [foldLayers_map]

/-- 嵌入保持规模。 -/
theorem toThr_size {n d : Nat} (c : ACC0Concrete.Circuit n d) :
    (toThr c).size = c.size := by
  simp only [toThr, ThrCircuit.size, ACC0Concrete.Circuit.size]
  have h : (c.layers.map (List.map mapGate)).map (fun l => l.length)
      = c.layers.map (fun l => l.length) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro l _
    simp
  exact congrArg List.sum h

/-- 嵌入保持真值表。 -/
theorem toThr_truthTable {n d : Nat} (c : ACC0Concrete.Circuit n d) :
    (toThr c).truthTable = ACC0Concrete.truthTable c := by
  simp [ThrCircuit.truthTable, ACC0Concrete.truthTable, toThr_eval]

/-- **主包含**：任何（深度预算 `d` 的）ACC⁰ 电路类都含于 THR 类。

    这是 `SubsetC` 层面的版本：`L` 有一族 ACC⁰ 电路 ⇒ `L` 有一族 THR 电路。 -/
theorem acc0_subset_thr (d : Nat) (L : RouteWilliams3.BinLang) :
    RouteWilliams3.SubsetC (ACC0Concrete.toCircuitClass d) L →
      RouteWilliams3.SubsetC THRClass L := by
  intro h n
  obtain ⟨c, hc⟩ := h n
  let c' : ACC0Concrete.Circuit n d := c
  have hc' : ∀ x : List Bool, x.length = n → (L x ↔ c'.eval x = true) :=
    fun x hx => hc x hx
  refine ⟨toThr c', fun x hx => ?_⟩
  show L x ↔ (toThr c').eval x = true
  rw [toThr_eval]
  exact hc' x hx

/-- 逆否：THR 的下界自动给 ACC⁰ 的下界（方向别写反）。 -/
theorem thr_lower_bound_implies_acc0_bound (d : Nat) (L : RouteWilliams3.BinLang) :
    ¬ RouteWilliams3.SubsetC THRClass L →
      ¬ RouteWilliams3.SubsetC (ACC0Concrete.toCircuitClass d) L :=
  fun h hacc => h (acc0_subset_thr d L hacc)

/-- 嵌入**不满**：`mapGate` 的像里没有任何阈值门（纯语法事实）。

    所以 `ACC⁰` 的语法严格小于 THR 的语法；`thrG 2 [0,1,2]`（多数门）
    在这套 ACC⁰ 语法里根本没有对应构造子。 -/
theorem mapGate_ne_thrG {n d : Nat} (g : ACC0Concrete.Gate n d)
    (k : Nat) (args : List Nat) : mapGate g ≠ ThrGate.thrG k args := by
  cases g <;> simp [mapGate]

/-! ### 反方向不成立：语义版（不形式化，只留指路）

  `THR ⊄ ACC⁰` 的**渐近**真陈述是 `MAJORITY ∉ ACC⁰`（Razborov 1987 /
  Smolensky 1987 的模门下界技术）。这条不能靠任何固定 `n` 的有限检查证明：
  固定 `n` 时**每个**布尔函数都在 AC⁰ 里（DNF 规模 ≤ n·2^n），
  所以「多数门不在 ACC⁰」只对**族**成立，是渐近命题。

  下面能机器检查的只是它的有限影子：
  ① 语法层：`mapGate_ne_thrG`（ACC⁰ 语法不产生阈值门）；
  ② 小电路层：3 输入多数门的真值表不等于任何「单门」ACC⁰ 电路的真值表。 -/

/-- 3 输入多数门（阈值 2）：`thrG 2 [0,1,2]`，三个操作数是前三个输入。 -/
def maj3Gate : ThrGate 3 := .thrG 2 [0, 1, 2]

/-- 3 输入多数电路：一层里放三个输入 + 一个多数门。 -/
def maj3Circuit : ThrCircuit 3 where
  layers := [[.inpG 0, .inpG 1, .inpG 2, maj3Gate]]

/-- **多数门实测**：真值表逐字为 `[F,F,F,T,F,T,T,T]`（`i` 的二进制是输入，LSB 在前）。 -/
theorem maj3_truthTable :
    maj3Circuit.truthTable = [false, false, false, true, false, true, true, true] := by
  decide

-- 直接看（与上面的定理同一个值）
#eval maj3Circuit.truthTable

/-- 一组「单门」ACC⁰ 电路（3 输入）：用来做有限反例演示。 -/
def flatACC0 : List (ThrCircuit 3) :=
  [ ⟨[[ThrGate.inpG 0, ThrGate.inpG 1, ThrGate.inpG 2, ThrGate.andG 0 1]]⟩
  , ⟨[[ThrGate.inpG 0, ThrGate.inpG 1, ThrGate.inpG 2, ThrGate.orG 0 1]]⟩
  , ⟨[[ThrGate.inpG 0, ThrGate.inpG 1, ThrGate.inpG 2, ThrGate.andG 0 2]]⟩
  , ⟨[[ThrGate.inpG 0, ThrGate.inpG 1, ThrGate.inpG 2, ThrGate.orG 0 2]]⟩
  , ⟨[[ThrGate.inpG 0, ThrGate.inpG 1, ThrGate.inpG 2, ThrGate.andG 1 2]]⟩
  , ⟨[[ThrGate.inpG 0, ThrGate.inpG 1, ThrGate.inpG 2, ThrGate.orG 1 2]]⟩
  , ⟨[[ThrGate.inpG 0, ThrGate.inpG 1, ThrGate.inpG 2,
        ThrGate.modG 2 (by decide) [0, 1, 2]]]⟩ ]

-- 有限反例演示：这些 ACC⁰ 电路没有一个算出多数门（全为 false）
#eval flatACC0.map (fun c => c.truthTable == maj3Circuit.truthTable)

/-! ## §3 核心命题 `FastTHRSAT`：缺的就是这个算法

  Williams 路线的「引擎」只需要 SAT 算法在**每条多项式规模门槛**内
  都跑进 `2^n / (n+2)^k`。写成一条命名清楚的 Prop：

  * `FastTHRSATAt k`：节省指数 `k ≥ 1` 已固定时，对**每个**规模门槛 `n^d`
    都存在一个 `CSATSolver THRClass`（现成接口，来自 `WilliamsEngine`），
    它的判定在门槛内正确，且声明运行时间 ≤ `2^n/(n+2)^k`；
  * `FastTHRSAT`：`∃ k, FastTHRSATAt k`。

  用「∀ d」而不是单个函数 `sizeLimit`，是因为 Williams 的归约对不同 `c`
  会产出不同多项式规模的电路；算法必须对每条多项式门槛都成立。 -/

/-- **固定节省指数 `k` 的快速 THR-SAT**（`k ≥ 1`，规模门槛覆盖每个多项式 `n^d`）。 -/
def FastTHRSATAt (k : Nat) : Prop :=
  1 ≤ k ∧
    ∀ d : Nat, ∃ A : WilliamsEngine.CSATSolver THRClass,
      (∀ n : Nat, n ^ d ≤ A.sizeLimit n) ∧
      (∀ (n : Nat) (c : THRClass.Circuit n), THRClass.size n c ≤ n ^ d →
        A.time n c ≤ 2 ^ n / (n + 2) ^ k)

/-- **下一个缺口**（命名命题）：THR 电路的可满足性有严格快于 `2^n` 的算法。

    它与 `NEXP ⊄ THR` 的关系就是 §4 的主定理：**有它 ⇒ 分离成立**。
    反方向（分离 ⇒ 算法）是 Williams 路线的另一半，本文件不管。 -/
def FastTHRSAT : Prop := ∃ k : Nat, FastTHRSATAt k

/-- 算术边角：`2^n/(n+2)^k ≤ 2^n/n`（`k ≥ 1`）。用于把
    「快于 `2^n/(n+2)^k`」放大成「快于 `2^n/n`」，喂给 `NEXPTierGapEv`。 -/
theorem two_pow_div_le_div (n k : Nat) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    2 ^ n / (n + 2) ^ k ≤ 2 ^ n / n := by
  refine Nat.div_le_div_left ?_ (by omega : 0 < n)
  -- 目标：`n ≤ (n+2)^k`
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  calc n ≤ n + 2 := Nat.le_add_right n 2
    _ ≤ (n + 2) ^ (j + 1) := by
        rw [pow_succ]
        have h1 : 1 ≤ (n + 2) ^ j := Nat.one_le_pow j (n + 2) (by omega)
        calc n + 2 = 1 * (n + 2) := by ring
          _ ≤ (n + 2) ^ j * (n + 2) := Nat.mul_le_mul_right _ h1

/-! ## §4 主定理：`FastTHRSAT → ¬ NEXP ⊆ THR`

  证明骨架（就是 Williams 引擎，换成 §1 的具体电路类 + §3 的算法假设）：

  1. 反设 `NEXP ⊆ THR`；
  2. IKW easy witness：正实例的见证是某个 `n^c` 输入、规模 ≤ `Sew n` 的 THR 电路真值表；
  3. succinct refutation：把「`tt(d)` 不是见证」压成一个 `n^c` 输入的 THR 电路
     `refute n x d`（规模 ≤ `Sr n`，落在算法的门槛 `(n^c)^d` 内）；
  4. 猜 `d`（长度 `Sew n`）+ 用快速 SAT 算法判定 `refute` 不可满足
     ⇒ `NEXP ⊆ NTIME(2^(n^c)/(n^c+2)^k)`（`hFits` 保证猜得下）；
  5. 单调性放大到 `2^(n^c)/n^c`，撞非确定时间层级定理（`hTier`）。

  逐条接口的出处：
  * `WitnessSystem / EasyWitnessCircuits / SuccinctRefutation`：`RouteWilliams3`；
  * `CSATSolver / GuessAndSolveEv / NEXPTierGapEv / inTimeEv_mono`：`WilliamsEngine`。

  为什么不用 `RouteWilliams3.williams_acc0`：那条定理的 `hFits` 是**逐点**的
  （`∀ n, n + Sew n ≤ alg.time (n^c)`），而 `time_spec 1` 给出 `time 1 = 0`，
  于是 `n = 1` 处 `1 + Sew 1 ≤ 0` 不可能成立 —— 它已经由
  `WilliamsEngine.williams_acc0_hFits_unsat` 机器证明是空真的。本文件用带
  `N₀` 松弛的 `GuessAndSolveEv / NEXPTierGapEv` 正是为了绕开这个空真陷阱。 -/

/-- **主结果：快速 THR-SAT ⇒ `NEXP ⊄ THR`。**

    条件分成三类：
    * `hSAT : FastTHRSATAt k` —— 本轮的**唯一新缺口**（公开问题的精确形态）；
    * `hW / hEW / hRed / hGuess / hTier` —— Williams 路线既有接口；
    * `hSize / hFits` —— 两条技术边条件：归约电路装得进算法的规模门槛
      （`Sr n ≤ (n^c)^d`），读输入 + 猜描述装得进算法的运行时间
      （`n + Sew n ≤ 2^(n^c)/(n^c+2)^k`）。两条都**不是** axiom，是定理参数。 -/
theorem fast_thr_sat_implies_separation
    (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c d k : Nat) (hc : 1 ≤ c) (Sew Sr : Nat → Nat) (N₀ : Nat)
    (hSAT : FastTHRSATAt k)
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW : RouteWilliams3.EasyWitnessCircuits THRClass NT W (fun n => n ^ c) Sew)
    (hRed : RouteWilliams3.SuccinctRefutation THRClass W (fun n => n ^ c) Sew Sr)
    (hSize : ∀ n : Nat, N₀ ≤ n → Sr n ≤ (n ^ c) ^ d)
    (hFits : ∀ n : Nat, N₀ ≤ n → n + Sew n ≤ 2 ^ (n ^ c) / (n ^ c + 2) ^ k)
    (hGuess : WilliamsEngine.GuessAndSolveEv NT THRClass (fun n => n ^ c))
    (hTier : WilliamsEngine.NEXPTierGapEv NT) :
    ¬ RouteWilliams3.NEXPSubsetC NT THRClass := by
  classical
  obtain ⟨hk, hA⟩ := hSAT
  obtain ⟨A, hlim, htime⟩ := hA d
  intro hsub
  -- 撞层级定理：先证 `NEXP ⊆ NTIME(2^(n^c)/n^c)` 的渐近版
  refine absurd ?_ (hTier c hc)
  intro L hL
  obtain ⟨refute, hRedSize, hRedSpec⟩ := hRed
  -- 第一步：用「猜描述 + 快速判定」把 L 放进 `NTIME(2^(n^c)/(n^c+2)^k)`
  have hfast : WilliamsEngine.InTimeEv NT
      (fun n => 2 ^ (n ^ c) / (n ^ c + 2) ^ k) L := by
    refine hGuess (fun n => 2 ^ (n ^ c) / (n ^ c + 2) ^ k) Sew
      (fun n x dd => ¬ RouteWilliams3.Satisfiable THRClass (n ^ c) (refute n x dd))
      (fun n x dd => !(A.decide (n ^ c) (refute n x dd))) L N₀ ?_ ?_ ?_
    · -- 成员关系 ⇔ 存在候选使 refute 电路不可满足
      intro n hn x hx
      constructor
      · intro hLx
        obtain ⟨dd, hd, hwit⟩ := hEW.short hsub L hL n x hx hLx
        exact ⟨dd, hd, fun hsat => (hRedSpec n x dd).mp hsat hwit⟩
      · rintro ⟨dd, hd, hnsat⟩
        refine hW.sound L hL n x hx ⟨THRClass.truthTable (n ^ c) dd, ?_⟩
        by_contra hcon
        exact hnsat ((hRedSpec n x dd).mpr hcon)
    · -- 判定器正确：`!decide` 恰好判「不可满足」（门槛由 hSize 保证）
      intro n hn x dd hx hd
      have hsz : THRClass.size (n ^ c) (refute n x dd) ≤ (n ^ c) ^ d :=
        le_trans (hRedSize n x dd hd) (hSize n hn)
      have hcor := A.correct (n ^ c) (refute n x dd) (le_trans hsz (hlim (n ^ c)))
      cases hb : A.decide (n ^ c) (refute n x dd) with
      | true =>
        have hsat : RouteWilliams3.Satisfiable THRClass (n ^ c) (refute n x dd) :=
          hcor.mp hb
        simp [hsat]
      | false =>
        have hnsat : ¬ RouteWilliams3.Satisfiable THRClass (n ^ c) (refute n x dd) := by
          intro hsat
          have h1 := hcor.mpr hsat
          rw [hb] at h1
          exact Bool.false_ne_true h1
        simp [hnsat]
    · -- 猜的长度装得下（技术边条件）
      intro n hn
      exact hFits n hn
  -- 第二步：无条件单调性，把界放大到 `2^(n^c)/n^c`
  exact WilliamsEngine.inTimeEv_mono hfast (max N₀ 1)
    (fun n hn =>
      two_pow_div_le_div (n ^ c) k hk
        (Nat.one_le_pow c n (by
          have h1 : 1 ≤ n := le_trans (Nat.le_max_right N₀ 1) hn
          omega)))

/-! ## §5 非空真检查（防止条件式是空真）

  `hFits` 形如 `n + Sew n ≤ 2^(n^c)/(n^c+2)^k`。它在 Williams 的参数下
  **确实可满足**（取 `c = 1`、`Sew n = n`、`k = 1`，`n` 大时指数压过多项式）。
  下面给逐点数值实例（`decide` 直接算），并给一条全称版本。 -/

/-- 具体实例 1：`n = 8`，`Sew n = n`，`k = 1`。 -/
example : 8 + 8 ≤ 2 ^ 8 / (8 + 2) ^ 1 := by decide

/-- 具体实例 2：`n = 100`。 -/
example : 100 + 100 ≤ 2 ^ 100 / (100 + 2) ^ 1 := by decide

/-- 算术中间式：`2·n·(n+2) ≤ 2^n` 对 `n ≥ 8` 成立（归纳证明）。 -/
theorem two_mul_quad_le_pow : ∀ n : Nat, 8 ≤ n → 2 * (n * (n + 2)) ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 8 with hlt | hge
    · -- `m < 8` 且 `8 ≤ m + 1` ⇒ `m = 7`
      have hm7 : m = 7 := by omega
      subst hm7
      norm_num
    · have ih' := ih hge
      have hstep : 2 * ((m + 1) * (m + 1 + 2)) ≤ 2 * (2 * (m * (m + 2))) := by
        nlinarith
      calc 2 * ((m + 1) * (m + 1 + 2)) ≤ 2 * (2 * (m * (m + 2))) := hstep
        _ ≤ 2 * 2 ^ m := by linarith
        _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- 全称实例：`Sew n = n`、`k = 1` 时 `hFits` 对一切 `n ≥ 8` 成立。 -/
theorem fits_linear (n : Nat) (hn : 8 ≤ n) : n + n ≤ 2 ^ n / (n + 2) ^ 1 := by
  simp only [pow_one]
  rw [Nat.le_div_iff_mul_le (by omega : 0 < n + 2)]
  have h : (n + n) * (n + 2) = 2 * (n * (n + 2)) := by ring
  rw [h]
  simpa using two_mul_quad_le_pow n hn

/-! ## §6 收尾审计（编译时自动跑） -/

#print axioms fast_thr_sat_implies_separation
#print axioms acc0_subset_thr
#print axioms maj3_truthTable

end WilliamsTHR
end PvsNP
