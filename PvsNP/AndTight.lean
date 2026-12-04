/-
  PvsNP/AndTight.lean — M2u：AND_n 门数下界补成**紧的**（单调、扇入 2、只有 inp/and）

  背景：`PvsNP/AndLowerBound.lean`（commit 8e5a288）在 ACC⁰ 的层-值表电路模型里证了
  `size ≥ n`（所有 n）和 `2n-1` 门链式电路算 `andN`，但 `2n-1 ≤ size` **没证**。
  卡点是那个模型里 `modG` 一个门吃任意多输入、且已算出的值可被后续任意多个门引用
  （DAG 共享），「叶子数 = 变量出现次数」「门数 = 叶子数 − 1」两条都不成立。

  本文件把语言**收窄**到干净的子类，在该子类上把下界补紧：

  * `MonotoneCircuit n`：只有 `inp i`（读第 i 位）和 `and a b`（二元合取）两类节点，
    单调、扇入 2、无 `notG/orG/modG`；语法上是**树 / formula**（每个 `and` 的两个孩子是
    互不相同的语法对象，**没有 DAG 共享**）。
  * `leaves c`（叶子数）、`gateCount c`（`and` 节点数）、`size c = leaves c + gateCount c`。
  * `leaves_eq_length`：`leaves c = (leafList c).length`。
  * `leaves_eq_gates`（§2）：`leaves c = gateCount c + 1`（树形结构）。
  * `size_eq_leaves`：`size c = 2 * leaves c - 1`。
  * `occurs_of_computes` + `leaves_ge_vars`（§3，**核心**）：若 `eval c = andN n`，
    则**每个变量都出现在某个叶子里** ⇒ `n ≤ leaves c`。
    反证用的是**显式**赋值 `x := fun i => if i = j then false else true`
    （只在 j 处为假，其余全真）：该位不被读 ⇒ 求值 = 全真处的值 = true；
    但它必须等于 `andN n x = false`，矛盾。
  * `and_tight_monotone`（§4，**所有 n**，不设 `2 ≤ n` 前提）：`2 * n - 1 ≤ size c`。
  * `and_tight_sharp`（§5）：存在 `size = 2n-1` 的单调扇入 2 电路算 `andN n`，
    且任何算 `andN n` 的同类电路 `size ≥ 2n-1` ⇒ 最小值恰是 `2n-1`（n ≥ 1）。
    上界这边的电路是本文件里显式构造的 `chainFrom`；`AndLowerBound.chainCircuit` 在
    一般门模型里给出**同一个** `2n-1` 计数（引用，不 import 其结构）。
  * §6：**诚实边界**——为什么换成一般电路（带 `modG`）或允许 DAG 共享就失效。

  零 sorry / 零 admit / 零新增 axiom。
-/
import PvsNP.AndLowerBound

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace AndTight
open PvsNP.AndLowerBound (andN andN_eq_true andN_true andN_false)

/-! ## §1 单调扇入 2 电路（树 / formula 模型） -/

/-- 只含 `inp`、二元 `and` 的单调电路（树形语法，无共享）。 -/
inductive MonotoneCircuit (n : Nat) : Type
  | inp (i : Fin n) : MonotoneCircuit n
  | and (a b : MonotoneCircuit n) : MonotoneCircuit n

namespace MonotoneCircuit

/-- 求值：`inp i` 读第 i 位，`and` 是 `&&`。 -/
def eval {n : Nat} : MonotoneCircuit n → (Fin n → Bool) → Bool
  | .inp i, x => x i
  | .and a b, x => eval a x && eval b x

/-- 叶子表：从左到右列出读到的输入位。 -/
def leafList {n : Nat} : MonotoneCircuit n → List (Fin n)
  | .inp i => [i]
  | .and a b => leafList a ++ leafList b

/-- 叶子数。 -/
def leaves {n : Nat} : MonotoneCircuit n → Nat
  | .inp _ => 1
  | .and a b => leaves a + leaves b

/-- `and` 节点数。 -/
def gateCount {n : Nat} : MonotoneCircuit n → Nat
  | .inp _ => 0
  | .and a b => gateCount a + gateCount b + 1

/-- 门数（与 `Circuit.size` 同一口径：每个节点算一门，含 `inp` 节点）。 -/
def size {n : Nat} (c : MonotoneCircuit n) : Nat := leaves c + gateCount c

/-! ## §2 结构计数：树形 ⇒ `size = 2·leaves − 1 = 2·gateCount + 1` -/

theorem leaves_eq_length {n : Nat} (c : MonotoneCircuit n) :
    leaves c = (leafList c).length := by
  induction c with
  | inp i => rfl
  | and a b iha ihb =>
      simp only [leaves, leafList, iha, ihb, List.length_append]

/-- 树形结构：叶子数恒比 `and` 节点数多 1。 -/
theorem leaves_eq_gates {n : Nat} (c : MonotoneCircuit n) :
    leaves c = gateCount c + 1 := by
  induction c with
  | inp i => rfl
  | and a b iha ihb => simp only [leaves, gateCount, iha, ihb]; omega

theorem size_eq {n : Nat} (c : MonotoneCircuit n) :
    size c = 2 * gateCount c + 1 := by
  have h := leaves_eq_gates c
  simp only [size]
  omega

theorem size_eq_leaves {n : Nat} (c : MonotoneCircuit n) :
    size c = 2 * leaves c - 1 := by
  have h := leaves_eq_gates c
  simp only [size]
  omega

/-! ## §3 核心：算 `andN` ⇒ 每个变量都要出现在叶子里 -/

/-- 若 `j` 不在叶子表里，则只改第 `j` 位不影响求值。 -/
theorem eval_agree {n : Nat} {j : Fin n} {x y : Fin n → Bool}
    (hxy : ∀ i : Fin n, i ≠ j → x i = y i) :
    ∀ (c : MonotoneCircuit n), j ∉ leafList c → eval c x = eval c y
  | .inp i, h => by
      have hji : i ≠ j := by
        intro hij
        subst hij
        exact h (by simp [leafList])
      simp only [eval]
      exact hxy i hji
  | .and a b, h => by
      have ha : j ∉ leafList a := by
        intro hj; exact h (by simp only [leafList, List.mem_append]; exact Or.inl hj)
      have hb : j ∉ leafList b := by
        intro hj; exact h (by simp only [leafList, List.mem_append]; exact Or.inr hj)
      simp only [eval]
      rw [eval_agree hxy a ha, eval_agree hxy b hb]

/-- **每个变量都必须被读到**（核心）。反证用显式赋值：只在 `j` 处为假、其余全真。 -/
theorem occurs_of_computes {n : Nat} (c : MonotoneCircuit n)
    (hcomp : ∀ x : Fin n → Bool, eval c x = andN n x) (j : Fin n) :
    j ∈ leafList c := by
  by_contra h
  -- 反例赋值：`x i = (i = j 吗？假 : 真)`
  let x : Fin n → Bool := fun i => if i = j then false else true
  have hx : ∀ i : Fin n, i ≠ j → x i = (fun _ => true) i := by
    intro i hi
    simp [x, hi]
  have heq : eval c x = eval c (fun _ => true) := eval_agree hx c h
  have h1 : eval c (fun _ => true) = true := by
    rw [hcomp]; exact andN_true n
  have h2 : eval c x = false := by
    rw [hcomp]; exact andN_false (i := j) (by simp [x])
  rw [h2, h1] at heq
  exact Bool.false_ne_true heq

/-- `n ≤ leaves c`：n 个不同变量各占一个不同的叶子。 -/
theorem leaves_ge_vars {n : Nat} (c : MonotoneCircuit n)
    (hcomp : ∀ x : Fin n → Bool, eval c x = andN n x) : n ≤ leaves c := by
  have hall : ∀ j : Fin n, j ∈ leafList c := fun j => occurs_of_computes c hcomp j
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ (leafList c).toFinset.card := by
    refine Finset.card_le_card ?_
    intro j _
    exact List.mem_toFinset.mpr (hall j)
  have hle : (leafList c).toFinset.card ≤ (leafList c).length := List.toFinset_card_le _
  rw [leaves_eq_length]
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-! ## §4 主定理：`2n-1 ≤ size`（所有 n） -/

theorem and_tight_monotone {n : Nat} (c : MonotoneCircuit n)
    (hcomp : ∀ x : Fin n → Bool, eval c x = andN n x) : 2 * n - 1 ≤ size c := by
  have h1 : n ≤ leaves c := leaves_ge_vars c hcomp
  have h2 : size c = 2 * leaves c - 1 := size_eq_leaves c
  omega

/-! ## §5 上界：`2n-1` 的单调扇入 2 电路，及紧性总结 -/

/-- Bool 的 `&&` 换位（`a && (b && c) = b && (a && c)`），避免依赖 simp 的 AC 归一。 -/
theorem bool_and_rotate (a b c : Bool) : (a && (b && c)) = (b && (a && c)) := by
  cases a <;> cases b <;> simp

/-- 把 `i` 与 `rest` 逐个左折成右结合 `and` 链。 -/
def chainBuild {n : Nat} (i : Fin n) (rest : List (Fin n)) : MonotoneCircuit n :=
  rest.foldr (fun j acc => .and (.inp j) acc) (.inp i)

theorem chain_eval {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    ∀ rest : List (Fin n),
      eval (chainBuild i rest) x = (x i && rest.all (fun k => x k))
  | [] => by simp [chainBuild, eval]
  | j :: rest => by
      have ih : eval (chainBuild i rest) x = (x i && rest.all (fun k => x k)) :=
        chain_eval i x rest
      show (x j && eval (chainBuild i rest) x)
        = (x i && (j :: rest).all (fun k => x k))
      rw [ih, List.all_cons]
      exact bool_and_rotate (x j) (x i) (rest.all (fun k => x k))

theorem chain_gates {n : Nat} (i : Fin n) (rest : List (Fin n)) :
    gateCount (chainBuild i rest) = rest.length := by
  induction rest with
  | nil => rfl
  | cons j rest ih =>
      simp only [chainBuild, List.foldr_cons] at *
      simp only [gateCount, List.length_cons, ih]
      omega

theorem chain_size {n : Nat} (i : Fin n) (rest : List (Fin n)) :
    size (chainBuild i rest) = 2 * rest.length + 1 := by
  rw [size_eq, chain_gates]

/-- 非空变量表 ⇒ 有 `2·长度 − 1` 门、求值 = 全合取的单调扇入 2 电路。 -/
theorem exists_chain {n : Nat} : ∀ (l : List (Fin n)), l ≠ [] →
    ∃ c : MonotoneCircuit n, size c = 2 * l.length - 1 ∧
      ∀ x : Fin n → Bool, eval c x = l.all (fun i => x i)
  | [], h => absurd rfl h
  | i :: rest, _ =>
      ⟨chainBuild i rest, by rw [chain_size, List.length_cons]; omega,
       fun x => by rw [chain_eval, List.all_cons]⟩

/-- `finRange n` 的全合取就是 `andN n`。 -/
theorem finRange_all {n : Nat} (x : Fin n → Bool) :
    (List.finRange n).all (fun i => x i) = andN n x := by
  rw [Bool.eq_iff_iff, List.all_eq_true, andN_eq_true]
  exact ⟨fun h i => h i (List.mem_finRange (x := i)), fun h i _ => h i⟩

/-- **紧性（n ≥ 1）**：最小值恰是 `2n-1` —— 上界 `exists_chain` + 下界 `and_tight_monotone`。 -/
theorem and_tight_sharp {n : Nat} (hn : 1 ≤ n) :
    (∃ c : MonotoneCircuit n, size c = 2 * n - 1 ∧
        ∀ x : Fin n → Bool, eval c x = andN n x)
      ∧ ∀ c : MonotoneCircuit n,
          (∀ x : Fin n → Bool, eval c x = andN n x) → 2 * n - 1 ≤ size c := by
  constructor
  · have hl : List.finRange n ≠ [] := by
      intro h
      have hlen := List.length_finRange (n := n)
      rw [h] at hlen
      simp at hlen
      omega
    obtain ⟨c, hsz, hev⟩ := exists_chain (List.finRange n) hl
    refine ⟨c, ?_, ?_⟩
    · rw [hsz, List.length_finRange]
    · intro x; rw [hev]; exact finRange_all x
  · exact fun c h => and_tight_monotone c h

/-! ## §6 诚实边界：为什么换成一般电路就失效

  1. **`modG` 吃掉任意多输入**：一般 `Circuit` 模型里 `modG m _ args` 的 `args` 是任意长
     下标表，一个门就能读任意多前驱。`2n-1` 的推导依赖 `size = leaves + gateCount` 且
     `leaves = gateCount + 1`；有 `modG`/`orG`/`notG` 时这三条**都不成立**（一个门既不
     贡献「一个叶子」，也不贡献「两条孩子的边」），叶子/边计数直接失效。
  2. **DAG 共享**：本文件是树（formula），每个 `and` 节点只有一个父亲。一般层-值表电路里
     一个值可被后续任意多个门引用，同一个子电路只算一次 ⇒ 门数不再等于 `2·(变量数) − 1`。
     本文件的 `leaves_ge_vars` 只给出「至少 n 个叶子」，而 `size` 与叶子数的关系 1:1 是
     树形语法才有的。
  3. 因此本文件**不**声称一般电路（含 `modG`、或允许 DAG 共享）的 `2n-1` 下界。
     一般的**扇入 2 单调 DAG** 电路上 AND_n 的 `n-1` 非输入门下界是经典结果，但它的
     标准证法（每个 `and` 门至多把「依赖的输入集」扩大一个）**未在本仓库机检**。
-/

/-! ## §7 `#eval` 计算证据（只是计算，不是内核证明） -/

/-- 具体数值冒烟：n=2 的链恰 3 门。 -/
example : MonotoneCircuit.size
    (chainBuild (⟨0, by decide⟩ : Fin 2) [⟨1, by decide⟩]) = 3 := rfl

/-- 内核检查（`decide`，4 个赋值）：n=2 的链求值 = `andN 2`。 -/
example : ((List.finRange 4).all (fun k =>
    let x : Fin 2 → Bool := fun j => (PvsNP.BitsOfN.bitsOf 2 k.val).getD j.val false
    MonotoneCircuit.eval (chainBuild (⟨0, by decide⟩ : Fin 2) [⟨1, by decide⟩]) x
      == andN 2 x)) = true := by decide

def chainOf {n : Nat} : List (Fin n) → Option (MonotoneCircuit n)
  | [] => none
  | i :: rest => some (chainBuild i rest)

#eval (chainOf (List.finRange 1)).map MonotoneCircuit.size   -- some 1
#eval (chainOf (List.finRange 2)).map MonotoneCircuit.size   -- some 3
#eval (chainOf (List.finRange 4)).map MonotoneCircuit.size   -- some 7
#eval (chainOf (List.finRange 6)).map MonotoneCircuit.size   -- some 11
#eval ((List.finRange 16).all (fun k =>
  let x : Fin 4 → Bool := fun j => (PvsNP.BitsOfN.bitsOf 4 k.val).getD j.val false
  match chainOf (List.finRange 4) with
  | none => false
  | some c => MonotoneCircuit.eval c x == andN 4 x))                   -- true
#eval ((List.finRange 32).all (fun k =>
  let x : Fin 5 → Bool := fun j => (PvsNP.BitsOfN.bitsOf 5 k.val).getD j.val false
  match chainOf (List.finRange 5) with
  | none => false
  | some c => MonotoneCircuit.eval c x == andN 5 x))                   -- true

#print axioms leaves_eq_gates
#print axioms leaves_ge_vars
#print axioms and_tight_monotone
#print axioms and_tight_sharp

end MonotoneCircuit
end AndTight
end PvsNP
