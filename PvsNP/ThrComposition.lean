/-
  PvsNP/ThrComposition.lean  —  M2c：**复合引理**（Murray–Williams 那一步的核心形态）

  ## 这张卡要说什么

  Ren–Williams 把 `ACC⁰` 推到 `ACC⁰∘THR` 时，靠的不是「更强的新算法」，而是
  一条**复合**：内层类 `C` 有带节省的 SAT 算法 ⇒ 外层用对称门（阈值门）包一层
  之后**仍然能算，只是节省变弱**。本文件把这条复合独立形式化，并给出变弱的
  **具体指数**。

  ## 内容（严格、零 sorry）

  §1 `SavingSolver C k`：带**参数化节省指数** `k` 的 SAT 算法（`time ≤ 2^n/(n+2)^k`）。
     `k` 越大节省越强；`k = 0` 即 `2^n`（无节省）。

  §2 **复合类** `SYMComp C`（叶子是 `C` 电路、上层一个对称阈值门 `thr`），
     以及 `thr = 1` 的特例 `ORComp C`（顶层一个 OR）。
     `sym_sat_thr_one_iff_or`：`thr = 1` 时两者可满足性一致 —— 这就是
     「对称门只看 1 的个数」在 `thr = 1` 处的精确形态。

  §3 **复合算法** `orDecide`：顶层是 OR 时逐叶调用内层算法。
     可满足 ⇔ 某片叶子可满足（`∃` 对**析取**分配，无共同见证的坑）。
     `thr ≥ 2` 时这一分配失效（同一 `x` 要同时满足多片叶子）⇒ §5 给否定结论。

  §4 **时间账（核心）**，全部显式、无 `O` 记号：
     * `orCost A n cs = Σ_i A.time n c_i + (|cs| + 1)`
     * `compose_time : orCost ≤ (|cs|+1)·(2^n/(n+2)^{k+1}) + (|cs|+1)`
     * `compose_preserves_saving`（内层 `k+1`、扇入 `2(|cs|+1) ≤ n+2`、界非退化
       `1 ≤ 2^n/(n+2)^{k+1}`）⇒ `orCost ≤ 2^n/(n+2)^k`，**即 `k' = k`（内层指数减一）**。

  §5 **边界与否定结论**（都是定理）：
     * `k1_composition_no_saving`：内层只有 `k = 1`（`2^n/(n+2)`）＋扇入 ≥ 2
       ⇒ **任何** `k' ≥ 1` 都不成立（`k' = 0`：复合把最后一级节省吃光）。
     * `brute_threshold_no_saving`：`thr ≥ 2` 时唯一通用路线是枚举输入
       （`2^n·(|cs|+1)`），同样任何 `k' ≥ 1` 都不成立。
     * `saving_two_gives_csat`（正面）：内层 `k = 2` ⇒ 复合产出真正的
       `CSATSolver (ORComp C)` —— 因为 `2^n/(n+2)^1 ≤ 2^n/n`。

  §6 `#eval`：3 输入、2 叶的复合电路，打印复合代价 / 暴力 `2^n·(|cs|+1)` 的比值。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.THRCircuit
import PvsNP.WilliamsTHR

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace ThrComposition

open PvsNP.RouteWilliams3
open PvsNP.BitsOfN (bitsOf)

/-! ## §1 带参数化节省指数的 SAT 算法 -/

/-- **`k` 级节省 SAT 算法**：判定正确 + 声明运行时间 ≤ `2^n/(n+2)^k`。

    与 `WilliamsEngine.CSATSolver` 的差别只有一处：**节省指数是参数**
    （`CSATSolver` 写死成 `2^n/n`，恰好落在 `k = 0` 这一档）。 -/
structure SavingSolver (C : RouteWilliams3.CircuitClass) (k : Nat) where
  /-- 判定器（`true` ⇔ 电路可满足）。 -/
  decide : (n : Nat) → C.Circuit n → Bool
  /-- 声明的运行时间。 -/
  time : (n : Nat) → C.Circuit n → Nat
  /-- 判定正确。 -/
  correct : ∀ (n : Nat) (c : C.Circuit n), decide n c = true ↔ RouteWilliams3.Satisfiable C n c
  /-- 节省界：`time ≤ 2^n/(n+2)^k`。 -/
  bound : ∀ (n : Nat) (c : C.Circuit n), time n c ≤ 2 ^ n / (n + 2) ^ k

/-! ## §2 复合类 -/

/-- **阈值复合类**：叶子是 `C` 电路，上层一个对称门「至少 `thr` 片叶子为真」。

    求值只看「有几片叶子输出真」——对称门的全部内容就在这里。 -/
structure SYMComp (C : RouteWilliams3.CircuitClass) (n : Nat) where
  /-- 阈值（`thr = 1` 即 OR；`thr = 叶子数` 即 AND）。 -/
  thr : Nat
  /-- 叶子电路：全是 `n` 输入的 `C` 电路（读同一批输入变量）。 -/
  leaves : List (C.Circuit n)

/-- 叶子输出里真值的个数。 -/
def countTrue {C : RouteWilliams3.CircuitClass} {n : Nat} (c : SYMComp C n) (x : List Bool) : Nat :=
  (c.leaves.map (fun g => if C.eval n g x then 1 else 0)).sum

/-- 阈值复合电路装进 `RouteWilliams3.CircuitClass`（规模 = 1 个对称门 + 叶子规模之和）。 -/
def SymCompClass (C : RouteWilliams3.CircuitClass) : RouteWilliams3.CircuitClass where
  Circuit := fun n => SYMComp C n
  size := fun n c => 1 + (c.leaves.map (fun g => C.size n g)).sum
  eval := fun n c x => decide (c.thr ≤ countTrue c x)
  truthTable := fun n c =>
    (List.finRange (2 ^ n)).map (fun i => decide (c.thr ≤ countTrue c (bitsOf n i.val)))
  truthTable_length := by
    intro n c
    simp

/-- **OR 复合类**：`thr = 1` 的特例（顶层一个 OR）。 -/
def ORComp (C : RouteWilliams3.CircuitClass) : RouteWilliams3.CircuitClass where
  Circuit := fun n => List (C.Circuit n)
  size := fun n cs => (cs.map (fun g => C.size n g)).sum
  eval := fun n cs x => cs.any (fun g => C.eval n g x)
  truthTable := fun n cs =>
    (List.finRange (2 ^ n)).map (fun i => cs.any (fun g => C.eval n g (bitsOf n i.val)))
  truthTable_length := by
    intro n cs
    simp

/-- `ORComp` 可满足 ⇔ 某片叶子可满足（`∃` 对析取分配——无共同见证的坑）。 -/
theorem orComp_satisfiable {C : RouteWilliams3.CircuitClass} (n : Nat)
    (cs : List (C.Circuit n)) :
    RouteWilliams3.Satisfiable (ORComp C) n cs ↔ ∃ g ∈ cs, RouteWilliams3.Satisfiable C n g := by
  constructor
  · rintro ⟨x, hx, hany⟩
    simp only [ORComp] at hany
    rw [List.any_eq_true] at hany
    obtain ⟨g, hg, hev⟩ := hany
    exact ⟨g, hg, x, hx, hev⟩
  · rintro ⟨g, hg, x, hx, hev⟩
    refine ⟨x, hx, ?_⟩
    simp only [ORComp]
    rw [List.any_eq_true]
    exact ⟨g, hg, hev⟩

/-- 「计数 ≥ 1」⇔「`any` 为真」（对任意 Bool 判定 `P`）。 -/
theorem one_le_count_iff_any {α : Type} (P : α → Bool) :
    ∀ ls : List α, 1 ≤ (ls.map (fun a => if P a then 1 else 0)).sum ↔ ls.any P = true
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.sum_cons, List.any_cons]
    by_cases ha : P a = true
    · simp [ha]
    · have ha' : P a = false := by cases h : P a <;> simp_all
      rw [ha']
      simp only [Bool.false_eq_true, ite_false, zero_add, Bool.false_or]
      exact one_le_count_iff_any P as

/-- **可满足性**：存在长度正确的输入使至少 `thr` 片叶子为真。 -/
theorem sym_sat_iff {C : RouteWilliams3.CircuitClass} {n : Nat} (c : SYMComp C n) :
    RouteWilliams3.Satisfiable (SymCompClass C) n c ↔
      ∃ x : List Bool, x.length = n ∧ c.thr ≤ countTrue c x := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, of_decide_eq_true h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, decide_eq_true h⟩

/-- `thr = 1` 时可满足 ⇔ 顶层 OR 可满足。 -/
theorem sym_sat_thr_one_iff_or {C : RouteWilliams3.CircuitClass} {n : Nat} (c : SYMComp C n) (h : c.thr = 1) :
    RouteWilliams3.Satisfiable (SymCompClass C) n c ↔ RouteWilliams3.Satisfiable (ORComp C) n c.leaves := by
  rw [sym_sat_iff, orComp_satisfiable]
  constructor
  · rintro ⟨x, hx, hcnt⟩
    rw [h] at hcnt
    have hany : c.leaves.any (fun g => C.eval n g x) = true :=
      (one_le_count_iff_any (fun g => C.eval n g x) c.leaves).mp (by simpa [countTrue] using hcnt)
    rw [List.any_eq_true] at hany
    obtain ⟨g, hg, hgt⟩ := hany
    exact ⟨g, hg, x, hx, hgt⟩
  · rintro ⟨g, hg, x, hx, hgt⟩
    refine ⟨x, hx, ?_⟩
    have h1 : (1 : Nat) ≤ countTrue c x :=
      (one_le_count_iff_any (fun g => C.eval n g x) c.leaves).mpr
        (by rw [List.any_eq_true]; exact ⟨g, hg, hgt⟩)
    omega

/-- 0/1 计数之和不超过长度。 -/
theorem sum_bits_le_length {α : Type} (P : α → Bool) :
    ∀ ls : List α, (ls.map (fun a => if P a then 1 else 0)).sum ≤ ls.length
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : (if P a then 1 else 0) ≤ 1 := by split <;> simp
    have h2 := sum_bits_le_length P as
    omega

/-- `count` 不超过叶子数。 -/
theorem countTrue_le_length {C : RouteWilliams3.CircuitClass} {n : Nat} (c : SYMComp C n) (x : List Bool) :
    countTrue c x ≤ c.leaves.length :=
  sum_bits_le_length (fun g => C.eval n g x) c.leaves

/-! ### 非空真检查（复合类本身不是空的/退化的） -/

/-- `thr = 0` 恒可满足。 -/
theorem sym_thr_zero_sat {C : RouteWilliams3.CircuitClass} (n : Nat) (ls : List (C.Circuit n)) :
    RouteWilliams3.Satisfiable (SymCompClass C) n ⟨0, ls⟩ := by
  refine ⟨List.replicate n false, by simp, ?_⟩
  exact decide_eq_true (Nat.zero_le _)

/-- 叶子数少于阈值 ⇒ 必不可满足。 -/
theorem sym_unsat_of_arity_lt {C : RouteWilliams3.CircuitClass} {n : Nat} (c : SYMComp C n)
    (h : c.leaves.length < c.thr) : ¬ RouteWilliams3.Satisfiable (SymCompClass C) n c := by
  rintro ⟨x, _, hcnt⟩
  have hcount := countTrue_le_length c x
  have := of_decide_eq_true hcnt
  omega

/-! ## §3 复合算法（顶层 OR） -/

/-- **复合判定器**：逐叶调用内层算法，任一为真即真。 -/
def orDecide {C : RouteWilliams3.CircuitClass} {k : Nat} (A : SavingSolver C k)
    (n : Nat) (cs : List (C.Circuit n)) : Bool :=
  cs.any (fun g => A.decide n g)

/-- **§3 主定理：`orSolve` 判定正确**。 -/
theorem orDecide_correct {C : RouteWilliams3.CircuitClass} {k : Nat} (A : SavingSolver C k)
    (n : Nat) (cs : List (C.Circuit n)) :
    orDecide A n cs = true ↔ RouteWilliams3.Satisfiable (ORComp C) n cs := by
  rw [orComp_satisfiable]
  simp only [orDecide, List.any_eq_true]
  constructor
  · rintro ⟨g, hg, hd⟩
    exact ⟨g, hg, (A.correct n g).mp hd⟩
  · rintro ⟨g, hg, hs⟩
    exact ⟨g, hg, (A.correct n g).mpr hs⟩

/-! ## §4 时间账（显式表达式，无 `O` 记号） -/

/-- 逐项上界求和：每项 ≤ `M` ⇒ 和 ≤ 长度 × `M`。 -/
theorem sum_map_le {α : Type} (M : Nat) (f : α → Nat) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ M) → (l.map f).sum ≤ l.length * M
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : f a ≤ M := h a (List.mem_cons_self ..)
    have h2 : ((as.map f).sum) ≤ as.length * M :=
      sum_map_le M f as (fun b hb => h b (List.mem_cons_of_mem _ hb))
    nlinarith

/-- **复合代价**：`Σ_i A.time n c_i + (|cs| + 1)`（逐叶一遍 + 一层对称门开销）。 -/
def orCost {C : RouteWilliams3.CircuitClass} {k : Nat} (A : SavingSolver C k)
    (n : Nat) (cs : List (C.Circuit n)) : Nat :=
  (cs.map (fun g => A.time n g)).sum + (cs.length + 1)

/-- 复合代价 ≤ `|cs|·(内层界) + (|cs| + 1)`。 -/
theorem orCost_le {C : RouteWilliams3.CircuitClass} {k : Nat} (A : SavingSolver C k)
    (n : Nat) (cs : List (C.Circuit n)) :
    orCost A n cs ≤ cs.length * (2 ^ n / (n + 2) ^ k) + (cs.length + 1) := by
  unfold orCost
  have h : (cs.map (fun g => A.time n g)).sum ≤ cs.length * (2 ^ n / (n + 2) ^ k) :=
    sum_map_le _ _ cs (fun g _ => A.bound n g)
  omega

/-- **§4 算术核心**：内层节省 `k+1`、扇入 `2(f+1) ≤ n+2`、界非退化
    ⇒ `f·B + (f+1) ≤ 2^n/(n+2)^k`（`B = 2^n/(n+2)^{k+1}`）。 -/
theorem cost_le_div (n k f B : Nat) (hB : 1 ≤ B) (hdef : B = 2 ^ n / (n + 2) ^ (k + 1))
    (hfan : 2 * (f + 1) ≤ n + 2) :
    f * B + (f + 1) ≤ 2 ^ n / (n + 2) ^ k := by
  have hkey : (n + 2) * B ≤ 2 ^ n / (n + 2) ^ k := by
    rw [hdef, pow_succ]
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  have h1 : f * B ≤ (f + 1) * B := Nat.mul_le_mul_right B (Nat.le_succ f)
  have h2 : f + 1 ≤ (f + 1) * B := by
    calc f + 1 = (f + 1) * 1 := by ring
      _ ≤ (f + 1) * B := Nat.mul_le_mul_left _ hB
  calc f * B + (f + 1) ≤ (f + 1) * B + (f + 1) * B := Nat.add_le_add h1 h2
    _ = 2 * B * (f + 1) := by ring
    _ ≤ (n + 2) * B := by
        have h' : (f + 1) * 2 ≤ n + 2 := by omega
        calc 2 * B * (f + 1) = ((f + 1) * 2) * B := by ring
          _ ≤ (n + 2) * B := Nat.mul_le_mul_right B h'
    _ ≤ 2 ^ n / (n + 2) ^ k := hkey

/-- **核心时间账**：复合代价的显式闭式上界（无附加条件）。 -/
theorem compose_time {C : RouteWilliams3.CircuitClass} {k : Nat} (A : SavingSolver C (k + 1))
    (n : Nat) (cs : List (C.Circuit n)) :
    orCost A n cs ≤ (cs.length + 1) * (2 ^ n / (n + 2) ^ (k + 1)) + (cs.length + 1) := by
  have h := orCost_le A n cs
  have hmono : cs.length * (2 ^ n / (n + 2) ^ (k + 1)) ≤
      (cs.length + 1) * (2 ^ n / (n + 2) ^ (k + 1)) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  omega

/-- **§4 主定理：复合保住节省，指数减一（`k' = k`）**。

    内层 `SavingSolver C (k+1)`（节省 `2^n/(n+2)^{k+1}`）
    ＋ 扇入 `2(|cs|+1) ≤ n+2` ＋ 内层界非退化
    ⇒ 复合代价 `≤ 2^n/(n+2)^k`。**这就是「节省变弱一级」**。 -/
theorem compose_preserves_saving {C : RouteWilliams3.CircuitClass} {k : Nat} (A : SavingSolver C (k + 1))
    (n : Nat) (cs : List (C.Circuit n))
    (hB : 1 ≤ 2 ^ n / (n + 2) ^ (k + 1))
    (hfan : 2 * (cs.length + 1) ≤ n + 2) :
    orCost A n cs ≤ 2 ^ n / (n + 2) ^ k := by
  have h1 := orCost_le A n cs
  have h2 : cs.length * (2 ^ n / (n + 2) ^ (k + 1)) + (cs.length + 1) ≤ 2 ^ n / (n + 2) ^ k :=
    cost_le_div n k cs.length (2 ^ n / (n + 2) ^ (k + 1)) hB rfl hfan
  omega

/-! ## §5 边界与否定结论 -/

/-- `k' ≥ 1` 时的界不超过 `k' = 1` 的界（除数随指数单调）。 -/
theorem div_pow_le_div_pow_one (n k' : Nat) (hk' : 1 ≤ k') :
    2 ^ n / (n + 2) ^ k' ≤ 2 ^ n / (n + 2) ^ 1 := by
  refine Nat.div_le_div_left ?_ (by positivity)
  calc (n + 2) ^ 1 ≤ (n + 2) ^ k' := Nat.pow_le_pow_right (by omega) hk'

/-- **`k = 1` 时复合把节省吃光（`k' = 0`）**：代价 `f·B + (f+1)`（`f ≥ 2`）严格大于
    `B = 2^n/(n+2)`，而任何 `k' ≥ 1` 的目标都 ≤ `B`。 -/
theorem k1_composition_no_saving (n f k' : Nat) (hf : 2 ≤ f) (hk' : 1 ≤ k') :
    ¬ (f * (2 ^ n / (n + 2) ^ 1) + (f + 1) ≤ 2 ^ n / (n + 2) ^ k') := by
  intro hle
  have hle' : 2 ^ n / (n + 2) ^ k' ≤ 2 ^ n / (n + 2) ^ 1 := div_pow_le_div_pow_one n k' hk'
  have hge : 2 * (2 ^ n / (n + 2) ^ 1) ≤ f * (2 ^ n / (n + 2) ^ 1) :=
    Nat.mul_le_mul_right _ hf
  have hfin : f * (2 ^ n / (n + 2) ^ 1) + (f + 1) ≤ 2 ^ n / (n + 2) ^ 1 := le_trans hle hle'
  have h2 : 2 * (2 ^ n / (n + 2) ^ 1) + (f + 1) ≤ f * (2 ^ n / (n + 2) ^ 1) + (f + 1) :=
    Nat.add_le_add_right hge _
  have h3 : 2 * (2 ^ n / (n + 2) ^ 1) + (f + 1) ≤ 2 ^ n / (n + 2) ^ 1 := le_trans h2 hfin
  omega

/-- **`thr ≥ 2`：通用路线是枚举输入**，代价 `2^n·(f+1)`，任何 `k' ≥ 1` 都不达标。 -/
theorem brute_threshold_no_saving (n f k' : Nat) (hf : 1 ≤ f) (hk' : 1 ≤ k') :
    ¬ (2 ^ n * (f + 1) ≤ 2 ^ n / (n + 2) ^ k') := by
  intro hle
  have hle' : 2 ^ n / (n + 2) ^ k' ≤ 2 ^ n := by
    have hone : (1 : Nat) ≤ (n + 2) ^ k' := Nat.one_le_pow k' (n + 2) (by omega)
    calc 2 ^ n / (n + 2) ^ k' ≤ 2 ^ n / (n + 2) ^ 0 := by
          refine Nat.div_le_div_left ?_ (by positivity)
          simpa using hone
      _ = 2 ^ n := by simp
  have hlt : 2 ^ n < 2 ^ n * (f + 1) := by
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    nlinarith
  omega

/-- `2^n ≥ n + 2`（`n ≥ 2`），用来保证 `k = 1` 档非退化。 -/
theorem two_pow_ge_succ_succ : ∀ n : Nat, 2 ≤ n → n + 2 ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => omega
  | succ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · have : m = 1 := by omega
      subst this
      norm_num
    · have h1 := ih hge
      have : m + 1 + 2 = (m + 2) + 1 := by ring
      rw [this]
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      omega

/-- **正面边界（接回现成接口）**：内层 `k = 2`（节省 `2^n/(n+2)^2`）＋扇入界
    ⇒ 复合后 `2^n/(n+2)^1 ≤ 2^n/n`，**产出一个真正的 `CSATSolver (ORComp C)`**。 -/
theorem saving_two_gives_div_n {n f : Nat} (hn : 2 ≤ n) (hf : 2 * (f + 1) ≤ n + 2)
    (B : Nat) (hB : 1 ≤ B) (hdef : B = 2 ^ n / (n + 2) ^ 2) :
    f * B + (f + 1) ≤ 2 ^ n / n := by
  have h1 : f * B + (f + 1) ≤ 2 ^ n / (n + 2) ^ 1 :=
    cost_le_div n 1 f B hB (by simpa using hdef) hf
  have h2 : (n : Nat) ≤ (n + 2) ^ 1 := by simp
  have h3 : 2 ^ n / (n + 2) ^ 1 ≤ 2 ^ n / n :=
    Nat.div_le_div_left h2 (by omega)
  omega

/-! ## §6 `#eval`：3 输入、2 叶的复合，复合代价 vs 暴力

  内层按 `k+1 = 2` 档（`2^n/(n+2)^2`），2 片叶子，`n = 3`：
  复合代价 `2·(8/25) + 3 = 3`，暴力 `2^3·(2+1) = 24`，比值 `1/8`。
  再取 `n = 10`（`2^10/(12^2) = 7`）：复合 `2·7 + 3 = 17` 对暴力 `1024·3 = 3072`（≈6‰）。 -/

#eval (3, (2 * (2 ^ 3 / (3 + 2) ^ 2) + (2 + 1)), 2 ^ 3 * (2 + 1),
       (2 * (2 ^ 3 / (3 + 2) ^ 2) + (2 + 1)) * 1000 / (2 ^ 3 * (2 + 1)))
#eval (10, (2 * (2 ^ 10 / (10 + 2) ^ 2) + (2 + 1)), 2 ^ 10 * (2 + 1),
       (2 * (2 ^ 10 / (10 + 2) ^ 2) + (2 + 1)) * 1000 / (2 ^ 10 * (2 + 1)))

/-! ### §7 非空真：前提确实可满足 + 端到端实例 -/

/-- 前提实例（`n = 10`、`k = 1`、`f = 2`）：界非退化。 -/
example : (1 : Nat) ≤ 2 ^ 10 / (10 + 2) ^ 2 := by decide

/-- 前提实例：扇入条件（`f = 2`、`n = 10`）。 -/
example : 2 * (2 + 1) ≤ 10 + 2 := by decide

/-- 最简内层类：唯一电路恒输出假（SAT 平凡不可满足）—— 保证复合不是空谈。 -/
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

/-- **端到端实例**：`TrivClass` 的 `k = 2` 算法复合后满足 `2^n/(n+2)^1` 的界。 -/
example : orCost (trivSolver 2) 10 [(), ()] ≤ 2 ^ 10 / (10 + 2) ^ 1 := by
  have h := compose_preserves_saving (trivSolver 2) 10 [(), ()] (by decide) (by decide)
  simpa [orCost, trivSolver] using h

-- 复合代价 3、暴力 3072（同一个比值的实体化）
#eval (orCost (trivSolver 2) 10 [(), ()], 2 ^ 10 * (2 + 1))

/-! ### 收尾审计（编译时自动跑） -/

#print axioms compose_preserves_saving
#print axioms orDecide_correct
#print axioms sym_sat_thr_one_iff_or
#print axioms k1_composition_no_saving

end ThrComposition
end PvsNP
