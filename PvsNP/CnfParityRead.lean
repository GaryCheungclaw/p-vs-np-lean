/-
  PvsNP/CnfParityRead.lean — §AK1：宽度 < n 的 CNF 算不了 PARITY（DNF 结果的对偶）

  ## 补的是哪一块

  `PvsNP/Depth2ParityRead.lean`（commit cfbabd9）证了：
  宽度 `< n` 的 **DNF**（顶层 OR、底层 AND）算不了 PARITY ——
  机制是「AND 项读不到全部输入 ⇒ 翻转未读坐标项值不变」。

  本文件做**对偶的一侧**：宽度 `< n` 的 **CNF**（顶层 AND、底层 OR）
  也算不了 PARITY，但论证方向反过来：

  * 取**偶**输入（全 false，`parity = false`），CNF 必须输出 `false`，
    故某个**子句**被 falsify；
  * 该子句宽度 `< n` ⇒ 有某个变量它在**两种极性下都不提**
    （`exists_unmentioned`，纯计数：`n` 个变量、子句至多 `cl.length` 个文字）；
  * 翻转这个不提的变量：子句求值不变（`clauseEval_flip`，库里已有），
    仍被 falsify ⇒ 整个 CNF 仍输出 `false`；
  * 但翻转一位后输入变**奇**（`parity_flip`），CNF 应当输出 `true` —— 矛盾。
    **这一步真正用到「门是 OR→AND 的合取（一个假子句就够）」与「子句只依赖自己提到的变量」。**

  ## 复用的口径（没有另造语法层）

  `PvsNP/CnfParity.lean` 的现成定义：
  `Clause n = List (Lit n)`、`Lit n = Fin n × Bool`、`CNF n = List (Clause n)`、
  `clauseEval`、`cnfEval`、`cnfSize`；
  以及引理 `clauseEval_flip`、`all_eq_false_imp`、`cnfEval_false_of_mem`。

  ## 这个文件**没有**说什么

  1. 不是「PARITY ∉ AC⁰」；只处理深度固定为 2、扇入不限的纯 CNF。
     结论是「**宽度**必须到 `n`」，不是「深度必须 `log n`」。
  2. 不比 `CnfParity.parity_cnf_lower_bound`（`size ≥ 2^(n-1)`）更强；
     这里要的是「**单条子句**宽到 `n`」这种形状结论，用于 depth-2 收口。
  3. `n = 0` 情形退化：本文件的定理都带 `0 < n`（或 `2 ≤ n`）前提。

  零 `sorry` / 零 `admit` / 零新增 `axiom`；不用 `native_decide`。
-/

import PvsNP.Duality

set_option autoImplicit false

namespace PvsNP
namespace CnfParityRead

open PvsNP.ParityDnf (parity psum flip zmod_two_eq Lit)
open PvsNP.Duality (parity_flip)
open PvsNP.CnfParity (Clause CNF clauseEval cnfEval clauseEval_flip
  all_eq_false_imp cnfEval_false_of_mem)

/-! ## §1 核心计数：宽度 `< n` 的子句有「两种极性都不提」的变量 -/

/-- **核心计数命题**：子句 `cl` 的长度 `< n` ⇒ 存在变量 `i : Fin n`，
它以**两种极性**都不出现在 `cl` 里。

证明纯计数：若每个 `i` 都有某个 `b` 使 `(i,b) ∈ cl`，则
`univ ⊆ cl.toFinset.image Prod.fst`，故 `n ≤ card(image) ≤ card(cl.toFinset) ≤ cl.length < n`，
矛盾。 -/
theorem exists_unmentioned {n : ℕ} {cl : Clause n} (h : cl.length < n) :
    ∃ i : Fin n, ∀ b : Bool, (i, b) ∉ cl := by
  by_contra hcon
  simp only [not_exists, not_forall, not_not] at hcon
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ cl.toFinset.image Prod.fst := by
    intro i _
    obtain ⟨b, hb⟩ := hcon i
    exact Finset.mem_image.mpr ⟨(i, b), List.mem_toFinset.mpr hb, rfl⟩
  have h1 : n ≤ (cl.toFinset.image Prod.fst).card := by
    simpa using Finset.card_le_card hsub
  have h2 : (cl.toFinset.image Prod.fst).card ≤ cl.length :=
    Finset.card_image_le.trans (List.toFinset_card_le cl)
  omega

/-- 上一条的「按坐标投影」形式：未提及的变量，子句里没有任何文字引用它。 -/
theorem clause_mentions_ne {n : ℕ} {cl : Clause n} {i : Fin n}
    (hi : ∀ b : Bool, (i, b) ∉ cl) ⦃l : Lit n⦄ (hl : l ∈ cl) : l.1 ≠ i := by
  obtain ⟨j, b⟩ := l
  intro hji
  exact hi b (hji ▸ hl)

/-! ## §2 语义形式：翻未读坐标，子句取值不变 -/

/-- **第 2 步的语义形式**：宽度 `< n` 的子句，在某一对「只差一个坐标、
且奇偶性相反」的输入上取同一个真值（对 CNF 是「同被 falsify」）。 -/
theorem clause_insensitive_of_width_lt {n : ℕ} (_hn : 0 < n) {cl : Clause n}
    (h : cl.length < n) (x : Fin n → Bool) :
    ∃ (i : Fin n) (x' : Fin n → Bool),
      x' = flip i x ∧ parity x' = !(parity x) ∧
        clauseEval x' cl = clauseEval x cl := by
  obtain ⟨i, hi⟩ := exists_unmentioned h
  exact ⟨i, flip i x, rfl, parity_flip x i, clauseEval_flip cl x i (clause_mentions_ne hi)⟩

/-! ## §3 主定理：宽度 `< n` 的 CNF 算不了 PARITY -/

/-- 全 false 输入是偶校验。 -/
theorem parity_false {n : ℕ} : parity (fun _ : Fin n => false) = false := by
  unfold parity psum
  simp

/-- **主定理（AK1）**：所有子句宽度 `< n` 的 CNF（= 深度 2、顶层 AND、
底层 OR 扇入 `< n` 的 de Morgan 电路）在 `Fin n` 上**算不出** PARITY。

反例思路：全 false 输入是偶校验，CNF 必须输出 `false`，故某子句被 falsify；
`exists_unmentioned` 给出它两种极性都不提的变量 `i`；翻转 `i` 后子句仍被 falsify
（OR 只依赖自己提到的文字），整个 CNF 仍输出 `false`；但输入已变奇校验 —— 矛盾。 -/
theorem cnf_no_parity_of_width_lt {n : ℕ} (_hn : 0 < n) (C : CNF n)
    (hwidth : ∀ cl ∈ C, cl.length < n) :
    ¬ ∀ x : Fin n → Bool, cnfEval x C = parity x := by
  intro hcomp
  have h0 : cnfEval (fun _ : Fin n => false) C = false := by
    rw [hcomp]
    exact parity_false
  obtain ⟨cl, hcl, hclf⟩ := all_eq_false_imp h0
  obtain ⟨i, hi⟩ := exists_unmentioned (hwidth cl hcl)
  have h1 : cnfEval (flip i (fun _ : Fin n => false)) C = false := by
    refine cnfEval_false_of_mem hcl ?_
    rw [clauseEval_flip cl _ i (clause_mentions_ne hi)]
    exact hclf
  have hp : parity (flip i (fun _ : Fin n => false)) = true := by
    rw [parity_flip, parity_false]
    rfl
  rw [hcomp, hp] at h1
  exact Bool.noConfusion h1

/-- 任务书要的 `n ≥ 2` 版（`0 < n` 的直接弱化）。 -/
theorem cnf_no_parity_of_width_lt_two {n : ℕ} (hn : 2 ≤ n) (C : CNF n)
    (hwidth : ∀ cl ∈ C, cl.length < n) :
    ¬ ∀ x : Fin n → Bool, cnfEval x C = parity x :=
  cnf_no_parity_of_width_lt (by omega) C hwidth

/-! ## §4 与 `parityBool` 的桥（`parity` 与 `decide (Odd ·)` 同一个函数） -/

/-- `psum` 就是把「true 的个数」放进 `ZMod 2`。 -/
theorem psum_eq_card {n : ℕ} (x : Fin n → Bool) :
    psum x = ((Finset.univ.filter (fun i => x i)).card : ZMod 2) := by
  unfold psum
  have h3 : (∑ i : Fin n, (if x i then (1 : ZMod 2) else 0))
      = ((∑ i : Fin n, (if x i then (1 : ℕ) else 0) : ℕ) : ZMod 2) := by
    push_cast
    rfl
  rw [h3]
  have h2 : (∑ i : Fin n, (if x i then (1 : ℕ) else 0))
      = (Finset.univ.filter (fun i => x i)).card := by
    rw [Finset.sum_boole]; simp
  rw [h2]

/-- `ZMod 2` 里 `k = 1` 当且仅当 `k` 是奇数。 -/
theorem zmod_two_eq_one_iff_odd (k : ℕ) : ((k : ZMod 2) = 1) ↔ Odd k := by
  have hval : (k : ZMod 2).val = k % 2 := ZMod.val_natCast 2 k
  have hone : ((1 : ZMod 2)).val = 1 := rfl
  constructor
  · intro h
    have hv : k % 2 = 1 := by
      rw [← hval, h, hone]
    exact Nat.odd_iff.mpr hv
  · intro hk
    have hv : k % 2 = 1 := Nat.odd_iff.mp hk
    have h2 : (k : ZMod 2).val = ((1 : ZMod 2)).val := by
      rw [hval, hone]; exact hv
    exact ZMod.val_injective 2 h2

/-- `parity` 与 `Depth2ParityRead`/`ACC0NoParity` 那套 `parityBool` 同一口径。 -/
theorem parity_eq_decide_odd {n : ℕ} (x : Fin n → Bool) :
    parity x = decide (Odd ((Finset.univ.filter (fun i => x i)).card)) := by
  unfold parity
  rw [psum_eq_card]
  by_cases h : Odd ((Finset.univ.filter (fun i => x i)).card)
  · have h1 : (((Finset.univ.filter (fun i => x i)).card : ZMod 2) = 1) :=
      (zmod_two_eq_one_iff_odd _).mpr h
    simp [h, h1]
  · have h1 : ¬ (((Finset.univ.filter (fun i => x i)).card : ZMod 2) = 1) :=
      fun hh => h ((zmod_two_eq_one_iff_odd _).mp hh)
    simp [h, h1]

/-! ## §5 机检证据与烟雾测试 -/

/-- 宽度 `< 2` 的子句（单文字）在 `n = 2` 上确实漏掉某个变量。 -/
example : ∃ i : Fin 2, ∀ b : Bool, (i, b) ∉ ([(0, true)] : Clause 2) := by
  decide

/-- `n = 2` 时宽度 `< 2` 的 CNF 算不出 PARITY：穷举 `Fin 2 → Bool` 四个输入。 -/
example : ¬ ∀ x : Fin 2 → Bool,
    cnfEval x ([[(0, true)], [(1, false)]] : CNF 2) = parity x := by
  decide

#eval cnfEval (fun i : Fin 2 => i = 0) ([[(0, true), (1, true)], [(0, false)]] : CNF 2)
#eval parity (fun i : Fin 2 => i = 0)

#print axioms PvsNP.CnfParityRead.exists_unmentioned
#print axioms PvsNP.CnfParityRead.clause_insensitive_of_width_lt
#print axioms PvsNP.CnfParityRead.cnf_no_parity_of_width_lt
#print axioms PvsNP.CnfParityRead.parity_eq_decide_odd

end CnfParityRead
end PvsNP
