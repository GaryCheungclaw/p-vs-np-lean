/-
  PvsNP/Depth2WidthSharp.lean — §AK1 第二部分：深度 2 ⇒「必须有一项宽到 n」

  ## 这条卡在做什么

  S1（`ACC0NoParity.acc0_no_parity_of_depth`）的实质结论就是
  **`n ≤ 2 ^ depth`**：扇入 ≤ 2、深度 `d` 的电路至多读 `2 ^ d` 个输入，
  算 PARITY(n) 就得 `n ≤ 2^d`。这跟**宽度**无关，本身就是它的最终形式
  （本文件不改写它；它已在别处机检）。

  本文件把它跟 `Depth2ParityRead.dnf_no_parity_of_width_lt` 合成一句
  **深度 2 的形状结论**：

  > 深度 2、顶层 OR、底层 AND、**任意扇入**的电路（= 本库的 `Dnf.DNF`：
  > 项列表，项 = 文字列表）若在 `Fin n` 上算 PARITY，则
  > **某个合取项的宽度 ≥ n**。

  换句话说：**深度 2 要么有读不到全部输入的项（S1 那类「漏读」），
  要么必须有一项把 `n` 个变量全读进去。** 两条路合起来 = `dnf_wide_or_miss`；
  算 PARITY 则只可能走后者 = `dnf_parity_implies_wide_term`。

  ## 证明

  * `dnf_parity_implies_wide_term`：反证。若所有项宽 `< n`，正是
    `dnf_no_parity_of_width_lt` 的前提，与「算 PARITY」直接矛盾。
  * `dnf_wide_or_miss`：对「是否存在宽 ≥ n 的项」做经典分派；
    否定分支逐项套 `exists_unread`（宽度 `< n` ⇒ 存在读不到的坐标）。
  * `narrow_terms_miss_input`：逐项版本（每个窄项各自漏至少一个输入）。

  ## 没有说什么

  1. 这里「深度 2 电路」= 本库的 `DNF` 口径（纯 OR-of-ANDs，扇入不限）。
     不涉及 `ACC0Syntax.Circuit` 那种带引用的 DAG 到 DNF 的**映射**；
     若要做那层映射，需要另写转换（本文件不做）。
  2. 不给 `n ≤ 2^depth` 的新证明：那是 S1 的已有结论，这里只引用其形状。
  3. 结论是「某项宽 ≥ n」，不是「所有项宽 ≥ n」，也不是规模下界
     （规模下界见 `ParityDnf.parity_dnf_lower_bound_bool`）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`；不用 `native_decide`。
-/

import PvsNP.Depth2ParityRead

set_option autoImplicit false

namespace PvsNP
namespace Depth2WidthSharp

open PvsNP.Dnf
open PvsNP.Depth2ParityRead
open PvsNP.ACC0NoParity (parityBool)

/-! ## §1 「不是所有项都窄」⇒ 存在宽项 -/

/-- 若并非「所有项宽度都 `< n`」，则存在一个宽度 `≥ n` 的项。
（`Nat` 上的 `¬(k < n) ↔ n ≤ k`。） -/
theorem exists_wide_of_not_all_narrow {n : ℕ} {d : DNF}
    (h : ¬ ∀ t ∈ d, t.length < n) : ∃ t ∈ d, n ≤ t.length := by
  by_contra hc
  exact h (fun t ht => by
    by_contra hlt
    exact hc ⟨t, ht, by omega⟩)

/-! ## §2 主定理：深度 2 算 PARITY ⇒ 必有宽 `≥ n` 的项 -/

/-- **主定理（AK1 · 深度 2 形状版）**：深度 2、顶层 OR、底层 AND、任意扇入的
电路（本库 `DNF` 口径）若在 `Fin n` 上逐点算出 PARITY，则**某个合取项的宽度 ≥ n**。

直接由 `dnf_no_parity_of_width_lt` 的逻辑逆否得到：
「所有项宽 `< n`」与「算 PARITY」不可兼得。 -/
theorem dnf_parity_implies_wide_term {n : ℕ} (hn : 0 < n) (d : DNF)
    (hcomp : ∀ x : Fin n → Bool, dnfEval (toBits n x) d = parityBool n x) :
    ∃ t ∈ d, n ≤ t.length := by
  refine exists_wide_of_not_all_narrow (n := n) (d := d) ?_
  intro hnarrow
  exact dnf_no_parity_of_width_lt hn d hnarrow hcomp

/-- `n ≥ 2` 版（任务书原样形状）。 -/
theorem dnf_parity_implies_wide_term_two {n : ℕ} (hn : 2 ≤ n) (d : DNF)
    (hcomp : ∀ x : Fin n → Bool, dnfEval (toBits n x) d = parityBool n x) :
    ∃ t ∈ d, n ≤ t.length :=
  dnf_parity_implies_wide_term (by omega) d hcomp

/-! ## §3 二择一：要么有宽项，要么每项都漏读输入 -/

/-- **深度 2 的二择一（S1 连接点）**：对任意 DNF `d`，
要么存在宽度 `≥ n` 的项（把全部输入读进去的那种），
要么每个项都至少有一个 `0..n-1` 里的变量读不到。

第二支正是 S1「扇入/深度限制 ⇒ 读不到全部输入」那条机制在 AND 项上的体现；
第一支说明「漏读」不是必然——宽到 `n` 的项可以不漏。 -/
theorem dnf_wide_or_miss {n : ℕ} (hn : 0 < n) (d : DNF) :
    (∃ t ∈ d, n ≤ t.length) ∨
      (∀ t ∈ d, ∃ j, j < n ∧ j ∉ termVars t) := by
  by_cases h : ∃ t ∈ d, n ≤ t.length
  · exact Or.inl h
  · refine Or.inr (fun t ht => exists_unread hn ?_)
    by_contra hlt
    exact h ⟨t, ht, by omega⟩

/-- 窄项的逐项漏读形式：所有项宽 `< n` ⇒ 每个项各自漏至少一个输入。 -/
theorem narrow_terms_miss_input {n : ℕ} (hn : 0 < n) {d : DNF}
    (hnarrow : ∀ t ∈ d, t.length < n) :
    ∀ t ∈ d, ∃ j, j < n ∧ j ∉ termVars t :=
  fun t ht => exists_unread hn (hnarrow t ht)

/-- 算 PARITY 的 DNF 不可能所有项都窄 —— 主定理的反向陈述。 -/
theorem dnf_parity_not_all_narrow {n : ℕ} (hn : 0 < n) (d : DNF)
    (hcomp : ∀ x : Fin n → Bool, dnfEval (toBits n x) d = parityBool n x) :
    ¬ ∀ t ∈ d, t.length < n :=
  fun hnarrow => dnf_no_parity_of_width_lt hn d hnarrow hcomp

/-! ## §4 机检证据与小值烟雾测试 -/

/-- `n = 2` 的真实算例：`parityDNF3` 太远，这里直接给一个宽 2 的项。 -/
example : ∃ t ∈ ([[Lit.pos 0, Lit.pos 1]] : DNF), 2 ≤ t.length :=
  ⟨[Lit.pos 0, Lit.pos 1], List.mem_singleton_self _, by simp⟩

/-- `n = 2`：宽度 `< 2` 的项 `[pos 0]` 漏掉坐标 `1`（S1 那类「漏读」的具体实例）。 -/
example : ∃ j, j < 2 ∧ j ∉ termVars ([Lit.pos 0] : Term) := by decide

#print axioms PvsNP.Depth2WidthSharp.exists_wide_of_not_all_narrow
#print axioms PvsNP.Depth2WidthSharp.dnf_parity_implies_wide_term
#print axioms PvsNP.Depth2WidthSharp.dnf_wide_or_miss
#print axioms PvsNP.Depth2WidthSharp.narrow_terms_miss_input

end Depth2WidthSharp
end PvsNP
