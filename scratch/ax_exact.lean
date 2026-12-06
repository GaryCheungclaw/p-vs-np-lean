import PvsNP.Width3Capacity7Exact
open Finset

set_option maxRecDepth 1000000

#print axioms PvsNP.Width3Capacity7Exact.assembly_25_le_306
#print axioms PvsNP.Width3Capacity7Exact.exact_max_306
#print axioms PvsNP.Width3Capacity7Exact.witness306
#print axioms PvsNP.Width3Capacity7Witness310.T306_subset
#print axioms PvsNP.Width3Capacity7Witness310.T306_card
#print axioms PvsNP.Width3Capacity7Witness310.T306_eq_range

/-! ## 非空真检查：前提实例存在（kernel `decide`，非 native_decide） -/

-- 存在一个满足 `assembly_25_le_306` 前提的 25 点集
example : ∃ T : Finset Nat, T ⊆ Finset.range 64 ∧ T.card = 25 :=
  ⟨Finset.range 25, by decide, by decide⟩

-- 把它代进主定理：得到一条真正有内容的实例（不是空句子）
example :
    (((Finset.range 25).product (Finset.range 25)).filter
      (fun p => 1 ≤ PvsNP.Width3Capacity7Asm.d6 p.1 p.2 ∧
                PvsNP.Width3Capacity7Asm.d6 p.1 p.2 ≤ 2)).card ≤ 306 :=
  PvsNP.Width3Capacity7Exact.assembly_25_le_306 (Finset.range 25) (by decide) (by decide)

-- 见证集 T306 的基数（kernel 已核）= 25
example : PvsNP.Width3Capacity7Witness310.T306.card = 25 :=
  PvsNP.Width3Capacity7Witness310.T306_card

-- T306 确实是合法的搜索域内集合
example : PvsNP.Width3Capacity7Witness310.T306 ⊆ Finset.range 64 :=
  PvsNP.Width3Capacity7Witness310.T306_subset
