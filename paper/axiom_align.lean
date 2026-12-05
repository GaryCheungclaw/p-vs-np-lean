/-
  paper/axiom_align.lean — 口径对齐用：n=8 上界 47 的陈述与公理审计
  运行：lake build PvsNP.Width3Capacity8Face47 && lake env lean paper/axiom_align.lean
-/
import PvsNP.Width3Capacity8Face47
import PvsNP.Width3Capacity8Face
import PvsNP.Width3Capacity7Face
import PvsNP.PigeonholeN

-- 陈述（逐字）：A ⊆ 奇重量点、3-CNF 可定义 ⇒ |A| ≤ 47
#check @PvsNP.Width3Capacity8Face47.cap8_le_47
#check @PvsNP.Width3Capacity8Face.cap8_le_48
#check @PvsNP.PigeonholeN.nbN_le_three
#check @PvsNP.PigeonholeN.n_mul_card_eq_sum

#print axioms PvsNP.Width3Capacity8Face47.cap8_le_47
#print axioms PvsNP.Width3Capacity8Face.cap8_le_48
#print axioms PvsNP.PigeonholeN.nbN_le_three
#print axioms PvsNP.PigeonholeN.n_mul_card_eq_sum
