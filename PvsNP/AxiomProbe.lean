/-
  PvsNP/AxiomProbe.lean — 自动生成（tools/axiom_audit.py），请勿手改。
  对 paper/WIDTH_ASSESSMENT.md 里全部「可背书」定理做 `#print axioms`。
  运行：lake build PvsNP.AxiomProbe && lake env lean PvsNP/AxiomProbe.lean
-/
import PvsNP.CircuitDnfBridge
import PvsNP.Depth2ParityEndToEnd
import PvsNP.FssAssembly
import PvsNP.KillWideTerms
import PvsNP.PackingBridge
import PvsNP.PigeonholeN
import PvsNP.RestrictionExpectation
import PvsNP.SwitchingInstance
import PvsNP.SwitchingPerTerm
import PvsNP.Width3Capacity
import PvsNP.Width3Capacity10Witness
import PvsNP.Width3Capacity11Witness
import PvsNP.Width3Capacity12Witness
import PvsNP.Width3Capacity5
import PvsNP.Width3Capacity5Eq
import PvsNP.Width3Capacity6
import PvsNP.Width3Capacity6Witness
import PvsNP.Width3Capacity7Face
import PvsNP.Width3Capacity7Witness
import PvsNP.Width3Capacity8Face
import PvsNP.Width3Capacity8Face47
import PvsNP.Width3Capacity8Witness
import PvsNP.Width3Capacity9Witness

-- BEGIN AUDIT（自动生成）
#print axioms PvsNP.Width3Capacity.maxCapacity3_4_eq
#print axioms PvsNP.Width3Capacity5.maxCapacity3_5_ge
#print axioms PvsNP.Width3Capacity5Eq.maxCapacity3_5_le
#print axioms PvsNP.Width3Capacity5Eq.maxCapacity3_5_eq
#print axioms PvsNP.Width3Capacity6.maxCapacity3_6_ge
#print axioms PvsNP.Width3Capacity6.maxCapacity3_6_eq
#print axioms PvsNP.Width3Capacity7.maxCapacity3_7_ge
#print axioms PvsNP.Width3Capacity7.maxCapacity3_7_le_26
#print axioms PvsNP.Width3Capacity7.maxCapacity3_7_bounds_26
#print axioms PvsNP.Width3Capacity8.maxCapacity3_8_ge
#print axioms PvsNP.Width3Capacity8Face47.cap8_le_47
#print axioms PvsNP.Width3Capacity8Face.cap8_le_48
#print axioms PvsNP.Width3Capacity9.maxCapacity3_9_ge
#print axioms PvsNP.Width3Capacity10.maxCapacity3_10_ge
#print axioms PvsNP.Width3Capacity11.maxCapacity3_11_ge
#print axioms PvsNP.Width3Capacity12.maxCapacity3_12_ge
#print axioms PvsNP.PigeonholeN.card_le_of_definableN
#print axioms PvsNP.PigeonholeN.card_le_div_of_definableN
#print axioms PvsNP.Depth2ParityEndToEnd.parity_dnf_terms_lower_bound
#print axioms PvsNP.Depth2ParityEndToEnd.parity_terms_exponential
#print axioms PvsNP.Depth2ParityEndToEnd.no_small_depth2_circuit
#print axioms PvsNP.Depth2ParityEndToEnd.term_mentions_all
#print axioms PvsNP.Depth2ParityEndToEnd.term_pins_all
#print axioms PvsNP.Depth2ParityEndToEnd.oddSet_card
#print axioms PvsNP.Depth2ParityEndToEnd.even_card_eq_odd_card
#print axioms PvsNP.Depth2ParityEndToEnd.xor_terms_bound
#print axioms PvsNP.Depth2ParityEndToEnd.xor_bound_tight
#print axioms PvsNP.KillWideTerms.kill_wide_exists
#print axioms PvsNP.KillWideTerms.numeric_eight_not_lt
#print axioms PvsNP.FssAssembly.kill_all_wide_of_small
#print axioms PvsNP.FssAssembly.kill_persists
#print axioms PvsNP.SwitchingPerTerm.perTerm_gt_one
#print axioms PvsNP.SwitchingPerTerm.wide_gt_one
#print axioms PvsNP.CircuitDnfBridge.toDNF_correct
#print axioms PvsNP.CircuitDnfBridge.circuit_parity_implies_wide
#print axioms PvsNP.RestrictionExpectation.term_survive_prob
#print axioms PvsNP.RestrictionExpectation.wide_expected_decrease
#print axioms PvsNP.SwitchingInstance.instance_ok
#print axioms PvsNP.SwitchingInstance.instance_ok_nonvacuous
#print axioms PvsNP.SwitchingInstance.badCount_three_one_le
#print axioms PvsNP.PackingBridge.packing3_image_projN
#print axioms PvsNP.Width3Capacity6.maxCapacity3_6_le
-- END AUDIT
