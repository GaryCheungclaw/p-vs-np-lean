/-
  paper/axiom_audit.lean
  文档引用定理的公理审计（一次性批量）。
  运行：lake env lean paper/axiom_audit.lean
  期望：每条只报 [propext, Classical.choice, Quot.sound]
-/
import PvsNP.Width3Capacity7Face
import PvsNP.Width3Capacity8Face47
import PvsNP.Width3Capacity8Witness
import PvsNP.Width3Capacity9Face
import PvsNP.Width3Capacity10Face
import PvsNP.MajorityParity
import PvsNP.NatWidth2Bridge
import PvsNP.AdvantageBarrierCircuit
import PvsNP.FssAssembly
import PvsNP.CoverageWitness

-- 容量类（6）
#print axioms PvsNP.Width3Capacity7.maxCapacity3_7_le_26
#print axioms PvsNP.Width3Capacity8Face47.cap8_le_47
#print axioms PvsNP.Width3Capacity8.maxCapacity3_8_ge
#print axioms PvsNP.Width3Capacity9Face.cap9_le_84
#print axioms PvsNP.Width3Capacity10Face.cap10_le_152
#print axioms PvsNP.MajorityParity.capacity_le_uncond

-- 桥接类（4）
#print axioms PvsNP.NatWidthBridge.coverage_bridge
#print axioms PvsNP.NatWidthBridge.nat_implies_hw_false
#print axioms PvsNP.Advantage.barrier_minimal_gap
#print axioms PvsNP.CoverageWitness.theorem_fires

-- FSS 类（2）
#print axioms PvsNP.FssAssembly.fss_step
#print axioms PvsNP.FssAssembly.fss_step_instance
