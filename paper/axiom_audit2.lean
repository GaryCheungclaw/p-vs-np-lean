/-
  paper/axiom_audit2.lean — 补充批次（容量高端 + 核心桥接）
  运行：lake env lean paper/axiom_audit2.lean
-/
import PvsNP.Width3Capacity11Face
import PvsNP.Width3Capacity12Face
import PvsNP.Width3Capacity8Face47Card
import PvsNP.AdvantageBarrierCircuit

#print axioms PvsNP.Width3Capacity11Face.cap11_le_278
#print axioms PvsNP.Width3Capacity12Face.cap12_le_512
#print axioms PvsNP.Width3Capacity8Face47Card.Sset_card
#print axioms PvsNP.Width3Capacity8Face47Card.exists_Sset_eq
#print axioms PvsNP.Width3Capacity12Face.face_split_no_strict
#print axioms PvsNP.Advantage.prf_kills_advantage_circuit
#print axioms PvsNP.Advantage.barrier_minimal_gap_nonvacuous
