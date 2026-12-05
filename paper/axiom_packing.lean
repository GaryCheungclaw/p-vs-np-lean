import PvsNP.PackingBridge

/- 机检审计：主定理的陈述与公理依赖（应当只有 propext / Classical.choice / Quot.sound）。 -/

#check @PvsNP.PackingBridge.Packing3
#check @PvsNP.PackingBridge.projN
#check @PvsNP.PackingBridge.packing3_image_projN
#check @PvsNP.PackingBridge.card_le_of_packing_bound

#print axioms PvsNP.PackingBridge.packing3_image_projN
#print axioms PvsNP.PackingBridge.card_le_of_packing_bound
#print axioms PvsNP.PackingBridge.Concrete.A5_packing
#print axioms PvsNP.PackingBridge.Concrete.A6_packing
#print axioms PvsNP.PackingBridge.Concrete.A7_packing

#check @PvsNP.PackingBridge.Concrete.A5_card
#check @PvsNP.PackingBridge.Concrete.A6_load_all
#check @PvsNP.PackingBridge.Concrete.A7_card
