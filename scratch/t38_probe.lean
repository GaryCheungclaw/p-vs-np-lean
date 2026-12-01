import PvsNP.FourNoHalt

open PvsNP

namespace T38Probe

open TM

def wsStr : CandZone.WS → String
  | .g j => "g" ++ toString j
  | .m j => "m" ++ toString j
  | .w j => "w" ++ toString j
  | .b j => "b" ++ toString j
  | .rej => "rej"

def stStr : Unit ⊕ CandZone.WS → String
  | .inl _ => "inl"
  | .inr w => wsStr w

def cfgStr (c : Cfg (Unit ⊕ CandZone.WS) (Option Bool)) : String :=
  stStr c.state ++ " | L=" ++ reprStr c.left ++ " | H=" ++ reprStr c.head ++
    " | R=" ++ reprStr c.right

#eval cfgStr ((CandZone.zoneTM 0 (Q := Unit) ()).run 6
  ⟨Sum.inr (CandZone.WS.g 1), [none], none, []⟩)
#eval cfgStr ((CandZone.zoneTM 0 (Q := Unit) ()).run 7
  ⟨Sum.inr (CandZone.WS.g 1), [none], none, []⟩)
#eval cfgStr ((CandZone.zoneTM 0 (Q := Unit) ()).run 8
  ⟨Sum.inr (CandZone.WS.g 1), [none], none, []⟩)

-- with one input symbol (n = 1)
#eval cfgStr ((CandZone.zoneTM 0 (Q := Unit) ()).run 8
  ⟨Sum.inr (CandZone.WS.g 1), [none], some true, []⟩)

end T38Probe
