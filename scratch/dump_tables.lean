import PvsNP.Width3Capacity7Tables

open PvsNP.Width3Capacity7Tab

/- 只导出表值（表是字面 List，不触发穷举证明，故 #eval 秒出）。 -/

def main : IO Unit := do
  IO.println "== f4tab (n : 0..16) =="
  for n in List.range 17 do
    IO.println s!"f4tab {n} = {f4tab n}"
  IO.println "== U4tab (p q : 0..16) =="
  for p in List.range 17 do
    for q in List.range 17 do
      IO.println s!"U4tab {p} {q} = {U4tab p q}"

#eval main
