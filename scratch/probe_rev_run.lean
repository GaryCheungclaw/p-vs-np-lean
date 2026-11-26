import PvsNP.EnumLoop


set_option maxRecDepth 100000

namespace ProbeRev

open PvsNP PvsNP.EnumLoop PvsNP.Count

/-- 内层机（`m=2`）：只拒绝候选 `10`（即 `[true,false]`），其余接受；带子原样回原位。 -/
def Bmix : TM (Fin 6) (Option Bool) where
  start := 0
  accept := 2
  reject := 3
  blank := none
  inp := some
  δ := fun q g =>
    match q with
    | 0 => (match g with
            | some true => (1, some true, Dir.right)
            | _ => (2, g, Dir.stay))
    | 1 => (match g with
            | some true => (4, some true, Dir.left)
            | some false => (5, some false, Dir.left)
            | none => (2, none, Dir.stay))
    | 4 => (2, g, Dir.stay)
    | 5 => (3, g, Dir.stay)
    | 2 => (2, g, Dir.stay)
    | _ => (3, g, Dir.stay)

def sc : Option Bool → String
  | none => "_"
  | some false => "0"
  | some true => "1"

def st (q : Fin 6 ⊕ Fin 6) : String :=
  match q with
  | Sum.inl a => "B" ++ toString a.val
  | Sum.inr a => "C" ++ toString a.val

def show1 (c : Cfg (Fin 6 ⊕ Fin 6) (Option Bool)) : String :=
  st c.state ++ " | " ++ String.join (c.left.map sc) ++ " ⟨" ++ sc c.head ++ "⟩ "
    ++ String.join (c.right.map sc)

-- 内层机本身：三个候选的真实行为（t=1 接受 / t=3 拒绝 / t=2 接受）
#eval (Bmix.run 1 (homeAt Bmix.start [false, false]) == homeAt Bmix.accept [false, false])
#eval (Bmix.run 3 (homeAt Bmix.start [true, false]) == homeAt Bmix.reject [true, false])
#eval (Bmix.run 3 (homeAt Bmix.start [true, true]) == homeAt Bmix.accept [true, true])

def c0 : Cfg (Fin 6 ⊕ Fin 6) (Option Bool) := homeAt (Sum.inl Bmix.start) (List.replicate 2 false)

-- 枚举机：第 9 步还没接受，第 10 步接受，且停在第 2 个候选 `10`（k=1）
#eval show1 ((loopTM Bmix).run 9 c0)
#eval show1 ((loopTM Bmix).run 10 c0)
#eval ((loopTM Bmix).run 10 c0 == homeAt (Sum.inr 4) [true, false])
#eval ((loopTM Bmix).run 9 c0).state == (Sum.inr 4 : Fin 6 ⊕ Fin 6)
-- 定理结论里的数：k = b2n [true,false] = 1、t = 3
#eval b2n [true, false]
#eval (incN 1 (List.replicate 2 false) == some [true, false])

end ProbeRev
