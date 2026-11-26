import PvsNP.EnumInner

set_option maxRecDepth 100000

namespace PvsNP
namespace EnumLoop

-- 试 1: reverseRecOn 是否存在、形式
#check @List.reverseRecOn
#check @List.dropWhile
#check @List.append_assoc
#check List.reverseRecOn_append

-- 试 2: 具体 loop 跑 14 步（decide）
def c1 : Cfg (Fin 7 ⊕ Fin 6) (Option Bool) := homeAt (Sum.inl Bpar.start) [false]
#eval ((loopTM Bpar).run 14 c1 == homeBlanks (Sum.inr 4) [true] 1)
#eval ((loopTM Bpar).run 14 c1).state
#eval ((loopTM Bpar).run 14 c1).left
#eval ((loopTM Bpar).run 14 c1).head
#eval ((loopTM Bpar).run 14 c1).right
#eval ((loopTM Bpar).run 13 c1).state

-- m=2
def c2 : Cfg (Fin 7 ⊕ Fin 6) (Option Bool) := homeAt (Sum.inl Bpar.start) [false, false]
#eval ((loopTM Bpar).run 18 c2 == homeBlanks (Sum.inr 4) [true, false] 1)
#eval ((loopTM Bpar).run 17 c2).state
#eval ((loopTM Bpar).run 18 c2).right

-- seq 全链
def C : TM ((Fin 7 ⊕ Fin 6) ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool) :=
  (initWorkTM Bpar).seq (loopTM Bpar)
def c3 : Cfg ((Fin 7 ⊕ Fin 6) ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool) := C.init [false]
#eval (C.run 17 c3).state
#eval (C.run 17 c3).left
#eval (C.run 17 c3).head
#eval (C.run 17 c3).right
#eval (C.run 16 c3).state
#eval (C.run 17 c3 == seqWrap (homeBlanks (Sum.inr 4 : Fin 7 ⊕ Fin 6) [true] 1))
def c4 : Cfg ((Fin 7 ⊕ Fin 6) ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool) := C.init [false, false]
#eval (C.run 21 c4 == seqWrap (homeBlanks (Sum.inr 4 : Fin 7 ⊕ Fin 6) [true, false] 1))
#eval (C.run 20 c4).state

end EnumLoop
end PvsNP
