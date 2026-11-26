import PvsNP.EnumInner

set_option maxRecDepth 100000

namespace PvsNP
namespace QTest2

open PvsNP.EnumLoop

-- decide 能证具体 run 形状吗？
example : (loopTM Bpar).run 14 (homeAt (Sum.inl Bpar.start) [false])
    = homeBlanks (Sum.inr 4) [true] 1 := by decide

example : (loopTM Bpar).run 18 (homeAt (Sum.inl Bpar.start) [false, false])
    = homeBlanks (Sum.inr 4) [true, false] 1 := by decide

-- 安全半句：interval_cases + decide
example : ∀ i < 14, ¬(loopTM Bpar).halted
    ((loopTM Bpar).run i (homeAt (Sum.inl Bpar.start) [false])) := by
  intro i hi
  interval_cases i <;> decide

example : ((initWorkTM Bpar).seq (loopTM Bpar)).run 17
    (((initWorkTM Bpar).seq (loopTM Bpar)).init [false])
    = seqWrap (homeBlanks (Sum.inr 4 : Fin 7 ⊕ Fin 6) [true] 1) := by decide

end QTest2
end PvsNP
