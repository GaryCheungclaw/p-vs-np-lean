import PvsNP.StepMove
import PvsNP.StepErase
import PvsNP.StepWrite
import PvsNP.Carry

open PvsNP PvsNP.Lookup PvsNP.Lookup.CfgCodec

-- 符号：o=1 w=4 z=0 s=2 x=3

-- A. moveLeft 出口：head 在新格的 z 位上，左=该格一元段，右=该格 w 填充 + 旧格
#eval StepMove.moveLeft.run (1 + 2 + 3)
  ⟨0, List.replicate 2 Lookup.o ++ (List.replicate 2 Lookup.w ++ Lookup.z :: [Lookup.s]), Lookup.x,
   [Lookup.w, Lookup.w, Lookup.o, Lookup.o, Lookup.z]⟩

-- B. dir=1 的写格链（eraseCell 要 o^(v+1) z :: L）
#eval StepErase.eraseCell.run 7 ⟨0, [Lookup.o, Lookup.o, Lookup.z], Lookup.x, [Lookup.w, Lookup.w]⟩

-- C. dir=0 时要写的形状：左=o^(v+1)（没有 z，因为 z 位被 x 占了）
#eval StepErase.eraseCell.run 7 ⟨0, [Lookup.o, Lookup.o], Lookup.x, [Lookup.w, Lookup.w]⟩

-- D. pushx 要 w^(v+1) z :: L；dir=0 时没有 z
#eval StepWrite.pushx.run 10 ⟨0, [Lookup.w, Lookup.w], Lookup.x, [Lookup.w, Lookup.w]⟩
