import PvsNP.StepBGapF
import PvsNP.StepErase
import PvsNP.StepWrite

open PvsNP PvsNP.Carry PvsNP.StepB PvsNP.Lookup PvsNP.Lookup.CfgCodec

-- 1. copyRun 写出来的格子（物理序）是否就是 encHeadW (pad+1) k
#eval (Carry.slotOut 1 4 [z]).reverse
#eval (Lookup.CfgCodec.encHeadW 5 1 ++ [Lookup.s, Lookup.o, Lookup.o])

-- 2. 三机原地重写：encCellW 形（5 宽）的格子，v=1, pad=2（pad_orig），写成值 1
#eval StepErase.eraseCell.run 7 ⟨0, [Lookup.o, Lookup.o, Lookup.z], Lookup.x, [Lookup.w, Lookup.w]⟩
#eval StepWrite.pushx.run 10 ⟨0, [Lookup.w, Lookup.w, Lookup.z], Lookup.x, [Lookup.w, Lookup.w]⟩
#eval StepWrite.copyRun.run (Carry.csteps 1 4) ⟨0, [Lookup.z], Lookup.x,
        List.replicate 4 Lookup.w ++ [Lookup.s, Lookup.o, Lookup.o, Lookup.z]⟩

-- 3. bridge3 残留右文能不能喂「去掉 copyRun 之后的行尾机」（moveRight 入口）
#eval (StepB.b3Right 7 0 0 0 [] []).take 6
#eval (List.replicate 1 Lookup.w ++ List.replicate 1 Lookup.o ++ [Lookup.z])
#eval ((StepB.b3Right 7 0 0 0 [] []).drop 3).take 4

-- 4. 三种符号确实两两不同
#eval [Lookup.o, Lookup.w, Lookup.z, Lookup.s, Lookup.x, Lookup.t, Lookup.y]
