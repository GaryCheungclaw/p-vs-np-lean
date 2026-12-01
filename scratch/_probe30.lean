import PvsNP.CleanVerifier

open PvsNP PvsNP.CleanVerifier PvsNP.EnumLoopOracle PvsNP.EnumLoop

#check @OTM.orun_add
#check @OTM.orun_succ
#check @PvsNP.EnumLoop.homeAt_state_self
#check @PvsNP.CleanVerifier.ohomeAt_state_self
#check @PvsNP.CleanVerifier.cw_orun_exit_acc
#check @PvsNP.CleanVerifier.cw_orun_exit_rej
#check @PvsNP.CleanVerifier.cleanWrap_ohomeAt_acc
#check @PvsNP.CleanVerifier.cleanWrap_decides
#check @PvsNP.EnumLoopOracle.CleanHaltsB_O
#check @PvsNP.CleanVerifier.cw_orun_sim
#check @PvsNP.EnumLoop.pack
example : (none : Option Bool).toList = [] := rfl
#check @Sum.inl_ne_inr
