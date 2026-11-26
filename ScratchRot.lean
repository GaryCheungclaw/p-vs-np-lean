import PvsNP.T9Loop8

open PvsNP PvsNP.Lookup PvsNP.Lookup.CfgCodec

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4000

-- 纯旋转：区 Z = 14 格，转 10 次
def Z14 : List ΓL := [1,1,1,1,0,1,1,3,4,4,2,1,1,0]  -- B ++ s ++ o o z

#eval (Z14.rotate 10)
#eval (Z14.length, (Z14.rotate 10).length)

-- 一次旋转（27 步）
#eval
  let M : TM PvsNP.T9G.QSW ΓL := PvsNP.T9G.segRot 14 10
  let c : Cfg _ ΓL := ⟨Sum.inl (10, (false, 13, y)), [], Z14.headD z, Z14.tail ++ []⟩
  let c27 := M.run 27 c
  (c27.state, c27.head, c27.right, (c27.right == (Z14.rotate 1)))

-- 十次旋转（270 步）
#eval
  let M : TM PvsNP.T9G.QSW ΓL := PvsNP.T9G.segRot 14 10
  let c : Cfg _ ΓL := ⟨Sum.inl (10, (false, 13, y)), [], Z14.headD z, Z14.tail ++ []⟩
  let c270 := M.run 270 c
  (c270.state, c270.head, c270.right, (c270.right == (Z14.rotate 10)),
   (M.run 269 c).state)
