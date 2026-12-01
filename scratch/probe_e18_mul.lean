import PvsNP.MulU
import PvsNP.StreamEnd
import PvsNP.TEntryD21

open PvsNP PvsNP.HeadTM3

set_option maxHeartbeats 4000000

-- no tail: baseline
#eval (MulU.mulU.run (MulU.mulSteps 1 1) (cfH 0 [] (hw :: (hx :: (hw :: [hz])))))

-- with tail [hx,hx,hx]
#eval (MulU.mulU.run (MulU.mulSteps 1 1) (cfH 0 [] (hw :: (hx :: (hw :: (hz :: [hx,hx,hx]))))))

-- bigger: a=2,b=2 with tail
#eval (MulU.mulU.run (MulU.mulSteps 2 2) (cfH 0 [] (List.replicate 2 hw ++ (hx :: (List.replicate 2 hw ++ (hz :: [hx,hx,hx]))))))

-- streamEnd with tail after terminator
#eval (PvsNP.StreamEnd.streamEnd.run (0 + 1 + 3) (cfH 0 [] (List.replicate 0 hw ++ (hx :: (List.replicate 1 hw ++ (hz :: [hx,hx,hx]))))))
