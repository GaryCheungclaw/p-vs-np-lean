import PvsNP.T9Loop8

open PvsNP PvsNP.Lookup PvsNP.Lookup.CfgCodec

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4000

-- 形状：oneStepOut
#eval (PvsNP.StepB.oneStepOut 5 1 2 1 3 2 [] [] []).right
#eval (PvsNP.StepB.oneStepOut 5 1 2 1 3 2 [] [] []).left
#eval (PvsNP.StepB.oneStepOut 5 1 2 1 3 2 [] [] []).head
-- 形状：roundIn（R₂ = 格块）
#eval (PvsNP.T9C.roundIn 5 2 1 [] (encCellsW 5 [(3,false),(1,true)])).right
#eval (PvsNP.T9C.roundIn 5 2 1 [] (encCellsW 5 [(3,false),(1,true)])).left
#eval (PvsNP.T9C.roundIn 5 2 1 [] (encCellsW 5 [(3,false),(1,true)])).head

def preW (W m : ℕ) : List ΓL := PvsNP.T9C.roundMid W m ++ encCellW W m

def segSwap (W k : ℕ) (B : List ΓL) :
    TM ((ℕ ⊕ Fin 2) ⊕ (PvsNP.T9G.QSW ⊕ (ℕ ⊕ Fin 2))) ΓL :=
  (PvsNP.T9E.walkR (2*W)).seq
    ((PvsNP.T9G.segRot (B.length + k + 3) B.length).seq (PvsNP.T9E.walkL (2*W)))

#eval (preW 5 2).length

-- 组合机真跑：W=5, m=2, k=1, B = encCellsW [3,1]（= oneStepOut 5 1 2 1 3 2 那条）
#eval
  let W := 5
  let k := 1
  let m := 2
  let B := encCellsW 5 [(3,false),(1,true)]
  let n := B.length + k + 3
  let M : TM _ ΓL := segSwap W k B
  let c : Cfg _ ΓL := ⟨M.start, [s], o, preW W m ++ (B ++ (s :: (Lookup.encU k ++ [])))⟩
  let t1 := (2*W+1) + B.length*(2*n-1)
  let t2 := t1 + 1
  let t3 := t2 + (2*W+1)
  let t4 := t3 + 1
  let out := M.run t4 c
  let tgt := PvsNP.T9C.roundIn W m k [] (B ++ [])
  ((n, B.length),
   ((M.run 0 c).state == M.accept),
   ((M.run t1 c).state == M.accept),
   ((M.run t2 c).state == M.accept),
   ((M.run t3 c).state == M.accept),
   ((M.run t4 c).state == M.accept),
   (out.left == tgt.left, out.head == tgt.head, out.right == tgt.right),
   out.right,
   out.left,
   out.head)
