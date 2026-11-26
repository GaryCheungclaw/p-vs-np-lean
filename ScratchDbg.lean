import PvsNP.T9Loop8

open PvsNP PvsNP.Lookup PvsNP.Lookup.CfgCodec

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4000

def preW (W m : ℕ) : List ΓL := PvsNP.T9C.roundMid W m ++ encCellW W m

def segSwap (W k : ℕ) (B : List ΓL) :
    TM ((ℕ ⊕ Fin 2) ⊕ (PvsNP.T9G.QSW ⊕ (ℕ ⊕ Fin 2))) ΓL :=
  (PvsNP.T9E.walkR (2*W+1)).seq
    ((PvsNP.T9G.segRot (B.length + k + 3) B.length).seq (PvsNP.T9E.walkL (2*W+1)))

def ent (W k m : ℕ) (B : List ΓL) : Cfg ((ℕ ⊕ Fin 2) ⊕ (PvsNP.T9G.QSW ⊕ (ℕ ⊕ Fin 2))) ΓL :=
  ⟨(segSwap W k B).start, [s], o, preW W m ++ (B ++ (s :: (Lookup.encU k ++ [])))⟩

-- 走位后（2W+2 = 12 步）
#eval
  let W := 5; let k := 1; let m := 2
  let B := encCellsW 5 [(3,false),(1,true)]
  let M := segSwap W k B
  let c := ent W k m B
  let c1 := M.run 12 c
  (c1.state, c1.head, c1.left.length, c1.right)

-- 旋转完 + 交接（12 + 270 + 1 = 283）
#eval
  let W := 5; let k := 1; let m := 2
  let B := encCellsW 5 [(3,false),(1,true)]
  let M := segSwap W k B
  let c := ent W k m B
  let c1 := M.run 283 c
  (c1.head, c1.left, c1.right)

-- 全跑（296 步）与 roundIn 入口比
#eval
  let W := 5; let k := 1; let m := 2
  let B := encCellsW 5 [(3,false),(1,true)]
  let M := segSwap W k B
  let c := ent W k m B
  let out := M.run 296 c
  let tgt := PvsNP.T9C.roundIn W m k [] (B ++ [])
  ((out.left == tgt.left, out.head == tgt.head, out.right == tgt.right),
   (M.run 295 c).state == M.accept,
   (M.run 296 c).state == M.accept,
   out.right, tgt.right)
