import PvsNP.StepLeftEnd
import PvsNP.StepOneStep

open PvsNP Lookup Lookup.CfgCodec StepBFinal StepLeftWrite StepB StepLeftEnd PvsNP.StepLeftSeam

set_option maxRecDepth 100000
set_option synthInstance.maxSize 2000

def sym : ΓL → Char
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | 6 => 't' | _ => '?'

def str (l : List ΓL) : String := String.ofList (l.map sym)

def showCfg {Q : Type} (c : Cfg Q ΓL) : String :=
  str c.left ++ " ⟨" ++ String.singleton (sym c.head) ++ "⟩ " ++ str c.right

abbrev Sst := (QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest

def wrap (t : Cfg QnavL ΓL) : Cfg Sst ΓL := ⟨leftStep.start, t.left, t.head, t.right⟩

def runStep (n : ℕ) (t : Cfg QnavL ΓL) : Cfg Sst ΓL := leftStep.run n (wrap t)

/-- 入口带子（`navLInB` 形状，尾部 `B` 任意）。 -/
def inTape (W q m k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QnavL ΓL :=
  navLInB W q m k a z0 A' B L R6

/-- 一轮的步数（`Rest = leftRestB`，长 `W*(1+|B|)`）。 -/
def stepB (W q k a z0 : ℕ) (A' B : List (ℕ × Bool)) : ℕ :=
  navLsteps W a z0 A' + 1 + leftMstep W z0 (k + 1) (W * (1 + B.length)) + 1
    + fiveSteps W q (k + 1) (A' ++ [(k, true), (a, false)] ++ B)

/-- 第 1 轮：W=6 q=2 k=1 a=2 v=3 z0=0 A'=[(0,false)] B=[] -/
def A1 : List (ℕ × Bool) := [(0, false)]

def e1 : Cfg Sst ΓL :=
  runStep (stepB 6 2 1 2 0 A1 [(3, false)]) (inTape 6 2 2 1 2 0 A1 [(3, false)] [s] [])

#eval "== 第 1 轮：出口 / 步数 =="
#eval showCfg e1
#eval toString (stepB 6 2 1 2 0 A1 [(3, false)])

/-- 第 2 轮入口：A'₂=[], z0₂=0, a₂=k=1, B₂=[(2,f),(3,f)] -/
def e2in : Cfg QnavL ΓL := inTape 6 2 2 1 1 0 [] [(2, false), (3, false)] [s] []
#eval "== 第 2 轮入口 == 第 1 轮出口？ =="
#eval decide (e2in.left = e1.left ∧ e2in.head = e1.head ∧ e2in.right = e1.right)
#eval showCfg e2in

def e2 : Cfg Sst ΓL :=
  runStep (stepB 6 2 1 1 0 [] [(2, false), (3, false)]) e2in

#eval "== 第 2 轮：出口 / 步数 =="
#eval showCfg e2
#eval toString (stepB 6 2 1 1 0 [] [(2, false), (3, false)])

/-- 第 3 轮入口候选：A'₃=[], z0₃=1, a₃=1, B₃=[(2,f),(3,f)] -/
def e3in : Cfg QnavL ΓL := inTape 6 2 2 1 1 1 [] [(2, false), (3, false)] [s] []
#eval "== 第 3 轮入口 == 第 2 轮出口？ =="
#eval decide (e3in.left = e2.left ∧ e3in.head = e2.head ∧ e3in.right = e2.right)
#eval showCfg e3in

def e3 : Cfg Sst ΓL :=
  runStep (stepB 6 2 1 1 1 [] [(2, false), (3, false)]) e3in

#eval "== 第 3 轮：出口 / 步数 =="
#eval showCfg e3
#eval toString (stepB 6 2 1 1 1 [] [(2, false), (3, false)])

#eval "== 第 3 轮出口 == 第 3 轮入口？ =="
#eval decide (e3in.left = e3.left ∧ e3in.head = e3.head ∧ e3in.right = e3.right)

/-! ### 诊断：第 2 轮的步数是否正好 -/

#eval "第 2 轮 @342 是接受态？"
#eval decide ((runStep 342 e2in).state = leftStep.accept)
#eval "第 2 轮 @342 是停机（接受或拒绝）？"
#eval decide (leftStep.halted (runStep 342 e2in))
#eval "第 2 轮 @330 带子："
#eval showCfg (runStep 330 e2in)
#eval "第 2 轮 @350 带子："
#eval showCfg (runStep 350 e2in)

/-! ### 逐格解码（定宽 W=6）：丢掉状态槽尾巴 + `s`，再每 6 个切成格 -/

def cellsOf (fuel : ℕ) (W : ℕ) (l : List ΓL) : List String :=
  match fuel with
  | 0 => []
  | n + 1 => match l with
    | [] => []
    | _ => str (l.take W) :: cellsOf n W (l.drop W)

def band (W q : ℕ) (r : List ΓL) : List String :=
  match r.drop (W - 1) with
  | [] => []
  | _ :: r' => cellsOf 12 W r'

#eval "== 第 1 轮出口 逐格 =="
#eval band 6 2 (runStep (stepB 6 2 1 2 0 A1 [(3, false)]) (inTape 6 2 2 1 2 0 A1 [(3, false)] [s] [])).right
#eval "== 第 2 轮出口 逐格 =="
#eval band 6 2 (runStep (stepB 6 2 1 1 0 [] [(2, false), (3, false)]) e2in).right
#eval "== 第 3 轮入口候选（A'=[], z0=1, a=1, B=[(2,f),(3,f)]）逐格 =="
#eval band 6 2 e3in.right

/-! ### k = 3：A'₀ = [(0,f),(1,f)] -/

def B1 : List (ℕ × Bool) := [(0, false), (1, false)]

def f1 : Cfg Sst ΓL :=
  runStep (stepB 6 2 1 3 1 B1 [(2, false)]) (inTape 6 2 2 1 3 1 B1 [(2, false)] [s] [])

#eval "== k=3 第 1 轮 步数 / 出口 =="
#eval toString (stepB 6 2 1 3 1 B1 [(2, false)])
#eval band 6 2 f1.right

def g2in : Cfg QnavL ΓL := inTape 6 2 2 1 1 1 [(0, false)] [(3, false), (2, false)] [s] []
#eval "第 2 轮入口 == 第 1 轮出口？"
#eval decide (g2in.left = f1.left ∧ g2in.head = f1.head ∧ g2in.right = f1.right)

def f2 : Cfg Sst ΓL := runStep (stepB 6 2 1 1 1 [(0, false)] [(3, false), (2, false)]) g2in
#eval "== k=3 第 2 轮 步数 / 出口 =="
#eval toString (stepB 6 2 1 1 1 [(0, false)] [(3, false), (2, false)])
#eval band 6 2 f2.right

def g3in : Cfg QnavL ΓL := inTape 6 2 2 1 1 0 [] [(1, false), (3, false), (2, false)] [s] []
#eval "第 3 轮入口 == 第 2 轮出口？"
#eval decide (g3in.left = f2.left ∧ g3in.head = f2.head ∧ g3in.right = f2.right)

def f3 : Cfg Sst ΓL := runStep (stepB 6 2 1 1 0 [] [(1, false), (3, false), (2, false)]) g3in
#eval "== k=3 第 3 轮 步数 / 出口 =="
#eval toString (stepB 6 2 1 1 0 [] [(1, false), (3, false), (2, false)])
#eval band 6 2 f3.right
#eval "总步数 ="
#eval toString (stepB 6 2 1 3 1 B1 [(2, false)] + stepB 6 2 1 1 1 [(0, false)] [(3, false), (2, false)]
  + stepB 6 2 1 1 0 [] [(1, false), (3, false), (2, false)])
