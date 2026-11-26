import PvsNP.StepBFree

/-! 探针 2：真跑 `bridge3`（`P=7, k₁=k₂=k₃=0`），把出口左文逐字喂给尾机 `tail3`。
两步都 `#eval`，逐格核对。 -/

namespace Probe3

open PvsNP Lookup PvsNP.GapBridge3

def gs (c : ΓL) : String := ["z", "o", "s", "x", "w", "y", "t"].getD c.val "?"

partial def rleGo : List ΓL → List (ΓL × Nat) → List (ΓL × Nat)
  | [], acc => acc.reverse
  | c :: r, [] => rleGo r [(c, 1)]
  | c :: r, (d, n) :: acc =>
    if c = d then rleGo r ((d, n + 1) :: acc) else rleGo r ((c, 1) :: (d, n) :: acc)

def rle (l : List ΓL) : String :=
  String.join ((rleGo l []).map fun p => gs p.1 ++ (if p.2 == 1 then "" else toString p.2))

def showTape (l : List ΓL) (h : ΓL) (r : List ΓL) : String :=
  rle l ++ " ⟨" ++ gs h ++ "⟩ " ++ rle r

/-- `bridge3` 的步数（`bridge3_run_safe` 的步数表达式，P=7、k 全 0、A=[]）。 -/
def b3steps : ℕ :=
  tSeg 7 0 [] + 1 + tMark1 7 0 [] + 1 +
  tSeg (7 - (0 + 1) - 1) 0 ([] ++ z :: List.replicate (0 + 1) o) + 1 +
  tMark2 7 0 0 [] + 1 +
  tSeg (7 - (0 + 1) - 1 - (0 + 1) - 1) 0
    ([] ++ z :: (List.replicate (0 + 1) o ++ z :: List.replicate (0 + 1) o))

/-- `bridge3` 的入口（`bridge3_run_safe` 的入口逐字，P=7、k₁=k₂=k₃=0、A=[]、L=[]、R=[]）。 -/
def b3in : Cfg ((((Fin 10 ⊕ ℕ) ⊕ Fin 10) ⊕ ℕ) ⊕ Fin 10) ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 10)))), [], x,
    List.replicate 7 w ++ [] ++ t ::
      (List.replicate (0 + 1) o ++ z ::
        (List.replicate (0 + 1) o ++ z ::
          (List.replicate (0 + 1) o ++ z :: [])))⟩

def b3out : Cfg ((((Fin 10 ⊕ ℕ) ⊕ Fin 10) ⊕ ℕ) ⊕ Fin 10) ΓL := bridge3.run b3steps b3in

#eval "=== bridge3 出口（P=7, k 全 0） ==="
#eval showTape b3out.left b3out.head b3out.right
#eval "=== 出口左文 == b3Triple 0 0 0 [] ？ ==="
#eval b3out.left == PvsNP.StepB.b3Triple 0 0 0 []
#eval "=== 出口状态 == 8 ？ ==="
#eval b3out.state == Sum.inr (8 : Fin 10)
#eval "=== 步数 ==="
#eval b3steps

/-- 把 `bridge3` 的真实出口左文当 `L0`，喂给尾机（右文按阶段 9 的入口伪造：`npad=1,u=0,pad2=3,kk=0`）。 -/
def tailIn : Cfg ((Fin 4 ⊕ Fin 10) ⊕ Fin 3) ΓL :=
  ⟨Sum.inl (Sum.inl (0 : Fin 4)), b3out.left, b3out.head,
    List.replicate 1 w ++ List.replicate (0 + 1) o ++ z ::
      (List.replicate 3 w ++ s :: (Lookup.encU 0 ++ []))⟩

def tailOut : Cfg ((Fin 4 ⊕ Fin 10) ⊕ Fin 3) ΓL :=
  PvsNP.StepB.tail3.run (PvsNP.StepB.tail3steps 1 0 3 0) tailIn

#eval "=== 尾机出口（左文 = bridge3 出口左文） ==="
#eval showTape tailOut.left tailOut.head tailOut.right
#eval "=== 状态 == 1 ？ ==="
#eval tailOut.state == Sum.inr (1 : Fin 3)
#eval "=== 步数 ==="
#eval PvsNP.StepB.tail3steps 1 0 3 0

end Probe3

#print axioms PvsNP.StepB.tail3_run
#print axioms PvsNP.StepB.tail3_run_b3
