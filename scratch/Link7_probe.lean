import PvsNP.StepB
import PvsNP.RoundFinal
import PvsNP.GapBridge3

/-! 探针：把三端形状逐字打出来（`#eval`，不是读代码推）。 -/

namespace Probe

open PvsNP Lookup

/-- 字母表字符。 -/
def gs (c : ΓL) : String := ["z", "o", "s", "x", "w", "y", "t"].getD c.val "?"

/-- 游程压缩：`o^3 z` 打印成 `o3z`。 -/
partial def rleGo : List ΓL → List (ΓL × Nat) → List (ΓL × Nat)
  | [], acc => acc.reverse
  | c :: r, [] => rleGo r [(c, 1)]
  | c :: r, (d, n) :: acc =>
    if c = d then rleGo r ((d, n + 1) :: acc) else rleGo r ((c, 1) :: (d, n) :: acc)

def rle (l : List ΓL) : String :=
  String.join ((rleGo l []).map fun p => gs p.1 ++ (if p.2 == 1 then "" else toString p.2))

def showTape (l : List ΓL) (h : ΓL) (r : List ΓL) : String :=
  rle l ++ " ⟨" ++ gs h ++ "⟩ " ++ rle r

end Probe

open PvsNP Lookup Probe GapBridge3

/-- 8c 命中出口（`round_full_run_hit_nohM`，γ=1, q1=1）。 -/
def H8c : Cfg (Fin 13 ⊕ ((Fin 3 ⊕ ℕ) ⊕ (((Fin 4 ⊕ Fin 3) ⊕ ℕ) ⊕ Fin 3))) ΓL :=
  (PvsNP.RoundBranch.roundFull 0).run
    (((1 + 4) + (1 * (2 * 1 + 9) + (2 * 1 + 10))) + 1 + (1 + 1 + (1 + 2)))
    ⟨Sum.inl (0 : Fin 13), [], o,
      List.replicate 1 o ++ z :: o :: (List.replicate 1 o ++ z ::
        (List.replicate (1 + 1) o ++ z :: (o :: [])))⟩

#eval "=== 8c 命中出口 (gamma=1,q1=1,L=[],Rest=[]) ==="
#eval showTape H8c.left H8c.head H8c.right
#eval s!"state = {repr H8c.state}"

/-- 8c 命中出口，Rest 非空。 -/
def H8c' : Cfg (Fin 13 ⊕ ((Fin 3 ⊕ ℕ) ⊕ (((Fin 4 ⊕ Fin 3) ⊕ ℕ) ⊕ Fin 3))) ΓL :=
  (PvsNP.RoundBranch.roundFull 0).run
    (((1 + 4) + (1 * (2 * 1 + 9) + (2 * 1 + 10))) + 1 + (1 + 1 + (1 + 2)))
    ⟨Sum.inl (0 : Fin 13), [w], o,
      List.replicate 1 o ++ z :: o :: (List.replicate 1 o ++ z ::
        (List.replicate (1 + 1) o ++ z :: (o :: [w, z])))⟩

#eval "=== 8c 命中出口 (gamma=1,q1=1,L=[w],Rest=[w,z]) ==="
#eval showTape H8c'.left H8c'.head H8c'.right
#eval s!"state = {repr H8c'.state}"

/-! ## bridge3：入口 / 出口 -/

def Pb : Nat := 6
def k1 : Nat := 0
def k2 : Nat := 0
def k3 : Nat := 0
def A6 : List ΓL := []

/-- `bridge3` 的步数（照 `GapBridge3.bridge3_run` 的表达式）。 -/
def b3steps : Nat :=
  tSeg Pb k1 A6 + 1 + tMark1 Pb k1 A6 + 1 +
  tSeg (Pb - (k1 + 1) - 1) k2 (A6 ++ z :: List.replicate (k1 + 1) o) + 1 +
  tMark2 Pb k1 k2 A6 + 1 +
  tSeg (Pb - (k1 + 1) - 1 - (k2 + 1) - 1) k3
    (A6 ++ z :: (List.replicate (k1 + 1) o ++ z :: List.replicate (k2 + 1) o))

def B3in : Cfg ((((Fin 10 ⊕ ℕ) ⊕ Fin 10) ⊕ ℕ) ⊕ Fin 10) ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 10)))), [], x,
    List.replicate Pb w ++ A6 ++ t ::
      (List.replicate (k1 + 1) o ++ z ::
        (List.replicate (k2 + 1) o ++ z ::
          (List.replicate (k3 + 1) o ++ z :: [])))⟩

def B3out : Cfg ((((Fin 10 ⊕ ℕ) ⊕ Fin 10) ⊕ ℕ) ⊕ Fin 10) ΓL :=
  bridge3.run b3steps B3in

#eval s!"=== bridge3 入口 (Pb={Pb}, k1=k2=k3=0, A=[], L=[], R=[]) ==="
#eval! showTape B3in.left B3in.head B3in.right
#eval s!"steps = {b3steps}"
#eval "=== bridge3 出口 ==="
#eval! showTape B3out.left B3out.head B3out.right
#eval! s!"state = {repr B3out.state}"

/-! ## stepB：入口 / 出口 -/

def sk : Nat := 1
def spad1 : Nat := 3
def sNpad : Nat := 1
def sU : Nat := 0
def sPad2 : Nat := 3
def sKK : Nat := 0

def Sin : Cfg StepB.QB ΓL := StepB.stepBIn sk spad1 0 0 0 sNpad sU sPad2 sKK [w] []

def Sout : Cfg StepB.QB ΓL :=
  StepB.stepB.run (StepB.stepBsteps sk spad1 0 0 0 sNpad sU sPad2 sKK) Sin

#eval s!"=== stepB 入口 (k={sk},pad1={spad1},k1=k2=k3=0,npad={sNpad},u={sU},pad2={sPad2},kk={sKK},L=[w],R=[]) ==="
#eval showTape Sin.left Sin.head Sin.right
#eval s!"steps = {StepB.stepBsteps sk spad1 0 0 0 sNpad sU sPad2 sKK}"
#eval "=== stepB 出口 ==="
#eval showTape Sout.left Sout.head Sout.right
#eval s!"state = {repr Sout.state}"

/- ## 尺寸 -/

#eval s!"bridge3 出口右文长度 = {B3out.right.length}；左文长度 = {B3out.left.length}"
#eval s!"stepB 入口右文长度 = {Sin.right.length}；左文长度 = {Sin.left.length}"
