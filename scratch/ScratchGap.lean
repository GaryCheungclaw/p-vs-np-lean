import Mathlib
import PvsNP.ParityDnfLower

namespace ScratchGap
open PvsNP.Dnf
open PvsNP.CircuitDnfBridge
open PvsNP.ACC0Syntax

-- test k+2 pattern
def nodesTest : Nat → List Nat
  | 0 => []
  | 1 => [7]
  | k + 2 => nodesTest (k + 1) ++ [k + 1]

example (j : Nat) : nodesTest (j + 1 + 1) = nodesTest (j + 1) ++ [j + 1] := rfl

-- getD juggling
example (v : List Bool) (a b c : Bool) (h : v.length = 3) :
    (v ++ [a, b, c]).getD (v.length + 2) false = c := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]

-- gateEval mod 2 pair
example (x : Nat → Bool) (vs : List Bool) (a b : Nat) :
    gateEval x vs (Gate.mod 2 [a, b]) = !(bxor (vs.getD a false) (vs.getD b false)) := by
  cases h1 : vs.getD a false <;> cases h2 : vs.getD b false <;>
    simp [gateEval, bxor, h1, h2]

-- xorAll [x k]
example (x : Nat → Bool) (k : Nat) : xorAll [x k] = x k := by
  simp [xorAll, bxor, bxor_false]

-- foldl append
example (ns : List Node) (ms : List Node) (x : Nat → Bool) :
    (ns ++ ms).foldl (stepN x) [] = ms.foldl (stepN x) (ns.foldl (stepN x) []) := by
  rw [List.foldl_append]

-- push evaluation shape
def pushTest (ns : List Node) (k : Nat) : List Node :=
  let L := ns.length
  ns ++ [⟨Gate.inp k, 0⟩, ⟨Gate.mod 2 [L - 1, L], 1⟩, ⟨Gate.not (L + 1), 2⟩]

example (ns : List Node) (k : Nat) (x : Nat → Bool) :
    (pushTest ns k).foldl (stepN x) []
      = ns.foldl (stepN x) [] ++
        [x k,
         gateEval x (ns.foldl (stepN x) [] ++ [x k]) (Gate.mod 2 [ns.length - 1, ns.length]),
         gateEval x (ns.foldl (stepN x) [] ++ [x k,
           gateEval x (ns.foldl (stepN x) [] ++ [x k]) (Gate.mod 2 [ns.length - 1, ns.length])])
           (Gate.not (ns.length + 1))] := by
  simp [pushTest, List.foldl_append, List.foldl, stepN, List.append_assoc]

end ScratchGap
