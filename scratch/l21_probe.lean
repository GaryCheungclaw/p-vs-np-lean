import PvsNP.ExactPrinter
import PvsNP.CodeEmit
import PvsNP.OCatGood
import PvsNP.RunSafe

namespace T

def foo (k : ℕ) : ℕ :=
  if k = 0 then 100 else if k = 1 then 101 else if k = 2 then 102 else
  if k = 3 then 103 else if k = 4 then 104 else if k = 5 then 105 else
  if k = 6 then 106 else if k = 7 then 107 else if k = 8 then 108 else
  if k = 9 then 109 else if k = 10 then 110 else if k = 11 then 111 else
  if k = 12 then 112 else if k = 13 then 113 else if k = 14 then 114 else
  if k = 15 then 115 else if k = 16 then 116 else if k = 17 then 117 else
  if k = 18 then 118 else if k = 19 then 119 else if k = 20 then 120 else
  if k = 21 then 121 else if k = 22 then 122 else if k = 23 then 123 else
  if k = 24 then 124 else if k = 25 then 125 else if k = 26 then 126 else
  if k = 27 then 127 else if k = 28 then 128 else 129

example : foo 0 = 100 := by simp [foo]
example : foo 12 = 112 := by simp [foo]
example : foo 27 = 127 := by simp [foo]

def bar : ℕ → ℕ
  | 0 => 100
  | 1 => 101
  | 2 => 102
  | 3 => 103
  | 4 => 104
  | 5 => 105
  | 6 => 106
  | 7 => 107
  | 8 => 108
  | 9 => 109
  | 10 => 110
  | 11 => 111
  | 12 => 112
  | _ => 999

example : bar 12 = 112 := by simp [bar]
example : bar 3 = 103 := by simp [bar]

end T
