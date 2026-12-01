import PvsNP.ExactBlockOdo

open PvsNP

example (n : ℕ) : List.replicate (0 + 1) (1:ℕ) = List.replicate 1 (1:ℕ) := by rfl
example (n : ℕ) : n - 1 - 0 = n - 1 := by rfl
example (n : ℕ) : 0 * (n + 1) + 0 * (0 + 1) = 0 := by rfl
example (n : ℕ) : 0 * (n + 1) + 0 * (0 + 1) = 0 := by simp
example (n : ℕ) (L : List ℕ) : cH :: L = List.replicate 1 cH ++ L := by rfl
