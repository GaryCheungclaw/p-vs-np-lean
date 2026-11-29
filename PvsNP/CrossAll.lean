/-
# D28：`c` 条 ferry 串接（`ferryN`）+ 整趟 `crossAll_run`

D27 交出 `CrossMove.lean`：单条 `ferry_run`（`2|P| + 2|K| + 7` 步）+ `fin_run` +
`c = 1` 的整趟 `cross_run_c1`。本文件补两件：

1. `ferryN`：`n` 条 ferry 串起来。入口 `P ++ hz :: hz :: (K ++ hw :: hw^n ++ L)`，
   出口 `(P ++ hk1^n) ++ hz :: hz :: (K ++ L)`（`P` 全 `hk1`、`K` 全 `hz`、`L ≠ []`）。
   步数 `n * (2|P| + 2|K| + n + 6)`。
2. `crossAll_run`：整趟 `fin_run ∘ enterFin ∘ ferry^c`，从
   `hz :: hz :: (K ++ hw :: hw^c ++ L)` 搬到 `hw^c ++ hz :: hz :: (K ++ L)`，
   步数 `c * (2|K| + c + 6) + (2c + 2)`；按 `d = |K| + 2` 记就是
   **`c² + 2cd + 4c + 2`**（`crossAll_steps` 给出这个改写）。

零 sorry / 零 admit；未改任何已有 `.lean`。
-/
import PvsNP.CrossMove
import Mathlib.Tactic.Ring

namespace PvsNP
namespace CrossMove

open PvsNP.HeadTM3

set_option maxHeartbeats 800000

/-- 全 `hz` 的段整体挪一格：`hz :: (K ++ hz :: X) = hz :: hz :: (K ++ X)`。 -/
theorem hz_shift : ∀ (K : List ΓH), (∀ x, x ∈ K → x = hz) → ∀ X : List ΓH,
    hz :: (K ++ hz :: X) = hz :: hz :: (K ++ X)
  | [], _, X => by simp
  | a :: K', hK, X => by
    have ha : a = hz := hK a (by simp)
    subst ha
    show hz :: ((hz :: K') ++ hz :: X) = hz :: hz :: ((hz :: K') ++ X)
    simp only [List.cons_append]
    exact congrArg (fun t => hz :: t) (hz_shift K' (fun x hx => hK x (by simp [hx])) X)

/-- `P ++ a :: X = (P ++ [a]) ++ X`。 -/
theorem append_singleton (P : List ΓH) (a : ΓH) (X : List ΓH) :
    P ++ a :: X = (P ++ [a]) ++ X := by simp [List.append_assoc]

/-- `run 0` 不动。 -/
theorem run_zero (X : Cfg ℕ ΓH) : crossTM.run 0 X = X := rfl

/-- `(P ++ [a]) ++ a^n = P ++ a^{n+1}`。 -/
theorem append_rep (P : List ΓH) (n : ℕ) (a : ΓH) :
    (P ++ [a]) ++ List.replicate n a = P ++ List.replicate (n + 1) a := by
  rw [List.append_assoc, List.replicate_succ, List.cons_append]
  simp

/-- `ferry_run` 的步数写成好算的形式 `2|P| + 2|K| + 7`。 -/
theorem ferry_run' (P K : List ΓH) (hP : ∀ x, x ∈ P → x = hk1)
    (hK : ∀ x, x ∈ K → x = hz) (Q : List ΓH) (hd : ΓH) (T : List ΓH)
    (h1 : hd ≠ hk1) (h2 : hd ≠ hz) (h3 : hd ≠ hw) (hQ : Q ≠ []) :
    crossTM.run (2 * P.length + 2 * K.length + 7)
      ⟨0, P ++ hz :: hz :: (K ++ hw :: Q), hd, T⟩
      = ⟨0, P ++ hk1 :: hz :: (K ++ hz :: Q), hd, T⟩ := by
  rw [show 2 * P.length + 2 * K.length + 7
      = (P.length + 1) + (1 + ((K.length + 1)
          + (((K.reverse ++ [hz]).length + 1) + ((P.reverse.length + 1) + 1)))) from by
    simp [List.length_reverse, List.length_append]
    omega]
  exact ferry_run P K hP hK Q hd T h1 h2 h3 hQ

/-- `replicate` 拆头（`c > 0`）。 -/
theorem rep_eq_cons (c : ℕ) (hc : 0 < c) (x : ΓH) :
    List.replicate c x = x :: List.replicate (c - 1) x := by
  cases c with
  | zero => omega
  | succ k => rw [List.replicate_succ]; simp

/-- **`n` 条 ferry 串接**（`n` 块 `hw` 全部交付）。步数 `n * (2|P| + 2|K| + n + 6)`。 -/
theorem ferryN : ∀ (n : ℕ) (P : List ΓH), (∀ x, x ∈ P → x = hk1) →
    ∀ (K : List ΓH), (∀ x, x ∈ K → x = hz) → ∀ (L : List ΓH), L ≠ [] →
    ∀ (hd : ΓH) (T : List ΓH), hd ≠ hk1 → hd ≠ hz → hd ≠ hw →
    crossTM.run (n * (2 * P.length + 2 * K.length + n + 6))
      ⟨0, P ++ hz :: hz :: (K ++ (List.replicate n hw ++ L)), hd, T⟩
      = ⟨0, (P ++ List.replicate n hk1) ++ hz :: hz :: (K ++ L), hd, T⟩
  | 0, P, hP, K, hK, L, hL, hd, T, h1, h2, h3 => by
    rw [show 0 * (2 * P.length + 2 * K.length + 0 + 6) = 0 from by simp, run_zero]
    simp
  | n + 1, P, hP, K, hK, L, hL, hd, T, h1, h2, h3 => by
    rw [show (n + 1) * (2 * P.length + 2 * K.length + (n + 1) + 6)
        = (2 * P.length + 2 * K.length + 7)
          + n * (2 * (P ++ [hk1]).length + 2 * K.length + n + 6) from by
      simp only [List.length_append, List.length_singleton]
      ring]
    rw [TM.run_add]
    rw [show List.replicate (n + 1) hw ++ L = hw :: (List.replicate n hw ++ L) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [ferry_run' P K hP hK (List.replicate n hw ++ L) hd T h1 h2 h3 (by
      cases n with
      | zero => simpa using hL
      | succ k => simp)]
    rw [append_singleton P hk1 (hz :: (K ++ hz :: (List.replicate n hw ++ L)))]
    rw [hz_shift K hK (List.replicate n hw ++ L)]
    rw [ferryN n (P ++ [hk1]) (by
          intro x hx
          rw [List.mem_append] at hx
          rcases hx with h | h
          · exact hP x h
          · rw [List.mem_singleton] at h
            exact h) K hK L hL hd T h1 h2 h3]
    rw [append_rep P n hk1]

/-- **整趟 `crossAll_run`**：`hz^d ++ hw^c ++ L` → `hw^c ++ hz^d ++ L`（`d = |K| + 2`），
中间空白一格不删、总格数不变、读头回原位。
步数 = `c * (2|K| + c + 6)`（ferry × `c`）+ `2c + 2`（finalize）。 -/
theorem crossAll_run (c : ℕ) (hc : 1 ≤ c) (K : List ΓH) (hK : ∀ x, x ∈ K → x = hz)
    (L : List ΓH) (hL : L ≠ []) (hd : ΓH) (T : List ΓH)
    (h1 : hd ≠ hk1) (h2 : hd ≠ hz) (h3 : hd ≠ hw) :
    crossTM.run (2 * c + 2)
      (enterFin (crossTM.run (c * (2 * K.length + c + 6))
        ⟨0, hz :: hz :: (K ++ (List.replicate c hw ++ L)), hd, T⟩))
      = ⟨4, List.replicate c hw ++ hz :: hz :: (K ++ L), hd, T⟩ := by
  rw [show c * (2 * K.length + c + 6)
      = c * (2 * ([] : List ΓH).length + 2 * K.length + c + 6) from by simp]
  rw [show (⟨0, hz :: hz :: (K ++ (List.replicate c hw ++ L)), hd, T⟩ : Cfg ℕ ΓH)
      = ⟨0, ([] : List ΓH) ++ hz :: hz :: (K ++ (List.replicate c hw ++ L)), hd, T⟩
      from by simp]
  rw [ferryN c ([] : List ΓH) (by intro x hx; simp at hx) K hK L hL hd T h1 h2 h3]
  show crossTM.run (2 * c + 2)
      ⟨3, ([] : List ΓH) ++ List.replicate c hk1 ++ hz :: hz :: (K ++ L), hd, T⟩
    = ⟨4, List.replicate c hw ++ hz :: hz :: (K ++ L), hd, T⟩
  rw [List.nil_append]
  rw [show 2 * c + 2
      = 1 + (((List.replicate (c - 1) hk1).length + 1)
          + (1 + ((List.replicate (c - 1) hk1).length + 1))) from by
    simp; omega]
  rw [show List.replicate c hk1 ++ hz :: hz :: (K ++ L)
      = hk1 :: (List.replicate (c - 1) hk1 ++ hz :: hz :: (K ++ L)) from by
    rw [rep_eq_cons c (by omega) hk1, List.cons_append]]
  rw [fin_run (List.replicate (c - 1) hk1) (mem_hk1 (c - 1)) (hz :: (K ++ L)) hd T h1 h2]
  rw [show (List.replicate (c - 1) hk1).length + 1 = c from by simp; omega]

/-- 整趟总步数 = `c² + 2cd + 4c + 2`（`d = |K| + 2`）。 -/
theorem crossAll_steps (c : ℕ) (K : List ΓH) :
    c * (2 * K.length + c + 6) + (2 * c + 2)
      = c * c + 2 * c * (K.length + 2) + 4 * c + 2 := by
  ring

end CrossMove
end PvsNP
