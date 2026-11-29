import PvsNP.MulU

/-!
# D17：`mulSteps` 的显式二次闭式

`MulU.lean` 里 `mulSteps` 是分段定义（`preSteps / innerChain / resetSteps` 各自右嵌套求和），
只到「`O((a*b)^2)` 量级」。本文件把三段求和全部算成显式多项式，给出

```
mulSteps a b = a²b² + 2a²b + 2ab² + 8ab + 3a + 4b + 6        (a, b ≥ 1)
```

（一次都不改 `MulU.lean`；全部用新引理 + 归纳，零 sorry / 零 admit。）

## 路线

1. `inTail_length` / `innerSteps_eq`：`innerSteps a b k j = 2ka + 2a + 2b + 2j + 7`（线性）；
2. `innerChain_eq_int`：`innerChain a b k n = n*(2ka+2a+2b+7) + n(n-1)`（`Σ 2j` = `n(n-1)`）；
3. `preSteps_eq` / `resetSteps_eq`：`preSteps + k = 2ka+a+2b+4`、`resetSteps = 3a+k+3`；
4. `roundSteps_eq_int = 2a²·k + (3a²+2ab+6a+2)`；`loopChain_eq_int` 对 `k` 求和（`Σk = b(b-1)/2`）；
5. `mulSteps_eq`：`(a+2) + loopChain + finSteps`（`finSteps_eq` 是 `MulU` 现成的）。

## 判据

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`。
-/

namespace PvsNP
namespace MulU

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000

/-! ## 1. 内层一段 -/

/-- `inTail` 的长度：`ka + b + a + j + 1`。 -/
theorem inTail_length (a b k j : ℕ) (hja : j + 2 ≤ a) (hbk : k + 1 ≤ b) :
    (inTail a b k j).length = k*a + b + a + j + 1 := by
  simp only [inTail, List.length_append, List.length_cons, List.length_replicate]
  omega

/-- 内层一步的显式线性形：`2ka + 2a + 2b + 2j + 7`。 -/
theorem innerSteps_eq (a b k j : ℕ) (hja : j + 2 ≤ a) (hbk : k + 1 ≤ b) :
    innerSteps a b k j = 2*(k*a) + 2*a + 2*b + 2*j + 7 := by
  simp only [innerSteps, inTail, List.length_append, List.length_cons,
    List.length_replicate]
  omega

/-- `ℤ` 版（供多项式运算）：`↑innerSteps = 2ka+2a+2b+2j+7`。 -/
theorem innerSteps_eq_int (a b k j : ℕ) (hja : j + 2 ≤ a) (hbk : k + 1 ≤ b) :
    (innerSteps a b k j : ℤ) = 2*((k:ℤ)*(a:ℤ)) + 2*(a:ℤ) + 2*(b:ℤ) + 2*(j:ℤ) + 7 := by
  rw [innerSteps_eq a b k j hja hbk]
  push_cast
  ring

/-! ## 2. 内层链求和 -/

/-- 内层链闭式：`innerChain a b k n = n*(2ka+2a+2b+7) + n*(n-1)`（在 `ℤ` 里写，避开 `ℕ` 截断减法）。 -/
theorem innerChain_eq_int (a b k : ℕ) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    ∀ n, n ≤ a - 1 →
      (innerChain a b k n : ℤ)
        = (n:ℤ)*(2*((k:ℤ)*(a:ℤ)) + 2*(a:ℤ) + 2*(b:ℤ) + 7) + (n:ℤ)*((n:ℤ) - 1)
  | 0, _ => by simp [innerChain]
  | n + 1, hn => by
    have ih := innerChain_eq_int a b k ha hbk n (by omega)
    have hja : n + 2 ≤ a := by omega
    have hs := innerSteps_eq_int a b k n hja hbk
    have hdef : innerChain a b k (n + 1) = innerChain a b k n + innerSteps a b k n := rfl
    rw [hdef]
    push_cast
    rw [ih, hs]
    ring

/-! ## 3. 轮首、归零相 -/

/-- 轮首左行段：`preSteps a b k + k = 2ka + a + 2b + 4`。 -/
theorem preSteps_eq (a b k : ℕ) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    preSteps a b k + k = 2*(k*a) + a + 2*b + 4 := by
  simp only [preSteps, preTail, List.length_append, List.length_cons,
    List.length_replicate]
  omega

/-- `ℤ` 版：`↑preSteps + k = 2ka + a + 2b + 4`。 -/
theorem preSteps_eq_int (a b k : ℕ) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    (preSteps a b k : ℤ) + (k:ℤ) = 2*((k:ℤ)*(a:ℤ)) + (a:ℤ) + 2*(b:ℤ) + 4 := by
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (preSteps_eq a b k ha hbk)
  push_cast at h2
  exact h2

/-- 归零相：`resetSteps a k = 3a + k + 3`。 -/
theorem resetSteps_eq (a k : ℕ) (ha : 1 ≤ a) : resetSteps a k = 3*a + k + 3 := by
  simp only [resetSteps]
  omega

/-- `ℤ` 版。 -/
theorem resetSteps_eq_int (a k : ℕ) (ha : 1 ≤ a) :
    (resetSteps a k : ℤ) = 3*(a:ℤ) + (k:ℤ) + 3 := by
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (resetSteps_eq a k ha)
  push_cast at h2
  exact h2

/-! ## 4. 一整轮与多轮链 -/

/-- 一整轮：`roundSteps a b k = k*(2a²) + (3a² + 2ab + 6a + 2)`。 -/
theorem roundSteps_eq_int (a b k : ℕ) (ha : 1 ≤ a) (hbk : k + 1 ≤ b) :
    (roundSteps a b k : ℤ)
      = (k:ℤ)*(2*((a:ℤ)*(a:ℤ)))
        + (3*((a:ℤ)*(a:ℤ)) + 2*((a:ℤ)*(b:ℤ)) + 6*(a:ℤ) + 2) := by
  have h1 := preSteps_eq_int a b k ha hbk
  have h2 := innerChain_eq_int a b k ha hbk (a - 1) (by omega)
  have h3 := resetSteps_eq_int a k ha
  have hu : ((a - 1 : ℕ) : ℤ) = (a:ℤ) - 1 := by
    have hh := Nat.cast_sub (R := ℤ) (m := 1) (n := a) ha
    simpa using hh
  rw [hu] at h2
  rw [roundSteps]
  push_cast
  linear_combination h1 + h2 + h3

/-- 多轮链：`loopChain a b 0 n = a²·n(n-1) + n*(3a²+2ab+6a+2)`（`ℤ` 版）。 -/
theorem loopChain_eq_int (a b : ℕ) (ha : 1 ≤ a) :
    ∀ n, n ≤ b →
      (loopChain a b 0 n : ℤ)
        = ((a:ℤ)*(a:ℤ))*(n:ℤ)*((n:ℤ) - 1)
          + (n:ℤ)*(3*((a:ℤ)*(a:ℤ)) + 2*((a:ℤ)*(b:ℤ)) + 6*(a:ℤ) + 2)
  | 0, _ => by simp [loopChain]
  | n + 1, hn => by
    have ih := loopChain_eq_int a b ha n (by omega)
    have hr := roundSteps_eq_int a b n ha (by omega)
    have hdef : loopChain a b 0 (n + 1) = loopChain a b 0 n + roundSteps a b (0 + n) := rfl
    rw [hdef]
    push_cast
    rw [Nat.zero_add, ih, hr]
    ring

/-- `ℕ` 版多轮链闭式。 -/
theorem loopChain_eq (a b : ℕ) (ha : 1 ≤ a) (n : ℕ) (hn : n ≤ b) :
    loopChain a b 0 n = a*a*n*(n-1) + n*(3*(a*a) + 2*(a*b) + 6*a + 2) := by
  have hint := loopChain_eq_int a b ha n hn
  have key : ((a*a*n*(n-1) + n*(3*(a*a) + 2*(a*b) + 6*a + 2) : ℕ) : ℤ)
      = ((a:ℤ)*(a:ℤ))*(n:ℤ)*((n:ℤ) - 1)
        + (n:ℤ)*(3*((a:ℤ)*(a:ℤ)) + 2*((a:ℤ)*(b:ℤ)) + 6*(a:ℤ) + 2) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have h1n : 1 ≤ n := h
      have hu : ((n - 1 : ℕ) : ℤ) = (n:ℤ) - 1 := by
        have hh := Nat.cast_sub (R := ℤ) (m := 1) (n := n) h1n
        simpa using hh
      push_cast
      rw [hu]
  exact Nat.cast_injective (hint.trans key.symm)

/-! ## 5. 主定理：`mulSteps` 的显式二次闭式 -/

/-- **`mulSteps_eq`**：`a, b ≥ 1` 时 `mulSteps a b = a²b² + 2a²b + 2ab² + 8ab + 3a + 4b + 6`。 -/
theorem mulSteps_eq (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    mulSteps a b = a*a*b*b + 2*(a*a)*b + 2*a*(b*b) + 8*(a*b) + 3*a + 4*b + 6 := by
  have hne1 : ¬ (a = 0) := by omega
  have hne2 : ¬ (b = 0) := by omega
  have key : ((mulSteps a b : ℕ) : ℤ)
      = ((a*a*b*b + 2*(a*a)*b + 2*a*(b*b) + 8*(a*b) + 3*a + 4*b + 6 : ℕ) : ℤ) := by
    rw [mulSteps, if_neg hne1, if_neg hne2, finSteps_eq a b ha hb]
    push_cast
    rw [loopChain_eq_int a b ha b (Nat.le_refl b)]
    ring
  exact_mod_cast key

/-! ## 6. 小例 / 一致性抽查 -/

example : mulSteps 1 1 = 26 := by decide
example : mulSteps 2 2 = 100 := by decide
example : mulSteps 3 2 = 167 := by decide
example : mulSteps 2 3 = 168 := by decide
example : mulSteps 3 3 = 288 := by decide

-- 闭式与机器实测对齐（`mulU_run` 的步数就是 `mulSteps`）
example : mulSteps 1 1 = 1*1*1*1 + 2*(1*1)*1 + 2*1*(1*1) + 8*(1*1) + 3*1 + 4*1 + 6 := by
  rw [mulSteps_eq 1 1 (by norm_num) (by norm_num)]

#print axioms mulSteps_eq

end MulU
end PvsNP
