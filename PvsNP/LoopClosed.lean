import PvsNP.LoopS1b

/-!
# S1b 步数闭式

`pCost n i = C(n) + D(n)·i`（`C = 2n²+10n+20`，`D = 2n²+4n+4`），故 `q` 回合总步数

```
T(n,q,0) = q·C(n) + D(n)·(q(q-1)/2) − 1
```

仍是 `O(q²n²)`（与设计文档结论一致），每回合多一项计数器成本 `2i`。

判据：零 sorry、零 admit、无新 axiom。
-/

namespace PvsNP
namespace LoopS1b

open PvsNP HeadTM3 HoldCfgH RoundCtx RoundCopy DecCtr

set_option autoImplicit false

/-! ## 一、单回合成本的线性形 -/

/-- 一回合成本是 `i` 的一次函数。 -/
theorem pCost_eval (n i : ℕ) :
    pCost n i = 2 * n ^ 2 + 10 * n + 20 + (2 * n ^ 2 + 4 * n + 4) * i := by
  simp only [pCost]
  ring

/-- 最后一回合比普通回合少一步。 -/
theorem pLast_add_one (n i : ℕ) : pLast n i + 1 = pCost n i := by
  simp only [pLast, pCost]

/-! ## 二、递推 = 求和的闭式 -/

/-- 求和移位：`Σ_{j<r+1} pCost (i+1+j) + pCost i = Σ_{j<r+2} pCost (i+j)`。 -/
theorem pCost_sum_shift (n r i : ℕ) :
    (∑ j ∈ Finset.range (r + 1), pCost n (i + 1 + j)) + pCost n i
      = ∑ j ∈ Finset.range (r + 2), pCost n (i + j) := by
  conv_rhs => rw [show r + 2 = (r + 1) + 1 from rfl, Finset.sum_range_succ']
  simp only [Nat.add_zero]
  rw [show (∑ k ∈ Finset.range (r + 1), pCost n (i + (k + 1)))
      = ∑ j ∈ Finset.range (r + 1), pCost n (i + 1 + j) from
    Finset.sum_congr rfl (fun k _ => congrArg (pCost n) (by omega))]

/-- `T` 的求和表示：`T n r i + 1 = Σ_{j<r} pCost n (i+j)`。 -/
theorem T_sum (n : ℕ) : ∀ r i, 1 ≤ r →
    T n r i + 1 = ∑ j ∈ Finset.range r, pCost n (i + j)
  | 1, i, _ => by
    simp [T, pLast_add_one]
  | r + 2, i, _ => by
    have ih := T_sum n (r + 1) (i + 1) (by omega)
    have hstep : T n (r + 2) i = pCost n i + T n (r + 1) (i + 1) := by simp [T]
    rw [hstep]
    calc pCost n i + T n (r + 1) (i + 1) + 1
        = pCost n i + (T n (r + 1) (i + 1) + 1) := by ring
      _ = pCost n i + ∑ j ∈ Finset.range (r + 1), pCost n (i + 1 + j) := by rw [ih]
      _ = ∑ j ∈ Finset.range (r + 2), pCost n (i + j) := by
        rw [add_comm]
        exact pCost_sum_shift n r i

/-- `i = 0` 时的求和闭式（被求和项是等差数列，故为二次）。 -/
theorem pCost_sum_zero (n Q : ℕ) :
    ∑ j ∈ Finset.range Q, pCost n (0 + j)
      = Q * (2 * n ^ 2 + 10 * n + 20) + (2 * n ^ 2 + 4 * n + 4) * (Q * (Q - 1) / 2) := by
  have h1 : (∑ _j ∈ Finset.range Q, (2 * n ^ 2 + 10 * n + 20))
      = Q * (2 * n ^ 2 + 10 * n + 20) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp
  have h2 : (∑ j ∈ Finset.range Q, (2 * n ^ 2 + 4 * n + 4) * j)
      = (2 * n ^ 2 + 4 * n + 4) * (Q * (Q - 1) / 2) := by
    rw [← Finset.mul_sum, Finset.sum_range_id]
  simp only [pCost_eval, Nat.zero_add]
  rw [Finset.sum_add_distrib, h1, h2]

/-- **`q` 回合总步数闭式**。 -/
theorem T_closed (n Q : ℕ) (hQ : 1 ≤ Q) :
    T n Q 0 = Q * (2 * n ^ 2 + 10 * n + 20) + (2 * n ^ 2 + 4 * n + 4) * (Q * (Q - 1) / 2) - 1 := by
  have h := T_sum n Q 0 hQ
  rw [pCost_sum_zero] at h
  generalize Q * (2 * n ^ 2 + 10 * n + 20) + (2 * n ^ 2 + 4 * n + 4) * (Q * (Q - 1) / 2) = S at h ⊢
  omega

/-! ## 三、副本区的显式形状 -/

/-- 往 `flatten` 末尾追加一块。 -/
theorem flatten_repl_append (i : ℕ) (blk : List ΓH) :
    (List.replicate i blk).flatten ++ blk = (List.replicate (i + 1) blk).flatten := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
      List.append_assoc, ← ih]

/-- 副本区就是 `q` 份 `hw^n ctxB` 的串联。 -/
theorem regOf_eq_flatten (n i : ℕ) :
    regOf n i = (List.replicate i (List.replicate n hw ++ [ctxB])).flatten := by
  induction i with
  | zero => simp [regOf]
  | succ i ih =>
    simp only [regOf, ih]
    exact flatten_repl_append i (List.replicate n hw ++ [ctxB])

/-! ## 四、闭式版总定理 -/

/-- **S1b 主定理（闭式步数）**：`q` 回合循环复制，
总步数 `q(2n²+10n+20) + (2n²+4n+4)·q(q−1)/2 − 1`。 -/
theorem s1b_spec_closed (n Q : ℕ) (hn : 1 ≤ n) (hQ : 1 ≤ Q) :
    loopTM.run (Q * (2 * n ^ 2 + 10 * n + 20)
        + (2 * n ^ 2 + 4 * n + 4) * (Q * (Q - 1) / 2) - 1)
        ⟨loopTM.start, (List.replicate Q hw ++ hs :: List.replicate n hw).reverse, hs, []⟩
      = End n Q := by
  rw [← T_closed n Q hQ]
  exact s1b_spec n Q hn hQ

/-- **S1b 主定理（副本区显式 `(hw^n ctxB)^q` 形状）**。 -/
theorem s1b_spec_shape (n Q : ℕ) (hn : 1 ≤ n) (hQ : 1 ≤ Q) :
    loopTM.run (Q * (2 * n ^ 2 + 10 * n + 20)
        + (2 * n ^ 2 + 4 * n + 4) * (Q * (Q - 1) / 2) - 1)
        ⟨loopTM.start, (List.replicate Q hw ++ hs :: List.replicate n hw).reverse, hs, []⟩
      = ⟨Sum.inr 0,
          List.replicate n hw ++ (hs :: (List.replicate Q ctxA ++ [hz])), hs,
          (List.replicate Q (List.replicate n hw ++ [ctxB])).flatten⟩ := by
  rw [← regOf_eq_flatten]
  exact s1b_spec_closed n Q hn hQ

end LoopS1b
end PvsNP
