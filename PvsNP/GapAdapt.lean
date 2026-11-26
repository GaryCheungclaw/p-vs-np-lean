import PvsNP.Lookup5
import PvsNP.GapFill
import PvsNP.Carry

/-!
# T3 · 缺件 B（一）：表区布局适配器 `markGap` / `unmarkGap`（缝里就地造 `s`）

真表的缝是 `w^G`（`Lookup5.tabGap`），而 `GapFill.fillGap` / `Carry.carry3` 的入口要
`x | w^pad | s | 源段`。本文件**不搬动任何一格**，只把缝里的两个 `w` 就地改写成 `x` 和 `s`：

```
w^(ν+1)  →  x  w^(ν-1)  s            （缝宽 G = ν+1，pad = ν-1）
```

* `markGap`：入口 `⟨0, L, w, w^ν ++ c :: R⟩`（读头在缝第一格 `w`，`ν ≥ 1`，`c ≠ w`）→
  出口 `⟨4, L, x, w^(ν-1) ++ s :: c :: R⟩`，步数 **`2ν+3`**。
* `unmarkGap`：入口 `⟨0, L, x, w^(ν-1) ++ s :: c :: R⟩` → 出口 `⟨3, L, w, w^ν ++ c :: R⟩`，
  步数 **`2ν+1`**。
* 往返 `mark_unmark`：`markGap` 之后接 `unmarkGap`，`4ν+4` 步后带子逐字回到原样（读头也回原位）。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace GapAdapt

open PvsNP Lookup

set_option autoImplicit false

/-! ## 0. 填充串小工具 -/

theorem rep_w_succ (n : ℕ) (Y : List ΓL) :
    List.replicate (n + 1) w ++ Y = w :: (List.replicate n w ++ Y) := by
  rw [List.replicate_succ, List.cons_append]

theorem rep_w_cons (n : ℕ) (Y : List ΓL) :
    List.replicate n w ++ w :: Y = List.replicate (n + 1) w ++ Y := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-! ## 1. `markGap` -/

/-- 缝首写 `x` 右行（0）；右行走 `w`（1）；在缝尾写 `s`（2）；左行走 `w` 见 `x` 接受（3）。 -/
def markGap : TM (Fin 6) ΓL where
  start := 0
  accept := 4
  reject := 5
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = w then (1, x, Dir.right) else (5, g, Dir.stay))
    else if q = 1 then
      (if g = w then (1, w, Dir.right) else (2, g, Dir.left))
    else if q = 2 then
      (if g = w then (3, s, Dir.left) else (5, g, Dir.stay))
    else if q = 3 then
      (if g = w then (3, w, Dir.left)
       else if g = x then (4, x, Dir.stay) else (5, g, Dir.stay))
    else (q, g, Dir.stay)

theorem mg_start : markGap.start = (0 : Fin 6) := rfl
theorem mg_accept : markGap.accept = (4 : Fin 6) := rfl
theorem mg_reject : markGap.reject = (5 : Fin 6) := rfl

/-! ### 单步 -/

theorem mg_step0 (L : List ΓL) (b : ΓL) (Y : List ΓL) :
    markGap.run 1 ⟨0, L, w, b :: Y⟩ = ⟨1, x :: L, b, Y⟩ := by
  show markGap.step ⟨0, L, w, b :: Y⟩ = _
  simp [TM.step, TM.halted, TM.move, markGap, show (0 : Fin 6) ≠ 4 from by decide,
    show (0 : Fin 6) ≠ 5 from by decide]

theorem mg_stepW (L : List ΓL) (b : ΓL) (Y : List ΓL) :
    markGap.run 1 ⟨1, L, w, b :: Y⟩ = ⟨1, w :: L, b, Y⟩ := by
  show markGap.step ⟨1, L, w, b :: Y⟩ = _
  simp [TM.step, TM.halted, TM.move, markGap, show (1 : Fin 6) ≠ 4 from by decide,
    show (1 : Fin 6) ≠ 5 from by decide]

theorem mg_stepN (b : ΓL) (L : List ΓL) (c : ΓL) (Y : List ΓL) (hc : c ≠ w) :
    markGap.run 1 ⟨1, b :: L, c, Y⟩ = ⟨2, L, b, c :: Y⟩ := by
  show markGap.step ⟨1, b :: L, c, Y⟩ = _
  simp [TM.step, TM.halted, TM.move, markGap, hc, show (1 : Fin 6) ≠ 4 from by decide,
    show (1 : Fin 6) ≠ 5 from by decide]

theorem mg_stepS (b : ΓL) (L : List ΓL) (Y : List ΓL) :
    markGap.run 1 ⟨2, b :: L, w, Y⟩ = ⟨3, L, b, s :: Y⟩ := by
  show markGap.step ⟨2, b :: L, w, Y⟩ = _
  simp [TM.step, TM.halted, TM.move, markGap, show (2 : Fin 6) ≠ 4 from by decide,
    show (2 : Fin 6) ≠ 5 from by decide]

theorem mg_stepB (b : ΓL) (L : List ΓL) (Y : List ΓL) :
    markGap.run 1 ⟨3, b :: L, w, Y⟩ = ⟨3, L, b, w :: Y⟩ := by
  show markGap.step ⟨3, b :: L, w, Y⟩ = _
  simp [TM.step, TM.halted, TM.move, markGap, show (3 : Fin 6) ≠ 4 from by decide,
    show (3 : Fin 6) ≠ 5 from by decide]

theorem mg_stepX (L : List ΓL) (Y : List ΓL) :
    markGap.run 1 ⟨3, L, x, Y⟩ = ⟨4, L, x, Y⟩ := by
  show markGap.step ⟨3, L, x, Y⟩ = _
  simp [TM.step, TM.halted, TM.move, markGap, show (3 : Fin 6) ≠ 4 from by decide,
    show (3 : Fin 6) ≠ 5 from by decide, show x ≠ w from by decide]

/-! ### 右行走 `w^j`（状态恒 1） -/

theorem mg_go_aux (n j : ℕ) (hj : j ≤ n) (M : List ΓL) (T : List ΓL) :
    markGap.run j ⟨1, M, w, List.replicate n w ++ T⟩
      = ⟨1, List.replicate j w ++ M, w, List.replicate (n - j) w ++ T⟩ := by
  induction j generalizing n M with
  | zero => rfl
  | succ m ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [rep_w_succ, show m + 1 = 1 + m by omega, TM.run_add,
      mg_stepW M w (List.replicate n' w ++ T)]
    rw [ih n' (by omega) (w :: M), show List.replicate m w ++ w :: M
      = List.replicate (m + 1) w ++ M from rep_w_cons m M]
    rw [show List.replicate (n' + 1 - (1 + m)) w = List.replicate (n' - m) w from by
      congr 1; omega]
    rw [show List.replicate (1 + m) w = List.replicate (m + 1) w from by congr 1; omega]

/-! ### 左行走 `w^j` 见 `x`（状态恒 3） -/

theorem mg_walk_aux (ℓ j : ℕ) (hj : j ≤ ℓ) (L : List ΓL) (Z : List ΓL) :
    markGap.run j ⟨3, List.replicate ℓ w ++ x :: L, w, Z⟩
      = ⟨3, List.replicate (ℓ - j) w ++ x :: L, w, List.replicate j w ++ Z⟩ := by
  induction j generalizing ℓ L Z with
  | zero => rfl
  | succ m ih =>
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
    rw [rep_w_succ, show m + 1 = 1 + m by omega, TM.run_add,
      mg_stepB w (List.replicate ℓ' w ++ x :: L) Z]
    rw [ih ℓ' (by omega) L (w :: Z),
      show List.replicate m w ++ w :: Z = List.replicate (m + 1) w ++ Z from rep_w_cons m Z]
    rw [show List.replicate (ℓ' + 1 - (1 + m)) w = List.replicate (ℓ' - m) w from by
      congr 1; omega]
    rw [show List.replicate (1 + m) w = List.replicate (m + 1) w from by congr 1; omega]

/-! ### 主定理 -/

/-- **造缝（主定理）**：缝 `w^(ν+1)`（读头在第一格）就地变成 `x w^(ν-1) s`。步数 `2ν+3`。 -/
theorem markGap_run (ν : ℕ) (hν : 1 ≤ ν) (L : List ΓL) (c : ΓL) (R : List ΓL) (hc : c ≠ w) :
    markGap.run (2 * ν + 3) ⟨0, L, w, List.replicate ν w ++ c :: R⟩
      = ⟨4, L, x, List.replicate (ν - 1) w ++ s :: c :: R⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, ν = n + 1 := ⟨ν - 1, by omega⟩
  rw [rep_w_succ n (c :: R)]
  rw [show 2 * (n + 1) + 3 = 1 + (n + (1 + (1 + (n + 2)))) by omega]
  rw [TM.run_add, mg_step0 L w (List.replicate n w ++ c :: R)]
  rw [TM.run_add, mg_go_aux n n (le_refl n) (x :: L) (c :: R)]
  rw [show List.replicate (n - n) w ++ c :: R = c :: R from by rw [Nat.sub_self]; rfl]
  rw [TM.run_add, mg_stepW (List.replicate n w ++ x :: L) c R]
  rw [TM.run_add, mg_stepN w (List.replicate n w ++ x :: L) c R hc]
  rw [show n + 1 - 1 = n from by omega]
  rcases n with _ | k
  · -- 缝只有 `x s` 两格
    rw [show List.replicate 0 w ++ x :: L = x :: L from rfl]
    rw [show 0 + 2 = 1 + (0 + 1) by omega]
    rw [TM.run_add, mg_stepS x L (c :: R)]
    rw [show List.replicate 0 w ++ s :: c :: R = s :: c :: R from rfl]
    show markGap.run 1 ⟨3, L, x, s :: c :: R⟩ = ⟨4, L, x, s :: c :: R⟩
    exact mg_stepX L (s :: c :: R)
  · rw [show List.replicate (k + 1) w ++ x :: L = w :: (List.replicate k w ++ x :: L)
      from rep_w_succ k (x :: L)]
    rw [show k + 1 + 2 = 1 + (k + (1 + 1)) by omega]
    rw [TM.run_add, mg_stepS w (List.replicate k w ++ x :: L) (c :: R)]
    rw [TM.run_add, mg_walk_aux k k (le_refl k) L (s :: c :: R)]
    rw [show k - k = 0 from by omega]
    rw [show List.replicate 0 w ++ x :: L = x :: L from rfl]
    rw [TM.run_add, mg_stepB x L (List.replicate k w ++ s :: c :: R)]
    rw [← rep_w_succ k (s :: c :: R)]
    exact mg_stepX L (List.replicate (k + 1) w ++ s :: c :: R)


/-! ## 2. `unmarkGap`：`x w^p s` → `w^(p+2)`（`markGap` 的逆） -/

/-- 0：把 `x` 写成 `y` 右行；1：右行走 `w` 到 `s`；2：左行走 `w` 见 `y` 写回 `w` 接受。 -/
def unmarkGap : TM (Fin 5) ΓL where
  start := 0
  accept := 3
  reject := 4
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      (if g = x then (1, y, Dir.right) else (4, g, Dir.stay))
    else if q = 1 then
      (if g = w then (1, w, Dir.right)
       else if g = s then (2, w, Dir.left) else (4, g, Dir.stay))
    else if q = 2 then
      (if g = w then (2, w, Dir.left)
       else if g = y then (3, w, Dir.stay) else (4, g, Dir.stay))
    else (q, g, Dir.stay)

theorem um_start : unmarkGap.start = (0 : Fin 5) := rfl
theorem um_accept : unmarkGap.accept = (3 : Fin 5) := rfl
theorem um_reject : unmarkGap.reject = (4 : Fin 5) := rfl

theorem um_step0 (L : List ΓL) (b : ΓL) (Y : List ΓL) :
    unmarkGap.run 1 ⟨0, L, x, b :: Y⟩ = ⟨1, y :: L, b, Y⟩ := by
  show unmarkGap.step ⟨0, L, x, b :: Y⟩ = _
  simp [TM.step, TM.halted, TM.move, unmarkGap, show (0 : Fin 5) ≠ 3 from by decide,
    show (0 : Fin 5) ≠ 4 from by decide]

theorem um_stepW (L : List ΓL) (b : ΓL) (Y : List ΓL) :
    unmarkGap.run 1 ⟨1, L, w, b :: Y⟩ = ⟨1, w :: L, b, Y⟩ := by
  show unmarkGap.step ⟨1, L, w, b :: Y⟩ = _
  simp [TM.step, TM.halted, TM.move, unmarkGap, show (1 : Fin 5) ≠ 3 from by decide,
    show (1 : Fin 5) ≠ 4 from by decide]

theorem um_stepS (b : ΓL) (L : List ΓL) (Y : List ΓL) :
    unmarkGap.run 1 ⟨1, b :: L, s, Y⟩ = ⟨2, L, b, w :: Y⟩ := by
  show unmarkGap.step ⟨1, b :: L, s, Y⟩ = _
  simp [TM.step, TM.halted, TM.move, unmarkGap, show (1 : Fin 5) ≠ 3 from by decide,
    show (1 : Fin 5) ≠ 4 from by decide, show s ≠ w from by decide]

theorem um_stepB (b : ΓL) (L : List ΓL) (Y : List ΓL) :
    unmarkGap.run 1 ⟨2, b :: L, w, Y⟩ = ⟨2, L, b, w :: Y⟩ := by
  show unmarkGap.step ⟨2, b :: L, w, Y⟩ = _
  simp [TM.step, TM.halted, TM.move, unmarkGap, show (2 : Fin 5) ≠ 3 from by decide,
    show (2 : Fin 5) ≠ 4 from by decide]

theorem um_stepY (L : List ΓL) (Y : List ΓL) :
    unmarkGap.run 1 ⟨2, L, y, Y⟩ = ⟨3, L, w, Y⟩ := by
  show unmarkGap.step ⟨2, L, y, Y⟩ = _
  simp [TM.step, TM.halted, TM.move, unmarkGap, show (2 : Fin 5) ≠ 3 from by decide,
    show (2 : Fin 5) ≠ 4 from by decide, show y ≠ w from by decide]

theorem um_go_aux (n j : ℕ) (hj : j ≤ n) (M : List ΓL) (T : List ΓL) :
    unmarkGap.run j ⟨1, M, w, List.replicate n w ++ T⟩
      = ⟨1, List.replicate j w ++ M, w, List.replicate (n - j) w ++ T⟩ := by
  induction j generalizing n M with
  | zero => rfl
  | succ m ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [rep_w_succ, show m + 1 = 1 + m by omega, TM.run_add,
      um_stepW M w (List.replicate n' w ++ T)]
    rw [ih n' (by omega) (w :: M), show List.replicate m w ++ w :: M
      = List.replicate (m + 1) w ++ M from rep_w_cons m M]
    rw [show List.replicate (n' + 1 - (1 + m)) w = List.replicate (n' - m) w from by
      congr 1; omega]
    rw [show List.replicate (1 + m) w = List.replicate (m + 1) w from by congr 1; omega]

theorem um_back_aux (m j : ℕ) (hj : j ≤ m) (L : List ΓL) (Z : List ΓL) :
    unmarkGap.run j ⟨2, List.replicate m w ++ y :: L, w, Z⟩
      = ⟨2, List.replicate (m - j) w ++ y :: L, w, List.replicate j w ++ Z⟩ := by
  induction j generalizing m L Z with
  | zero => rfl
  | succ r ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [rep_w_succ, show r + 1 = 1 + r by omega, TM.run_add,
      um_stepB w (List.replicate m' w ++ y :: L) Z]
    rw [ih m' (by omega) L (w :: Z)]
    rw [show List.replicate r w ++ w :: Z = List.replicate (r + 1) w ++ Z from rep_w_cons r Z]
    rw [show List.replicate (m' + 1 - (1 + r)) w = List.replicate (m' - r) w from by
      congr 1; omega]
    rw [show List.replicate (1 + r) w = List.replicate (r + 1) w from by congr 1; omega]

/-- **拆缝（主定理）**：`x w^(ν-1) s` 还原成 `w^(ν+1)`，读头回到缝第一格。步数 `2ν+1`。 -/
theorem unmarkGap_run (ν : ℕ) (hν : 1 ≤ ν) (L : List ΓL) (c : ΓL) (R : List ΓL) :
    unmarkGap.run (2 * ν + 1) ⟨0, L, x, List.replicate (ν - 1) w ++ s :: c :: R⟩
      = ⟨3, L, w, List.replicate ν w ++ c :: R⟩ := by
  obtain ⟨p, rfl⟩ : ∃ p, ν = p + 1 := ⟨ν - 1, by omega⟩
  rcases p with _ | k
  · -- 退化：缝只有 `x s` 两格
    rw [show List.replicate (0 + 1 - 1) w ++ s :: c :: R = s :: c :: R from rfl]
    rw [show 2 * (0 + 1) + 1 = 1 + (1 + 1) by omega]
    rw [TM.run_add, um_step0 L s (c :: R)]
    rw [TM.run_add, um_stepS y L (c :: R)]
    exact um_stepY L (w :: c :: R)
  · rw [show k + 1 + 1 - 1 = k + 1 by omega]
    rw [show 2 * (k + 1 + 1) + 1 = 1 + (k + (1 + (1 + (k + (1 + 1))))) by omega]
    rw [TM.run_add, rep_w_succ k (s :: c :: R),
      um_step0 L w (List.replicate k w ++ s :: c :: R)]
    rw [TM.run_add, um_go_aux k k (le_refl k) (y :: L) (s :: c :: R)]
    rw [show k - k = 0 from by omega,
      show List.replicate 0 w ++ s :: c :: R = s :: c :: R from rfl]
    rw [TM.run_add, um_stepW (List.replicate k w ++ y :: L) s (c :: R)]
    rw [TM.run_add, um_stepS w (List.replicate k w ++ y :: L) (c :: R)]
    rw [TM.run_add, um_back_aux k k (le_refl k) L (w :: c :: R)]
    rw [show k - k = 0 from by omega,
      show List.replicate 0 w ++ y :: L = y :: L from rfl]
    rw [TM.run_add, um_stepB y L (List.replicate k w ++ w :: c :: R)]
    rw [um_stepY L (w :: (List.replicate k w ++ w :: c :: R))]
    rw [← rep_w_succ k (w :: c :: R), rep_w_cons (k + 1) (c :: R)]

/-- **往返（摆过去再摆回来）**：`markGap` 的出口带子（`L | x | w^(ν-1) s c…`）正是
`unmarkGap` 的入口；把状态号换成 `unmarkGap.start` 再跑 `2ν+1` 步，带子逐字回到原样
（读头也回到缝第一格），只是状态停在 `unmarkGap.accept`。 -/
theorem mark_unmark (ν : ℕ) (hν : 1 ≤ ν) (L : List ΓL) (c : ΓL) (R : List ΓL) (hc : c ≠ w) :
    ∃ cf : Cfg (Fin 6) ΓL,
      markGap.run (2 * ν + 3) ⟨0, L, w, List.replicate ν w ++ c :: R⟩ = cf
      ∧ unmarkGap.run (2 * ν + 1) ⟨0, cf.left, cf.head, cf.right⟩
          = ⟨3, L, w, List.replicate ν w ++ c :: R⟩ := by
  refine ⟨⟨4, L, x, List.replicate (ν - 1) w ++ s :: c :: R⟩, markGap_run ν hν L c R hc, ?_⟩
  exact unmarkGap_run ν hν L c R

/-! ## 3. 接到 `fillGap` / `carry3` 上（缺件 B 的落点） -/

/-- **把查询抄进缝（缺件 B）**：`markGap` 的出口带子正是 `GapFill.fillGap`（= `copyRun`）的入口，
所以「缝 `w^(ν+1)` + 源段 `encU k`」一步到位变成「缝里右贴 `s` 出现一份 `o^(k+1)`」。
（`hk : k + 2 ≤ ν - 1` 是 `copyRun` 要的 `pad ≥ k+2`，`pad = ν-1`。） -/
theorem fillFromGap_run (ν k : ℕ) (hν : 1 ≤ ν) (hk : k + 2 ≤ ν - 1) (L : List ΓL) (R : List ΓL) :
    GapFill.fillGap.run ((k + 1) * (2 * (ν - 1) + 8) + ((ν - 1) + 2 * k + 8))
      ⟨0,
        (markGap.run (2 * ν + 3)
          ⟨0, L, w, List.replicate ν w ++ (o :: (List.replicate k o ++ z :: R))⟩).left,
        (markGap.run (2 * ν + 3)
          ⟨0, L, w, List.replicate ν w ++ (o :: (List.replicate k o ++ z :: R))⟩).head,
        (markGap.run (2 * ν + 3)
          ⟨0, L, w, List.replicate ν w ++ (o :: (List.replicate k o ++ z :: R))⟩).right⟩
      = ⟨8, List.replicate (k + 1) o
            ++ (s :: (List.replicate (ν - 1 - (k + 1)) w
              ++ (x :: (List.replicate (k + 1) o ++ L)))), z, R⟩ := by
  have h := markGap_run ν hν L o (List.replicate k o ++ z :: R) (by decide)
  rw [h]
  exact GapFill.fillGap_run k (ν - 1) L R hk

/-- **三段都摆好之后 `carry3` 直接吃**：`Carry.carry3In` 的入口就是
三个 `markGap` 出口（`x w^pad s 段`）首尾相接，`pad = ν-1`。 -/
theorem carry3_from_marks (pad : ℕ) (k1 k2 k3 : ℕ) (L : List ΓL) (R : List ΓL)
    (h1 : k1 + 2 ≤ pad) (h2 : k2 + 2 ≤ pad) (h3 : k3 + 2 ≤ pad) :
    Carry.carry3.run (Carry.carry3steps pad k1 k2 k3) (Carry.carry3In pad k1 k2 k3 L R)
        = Carry.carry3Out pad k1 k2 k3 L R
      ∧ ∀ i < Carry.carry3steps pad k1 k2 k3,
          (Carry.carry3.run i (Carry.carry3In pad k1 k2 k3 L R)).state ≠ Carry.carry3.accept
          ∧ (Carry.carry3.run i (Carry.carry3In pad k1 k2 k3 L R)).state ≠ Carry.carry3.reject :=
  Carry.carry3_run pad k1 k2 k3 L R h1 h2 h3

#print axioms PvsNP.GapAdapt.fillFromGap_run
#print axioms PvsNP.GapAdapt.carry3_from_marks

/-! ## 4. 具体验算（`decide` 真跑，不套定理） -/

-- 缝 `w w w`（ν=2）：`7` 步 → `x w s`
example : markGap.run 7 ⟨(0 : Fin 6), [], w, [w, w, o]⟩
    = ⟨(4 : Fin 6), [], x, [w, s, o]⟩ := by decide

-- 回头：`5` 步 → `w w w`
example : unmarkGap.run 5 ⟨(0 : Fin 5), [], x, [w, s, o]⟩
    = ⟨(3 : Fin 5), [], w, [w, w, o]⟩ := by decide

-- 缝 `w w w w o`（ν=3）：`9` 步 → `x w w s o`
example : markGap.run 9 ⟨(0 : Fin 6), [], w, [w, w, w, o]⟩
    = ⟨(4 : Fin 6), [], x, [w, w, s, o]⟩ := by decide

#print axioms PvsNP.GapAdapt.markGap_run
#print axioms PvsNP.GapAdapt.unmarkGap_run
#print axioms PvsNP.GapAdapt.mark_unmark

end GapAdapt
end PvsNP
