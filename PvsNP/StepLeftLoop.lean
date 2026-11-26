import PvsNP.StepLeftEnd
import PvsNP.StepOneStep

/-!
# T3 左向 · 把一整趟套成循环（`leftStep` 接自己）

`NOTES_T3_leftloop.md` 的 `#eval` 结论：`leftStep` 出口的**带子**与下一趟 `navL` 的入口带子
**逐字相等**，但要按「左移一格」重新对齐参数：

```
(A', a, z0, B)  --一轮-->  (A'[:-1], k, A' 最后一个, (a,false) :: B)
```

（`B` = 头格右边、旧头之后的那些格子；`A'` 非空是关键前提。第一轮 `B = [(v,false)]`。）

本文件把这件事做成定理：

* `leftRestB` / `leftRestB_ne_s` / `leftRestB_ne_x` —— 写段跨的 `Rest` 尾部一般化
* `rev_leftRestB` / `rev_leftCells_split` / `rev_leftCells_fourB` —— 反写形状
* `navLOutB_split` —— `navL` 出口左文拆成 `o^(z0+1) ++ g :: L1`（`g ≠ o`）
* `leftRoundB_run` / `leftRoundB_safe` —— 整趟（`navL ▸ munch ▸ copyRun`）在 `B` 尾部下照样跑
* `leftRoundOut_left_formB` —— 整趟出口左文 = 五台机入口形状（`A' ++ [(k,t),(a,f)] ++ B` 版）
* `loopIn` / `loopOut` / `loopStep_run` / `loopStep_safe` —— **一轮：`loopIn → loopOut`**，
  `loopOut` 的带子就是下一轮 `loopIn` 的带子（`loopNext` 逐字给出对齐）

判据：零 sorry / 零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace StepLeftLoop

open PvsNP Lookup Lookup.CfgCodec StepBFinal StepLeftWrite StepB
open PvsNP.StepLeftSeam StepLeftEnd
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000

/-! ## 1. `Rest` 尾部一般化 -/

/-- 写段要跨过的 `Rest`（尾部 `B` 任意）：旧头格 + 其后所有格。 -/
def leftRestB (W a : ℕ) (B : List (ℕ × Bool)) : List ΓL :=
  List.replicate (a + 1) o ++ z :: (List.replicate (W - (a + 2)) w ++ encCellsW W B)

/-- `leftRestB` 长 `W * (1 + |B|)`。 -/
theorem leftRestB_length (W a : ℕ) (B : List (ℕ × Bool)) (ha : a + 2 ≤ W)
    (hBW : ∀ p ∈ B, p.1 + 2 ≤ W) :
    (leftRestB W a B).length = W * (1 + B.length) := by
  have hlen := StepPhase.encCellsW_length W B hBW
  have h1 : W - (a + 2) + (a + 2) = W := Nat.sub_add_cancel ha
  simp only [leftRestB, List.length_append, List.length_cons, List.length_replicate, hlen]
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm B.length W]
  omega

/-- `leftRestB` 里没有 `s`。 -/
theorem leftRestB_ne_s (W a : ℕ) (B : List (ℕ × Bool)) :
    ∀ c ∈ leftRestB W a B, c ≠ s := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · rw [(List.mem_replicate.mp h1).2]; decide
  · rcases List.mem_cons.mp h2 with rfl | h3
    · decide
    · rcases List.mem_append.mp h3 with h4 | h5
      · rw [(List.mem_replicate.mp h4).2]; decide
      · exact encCellsW_ne_s W B c h5

/-- `B` 全 `false` ⇒ `encCellsW W B` 里没有 `x`。 -/
theorem encCellsW_ne_x_false (W : ℕ) :
    ∀ (vs : List (ℕ × Bool)), (∀ p ∈ vs, p.2 = false) → ∀ c ∈ encCellsW W vs, c ≠ x
  | [], _, c, hc => by simp [encCellsW] at hc
  | (v, b) :: vs, hv, c, hc => by
    rw [encCellsW] at hc
    rcases List.mem_append.mp hc with h | h
    · have hb : b = false := hv (v, b) (by simp)
      rw [hb] at h
      exact StepLeftSeam.encCellW_ne_x W v c h
    · exact encCellsW_ne_x_false W vs (fun p hp => hv p (List.mem_cons_of_mem _ hp)) c h

/-- `leftRestB` 里没有 `x`（`B` 全 `false`）。 -/
theorem leftRestB_ne_x (W a : ℕ) (B : List (ℕ × Bool)) (hf : ∀ p ∈ B, p.2 = false) :
    ∀ c ∈ leftRestB W a B, c ≠ x := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · rw [(List.mem_replicate.mp h1).2]; decide
  · rcases List.mem_cons.mp h2 with rfl | h3
    · decide
    · rcases List.mem_append.mp h3 with h4 | h5
      · rw [(List.mem_replicate.mp h4).2]; decide
      · exact encCellsW_ne_x_false W B hf c h5

/-- **`leftRestB` 倒过来**：`(encCellsW W B).rev ++ (encCellW W a).rev`。 -/
theorem rev_leftRestB (W a : ℕ) (B : List (ℕ × Bool)) :
    (leftRestB W a B).reverse = (encCellsW W B).reverse ++ (encCellW W a).reverse := by
  simp only [leftRestB, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    rev_encCellW, List.append_assoc, List.singleton_append]

/-! ## 2. 反向格子表：`(leftCells W m (A ++ B)).rev` -/

/-- `leftCells` 拆尾：`(leftCells W m (A ++ B)).rev = (encCellsW W B).rev ++ (encCellsW W A).rev
++ (encCellW W m).rev`。 -/
theorem rev_leftCells_split (W m : ℕ) (A B : List (ℕ × Bool)) :
    (leftCells W m (A ++ B)).reverse
      = (encCellsW W B).reverse
        ++ ((encCellsW W A).reverse ++ (encCellW W m).reverse) := by
  rw [leftCells_eq, StepPhase.encCellsW_append, List.reverse_append, List.reverse_append]
  simp only [List.append_assoc]

/-- 四格串倒写（`B` 版）：`[(k,t),(a,f)] ++ B`。 -/
theorem rev_leftCells_fourB (W m k a : ℕ) (A' B : List (ℕ × Bool)) :
    (leftCells W m (A' ++ (k, true) :: (a, false) :: B)).reverse
      = (encCellsW W B).reverse ++ ((encCellW W a).reverse
        ++ ((encHeadW W k).reverse
          ++ ((encCellsW W A').reverse ++ (encCellW W m).reverse))) := by
  rw [rev_leftCells_split]
  simp only [encCellsW, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, ite_true, Bool.false_eq_true, ite_false,
    List.append_assoc, List.singleton_append]

/-! ## 3. `navL` 出口左文的拆分（`∃ g L1`） -/

/-- 单个定宽格倒写后，第一个符号不是 `o`（是 `w` 或 `z`）。 -/
theorem rev_cell_head (W v : ℕ) (T : List ΓL) :
    ∃ g L1, (encCellW W v).reverse ++ T = g :: L1 ∧ g ≠ o := by
  have h0 : (encCellW W v).reverse ++ T
      = List.replicate (W - (v + 2)) w ++ (z :: (List.replicate (v + 1) o ++ T)) := by
    rw [rev_encCellW, List.append_assoc, List.cons_append]
  rw [h0]
  cases h : W - (v + 2) with
  | zero =>
    exact ⟨z, List.replicate (v + 1) o ++ T,
      by rw [List.replicate_zero, List.nil_append], by decide⟩
  | succ n =>
    exact ⟨w, List.replicate n w ++ (z :: (List.replicate (v + 1) o ++ T)),
      by rw [List.replicate_succ]; rfl, by decide⟩

/-- 格子串倒写后，第一个符号不是 `o`（`A'` 全 `false`）。 -/
theorem rev_cells_head_aux (W : ℕ) :
    ∀ (A' : List (ℕ × Bool)), (∀ p ∈ A', p.2 = false) →
      ∀ (T : List ΓL) (g : ΓL) (L1 : List ΓL), T = g :: L1 → g ≠ o →
        ∃ g' L1', (encCellsW W A').reverse ++ T = g' :: L1' ∧ g' ≠ o
  | [], _, T, g, L1, hT, hg => ⟨g, L1, hT, hg⟩
  | (v, b) :: cs, hA, T, g, L1, hT, hg => by
    have hb : b = false := hA (v, b) (by simp)
    obtain ⟨g₁, L1₁, h1, hg1⟩ := rev_cell_head W v T
    obtain ⟨g₂, L1₂, h2, hg2⟩ :=
      rev_cells_head_aux W cs (fun p hp => hA p (List.mem_cons_of_mem _ hp)) (g₁ :: L1₁) g₁ L1₁
        rfl hg1
    refine ⟨g₂, L1₂, ?_, hg2⟩
    simp only [encCellsW, hb, Bool.false_eq_true, ite_false]
    rw [List.reverse_append, List.append_assoc, h1, h2]

/-- **`navL` 出口左文拆分**：`o^(z0+1) ++ g :: L1`，`g ≠ o`。 -/
theorem navLOutB_split (W q m a z0 k : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hA : ∀ p ∈ A', p.2 = false) :
    ∃ g L1, (navLOutB W q m a z0 k A' B L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1 ∧ g ≠ o := by
  obtain ⟨g₀, L1₀, h0, hg₀⟩ := rev_cell_head W m
    (s :: (List.replicate (W - (q + 2)) w ++ (z :: (List.replicate (q + 1) x ++ (s :: L)))))
  obtain ⟨g, L1, h1, hg⟩ := rev_cells_head_aux W A' hA (g₀ :: L1₀) g₀ L1₀ rfl hg₀
  exact ⟨g, L1, by rw [navLOutB, h0, h1], hg⟩

/-! ## 4. 整趟（`navL ▸ munch ▸ copyRun`）在 `B` 尾部下 -/

/-- 整趟的入口（带子 = `navLInB`，状态裹一层 `Sum.inl`）。 -/
def leftRoundInB (W q m k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg (QnavL ⊕ (Fin 5 ⊕ Fin 10)) ΓL :=
  ⟨Sum.inl (navLInB W q m k a z0 A' B L R6).state,
    (navLInB W q m k a z0 A' B L R6).left,
    (navLInB W q m k a z0 A' B L R6).head,
    (navLInB W q m k a z0 A' B L R6).right⟩

/-- `navLOutB` 出口左文的 `g :: L1` 展开。 -/
theorem navLOutB_tail_form (W q m a z0 k : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hsplit : (navLOutB W q m a z0 k A' B L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1) :
    g :: L1 = (encCellsW W A').reverse ++ ((encCellW W m).reverse
      ++ (s :: (List.replicate (W - (q + 2)) w
        ++ (z :: (List.replicate (q + 1) x ++ (s :: L)))))) := by
  simp only [navLOutB] at hsplit
  exact List.append_cancel_left hsplit.symm

theorem leftRoundB_run_aux (W q m k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (ha : a + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false)
    (hAW : ∀ p ∈ A' ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hBf : ∀ p ∈ B, p.2 = false)
    (hk : k + 3 ≤ W)
    (hsplit : (navLOutB W q m a z0 k A' B L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1)
    (hg : g ≠ o) :
    leftRound.run (navLsteps W a z0 A' + 1
        + leftMstep W z0 (k + 1) (leftRestB W a B).length)
        (leftRoundInB W q m k a z0 A' B L R6)
        = leftRoundOut W (k + 1) (leftRestB W a B) L1 R6 g
      ∧ ∀ i < navLsteps W a z0 A' + 1
          + leftMstep W z0 (k + 1) (leftRestB W a B).length,
          (leftRound.run i (leftRoundInB W q m k a z0 A' B L R6)).state ≠ leftRound.accept
          ∧ (leftRound.run i (leftRoundInB W q m k a z0 A' B L R6)).state ≠ leftRound.reject := by
  have hnav := navL_runB W q m k a z0 A' B L R6 hq hm hAW hz0 hA
  have hnavS := navL_runB_state W q m k a z0 A' B L R6 hq hm hAW hz0 hA
  have hout : navLOutB W q m a z0 k A' B L R6
      = ⟨Sum.inr (Sum.inr (2 : Fin 4)), List.replicate (z0 + 1) o ++ g :: L1, x,
          List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o
            ++ z :: (List.replicate (W - (a + 2)) w ++ (encCellsW W B
              ++ s :: (List.replicate (k + 1) o ++ z :: R6))))⟩ := by
    have hl : (navLOutB W q m a z0 k A' B L R6).left
        = List.replicate (z0 + 1) o ++ g :: L1 := hsplit
    simp only [navLOutB] at hl ⊢
    rw [hl]
  have hmain := copyRunL_run W (k + 1) z0 (leftRestB W a B) L1 R6 g hg
    (leftRestB_ne_s W a B) (leftRestB_ne_x W a B hBf) hz0 (by omega) (by omega)
  have hmainS := copyRunL_run_state W (k + 1) z0 (leftRestB W a B) L1 R6 g hg
    (leftRestB_ne_s W a B) (leftRestB_ne_x W a B hBf) hz0 (by omega) (by omega)
  have hR : List.replicate (W - (z0 + 2)) w ++ leftRestB W a B
        ++ s :: (List.replicate (k + 1) o ++ z :: R6)
      = List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o
          ++ z :: (List.replicate (W - (a + 2)) w ++ (encCellsW W B
            ++ s :: (List.replicate (k + 1) o ++ z :: R6)))) := by
    simp only [leftRestB, List.append_assoc, List.cons_append]
  rw [hR] at hmain
  have hmainL : copyRunL.run (leftMstep W z0 (k + 1) (leftRestB W a B).length)
      ⟨Sum.inl (0 : Fin 5), List.replicate (z0 + 1) o ++ g :: L1, x,
        List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o
          ++ z :: (List.replicate (W - (a + 2)) w ++ (encCellsW W B
            ++ s :: (List.replicate (k + 1) o ++ z :: R6))))⟩
      = leftWriteOut W (k + 1) (leftRestB W a B) L1 R6 g := by
    simpa only [leftWriteOut, leftMstep, List.append_assoc, List.cons_append] using hmain
  rw [hR] at hmainS
  have hseq := Search5Run.seq_round navL copyRunL rfl (navLInB W q m k a z0 A' B L R6)
    (navLsteps W a z0 A')
    ⟨Sum.inr (Sum.inr (2 : Fin 4)), List.replicate (z0 + 1) o ++ g :: L1, x,
      List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o
        ++ z :: (List.replicate (W - (a + 2)) w ++ (encCellsW W B
          ++ s :: (List.replicate (k + 1) o ++ z :: R6))))⟩
    (hnav.trans hout) hnavS (by rfl)
    (leftMstep W z0 (k + 1) (leftRestB W a B).length)
    (leftWriteOut W (k + 1) (leftRestB W a B) L1 R6 g)
    hmainL hmainS
  simp only [leftRound, leftRoundInB, leftWriteOut, leftRoundOut] at hseq ⊢
  exact hseq

/-- **整趟（`B` 版）**：run 等式。 -/
theorem leftRoundB_run (W q m k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (ha : a + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false)
    (hAW : ∀ p ∈ A' ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hBf : ∀ p ∈ B, p.2 = false)
    (hk : k + 3 ≤ W)
    (hsplit : (navLOutB W q m a z0 k A' B L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1)
    (hg : g ≠ o) :
    leftRound.run (navLsteps W a z0 A' + 1
        + leftMstep W z0 (k + 1) (leftRestB W a B).length)
        (leftRoundInB W q m k a z0 A' B L R6)
      = leftRoundOut W (k + 1) (leftRestB W a B) L1 R6 g :=
  (leftRoundB_run_aux W q m k a z0 A' B L R6 g L1 hq hm ha hz0 hA hAW hBf hk hsplit hg).1

/-- **整趟（`B` 版）**：全程不停机。 -/
theorem leftRoundB_safe (W q m k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (ha : a + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false)
    (hAW : ∀ p ∈ A' ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hBf : ∀ p ∈ B, p.2 = false)
    (hk : k + 3 ≤ W)
    (hsplit : (navLOutB W q m a z0 k A' B L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1)
    (hg : g ≠ o) :
    ∀ i < navLsteps W a z0 A' + 1
        + leftMstep W z0 (k + 1) (leftRestB W a B).length,
        (leftRound.run i (leftRoundInB W q m k a z0 A' B L R6)).state ≠ leftRound.accept
        ∧ (leftRound.run i (leftRoundInB W q m k a z0 A' B L R6)).state ≠ leftRound.reject :=
  (leftRoundB_run_aux W q m k a z0 A' B L R6 g L1 hq hm ha hz0 hA hAW hBf hk hsplit hg).2

/-! ## 5. 整趟出口左文 = 五台机入口形状（`B` 版） -/

theorem leftRoundOut_left_formB (W q m k a z0 : ℕ) (A' B : List (ℕ × Bool))
    (L R6 : List ΓL) (g : ΓL) (L1 : List ΓL)
    (hk : k + 1 = m)
    (hgl : g :: L1
      = (encCellsW W A').reverse ++ ((encCellW W m).reverse
          ++ (s :: (List.replicate (W - (q + 2)) w
            ++ (z :: (List.replicate (q + 1) x ++ (s :: L))))))) :
    (leftRoundOut W m (leftRestB W a B) L1 R6 g).left
      = List.replicate m o ++ (s :: ((leftCells W m (A' ++ (k, true) :: (a, false) :: B)).reverse
          ++ (s :: ((swC0 W q).reverse ++ (s :: L))))) := by
  have hk1 : k + 2 = m + 1 := by omega
  have hfill : W - (k + 2) = W - 1 - m := by rw [hk1, Nat.sub_sub, Nat.add_comm]
  have hkrep : List.replicate (k + 1) o = List.replicate m o := by rw [hk]
  have hZ : List.replicate (W - (q + 2)) w
      ++ (z :: (List.replicate (q + 1) x ++ (s :: L))) = (swC0 W q).reverse ++ (s :: L) := by
    simp [swC0]
  rw [leftRoundOut]
  rw [List.reverse_append, rev_leftRestB, hgl, hZ, rev_leftCells_fourB, rev_encCellW, rev_encHeadW,
    hfill, hkrep]
  simp only [List.reverse_replicate, List.cons_append, List.append_assoc]

/-! ## 6. 一轮：`loopIn → loopOut`，`loopOut` 的带子 = 下一轮 `loopIn` 的带子 -/

/-- 一轮的入口：带子是 `navLInB` 形状

```
o^(k+1) z w^(W-(k+3)) s | (k+1,f) | A' | (z0,f) | (a,t) | B | s o^(k+1) z R6
```

（`loopIn_tape` 给出它与 `leftNextIn` 的逐字关系）。 -/
def loopIn (W k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg ((QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest) ΓL :=
  let c := leftRoundInB W (k + 1) (k + 1) k a z0 A' B L R6
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

/-- 一轮的出口：带子是**下一轮的入口形状**（`(k,t)` 顶上旧头位、旧头降级进尾部 `B`）。

```
o^(k+1) z w^(W-(k+3)) s | (k+1,f) | A' | (k,t) | (a,f) | B | s o^(k+1) z R6
```
 -/
def loopOut (W k a : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg ((QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest) ΓL :=
  let c := liftR (liftR (liftR (liftR
    (midF_L W (k + 1) (A' ++ (k, true) :: (a, false) :: B) L R6))))
  ⟨Sum.inr c.state, c.left, c.head, c.right⟩

/-- `loopOut` 的带子 = `leftNextIn` 的带子。 -/
theorem loopOut_tape (W k a : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL) :
    (loopOut W k a A' B L R6).left
        = (leftNextIn W (k + 1) (A' ++ (k, true) :: (a, false) :: B) L R6).left
      ∧ (loopOut W k a A' B L R6).head
        = (leftNextIn W (k + 1) (A' ++ (k, true) :: (a, false) :: B) L R6).head
      ∧ (loopOut W k a A' B L R6).right
        = (leftNextIn W (k + 1) (A' ++ (k, true) :: (a, false) :: B) L R6).right := by
  simp [loopOut, midF_L_eq_nextIn, liftR]

/-- `loopIn` 的带子 = `leftNextIn` 的带子（把格子表拆成 `A' ++ [(z0,f),(a,t)] ++ B`）。 -/
theorem loopIn_tape (W k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL) :
    (loopIn W k a z0 A' B L R6).left
        = (leftNextIn W (k + 1) (A' ++ (z0, false) :: (a, true) :: B) L R6).left
      ∧ (loopIn W k a z0 A' B L R6).head
        = (leftNextIn W (k + 1) (A' ++ (z0, false) :: (a, true) :: B) L R6).head
      ∧ (loopIn W k a z0 A' B L R6).right
        = (leftNextIn W (k + 1) (A' ++ (z0, false) :: (a, true) :: B) L R6).right := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [loopIn, leftRoundInB, navLInB, leftNextIn, encCfgW, encCellW, List.replicate_succ,
    List.tail_cons, List.cons_append, List.append_assoc]

/-- 一轮的步数。 -/
def loopSteps (W a z0 k : ℕ) (A' B : List (ℕ × Bool)) : ℕ :=
  navLsteps W a z0 A' + 1 + leftMstep W z0 (k + 1) (leftRestB W a B).length + 1
    + fiveSteps W (k + 1) (k + 1) (A' ++ (k, true) :: (a, false) :: B)

/-- **一轮跑完**：`loopIn → loopOut`（run 等式 + 全程不停机）。 -/
theorem loopStep_run_aux (W k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : k + 1 + 2 ≤ W) (hk4 : k + 4 ≤ W) (ha : a + 2 ≤ W) (hz0 : z0 + 2 ≤ W)
    (hA : ∀ p ∈ A', p.2 = false)
    (hAW : ∀ p ∈ A' ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hBf : ∀ p ∈ B, p.2 = false)
    (hAW5 : ∀ p ∈ A' ++ (k, true) :: (a, false) :: B, p.1 + 2 ≤ W) :
    leftStep.run (loopSteps W a z0 k A' B) (loopIn W k a z0 A' B L R6)
        = loopOut W k a A' B L R6
      ∧ ∀ i < loopSteps W a z0 k A' B,
          (leftStep.run i (loopIn W k a z0 A' B L R6)).state ≠ leftStep.accept
          ∧ (leftStep.run i (loopIn W k a z0 A' B L R6)).state ≠ leftStep.reject := by
  -- 尾巴
  obtain ⟨g, L1, hsplit, hg⟩ := navLOutB_split W (k + 1) (k + 1) a z0 k A' B L R6 hA
  have hround := leftRoundB_run W (k + 1) (k + 1) k a z0 A' B L R6 g L1
    (by omega) (by omega) ha hz0 hA hAW hBf (by omega) hsplit hg
  have hroundS := leftRoundB_safe W (k + 1) (k + 1) k a z0 A' B L R6 g L1
    (by omega) (by omega) ha hz0 hA hAW hBf (by omega) hsplit hg
  have hgl := navLOutB_tail_form W (k + 1) (k + 1) a z0 k A' B L R6 g L1 hsplit
  · -- `leftRoundOut` 的左文 = 五台机入口
    have hleft := leftRoundOut_left_formB W (k + 1) (k + 1) k a z0 A' B L R6 g L1 rfl hgl
    have h5 := fiveL_run W (k + 1) (k + 1) (A' ++ (k, true) :: (a, false) :: B) L R6
      (by omega) (by omega) hAW5
    have h5S := fiveL_safe W (k + 1) (k + 1) (A' ++ (k, true) :: (a, false) :: B) L R6
      (by omega) (by omega) hAW5
    have hstep : (leftRoundOut W (k + 1) (leftRestB W a B) L1 R6 g).state
        = leftRound.accept := rfl
    have h5' : fiveL.run (fiveSteps W (k + 1) (k + 1) (A' ++ (k, true) :: (a, false) :: B))
        ⟨fiveL.start, (leftRoundOut W (k + 1) (leftRestB W a B) L1 R6 g).left, z, R6⟩
        = liftR (liftR (liftR (liftR (midF_L W (k + 1)
            (A' ++ (k, true) :: (a, false) :: B) L R6)))) := by
      have hs : fiveL.start = Sum.inl (0 : Fin 5) := rfl
      rw [hs, hleft]
      exact h5
    have h5S' : ∀ i < fiveSteps W (k + 1) (k + 1) (A' ++ (k, true) :: (a, false) :: B),
        (fiveL.run i ⟨fiveL.start,
          (leftRoundOut W (k + 1) (leftRestB W a B) L1 R6 g).left, z, R6⟩).state
            ≠ fiveL.accept
        ∧ (fiveL.run i ⟨fiveL.start,
          (leftRoundOut W (k + 1) (leftRestB W a B) L1 R6 g).left, z, R6⟩).state
            ≠ fiveL.reject := by
      intro i hi
      have hs : fiveL.start = Sum.inl (0 : Fin 5) := rfl
      rw [hs, hleft]
      exact h5S i hi
    obtain ⟨hmain, hsafe⟩ := seq_round leftRound fiveL rfl
      (leftRoundInB W (k + 1) (k + 1) k a z0 A' B L R6)
      (navLsteps W a z0 A' + 1 + leftMstep W z0 (k + 1) (leftRestB W a B).length)
      (leftRoundOut W (k + 1) (leftRestB W a B) L1 R6 g)
      hround hroundS hstep
      (fiveSteps W (k + 1) (k + 1) (A' ++ (k, true) :: (a, false) :: B))
      (liftR (liftR (liftR (liftR (midF_L W (k + 1)
        (A' ++ (k, true) :: (a, false) :: B) L R6)))))
      h5' h5S'
    constructor
    · rw [loopSteps]
      exact hmain
    · intro i hi
      rw [loopSteps] at hi
      exact hsafe i hi

/-- **一轮跑完（run 等式）**：`loopIn → loopOut`。 -/
theorem loopStep_run (W k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : k + 1 + 2 ≤ W) (hk4 : k + 4 ≤ W) (ha : a + 2 ≤ W) (hz0 : z0 + 2 ≤ W)
    (hA : ∀ p ∈ A', p.2 = false)
    (hAW : ∀ p ∈ A' ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hBf : ∀ p ∈ B, p.2 = false)
    (hAW5 : ∀ p ∈ A' ++ (k, true) :: (a, false) :: B, p.1 + 2 ≤ W) :
    leftStep.run (loopSteps W a z0 k A' B) (loopIn W k a z0 A' B L R6)
      = loopOut W k a A' B L R6 :=
  (loopStep_run_aux W k a z0 A' B L R6 hq hk4 ha hz0 hA hAW hBf hAW5).1

/-- **一轮全程不停机**。 -/
theorem loopStep_safe (W k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : k + 1 + 2 ≤ W) (hk4 : k + 4 ≤ W) (ha : a + 2 ≤ W) (hz0 : z0 + 2 ≤ W)
    (hA : ∀ p ∈ A', p.2 = false)
    (hAW : ∀ p ∈ A' ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hBf : ∀ p ∈ B, p.2 = false)
    (hAW5 : ∀ p ∈ A' ++ (k, true) :: (a, false) :: B, p.1 + 2 ≤ W) :
    ∀ i < loopSteps W a z0 k A' B,
      (leftStep.run i (loopIn W k a z0 A' B L R6)).state ≠ leftStep.accept
      ∧ (leftStep.run i (loopIn W k a z0 A' B L R6)).state ≠ leftStep.reject :=
  (loopStep_run_aux W k a z0 A' B L R6 hq hk4 ha hz0 hA hAW hBf hAW5).2

/-! ## 7. 接缝定理：出口带子 = 下一轮入口带子 -/

/-- **`loopOut → 下一轮 loopIn`（逐字）**：`A' = A'₂ ++ [(z0₂,false)]` 时，

```
(A', a, z0, B)  --->  (A'₂, k, z0₂, (a,false) :: B)
```

带子三件（左/头/右）逐字相等。这是「套成循环」的接缝本体。 -/
theorem loopNext (W k a z0 z02 : ℕ) (A' A2 B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hA' : A' = A2 ++ [(z02, false)]) :
    (loopOut W k a A' B L R6).left = (loopIn W k k z02 A2 ((a, false) :: B) L R6).left
      ∧ (loopOut W k a A' B L R6).head = (loopIn W k k z02 A2 ((a, false) :: B) L R6).head
      ∧ (loopOut W k a A' B L R6).right = (loopIn W k k z02 A2 ((a, false) :: B) L R6).right := by
  have h1 := loopOut_tape W k a A' B L R6
  have h2 := loopIn_tape W k k z02 A2 ((a, false) :: B) L R6
  refine ⟨?_, ?_, ?_⟩
  · rw [h1.1, h2.1, hA']
    rfl
  · rw [h1.2.1, h2.2.1, hA']
    rfl
  · rw [h1.2.2, h2.2.2, hA']
    simp only [List.append_assoc, List.singleton_append]

/-! ## 8. 两轮：把 `loopNext` 真接到 `loopStep_run` 上 -/

/-- 带子换状态（一轮之间复位到 `leftStep.start`，项目里这一步是 `TM.seq` 的交接）。 -/
def reset (c : Cfg ((QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest) ΓL) :
    Cfg ((QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest) ΓL :=
  ⟨leftStep.start, c.left, c.head, c.right⟩

/-- **两轮连跑**：第 1 轮的前提全部由第 2 轮沿用（`loopNext` 对齐），一步不多。 -/
theorem loop2_run (W k a z0 z02 : ℕ) (A' A2 B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : k + 3 ≤ W) (hk4 : k + 4 ≤ W) (ha : a + 2 ≤ W) (hz0 : z0 + 2 ≤ W)
    (hA' : A' = A2 ++ [(z02, false)])
    (hfA : ∀ p ∈ A', p.2 = false) (hfB : ∀ p ∈ B, p.2 = false)
    (hAWz : ∀ p ∈ A' ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hAW5 : ∀ p ∈ A' ++ (k, true) :: (a, false) :: B, p.1 + 2 ≤ W) :
    leftStep.run (loopSteps W k z02 k A2 ((a, false) :: B))
        (reset (leftStep.run (loopSteps W a z0 k A' B) (loopIn W k a z0 A' B L R6)))
      = loopOut W k k A2 ((a, false) :: B) L R6 := by
  -- 第 1 轮
  have h1 := loopStep_run W k a z0 A' B L R6 hq hk4 ha hz0 hfA
    (by simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hAWz) hfB
    (by simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hAW5)
  -- 接缝
  have h2 := loopNext W k a z0 z02 A' A2 B L R6 hA'
  -- 第 2 轮的前提
  have hz02 : z02 + 2 ≤ W := by
    apply hAWz (z02, false)
    rw [hA']
    exact List.mem_append_left _ (by simp)
  have hfA2 : ∀ p ∈ A2, p.2 = false := by
    intro p hp
    exact hfA p (by rw [hA']; exact List.mem_append_left _ hp)
  have hAW2 : ∀ p ∈ A2 ++ (k, true) :: ((a, false) :: B), p.1 + 2 ≤ W := by
    intro p hp
    apply hAW5 p
    rw [hA']
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    tauto
  have hfB2 : ∀ p ∈ (a, false) :: B, p.2 = false := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · rfl
    · exact hfB p h
  have hAW5b : ∀ p ∈ A2 ++ (k, true) :: (k, false) :: (a, false) :: B, p.1 + 2 ≤ W := by
    intro p hp
    simp only [List.mem_append, List.mem_cons, List.singleton_append] at hp
    rcases hp with h | rfl | rfl | rfl | h
    · exact hAW5 p (by rw [hA']; simp only [List.mem_append, List.mem_cons]; tauto)
    · omega
    · omega
    · exact ha
    · exact hAWz p (by simp only [List.mem_append, List.mem_cons]; tauto)
  -- 拼
  have h3 := loopStep_run W k k z02 A2 ((a, false) :: B) L R6 hq hk4 (by omega) hz02
    hfA2 hAW2 hfB2 (by simpa only [List.cons_append] using hAW5b)
  rw [h1]
  simp only [reset]
  rw [h2.1, h2.2.1, h2.2.2]
  exact h3


/-- **三轮连跑**（`|A'| = 2` 拆两层；这是 `k = 3` 的参数）。 -/
theorem loop3_run (W k a z0 z02 z03 : ℕ) (A' A2 A3 B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : k + 3 ≤ W) (hk4 : k + 4 ≤ W) (ha : a + 2 ≤ W) (hz0 : z0 + 2 ≤ W)
    (hA' : A' = A2 ++ [(z02, false)]) (hA2 : A2 = A3 ++ [(z03, false)])
    (hfA : ∀ p ∈ A', p.2 = false) (hfB : ∀ p ∈ B, p.2 = false)
    (hAWz : ∀ p ∈ A' ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hAW5 : ∀ p ∈ A' ++ (k, true) :: (a, false) :: B, p.1 + 2 ≤ W) :
    leftStep.run (loopSteps W k z03 k A3 ((k, false) :: (a, false) :: B))
        (reset (leftStep.run (loopSteps W k z02 k A2 ((a, false) :: B))
          (reset (leftStep.run (loopSteps W a z0 k A' B) (loopIn W k a z0 A' B L R6)))))
      = loopOut W k k A3 ((k, false) :: (a, false) :: B) L R6 := by
  have h12 := loop2_run W k a z0 z02 A' A2 B L R6 hq hk4 ha hz0 hA' hfA hfB hAWz hAW5
  -- 第 3 轮的前提
  have hfA2 : ∀ p ∈ A2, p.2 = false := by
    intro p hp
    exact hfA p (by rw [hA']; exact List.mem_append_left _ hp)
  have hfA3 : ∀ p ∈ A3, p.2 = false := by
    intro p hp
    exact hfA2 p (by rw [hA2]; exact List.mem_append_left _ hp)
  have hz03 : z03 + 2 ≤ W := by
    apply hAWz (z03, false)
    rw [hA', hA2]
    simp only [List.mem_append, List.mem_cons, List.singleton_append]
    tauto
  have hAW2 : ∀ p ∈ A2 ++ (k, true) :: ((a, false) :: B), p.1 + 2 ≤ W := by
    intro p hp
    apply hAW5 p
    rw [hA']
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    tauto
  have hfB2 : ∀ p ∈ (a, false) :: B, p.2 = false := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · rfl
    · exact hfB p h
  have hz02 : z02 + 2 ≤ W := by
    apply hAWz (z02, false)
    rw [hA']
    exact List.mem_append_left _ (by simp)
  have hAW5b : ∀ p ∈ A2 ++ (k, true) :: (k, false) :: (a, false) :: B, p.1 + 2 ≤ W := by
    intro p hp
    simp only [List.mem_append, List.mem_cons, List.singleton_append] at hp
    rcases hp with h | rfl | rfl | rfl | h
    · exact hAW5 p (by rw [hA']; simp only [List.mem_append, List.mem_cons]; tauto)
    · omega
    · omega
    · exact ha
    · exact hAWz p (by simp only [List.mem_append, List.mem_cons]; tauto)
  -- 第 3 轮：A3 的界
  have hAW3 : ∀ p ∈ A3 ++ (k, true) :: ((k, false) :: (a, false) :: B), p.1 + 2 ≤ W := by
    intro p hp
    apply hAW5b p
    rw [hA2]
    simp only [List.mem_append, List.mem_cons, List.singleton_append] at hp ⊢
    tauto
  have hfB3 : ∀ p ∈ (k, false) :: (a, false) :: B, p.2 = false := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact hfB2 p hp
  have hAW5c : ∀ p ∈ A3 ++ (k, true) :: (k, false) :: (k, false) :: (a, false) :: B,
      p.1 + 2 ≤ W := by
    intro p hp
    simp only [List.mem_append, List.mem_cons, List.singleton_append] at hp
    rcases hp with h | rfl | rfl | rfl | rfl | h
    · exact hAW5b p (by rw [hA2]; simp only [List.mem_append, List.mem_cons]; tauto)
    · omega
    · omega
    · omega
    · exact ha
    · exact hAWz p (by simp only [List.mem_append, List.mem_cons]; tauto)
  -- 接缝（第 2 轮 → 第 3 轮）
  have hsep := loopNext W k k z02 z03 A2 A3 ((a, false) :: B) L R6 hA2
  -- 第 3 轮
  have h3 := loopStep_run W k k z03 A3 ((k, false) :: (a, false) :: B) L R6 hq hk4 (by omega)
    hz03 hfA3 hAW3 hfB3 hAW5c
  rw [h12]
  simp only [reset]
  rw [hsep.1, hsep.2.1, hsep.2.2]
  exact h3


/-! ## 9. `n` 轮：参数族 + 归纳

一轮的参数递推（§7 `loopNext`）：

```
(A', a, z0, B)  --一轮-->  (A'.dropLast, k, lastV A', (a,false) :: B)
```

把「参数族」写成递归定义（`dropN` 去尾 `n` 次、`nA`/`nZ`/`nB` 三件随轮数变），
再对轮数归纳。**结构约束留在类型里**：`n+2` 轮需要 `n+1 ≤ A.length`
（每轮吃掉 `A` 的一格，接缝 `loopNext` 要求当前 `A` 非空）。 -/

/-- 表尾值（空表给 `0`；只在非空时用，见 `lastV_eq`）。 -/
def lastV (A : List (ℕ × Bool)) : ℕ := (A.getLastD (0, false)).1

/-- `dropN A n`：`A` 去尾 `n` 次（每轮吃掉一格）。 -/
def dropN : List (ℕ × Bool) → ℕ → List (ℕ × Bool)
  | A, 0 => A
  | A, n + 1 => (dropN A n).dropLast

theorem dropN_succ (A : List (ℕ × Bool)) (n : ℕ) :
    dropN A (n + 1) = (dropN A n).dropLast := rfl

theorem dropN_zero (A : List (ℕ × Bool)) : dropN A 0 = A := rfl

theorem length_dropN (A : List (ℕ × Bool)) (n : ℕ) :
    (dropN A n).length = A.length - n := by
  induction n with
  | zero => simp [dropN]
  | succ n ih => rw [dropN_succ, List.length_dropLast, ih]; omega

/-- `dropN` 的元素都还在原表里。 -/
theorem mem_dropN {A : List (ℕ × Bool)} {p : ℕ × Bool} :
    ∀ {n : ℕ}, p ∈ dropN A n → p ∈ A
  | 0, h => h
  | n + 1, h => by
    rw [dropN_succ] at h
    exact mem_dropN (List.mem_of_mem_dropLast h)

/-- `dropN` 保留「全 `false`」。 -/
theorem false_dropN {A : List (ℕ × Bool)} (hf : ∀ p ∈ A, p.2 = false) (n : ℕ) :
    ∀ p ∈ dropN A n, p.2 = false :=
  fun p hp => hf p (mem_dropN hp)

theorem lastV_concat (A : List (ℕ × Bool)) (p : ℕ × Bool) : lastV (A ++ [p]) = p.1 := by
  simp [lastV, List.getLastD_concat]

theorem lastV_eq (A : List (ℕ × Bool)) (h : A ≠ []) : lastV A = (A.getLast h).1 := by
  cases A with
  | nil => exact absurd rfl h
  | cons a as => rfl

/-- 非空 + 全 `false` ⇒ `A = A.dropLast ++ [(lastV A, false)]`（喂 `loopNext` 的 `hA'`）。 -/
theorem eq_dropLast_lastV (A : List (ℕ × Bool)) (h : A ≠ [])
    (hf : ∀ p ∈ A, p.2 = false) :
    A = A.dropLast ++ [(lastV A, false)] := by
  have hsplit : A.dropLast ++ [A.getLast h] = A := List.dropLast_append_getLast h
  have hflag : (A.getLast h).2 = false := hf _ (List.getLast_mem h)
  have hp : ((A.getLast h).1, false) = A.getLast h := by
    rw [Prod.ext_iff]
    exact ⟨rfl, hflag.symm⟩
  rw [lastV_eq A h]
  rw [show A.dropLast ++ [((A.getLast h).1, false)] = A from by rw [hp]; exact hsplit]

/-- `lastV (dropN A m)` 在 `A` 里取得到（`dropN A m` 非空时）。 -/
theorem lastV_dropN_exists {A : List (ℕ × Bool)} {m : ℕ} (h : dropN A m ≠ []) :
    ∃ p ∈ A, p.1 = lastV (dropN A m) := by
  refine ⟨(dropN A m).getLast h, mem_dropN (List.getLast_mem h), ?_⟩
  exact (lastV_eq _ h).symm

/-- 第 `m+1` 轮的 `a`：首轮用 `a`，之后都是 `k`。 -/
def nA (k a : ℕ) : ℕ → ℕ
  | 0 => a
  | _ + 1 => k

/-- 第 `m+1` 轮的 `z0`：首轮用 `z0`，之后是上一轮 `A` 的尾值。 -/
def nZ (z0 : ℕ) (A : List (ℕ × Bool)) : ℕ → ℕ
  | 0 => z0
  | m + 1 => lastV (dropN A m)

/-- 第 `m+1` 轮的 `B` 段：每轮把上一轮的头格 `(a,false)` 收进尾部。 -/
def nB (k a : ℕ) : List (ℕ × Bool) → ℕ → List (ℕ × Bool)
  | B, 0 => B
  | B, m + 1 => (nA k a m, false) :: nB k a B m

theorem nA_zero (k a : ℕ) : nA k a 0 = a := rfl
theorem nA_succ (k a m : ℕ) : nA k a (m + 1) = k := rfl
theorem nZ_zero (z0 : ℕ) (A : List (ℕ × Bool)) : nZ z0 A 0 = z0 := rfl
theorem nZ_succ (z0 m : ℕ) (A : List (ℕ × Bool)) :
    nZ z0 A (m + 1) = lastV (dropN A m) := rfl
theorem nB_zero (k a : ℕ) (B : List (ℕ × Bool)) : nB k a B 0 = B := rfl
theorem nB_succ (k a m : ℕ) (B : List (ℕ × Bool)) :
    nB k a B (m + 1) = (nA k a m, false) :: nB k a B m := rfl

/-- `nB` 的闭式：`m+1` 轮后尾部 = `(k,f)^m ++ (a,f) :: B`。 -/
theorem nB_closed (k a : ℕ) (B : List (ℕ × Bool)) (m : ℕ) :
    nB k a B (m + 1) = List.replicate m (k, false) ++ (a, false) :: B := by
  induction m with
  | zero => simp [nB, nA]
  | succ m ih =>
    rw [nB_succ, ih, nA_succ, List.replicate_succ, List.cons_append]

/-- `dropN A m` 的闭式：`A.dropLast` 迭代 `m` 次。 -/
theorem dropN_one (A : List (ℕ × Bool)) : dropN A 1 = A.dropLast := rfl

/-- 从 `loopIn` 起连跑 `n` 轮；每轮之间一步状态复位（`reset`，项目里就是 `TM.seq` 的交接步）。

第 `m+1` 轮用参数 `(A_m, nA k a m, nZ z0 A m, nB k a B m)`，`A_m = dropN A m` ——
即「一轮吃一格、尾部收一格」。 -/
def nRun (W k : ℕ) : ℕ → ℕ → ℕ → List (ℕ × Bool) → List (ℕ × Bool) → List ΓL → List ΓL →
    Cfg ((QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest) ΓL
  | 0, a, z0, A, B, L, R6 => loopIn W k a z0 A B L R6
  | m + 1, a, z0, A, B, L, R6 =>
      leftStep.run (loopSteps W (nA k a m) (nZ z0 A m) k (dropN A m) (nB k a B m))
        (reset (nRun W k m a z0 A B L R6))

/-- `reset` 作用在 `loopIn` 上不动（入口状态本来就是 `leftStep.start`）。 -/
theorem reset_loopIn (W k a z0 : ℕ) (A B : List (ℕ × Bool)) (L R6 : List ΓL) :
    reset (loopIn W k a z0 A B L R6) = loopIn W k a z0 A B L R6 := rfl

/-- 格子宽度界：`A ++ x :: y :: B` 全在界内。 -/
theorem width_append3 {A B : List (ℕ × Bool)} {x y : ℕ × Bool} {W : ℕ}
    (hA : ∀ p ∈ A, p.1 + 2 ≤ W) (hB : ∀ p ∈ B, p.1 + 2 ≤ W)
    (hx : x.1 + 2 ≤ W) (hy : y.1 + 2 ≤ W) :
    ∀ p ∈ A ++ x :: y :: B, p.1 + 2 ≤ W := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hA p h
  · rcases List.mem_cons.mp h with rfl | h
    · exact hx
    · rcases List.mem_cons.mp h with rfl | h
      · exact hy
      · exact hB p h

/-- 格子宽度界：`A ++ x :: B` 全在界内。 -/
theorem width_append2 {A B : List (ℕ × Bool)} {x : ℕ × Bool} {W : ℕ}
    (hA : ∀ p ∈ A, p.1 + 2 ≤ W) (hB : ∀ p ∈ B, p.1 + 2 ≤ W)
    (hx : x.1 + 2 ≤ W) :
    ∀ p ∈ A ++ x :: B, p.1 + 2 ≤ W := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hA p h
  · rcases List.mem_cons.mp h with rfl | h
    · exact hx
    · exact hB p h

/-- 格子宽度界：`A ++ x :: y :: z :: B` 全在界内。 -/
theorem width_append4 {A B : List (ℕ × Bool)} {x y zz : ℕ × Bool} {W : ℕ}
    (hA : ∀ p ∈ A, p.1 + 2 ≤ W) (hB : ∀ p ∈ B, p.1 + 2 ≤ W)
    (hx : x.1 + 2 ≤ W) (hy : y.1 + 2 ≤ W) (hz : zz.1 + 2 ≤ W) :
    ∀ p ∈ A ++ x :: y :: zz :: B, p.1 + 2 ≤ W := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hA p h
  · rcases List.mem_cons.mp h with rfl | h
    · exact hx
    · rcases List.mem_cons.mp h with rfl | h
      · exact hy
      · rcases List.mem_cons.mp h with rfl | h
        · exact hz
        · exact hB p h

/-- 全 `false`：`(k,f) :: (a,f) :: B` 还是全 `false`。 -/
theorem false_cons2 (k a : ℕ) {B : List (ℕ × Bool)} (hB : ∀ p ∈ B, p.2 = false) :
    ∀ p ∈ (k, false) :: (a, false) :: B, p.2 = false := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · rfl
  · rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact hB p hp

/-- `nA k a m` 的宽度界。 -/
theorem nA_width {W : ℕ} (k a : ℕ) (hk : k + 2 ≤ W) (ha : a + 2 ≤ W) (m : ℕ) :
    nA k a m + 2 ≤ W := by
  cases m with
  | zero => simpa [nA] using ha
  | succ m => simpa [nA] using hk

/-- `nB` 段全 `false`。 -/
theorem nB_false (k a : ℕ) {B : List (ℕ × Bool)} (hB : ∀ p ∈ B, p.2 = false) (m : ℕ) :
    ∀ p ∈ nB k a B m, p.2 = false := by
  induction m with
  | zero => rw [nB_zero]; exact hB
  | succ m ih =>
    rw [nB_succ]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact ih p hp

/-- `nB` 段的宽度界。 -/
theorem nB_width {W : ℕ} (k a : ℕ) {B : List (ℕ × Bool)}
    (hB : ∀ p ∈ B, p.1 + 2 ≤ W) (hk : k + 2 ≤ W) (ha : a + 2 ≤ W) (m : ℕ) :
    ∀ p ∈ nB k a B m, p.1 + 2 ≤ W := by
  induction m with
  | zero => rw [nB_zero]; exact hB
  | succ m ih =>
    rw [nB_succ]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact nA_width k a hk ha m
    · exact ih p hp

/-! ## 10. `n` 轮归纳定理 -/

/-- **`n` 轮归纳**：从 `loopIn` 起连跑 `n+1` 轮（每轮之间 `reset` 一步），前提 **逐轮自推**。

* 前提只要三组：`k` 的宽界、首轮的 `a`/`z0` 宽界、`A`/`B` 的宽界 + 全 `false`；
  后续轮的 `a/m/z0/B` 宽界全由这三组推出来（见 `nA_width` / `nB_width`）。
* **结构约束在类型里**：`n ≤ A.length`（`n+1` 轮要 `n` 个接缝，每个接缝要求当前 `A` 非空），
  即 `|A'₀| ≥ 轮数 − 1`。
* 结论：`loopOut` 的参数逐格左移 `n` 格、尾部收 `n` 格——`(A, k, lastV A, (a,f)::B)` 递推 `n` 次。 -/
theorem loopN_run (n : ℕ) : ∀ (W k a z0 : ℕ) (A B : List (ℕ × Bool)) (L R6 : List ΓL),
    k + 3 ≤ W → k + 4 ≤ W → a + 2 ≤ W → z0 + 2 ≤ W → n ≤ A.length →
    (∀ p ∈ A, p.2 = false) → (∀ p ∈ B, p.2 = false) →
    (∀ p ∈ A, p.1 + 2 ≤ W) → (∀ p ∈ B, p.1 + 2 ≤ W) →
    nRun W k (n + 1) a z0 A B L R6
      = loopOut W k (nA k a n) (dropN A n) (nB k a B n) L R6 := by
  induction n with
  | zero =>
    intro W k a z0 A B L R6 hq hk4 ha hz0 hLen hfA hfB hAW hBW
    simpa [nRun, nA, nZ, nB, dropN, reset_loopIn] using
      loopStep_run W k a z0 A B L R6 hq hk4 ha hz0 hfA
        (width_append2 hAW hBW ha) hfB (width_append3 hAW hBW (by omega) ha)
  | succ n ih =>
    intro W k a z0 A B L R6 hq hk4 ha hz0 hLen hfA hfB hAW hBW
    have hk2 : k + 2 ≤ W := by omega
    -- 结构约束：当前 `A` 非空
    have hAne : dropN A n ≠ [] := by
      have hl := length_dropN A n
      intro h0
      rw [h0] at hl
      simp at hl
      omega
    have hA1f : ∀ p ∈ dropN A n, p.2 = false := false_dropN hfA n
    have hA1W : ∀ p ∈ dropN A n, p.1 + 2 ≤ W := fun p hp => hAW p (mem_dropN hp)
    have hA1eq : dropN A n = (dropN A n).dropLast ++ [(lastV (dropN A n), false)] :=
      eq_dropLast_lastV _ hAne hA1f
    have hz1W : lastV (dropN A n) + 2 ≤ W := by
      obtain ⟨p, hpA, hpv⟩ := lastV_dropN_exists (A := A) (m := n) hAne
      rw [← hpv]
      exact hAW p hpA
    have hB1f : ∀ p ∈ nB k a B n, p.2 = false := nB_false k a hfB n
    have hB1W : ∀ p ∈ nB k a B n, p.1 + 2 ≤ W := nB_width k a hBW hk2 ha n
    have hnaW : nA k a n + 2 ≤ W := nA_width k a hk2 ha n
    -- 归纳假设（`n` 轮）
    have hIH := ih W k a z0 A B L R6 hq hk4 ha hz0 (by omega) hfA hfB hAW hBW
    -- 接缝：`loopOut → 下一轮 loopIn`（左移一格，带子逐字相等）
    have hseam := loopNext W k (nA k a n) (nZ z0 A n) (lastV (dropN A n))
      (dropN A n) ((dropN A n).dropLast) (nB k a B n) L R6 hA1eq
    -- 第 `n+2` 轮：入口 = 归一化参数（上面所有 `_succ` 等式都是 `rfl`）
    have h3 := loopStep_run W k k (lastV (dropN A n)) ((dropN A n).dropLast)
      ((nA k a n, false) :: nB k a B n) L R6 hq hk4 hk2 hz1W
      (fun p hp => hA1f p (List.mem_of_mem_dropLast hp))
      (width_append3
        (A := (dropN A n).dropLast) (B := nB k a B n) (x := (k, true)) (y := (nA k a n, false))
        (fun p hp => hA1W p (List.mem_of_mem_dropLast hp)) hB1W hk2 hnaW)
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hB1f p hp)
      (width_append4
        (A := (dropN A n).dropLast) (B := nB k a B n) (x := (k, true)) (y := (k, false))
        (zz := (nA k a n, false))
        (fun p hp => hA1W p (List.mem_of_mem_dropLast hp)) hB1W hk2 hk2 hnaW)
    -- 展开一轮，再把 IH / 接缝接上
    rw [show nRun W k (n + 1 + 1) a z0 A B L R6
        = leftStep.run (loopSteps W (nA k a (n + 1)) (nZ z0 A (n + 1)) k
            (dropN A (n + 1)) (nB k a B (n + 1)))
          (reset (nRun W k (n + 1) a z0 A B L R6)) from rfl]
    simp only [nA_succ, nZ_succ, dropN_succ, nB_succ]
    rw [hIH]
    simp only [reset]
    rw [hseam.1, hseam.2.1, hseam.2.2]
    exact h3

#print axioms PvsNP.StepLeftLoop.leftRestB_length
#print axioms PvsNP.StepLeftLoop.rev_leftRestB
#print axioms PvsNP.StepLeftLoop.rev_leftCells_fourB
#print axioms PvsNP.StepLeftLoop.navLOutB_split
#print axioms PvsNP.StepLeftLoop.leftRoundB_run
#print axioms PvsNP.StepLeftLoop.leftRoundB_safe
#print axioms PvsNP.StepLeftLoop.leftRoundOut_left_formB
#print axioms PvsNP.StepLeftLoop.loopOut_tape
#print axioms PvsNP.StepLeftLoop.loopIn_tape
#print axioms PvsNP.StepLeftLoop.loopStep_run
#print axioms PvsNP.StepLeftLoop.loopStep_safe
#print axioms PvsNP.StepLeftLoop.loopNext
#print axioms PvsNP.StepLeftLoop.loop2_run
/-- **闭式**（`n ≥ 1`）：`n+1` 轮后尾部 = `(k,f)^(n−1) ++ (a,f) :: B`，`A` 剥 `n` 格。 -/
theorem loopN_run_closed (n : ℕ) (hn : 1 ≤ n) :
    ∀ (W k a z0 : ℕ) (A B : List (ℕ × Bool)) (L R6 : List ΓL),
    k + 3 ≤ W → k + 4 ≤ W → a + 2 ≤ W → z0 + 2 ≤ W → n ≤ A.length →
    (∀ p ∈ A, p.2 = false) → (∀ p ∈ B, p.2 = false) →
    (∀ p ∈ A, p.1 + 2 ≤ W) → (∀ p ∈ B, p.1 + 2 ≤ W) →
    nRun W k (n + 1) a z0 A B L R6
      = loopOut W k k (dropN A n)
          (List.replicate (n - 1) (k, false) ++ (a, false) :: B) L R6 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro W k a z0 A B L R6 hq hk4 ha hz0 hLen hfA hfB hAW hBW
  rw [loopN_run (m + 1) W k a z0 A B L R6 hq hk4 ha hz0 hLen hfA hfB hAW hBW,
    nA_succ, nB_closed, Nat.succ_sub_one]

/-- 与手写的 `loop2_run` 一致（`n = 1`，两轮）。 -/
theorem loopN_one (W k a z0 : ℕ) (A B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : k + 3 ≤ W) (hk4 : k + 4 ≤ W) (ha : a + 2 ≤ W) (hz0 : z0 + 2 ≤ W)
    (hLen : 1 ≤ A.length)
    (hfA : ∀ p ∈ A, p.2 = false) (hfB : ∀ p ∈ B, p.2 = false)
    (hAW : ∀ p ∈ A, p.1 + 2 ≤ W) (hBW : ∀ p ∈ B, p.1 + 2 ≤ W) :
    nRun W k 2 a z0 A B L R6 = loopOut W k k A.dropLast ((a, false) :: B) L R6 := by
  rw [loopN_run 1 W k a z0 A B L R6 hq hk4 ha hz0 hLen hfA hfB hAW hBW,
    nA_succ, nB_succ, nA_zero, nB_zero, dropN_one]

/-! ## 11. 真循环机：一轮之后 1 步状态复位

一轮跑完状态是 `leftStep.accept`，而 `TM.halted` 会把停机态咬死 —— 所以 `leftStep` 自己
转不起来。这里加**一步复位**（`leftStep.accept` 原地换回 `leftStep.start`，带子不动、
`Dir.stay`），停机态改到 `Sum.inr 0/1`（永远到不了的地方）。这就是 `TM.seq` 交接步的
特例（出口 = 入口），机器于是能一轮接一轮地真转。

* `leftLoop` —— 机器本体
* `leftLoop_round` —— 一轮 `+1` 步（复位），终点状态回到 `leftStep.start`
* `leftLoop_nRounds` —— `n` 轮连转（步数 `nSteps`），结构约束 `n ≤ |A|` 照样在类型里
-/

/-- `leftStep` 的状态类型。 -/
abbrev Qstep : Type := (QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest

/-- **真循环机**：`leftStep` 跑完一轮即复位、继续下一轮。 -/
def leftLoop : TM (Qstep ⊕ Fin 2) ΓL where
  start := Sum.inl leftStep.start
  accept := Sum.inr 0
  reject := Sum.inr 1
  blank := leftStep.blank
  inp := leftStep.inp
  δ := fun q g =>
    match q with
    | Sum.inl q1 =>
      if q1 = leftStep.accept then (Sum.inl leftStep.start, g, Dir.stay)
      else if q1 = leftStep.reject then (Sum.inr (1 : Fin 2), g, Dir.stay)
      else
        let t := leftStep.δ q1 g
        (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr q2 =>
      if q2 = (0 : Fin 2) then (Sum.inr 0, g, Dir.stay)
      else (Sum.inr 1, g, Dir.stay)

/-- 停机态都在 `Sum.inr` 那半边，`leftStep` 那半边永远不停。 -/
theorem leftLoop_not_halted_inl (q : Qstep) (l : List ΓL) (a : ΓL) (r : List ΓL) :
    ¬ leftLoop.halted ⟨Sum.inl q, l, a, r⟩ := by
  rintro (h | h) <;> exact Sum.inl_ne_inr h

/-- `leftLoop` 在 `leftStep` 半边（未到接受态）就是 `leftStep` 的 δ，状态包 `inl`。 -/
theorem leftLoop_delta_inl {q : Qstep} (hacc : q ≠ leftStep.accept)
    (hrej : q ≠ leftStep.reject) (a : ΓL) :
    leftLoop.δ (Sum.inl q) a =
      (Sum.inl (leftStep.δ q a).1, (leftStep.δ q a).2.1, (leftStep.δ q a).2.2) := by
  rcases h : leftStep.δ q a with ⟨q', g', d'⟩
  simp [leftLoop, hacc, hrej, h]

/-- δ 在 `leftStep.accept`：**复位**（原地，`Dir.stay`）。 -/
theorem leftLoop_delta_reset (a : ΓL) :
    leftLoop.δ (Sum.inl leftStep.accept) a = (Sum.inl leftStep.start, a, Dir.stay) := by
  simp [leftLoop]

/-- `leftStep` 没停机时，`leftLoop` 的单步与 `leftStep` 逐格一致。 -/
theorem leftLoop_step_inl {q : Qstep} (hacc : q ≠ leftStep.accept) (hrej : q ≠ leftStep.reject)
    (l : List ΓL) (a : ΓL) (r : List ΓL) :
    leftLoop.step ⟨Sum.inl q, l, a, r⟩ =
      ⟨Sum.inl (leftStep.step ⟨q, l, a, r⟩).state, (leftStep.step ⟨q, l, a, r⟩).left,
        (leftStep.step ⟨q, l, a, r⟩).head, (leftStep.step ⟨q, l, a, r⟩).right⟩ := by
  have hnh : ¬ leftStep.halted ⟨q, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  rw [TM.step, if_neg (leftLoop_not_halted_inl q l a r), TM.step, if_neg hnh]
  rcases hδ : leftStep.δ q a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, leftLoop, hacc, hrej, hδ]

/-- **复位那一步**：接受态原地回 `leftStep.start`，带子不动。 -/
theorem leftLoop_step_reset (l : List ΓL) (a : ΓL) (r : List ΓL) :
    leftLoop.step ⟨Sum.inl leftStep.accept, l, a, r⟩ = ⟨Sum.inl leftStep.start, l, a, r⟩ := by
  rw [TM.step, if_neg (leftLoop_not_halted_inl _ l a r), leftLoop_delta_reset]
  simp [TM.move]

/-- 没碰停机态时，`leftLoop` 的 `run` 整段就是 `leftStep` 的 `run` 包一层 `inl`。 -/
theorem leftLoop_run_inl (c : Cfg Qstep ΓL) : ∀ (t : ℕ),
    (∀ i < t, (leftStep.run i c).state ≠ leftStep.accept
      ∧ (leftStep.run i c).state ≠ leftStep.reject) →
    leftLoop.run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (leftStep.run t c).state, (leftStep.run t c).left,
          (leftStep.run t c).head, (leftStep.run t c).right⟩
  | 0, _ => rfl
  | t + 1, h => by
    have hprev := leftLoop_run_inl c t (fun i hi => h i (by omega))
    have ht := h t (by omega)
    rw [TM.run_succ (M := leftLoop) t, hprev, leftLoop_step_inl ht.1 ht.2]
    simp only [TM.run_succ leftStep t]

/-- **一轮 + 一步复位**：从 `c` 跑 `t` 步到接受态 `c'`，再 1 步复位。 -/
theorem leftLoop_round (c : Cfg Qstep ΓL) (t : ℕ) (c' : Cfg Qstep ΓL)
    (hrun : leftStep.run t c = c')
    (hsafe : ∀ i < t, (leftStep.run i c).state ≠ leftStep.accept
      ∧ (leftStep.run i c).state ≠ leftStep.reject)
    (hacc : c'.state = leftStep.accept) :
    leftLoop.run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl leftStep.start, c'.left, c'.head, c'.right⟩ := by
  rw [TM.run_add (m := t) (n := 1), leftLoop_run_inl c t hsafe, hrun, hacc]
  show leftLoop.step ⟨Sum.inl leftStep.accept, c'.left, c'.head, c'.right⟩ = _
  rw [leftLoop_step_reset]

/-- 一轮（参数 `(A', a, z0, B)`）+ 复位：`loopIn → (状态复位到 start, loopOut 的带子)`。 -/
theorem leftLoop_round_std (W k a z0 : ℕ) (A B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : k + 3 ≤ W) (hk4 : k + 4 ≤ W) (ha : a + 2 ≤ W) (hz0 : z0 + 2 ≤ W)
    (hA : ∀ p ∈ A, p.2 = false)
    (hAW : ∀ p ∈ A ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hBf : ∀ p ∈ B, p.2 = false)
    (hAW5 : ∀ p ∈ A ++ (k, true) :: (a, false) :: B, p.1 + 2 ≤ W) :
    leftLoop.run (loopSteps W a z0 k A B + 1)
        ⟨Sum.inl (loopIn W k a z0 A B L R6).state, (loopIn W k a z0 A B L R6).left,
          (loopIn W k a z0 A B L R6).head, (loopIn W k a z0 A B L R6).right⟩
      = ⟨Sum.inl leftStep.start, (loopOut W k a A B L R6).left,
          (loopOut W k a A B L R6).head, (loopOut W k a A B L R6).right⟩ :=
  leftLoop_round (loopIn W k a z0 A B L R6) (loopSteps W a z0 k A B) (loopOut W k a A B L R6)
    (loopStep_run W k a z0 A B L R6 hq hk4 ha hz0 hA hAW hBf hAW5)
    (loopStep_safe W k a z0 A B L R6 hq hk4 ha hz0 hA hAW hBf hAW5) rfl

/-- 每轮 `loopSteps + 1` 步（多的那步是复位）。 -/
def nSteps (W k a z0 : ℕ) (A B : List (ℕ × Bool)) : ℕ → ℕ
  | 0 => 0
  | m + 1 => nSteps W k a z0 A B m
      + (loopSteps W (nA k a m) (nZ z0 A m) k (dropN A m) (nB k a B m) + 1)

/-- 第 `m+1` 轮的入口（`nRun` 的参数族）。 -/
def loopInN (W k a z0 : ℕ) (A B : List (ℕ × Bool)) (L R6 : List ΓL) (m : ℕ) :
    Cfg Qstep ΓL :=
  loopIn W k (nA k a m) (nZ z0 A m) (dropN A m) (nB k a B m) L R6

/-- 第 `m+1` 轮的出口。 -/
def loopOutN (W k a : ℕ) (A B : List (ℕ × Bool)) (L R6 : List ΓL) (m : ℕ) :
    Cfg Qstep ΓL :=
  loopOut W k (nA k a m) (dropN A m) (nB k a B m) L R6

/-- 出口 `loopOutN m` 的带子 = 下一轮入口 `loopInN (m+1)` 的带子（接缝 `loopNext`）。 -/
theorem loopOutN_tape (W k a z0 : ℕ) (A B : List (ℕ × Bool)) (L R6 : List ΓL) (m : ℕ)
    (hne : dropN A m ≠ []) (hf : ∀ p ∈ dropN A m, p.2 = false) :
    (loopOutN W k a A B L R6 m).left = (loopInN W k a z0 A B L R6 (m + 1)).left
      ∧ (loopOutN W k a A B L R6 m).head = (loopInN W k a z0 A B L R6 (m + 1)).head
      ∧ (loopOutN W k a A B L R6 m).right = (loopInN W k a z0 A B L R6 (m + 1)).right := by
  have h := loopNext W k (nA k a m) (nZ z0 A m) (lastV (dropN A m))
    (dropN A m) ((dropN A m).dropLast) (nB k a B m) L R6 (eq_dropLast_lastV _ hne hf)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [loopOutN, loopInN, nA_succ, nZ_succ, dropN_succ, nB_succ] using h.1
  · simpa only [loopOutN, loopInN, nA_succ, nZ_succ, dropN_succ, nB_succ] using h.2.1
  · simpa only [loopOutN, loopInN, nA_succ, nZ_succ, dropN_succ, nB_succ] using h.2.2

/-- `nRun m` 的带子就是第 `m+1` 轮入口 `loopInN m` 的带子（真循环机的「轮首」）。 -/
theorem nRun_tape_eq (n : ℕ) : ∀ (W k a z0 : ℕ) (A B : List (ℕ × Bool)) (L R6 : List ΓL),
    k + 3 ≤ W → k + 4 ≤ W → a + 2 ≤ W → z0 + 2 ≤ W → n ≤ A.length →
    (∀ p ∈ A, p.2 = false) → (∀ p ∈ B, p.2 = false) →
    (∀ p ∈ A, p.1 + 2 ≤ W) → (∀ p ∈ B, p.1 + 2 ≤ W) →
    (nRun W k n a z0 A B L R6).left = (loopInN W k a z0 A B L R6 n).left
      ∧ (nRun W k n a z0 A B L R6).head = (loopInN W k a z0 A B L R6 n).head
      ∧ (nRun W k n a z0 A B L R6).right = (loopInN W k a z0 A B L R6 n).right := by
  induction n with
  | zero =>
    intro W k a z0 A B L R6 hq hk4 ha hz0 hLen hfA hfB hAW hBW
    exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    intro W k a z0 A B L R6 hq hk4 ha hz0 hLen hfA hfB hAW hBW
    have hk2 : k + 2 ≤ W := by omega
    have hne : dropN A n ≠ [] := by
      have hl := length_dropN A n
      intro h0
      rw [h0] at hl
      simp at hl
      omega
    have hloop := loopN_run n W k a z0 A B L R6 hq hk4 ha hz0 (by omega) hfA hfB hAW hBW
    have htape := loopOutN_tape W k a z0 A B L R6 n hne (false_dropN hfA n)
    rw [hloop]
    exact htape

/-- **`n` 轮真循环**：机器从轮首连转 `n` 轮（`nSteps` 步，每轮多一步复位），
状态始终回到 `leftStep.start`，带子 = `nRun n`。结构约束 `n ≤ |A|` 在类型里。 -/
theorem leftLoop_nRounds (n : ℕ) : ∀ (W k a z0 : ℕ) (A B : List (ℕ × Bool)) (L R6 : List ΓL),
    k + 3 ≤ W → k + 4 ≤ W → a + 2 ≤ W → z0 + 2 ≤ W → n ≤ A.length →
    (∀ p ∈ A, p.2 = false) → (∀ p ∈ B, p.2 = false) →
    (∀ p ∈ A, p.1 + 2 ≤ W) → (∀ p ∈ B, p.1 + 2 ≤ W) →
    leftLoop.run (nSteps W k a z0 A B n)
        ⟨Sum.inl (loopInN W k a z0 A B L R6 0).state, (loopInN W k a z0 A B L R6 0).left,
          (loopInN W k a z0 A B L R6 0).head, (loopInN W k a z0 A B L R6 0).right⟩
      = ⟨Sum.inl leftStep.start, (nRun W k n a z0 A B L R6).left,
          (nRun W k n a z0 A B L R6).head, (nRun W k n a z0 A B L R6).right⟩ := by
  induction n with
  | zero =>
    intro W k a z0 A B L R6 hq hk4 ha hz0 hLen hfA hfB hAW hBW
    rfl
  | succ n ih =>
    intro W k a z0 A B L R6 hq hk4 ha hz0 hLen hfA hfB hAW hBW
    have hk2 : k + 2 ≤ W := by omega
    -- 当前轮（第 `n+1` 轮）参数的前提
    have hne : dropN A n ≠ [] := by
      have hl := length_dropN A n
      intro h0
      rw [h0] at hl
      simp at hl
      omega
    have hA1f : ∀ p ∈ dropN A n, p.2 = false := false_dropN hfA n
    have hA1W : ∀ p ∈ dropN A n, p.1 + 2 ≤ W := fun p hp => hAW p (mem_dropN hp)
    have hB1f : ∀ p ∈ nB k a B n, p.2 = false := nB_false k a hfB n
    have hB1W : ∀ p ∈ nB k a B n, p.1 + 2 ≤ W := nB_width k a hBW hk2 ha n
    have hnaW : nA k a n + 2 ≤ W := nA_width k a hk2 ha n
    have hzNW : nZ z0 A n + 2 ≤ W := by
      cases n with
      | zero => simpa [nZ] using hz0
      | succ m =>
        have hne' : dropN A m ≠ [] := by
          intro h0
          apply hne
          rw [dropN_succ, h0]
          rfl
        obtain ⟨p, hpA, hpv⟩ := lastV_dropN_exists (A := A) (m := m) hne'
        rw [nZ_succ, ← hpv]
        exact hAW p hpA
    -- 一轮 + 复位
    have hr := leftLoop_round_std W k (nA k a n) (nZ z0 A n) (dropN A n) (nB k a B n) L R6
      hq hk4 hnaW hzNW hA1f
      (width_append2 hA1W hB1W hnaW) hB1f
      (width_append3 hA1W hB1W hk2 hnaW)
    -- 归纳假设 + 轮首对齐
    have hIH := ih W k a z0 A B L R6 hq hk4 ha hz0 (by omega) hfA hfB hAW hBW
    have htape := nRun_tape_eq n W k a z0 A B L R6 hq hk4 ha hz0 (by omega) hfA hfB hAW hBW
    -- 拼步数
    rw [nSteps, TM.run_add (m := nSteps W k a z0 A B n), hIH]
    -- 轮首对齐：`⟨start, nRun n 的带子⟩ = ⟨loopIn 的状态, loopIn 的带子⟩`
    rw [show (⟨Sum.inl leftStep.start, (nRun W k n a z0 A B L R6).left,
        (nRun W k n a z0 A B L R6).head, (nRun W k n a z0 A B L R6).right⟩ :
          Cfg (Qstep ⊕ Fin 2) ΓL)
      = ⟨Sum.inl (loopIn W k (nA k a n) (nZ z0 A n) (dropN A n) (nB k a B n) L R6).state,
          (loopIn W k (nA k a n) (nZ z0 A n) (dropN A n) (nB k a B n) L R6).left,
          (loopIn W k (nA k a n) (nZ z0 A n) (dropN A n) (nB k a B n) L R6).head,
          (loopIn W k (nA k a n) (nZ z0 A n) (dropN A n) (nB k a B n) L R6).right⟩ from by
        rw [htape.1, htape.2.1, htape.2.2]
        rfl]
    rw [hr]
    -- 收尾：`nRun (n+1) = loopOutN n`
    rw [loopN_run n W k a z0 A B L R6 hq hk4 ha hz0 (by omega) hfA hfB hAW hBW]

#print axioms PvsNP.StepLeftLoop.loop3_run



end StepLeftLoop
end PvsNP
#print axioms PvsNP.StepLeftLoop.loopN_run
#print axioms PvsNP.StepLeftLoop.loopN_run_closed
#print axioms PvsNP.StepLeftLoop.loopN_one
#print axioms PvsNP.StepLeftLoop.nA_width
#print axioms PvsNP.StepLeftLoop.nB_width
#print axioms PvsNP.StepLeftLoop.nB_closed
#print axioms PvsNP.StepLeftLoop.leftLoop_round
#print axioms PvsNP.StepLeftLoop.leftLoop_round_std
#print axioms PvsNP.StepLeftLoop.loopOutN_tape
#print axioms PvsNP.StepLeftLoop.nRun_tape_eq
#print axioms PvsNP.StepLeftLoop.leftLoop_nRounds
