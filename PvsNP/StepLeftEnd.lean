import PvsNP.StepLeftSeam
import PvsNP.StepOneStep

/-!
# T3 左向 · 接回主链（一）：左向出口 → 五台机（`toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0`）

`NOTES_T3_leftwrite_seam.md` §3.4 判定：左向整趟（`leftRound`）出口**形状是对的**，
但接回主链要补三件活。本文件做 (b) 件：给 dir=1 那五台机写**左向形状引理**。

左向出口（`leftRoundOut W m Rest L1 R6 g`，`m = k+1`）逐字是

```
近端序： o^m | s | <格子串反序> | s | swC0.rev | s | L          头 = z，右 = R6
```

与 dir=1 的 `midA`（`stepA` 出口）同形，只有一处不同：**格子串**不是
`swCells`（= `encCellsW` ++ 擦过的旧头格 ++ 新格），而是一个**规规矩矩的格子表**

```
leftCells W m A'' = encCellsW W ((m,false) :: A'')
```

（`A''` = 头格右边剩下的格子；左向新头格 = 被写的那格，它的 `x` 已经长在
`encHeadW` 里了，所以整段就是 `encCellsW`）。于是五台**机本身原样复用**，
形状引理在这里按左向重写。

判据：零 sorry / 零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace StepLeftEnd

open PvsNP Lookup Lookup.CfgCodec StepBFinal StepLeftWrite StepB
open PvsNP.StepLeftSeam

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 单格反转：`encCellW` / `encHeadW` 倒过来写 -/

/-- `(encCellW W v).rev = w^fill ++ z :: o^(v+1)`。 -/
theorem rev_encCellW (W v : ℕ) :
    (encCellW W v).reverse
      = List.replicate (W - (v + 2)) w ++ (z :: List.replicate (v + 1) o) := by
  simp only [encCellW, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.singleton_append, List.append_assoc]

/-- `(encHeadW W v).rev = w^fill ++ x :: o^(v+1)`。 -/
theorem rev_encHeadW (W v : ℕ) :
    (encHeadW W v).reverse
      = List.replicate (W - (v + 2)) w ++ (x :: List.replicate (v + 1) o) := by
  simp only [encHeadW, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.singleton_append, List.append_assoc]

/-- **`leftRest` 倒过来 = 下一格倒着 ++ 旧头格倒着**。 -/
theorem rev_leftRest (W a v : ℕ) :
    (leftRest W a v).reverse = (encCellW W v).reverse ++ (encCellW W a).reverse := by
  simp only [leftRest, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.singleton_append, List.append_assoc]
  rw [rev_encCellW W a]

/-! ## 2. 左向的格子串：`encCellsW W ((m,false) :: A'')` -/

/-- 左向出口的格子串（物理序）：`(m,false)` 打头，后面任意格（全 `false`）。 -/
def leftCells (W m : ℕ) (A'' : List (ℕ × Bool)) : List ΓL :=
  encCellsW W ((m, false) :: A'')

theorem leftCells_eq (W m : ℕ) (A'' : List (ℕ × Bool)) :
    leftCells W m A'' = encCellW W m ++ encCellsW W A'' := rfl

theorem leftCells_ne_nil (W m : ℕ) (A'' : List (ℕ × Bool)) : leftCells W m A'' ≠ [] := by
  intro h
  have hz : (z : ΓL) ∈ leftCells W m A'' := by
    rw [leftCells_eq]
    exact List.mem_append_left _ (by simp [encCellW])
  rw [h] at hz
  exact List.not_mem_nil hz

theorem leftCells_length (W m : ℕ) (A'' : List (ℕ × Bool)) (hm : m + 2 ≤ W)
    (hA : ∀ p ∈ A'', p.1 + 2 ≤ W) :
    (leftCells W m A'').length = W * (A''.length + 1) := by
  rw [leftCells, StepPhase.encCellsW_length W ((m, false) :: A'') ?_]
  · simp [Nat.mul_comm]
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact hm
    · exact hA p h

/-- **`leftCells` 劈出「源段 `encU m` + 其余」**（`slotWriteS` 的入口形状）。 -/
theorem leftCells_split (W m : ℕ) (A'' : List (ℕ × Bool)) (X : List ΓL) :
    leftCells W m A'' ++ X
      = Lookup.encU m ++ (List.replicate (W - (m + 2)) w ++ (encCellsW W A'' ++ X)) := by
  have h : encCellW W m = Lookup.encU m ++ List.replicate (W - (m + 2)) w := by
    simp [encCellW, Lookup.encU, List.append_assoc]
  rw [leftCells_eq, h, List.append_assoc]
  simp only [List.append_assoc]

/-- 写段（`slotWriteS`）读完之后剩下的右文（`leftCells` 版）。 -/
def swTailL (W m : ℕ) (A'' : List (ℕ × Bool)) (R6 : List ΓL) : List ΓL :=
  List.replicate (W - (m + 2)) w
    ++ (encCellsW W A'' ++ (s :: (List.replicate m o ++ (z :: R6))))

/-! ## 3. 出口左文的整形：`leftRoundOut.left` = 五台机的入口形状 -/

/-- **四格串倒着写**（左向出口的格子串）。 -/
theorem rev_leftCells_four (W m k a v : ℕ) (A' : List (ℕ × Bool)) :
    (leftCells W m (A' ++ (k, true) :: (a, false) :: (v, false) :: [])).reverse
      = (encCellW W v).reverse ++ ((encCellW W a).reverse
        ++ ((encHeadW W k).reverse
          ++ ((encCellsW W A').reverse ++ (encCellW W m).reverse))) := by
  rw [leftCells_eq]
  rw [List.reverse_append, StepPhase.encCellsW_append]
  simp only [encCellsW, List.reverse_append, List.reverse_nil, List.nil_append, ite_true,
    Bool.false_eq_true, ite_false, List.append_assoc]

/-- **`leftRoundOut` 的左文整形**（五台机的入口）。 -/
theorem leftRoundOut_left_form (W q m k a v _z0 : ℕ) (A' : List (ℕ × Bool))
    (L R6 : List ΓL) (g : ΓL) (L1 : List ΓL)
    (hk : k + 1 = m)
    (hgl : g :: L1
      = (encCellsW W A').reverse ++ ((encCellW W m).reverse
          ++ (s :: (List.replicate (W - (q + 2)) w
            ++ (z :: (List.replicate (q + 1) x ++ (s :: L))))))) :
    (leftRoundOut W m (leftRest W a v) L1 R6 g).left
      = List.replicate m o ++ (s :: ((leftCells W m (A' ++ (k, true) :: (a, false)
          :: (v, false) :: [])).reverse
          ++ (s :: ((swC0 W q).reverse ++ (s :: L))))) := by
  have hk1 : k + 2 = m + 1 := by omega
  have hfill : W - (k + 2) = W - 1 - m := by rw [hk1, Nat.sub_sub, Nat.add_comm]
  have hkrep : List.replicate (k + 1) o = List.replicate m o := by rw [hk]
  have hZ : List.replicate (W - (q + 2)) w
      ++ (z :: (List.replicate (q + 1) x ++ (s :: L))) = (swC0 W q).reverse ++ (s :: L) := by
    simp [swC0]
  rw [leftRoundOut]
  rw [List.reverse_append, rev_leftRest, hgl, hZ, rev_leftCells_four, rev_encCellW, rev_encHeadW,
    hfill, hkrep]
  simp only [List.reverse_replicate, List.cons_append, List.append_assoc]

/-- `navLOut_split` 的 `g :: L1` 展开：把 `o^(z0+1)` 前缀吃掉之后的**唯一形状**。 -/
theorem navLOut_tail_form (W q m a v z0 k : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hsplit : (navLOut W q m a v z0 k A' L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1) :
    g :: L1 = (encCellsW W A').reverse ++ ((encCellW W m).reverse
      ++ (s :: (List.replicate (W - (q + 2)) w
        ++ (z :: (List.replicate (q + 1) x ++ (s :: L)))))) := by
  simp only [navLOut] at hsplit
  exact List.append_cancel_left hsplit.symm

/-! ## 4. 五台机的落点（`leftCells` 版，形状照 dir=1 的 `midB..midF`） -/

/-- `toMark3` 入口（`leftRoundOut` 的带子，状态 `0 : Fin 5`）。 -/
def leftEntry (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg (Fin 5) ΓL :=
  ⟨(0 : Fin 5), List.replicate m o ++ (s :: ((leftCells W m A'').reverse
      ++ (s :: ((swC0 W q).reverse ++ (s :: L))))), z, R6⟩

/-- `toMark3` 出口：头停在前地标 `s`。 -/
def midB_L (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg (Fin 5) ΓL :=
  ⟨(3 : Fin 5), L, s,
    swC0 W q ++ s :: (leftCells W m A'' ++ s :: (List.replicate m o ++ z :: R6))⟩

/-- `rearm` 出口：状态槽反涂成 `o^(q+1) ⟨x⟩ w^fill`。 -/
def midC_L (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨(2 : Fin 4), List.replicate (q + 1) o ++ s :: L, x,
    List.replicate (W - (q + 2)) w
      ++ s :: (leftCells W m A'' ++ s :: (List.replicate m o ++ z :: R6))⟩

/-- `slotWriteS` 出口：状态槽装新状态 `m`，头回源段 `z`。 -/
def midD_L (W m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL :=
  ⟨Sum.inr (Sum.inr (8 : Fin 10)), Carry.slotOut m (W - 1) (s :: L), z,
    swTailL W m A'' R6⟩

/-- `slotNavX` 出口：头回到新格的 `x`。 -/
def midE_L (W m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg (Fin 3) ΓL :=
  ⟨(1 : Fin 3), List.replicate m o ++ o :: s :: L, x,
    (List.replicate (W - (m + 2)) w ++ (s :: List.replicate (m + 1) o))
      ++ z :: swTailL W m A'' R6⟩

/-- `toSlot0` 出口：状态槽回位 —— 逐字是下一趟的左向入口形状。 -/
def midF_L (W m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨(1 : Fin 4), s :: L, o, List.replicate m o ++ z :: ((List.replicate (W - (m + 2)) w
    ++ (s :: List.replicate (m + 1) o)) ++ z :: swTailL W m A'' R6)⟩

/-! ## 5. 五段各自的 `run` / 前缀安全 -/

theorem seg_tm3L_steps (W q m : ℕ) (A'' : List (ℕ × Bool)) (hq : q + 2 ≤ W)
    (hm : m + 2 ≤ W) (hAW : ∀ p ∈ A'', p.1 + 2 ≤ W) :
    (List.replicate m o).length + (leftCells W m A'').reverse.length
        + (swC0 W q).reverse.length + 4 = m + W * (A''.length + 1) + W + 4 := by
  rw [List.length_reverse, List.length_reverse, leftCells_length W m A'' hm hAW,
    swC0_length W q hq, List.length_replicate]

theorem seg_tm3L (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (hAW : ∀ p ∈ A'', p.1 + 2 ≤ W) :
    toMark3.run (m + W * (A''.length + 1) + W + 4) (leftEntry W q m A'' L R6)
      = midB_L W q m A'' L R6 := by
  have h := tm3_run3 (List.replicate m o) (leftCells W m A'').reverse (swC0 W q).reverse
    L z R6 rep_o_ne_s
    (fun c hc => encCellsW_ne_s W ((m, false) :: A'') c (List.mem_reverse.mp hc))
    (fun c hc => swC0_ne_s W q c (List.mem_reverse.mp hc))
    (fun h0 => leftCells_ne_nil W m A'' (List.reverse_eq_nil_iff.mp h0))
    (fun h0 => swC0_ne_nil W q (List.reverse_eq_nil_iff.mp h0))
    g_z_ne_s
  rw [seg_tm3L_steps W q m A'' hq hm hAW] at h
  refine h.trans ?_
  simp only [midB_L, List.reverse_reverse, List.reverse_replicate, List.cons_append]

theorem seg_tm3L_state (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (hAW : ∀ p ∈ A'', p.1 + 2 ≤ W) (i : ℕ)
    (hi : i < m + W * (A''.length + 1) + W + 4) :
    (toMark3.run i (leftEntry W q m A'' L R6)).state ≠ toMark3.accept ∧
    (toMark3.run i (leftEntry W q m A'' L R6)).state ≠ toMark3.reject := by
  have h := tm3_run3_state (List.replicate m o) (leftCells W m A'').reverse
    (swC0 W q).reverse L z R6 rep_o_ne_s
    (fun c hc => encCellsW_ne_s W ((m, false) :: A'') c (List.mem_reverse.mp hc))
    (fun c hc => swC0_ne_s W q c (List.mem_reverse.mp hc))
    (fun h0 => leftCells_ne_nil W m A'' (List.reverse_eq_nil_iff.mp h0))
    (fun h0 => swC0_ne_nil W q (List.reverse_eq_nil_iff.mp h0))
    g_z_ne_s i
  rw [seg_tm3L_steps W q m A'' hq hm hAW] at h
  exact h hi

end StepLeftEnd
end PvsNP
