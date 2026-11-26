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
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000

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

/-- `midF_L` 的「下一趟入口」带子（`oneStepIn` / `navLIn` 的形状，尾部任意）。 -/
def leftNextIn (W m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨(1 : Fin 4), s :: L, o, List.replicate m o ++ z :: (List.replicate (W - (m + 2)) w
    ++ (s :: (encCellsW W ((m, false) :: A'') ++ s :: (List.replicate m o ++ z :: R6))))⟩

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
  simp only [midB_L, List.reverse_reverse, List.reverse_replicate]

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


theorem seg_rearmL (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) :
    rearm.run (q + 3)
      ⟨(0 : Fin 4), (midB_L W q m A'' L R6).left, (midB_L W q m A'' L R6).head,
        (midB_L W q m A'' L R6).right⟩
      = midC_L W q m A'' L R6 := by
  have h := rearm_run q L (List.replicate (W - (q + 2)) w
    ++ s :: (leftCells W m A'' ++ s :: (List.replicate m o ++ z :: R6)))
  simpa only [midB_L, midC_L, swC0, List.append_assoc, List.cons_append] using h

theorem seg_rearmL_state (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) (i : ℕ)
    (hi : i < q + 3) :
    (rearm.run i ⟨(0 : Fin 4), (midB_L W q m A'' L R6).left, (midB_L W q m A'' L R6).head,
        (midB_L W q m A'' L R6).right⟩).state ≠ rearm.accept ∧
    (rearm.run i ⟨(0 : Fin 4), (midB_L W q m A'' L R6).left, (midB_L W q m A'' L R6).head,
        (midB_L W q m A'' L R6).right⟩).state ≠ rearm.reject := by
  have h := rearm_run_state q L (List.replicate (W - (q + 2)) w
    ++ s :: (leftCells W m A'' ++ s :: (List.replicate m o ++ z :: R6))) i hi
  simpa only [midB_L, swC0, List.append_assoc, List.cons_append] using h

theorem seg_swsL (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hqW : q + 2 ≤ W) (hm : m + 2 ≤ W - 1) :
    slotWriteS.run (swsSteps q m W)
      ⟨Sum.inl eraseSlot.start, (midC_L W q m A'' L R6).left,
        (midC_L W q m A'' L R6).head, (midC_L W q m A'' L R6).right⟩
      = midD_L W m A'' L R6 := by
  have h := slotWriteS_run W q m L (swTailL W m A'' R6) hqW hm
  simpa only [midC_L, midD_L, leftCells_split, swTailL, List.append_assoc,
    List.cons_append] using h

theorem seg_swsL_state (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hqW : q + 2 ≤ W) (hm : m + 2 ≤ W - 1) (i : ℕ) (hi : i < swsSteps q m W) :
    (slotWriteS.run i ⟨Sum.inl eraseSlot.start, (midC_L W q m A'' L R6).left,
        (midC_L W q m A'' L R6).head, (midC_L W q m A'' L R6).right⟩).state
        ≠ slotWriteS.accept ∧
    (slotWriteS.run i ⟨Sum.inl eraseSlot.start, (midC_L W q m A'' L R6).left,
        (midC_L W q m A'' L R6).head, (midC_L W q m A'' L R6).right⟩).state
        ≠ slotWriteS.reject := by
  have h := slotWriteS_run_state W q m L (swTailL W m A'' R6) hqW hm i hi
  simpa only [midC_L, leftCells_split, swTailL, List.append_assoc, List.cons_append] using h

theorem seg_navL_entry (W m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) :
    (⟨(0 : Fin 3), (midD_L W m A'' L R6).left, (midD_L W m A'' L R6).head,
        (midD_L W m A'' L R6).right⟩ : Cfg (Fin 3) ΓL)
      = ⟨(0 : Fin 3), (List.replicate (m + 1) o ++ (s :: List.replicate (W - (m + 2)) w))
          ++ x :: (List.replicate (m + 1) o ++ s :: L), z, swTailL W m A'' R6⟩ := by
  simp only [midD_L, Carry.slotOut, show W - 1 - (m + 1) = W - (m + 2) by omega]
  simp [List.append_assoc]

theorem seg_navL (W m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) (hm : m + 2 ≤ W) :
    slotNavX.run (W + 2)
      ⟨(0 : Fin 3), (midD_L W m A'' L R6).left, (midD_L W m A'' L R6).head,
        (midD_L W m A'' L R6).right⟩
      = midE_L W m A'' L R6 := by
  have h := slotNavX_run (List.replicate (m + 1) o ++ (s :: List.replicate (W - (m + 2)) w))
    (seg_nav_Kmem W m) (List.replicate (m + 1) o ++ s :: L) (swTailL W m A'' R6) z g_z_ne_x
  rw [seg_nav_Klen W m hm] at h
  rw [seg_navL_entry]
  rw [h, midE_L, seg_nav_K W m, es_rep_shift m o (s :: L)]

theorem seg_navL_state (W m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hm : m + 2 ≤ W) (i : ℕ) (hi : i < W + 2) :
    (slotNavX.run i ⟨(0 : Fin 3), (midD_L W m A'' L R6).left, (midD_L W m A'' L R6).head,
        (midD_L W m A'' L R6).right⟩).state ≠ slotNavX.accept ∧
    (slotNavX.run i ⟨(0 : Fin 3), (midD_L W m A'' L R6).left, (midD_L W m A'' L R6).head,
        (midD_L W m A'' L R6).right⟩).state ≠ slotNavX.reject := by
  have h := slotNavX_run_state (List.replicate (m + 1) o ++ (s :: List.replicate (W - (m + 2)) w))
    (seg_nav_Kmem W m) (List.replicate (m + 1) o ++ s :: L) (swTailL W m A'' R6) z g_z_ne_x i
    (by rw [seg_nav_Klen W m hm]; exact hi)
  rw [seg_navL_entry]
  exact h

theorem seg_slot0L (W m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) :
    toSlot0.run (m + 3)
      ⟨(0 : Fin 4), (midE_L W m A'' L R6).left, (midE_L W m A'' L R6).head,
        (midE_L W m A'' L R6).right⟩
      = midF_L W m A'' L R6 := by
  have hA : ∀ c ∈ List.replicate m o, slotAll c := by
    intro c hc
    exact Or.inl ((List.mem_replicate.mp hc).2)
  have h := toSlot0_run (List.replicate m o) hA L
    ((List.replicate (W - (m + 2)) w ++ (s :: List.replicate (m + 1) o))
      ++ z :: swTailL W m A'' R6) x (Or.inr (Or.inr (Or.inr rfl)))
  simpa only [midE_L, midF_L, slotId_o, slotId_x, List.map_replicate, List.reverse_replicate,
    List.length_replicate, List.append_assoc] using h

theorem seg_slot0L_state (W m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) (i : ℕ)
    (hi : i < m + 3) :
    (toSlot0.run i ⟨(0 : Fin 4), (midE_L W m A'' L R6).left, (midE_L W m A'' L R6).head,
        (midE_L W m A'' L R6).right⟩).state ≠ toSlot0.accept ∧
    (toSlot0.run i ⟨(0 : Fin 4), (midE_L W m A'' L R6).left, (midE_L W m A'' L R6).head,
        (midE_L W m A'' L R6).right⟩).state ≠ toSlot0.reject := by
  have hA : ∀ c ∈ List.replicate m o, slotAll c := by
    intro c hc
    exact Or.inl ((List.mem_replicate.mp hc).2)
  have h := toSlot0_run_state (List.replicate m o) hA L
    ((List.replicate (W - (m + 2)) w ++ (s :: List.replicate (m + 1) o))
      ++ z :: swTailL W m A'' R6) x (Or.inr (Or.inr (Or.inr rfl))) i (by simpa using hi)
  simpa only [midE_L] using h

/-! ## 6. 五台机整趟（`leftEntry → midF_L`） -/

/-- 五台机的入口配置（状态裹 `Sum.inl` 一层）。 -/
def fiveIn {Q : Type} (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg (Fin 5 ⊕ Q) ΓL :=
  ⟨Sum.inl (0 : Fin 5), (leftEntry W q m A'' L R6).left, z, R6⟩

/-- 五台机的合成（与 `StepB.oneStep` 的尾巴同一台机器、同一套状态类型）。 -/
def fiveL := toMark3.seq (rearm.seq (slotWriteS.seq (slotNavX.seq toSlot0)))

def fiveSteps (W q m : ℕ) (A'' : List (ℕ × Bool)) : ℕ :=
  (m + W * (A''.length + 1) + W + 4) + 1
    + ((q + 3) + 1 + (swsSteps q m W + 1 + ((W + 2) + 1 + (m + 3))))

/-- **五台机整趟**（`leftEntry → midF_L`）+ 全程不停机。 -/
theorem fiveL_run_aux (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W - 1) (hAW : ∀ p ∈ A'', p.1 + 2 ≤ W) :
    fiveL.run (fiveSteps W q m A'') (fiveIn W q m A'' L R6)
        = liftR (liftR (liftR (liftR (midF_L W m A'' L R6))))
      ∧ ∀ i < fiveSteps W q m A'',
          (fiveL.run i (fiveIn W q m A'' L R6)).state ≠ fiveL.accept
          ∧ (fiveL.run i (fiveIn W q m A'' L R6)).state ≠ fiveL.reject := by
  have hm2 : m + 2 ≤ W := by omega
  -- 第 5 段
  have h45 := seq_round slotNavX toSlot0 rfl
    (⟨(0 : Fin 3), (midD_L W m A'' L R6).left, (midD_L W m A'' L R6).head,
      (midD_L W m A'' L R6).right⟩ : Cfg (Fin 3) ΓL)
    (W + 2) (midE_L W m A'' L R6)
    (seg_navL W m A'' L R6 hm2) (seg_navL_state W m A'' L R6 hm2) rfl
    (m + 3) (midF_L W m A'' L R6) (seg_slot0L W m A'' L R6) (seg_slot0L_state W m A'' L R6)
  -- 第 4 段
  have h345 := seq_round slotWriteS (slotNavX.seq toSlot0) rfl
    (⟨Sum.inl eraseSlot.start, (midC_L W q m A'' L R6).left, (midC_L W q m A'' L R6).head,
      (midC_L W q m A'' L R6).right⟩ : Cfg (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL)
    (swsSteps q m W)
    (⟨Sum.inr (Sum.inr (8 : Fin 10)), Carry.slotOut m (W - 1) (s :: L), z,
      swTailL W m A'' R6⟩ : Cfg (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL)
    (seg_swsL W q m A'' L R6 hq hm) (seg_swsL_state W q m A'' L R6 hq hm)
    rfl (W + 2 + 1 + (m + 3)) (liftR (midF_L W m A'' L R6)) h45.1 h45.2
  -- 第 3 段
  have h2345 := seq_round rearm (slotWriteS.seq (slotNavX.seq toSlot0)) rfl
    (⟨(0 : Fin 4), (midB_L W q m A'' L R6).left, (midB_L W q m A'' L R6).head,
      (midB_L W q m A'' L R6).right⟩ : Cfg (Fin 4) ΓL)
    (q + 3) (midC_L W q m A'' L R6)
    (seg_rearmL W q m A'' L R6) (seg_rearmL_state W q m A'' L R6) rfl
    (swsSteps q m W + 1 + (W + 2 + 1 + (m + 3))) (liftR (liftR (midF_L W m A'' L R6)))
    h345.1 h345.2
  -- 第 2 段
  have h12345 := seq_round toMark3
    (rearm.seq (slotWriteS.seq (slotNavX.seq toSlot0))) rfl
    (leftEntry W q m A'' L R6)
    (m + W * (A''.length + 1) + W + 4) (midB_L W q m A'' L R6)
    (seg_tm3L W q m A'' L R6 hq hm2 hAW) (seg_tm3L_state W q m A'' L R6 hq hm2 hAW) rfl
    (q + 3 + 1 + (swsSteps q m W + 1 + (W + 2 + 1 + (m + 3))))
    (liftR (liftR (liftR (midF_L W m A'' L R6)))) h2345.1 h2345.2
  have hsteps : fiveSteps W q m A''
      = (m + W * (A''.length + 1) + W + 4) + 1
        + ((q + 3) + 1 + (swsSteps q m W + 1 + ((W + 2) + 1 + (m + 3)))) := rfl
  constructor
  · rw [hsteps]
    exact h12345.1
  · intro i hi
    rw [hsteps] at hi
    exact h12345.2 i hi

/-- **五台机整趟**（run 等式）。 -/
theorem fiveL_run (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W - 1) (hAW : ∀ p ∈ A'', p.1 + 2 ≤ W) :
    fiveL.run (fiveSteps W q m A'') (fiveIn W q m A'' L R6)
      = liftR (liftR (liftR (liftR (midF_L W m A'' L R6)))) :=
  (fiveL_run_aux W q m A'' L R6 hq hm hAW).1

/-- **五台机全程不停机**。 -/
theorem fiveL_safe (W q m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W - 1) (hAW : ∀ p ∈ A'', p.1 + 2 ≤ W) :
    ∀ i < fiveSteps W q m A'',
      (fiveL.run i (fiveIn W q m A'' L R6)).state ≠ fiveL.accept
      ∧ (fiveL.run i (fiveIn W q m A'' L R6)).state ≠ fiveL.reject :=
  (fiveL_run_aux W q m A'' L R6 hq hm hAW).2

/-! ## 7. `midF_L` 就是下一趟的入口（`oneStepIn` / `navLIn` 的带子形状） -/

theorem midF_L_eq_nextIn (W m : ℕ) (A'' : List (ℕ × Bool)) (L R6 : List ΓL) :
    midF_L W m A'' L R6 = leftNextIn W m A'' L R6 := by
  simp only [midF_L, leftNextIn, swTailL, encCellsW, encCellW, Bool.false_eq_true,
    ite_false, List.replicate_succ, List.cons_append, List.append_assoc]


/-! ## 8. 端到端：`leftRound ▸ 五台机`（左向整趟 + 回槽）

出口带子 = `leftNextIn`（下一趟 `navL` 的入口形状，见 §7）。 -/

/-- 左向一整个「步」：整趟（`navL ▸ munchRun ▸ copyRun`）▸ 五台机回槽。 -/
def leftStep := leftRound.seq fiveL

/-- `leftStep` 的总步数。 -/
def leftStepSteps (W q k a v z0 : ℕ) (A' : List (ℕ × Bool))
    (A'' : List (ℕ × Bool)) : ℕ :=
  (navLsteps W a z0 A' + 1 + leftMstep W z0 (k + 1) (leftRest W a v).length)
    + 1 + fiveSteps W q (k + 1) A''

/-- `leftStep` 的入口（`leftRoundIn` 的状态裹一层 `Sum.inl`）。 -/
def leftStepIn (W q k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg ((QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest) ΓL :=
  ⟨Sum.inl (leftRoundIn W q (k + 1) k a v z0 A' L R6).state,
    (leftRoundIn W q (k + 1) k a v z0 A' L R6).left,
    (leftRoundIn W q (k + 1) k a v z0 A' L R6).head,
    (leftRoundIn W q (k + 1) k a v z0 A' L R6).right⟩

/-- `leftStep` 的出口（状态裹 `Sum.inr`，其余是 `midF_L` 的带子 = 下一趟入口）。 -/
def leftStepOut (W _q k a v _z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg ((QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest) ΓL :=
  ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (1 : Fin 4))))),
    (leftNextIn W (k + 1) (A' ++ (k, true) :: (a, false) :: (v, false) :: []) L R6).left,
    (leftNextIn W (k + 1) (A' ++ (k, true) :: (a, false) :: (v, false) :: []) L R6).head,
    (leftNextIn W (k + 1) (A' ++ (k, true) :: (a, false) :: (v, false) :: []) L R6).right⟩

theorem leftStep_run_aux (W q k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hq : q + 2 ≤ W) (hk4 : k + 4 ≤ W) (ha : a + 2 ≤ W) (hv : v + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) (hAW : ∀ p ∈ A', p.1 + 2 ≤ W)
    (hsplit : (navLOut W q (k + 1) a v z0 k A' L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1)
    (hg : g ≠ o) :
    leftStep.run (leftStepSteps W q k a v z0 A'
        (A' ++ (k, true) :: (a, false) :: (v, false) :: []))
        (leftStepIn W q k a v z0 A' L R6) = leftStepOut W q k a v z0 A' L R6
      ∧ ∀ i < leftStepSteps W q k a v z0 A'
          (A' ++ (k, true) :: (a, false) :: (v, false) :: []),
          (leftStep.run i (leftStepIn W q k a v z0 A' L R6)).state ≠ leftStep.accept
          ∧ (leftStep.run i (leftStepIn W q k a v z0 A' L R6)).state ≠ leftStep.reject := by
  have hk3 : k + 3 ≤ W := by omega
  have hk : k + 2 ≤ W := by omega
  have hm5 : k + 1 + 2 ≤ W - 1 := by omega
  have hA'' : ∀ p ∈ A' ++ (k, true) :: (a, false) :: (v, false) :: [], p.1 + 2 ≤ W := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hAW p h
    · rcases List.mem_cons.mp h with h1 | h
      · rw [h1]; exact hk
      rcases List.mem_cons.mp h with h2 | h
      · rw [h2]; exact ha
      rcases List.mem_cons.mp h with h3 | h
      · rw [h3]; exact hv
      exact absurd h (by simp)
  have hgl := navLOut_tail_form W q (k + 1) a v z0 k A' L R6 g L1 hsplit
  have hleft := leftRoundOut_left_form W q (k + 1) k a v z0 A' L R6 g L1 rfl hgl
  have hround := leftRound_run W q (k + 1) k a v z0 A' L R6 g L1 hq (by omega) ha hv hz0 hA hAW
    hk3 hsplit hg
  have hroundS := leftRound_safe W q (k + 1) k a v z0 A' L R6 g L1 hq (by omega) ha hv hz0 hA hAW
    hk3 hsplit hg
  have h5 := fiveL_run W q (k + 1) (A' ++ (k, true) :: (a, false) :: (v, false) :: []) L R6
    hq hm5 hA''
  have h5S := fiveL_safe W q (k + 1) (A' ++ (k, true) :: (a, false) :: (v, false) :: []) L R6
    hq hm5 hA''
  have hstep : (leftRoundOut W (k + 1) (leftRest W a v) L1 R6 g).state = leftRound.accept := rfl
  have h5' : fiveL.run (fiveSteps W q (k + 1) (A' ++ (k, true) :: (a, false) :: (v, false) :: []))
      ⟨fiveL.start,
        (leftRoundOut W (k + 1) (leftRest W a v) L1 R6 g).left, z, R6⟩
      = liftR (liftR (liftR (liftR (midF_L W (k + 1)
          (A' ++ (k, true) :: (a, false) :: (v, false) :: []) L R6)))) := by
    have hs : fiveL.start = Sum.inl (0 : Fin 5) := rfl
    rw [hs, hleft]
    exact h5
  have h5S' : ∀ i < fiveSteps W q (k + 1) (A' ++ (k, true) :: (a, false) :: (v, false) :: []),
      (fiveL.run i ⟨fiveL.start, (leftRoundOut W (k + 1) (leftRest W a v) L1 R6 g).left, z, R6⟩).state
          ≠ fiveL.accept
      ∧ (fiveL.run i ⟨fiveL.start, (leftRoundOut W (k + 1) (leftRest W a v) L1 R6 g).left, z, R6⟩).state
          ≠ fiveL.reject := by
    intro i hi
    have hs : fiveL.start = Sum.inl (0 : Fin 5) := rfl
    rw [hs, hleft]
    exact h5S i hi
  obtain ⟨hmain, hsafe⟩ := seq_round leftRound fiveL rfl
    (leftRoundIn W q (k + 1) k a v z0 A' L R6)
    (navLsteps W a z0 A' + 1 + leftMstep W z0 (k + 1) (leftRest W a v).length)
    (leftRoundOut W (k + 1) (leftRest W a v) L1 R6 g)
    hround hroundS hstep
    (fiveSteps W q (k + 1) (A' ++ (k, true) :: (a, false) :: (v, false) :: []))
    (liftR (liftR (liftR (liftR (midF_L W (k + 1)
      (A' ++ (k, true) :: (a, false) :: (v, false) :: []) L R6)))))
    h5' h5S'
  refine ⟨?_, ?_⟩
  · rw [leftStepSteps]
    rw [midF_L_eq_nextIn] at hmain
    exact hmain
  · intro i hi
    exact hsafe i hi

/-- **端到端**：左向一整步（整趟 + 五台机回槽）。 -/
theorem leftStep_run (W q k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hq : q + 2 ≤ W) (hk4 : k + 4 ≤ W) (ha : a + 2 ≤ W) (hv : v + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) (hAW : ∀ p ∈ A', p.1 + 2 ≤ W)
    (hsplit : (navLOut W q (k + 1) a v z0 k A' L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1)
    (hg : g ≠ o) :
    leftStep.run (leftStepSteps W q k a v z0 A'
        (A' ++ (k, true) :: (a, false) :: (v, false) :: []))
        (leftStepIn W q k a v z0 A' L R6) = leftStepOut W q k a v z0 A' L R6 :=
  (leftStep_run_aux W q k a v z0 A' L R6 g L1 hq hk4 ha hv hz0 hA hAW hsplit hg).1

/-- **端到端全程不停机**。 -/
theorem leftStep_safe (W q k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL)
    (g : ΓL) (L1 : List ΓL)
    (hq : q + 2 ≤ W) (hk4 : k + 4 ≤ W) (ha : a + 2 ≤ W) (hv : v + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) (hAW : ∀ p ∈ A', p.1 + 2 ≤ W)
    (hsplit : (navLOut W q (k + 1) a v z0 k A' L R6).left
      = List.replicate (z0 + 1) o ++ g :: L1)
    (hg : g ≠ o) :
    ∀ i < leftStepSteps W q k a v z0 A'
        (A' ++ (k, true) :: (a, false) :: (v, false) :: []),
        (leftStep.run i (leftStepIn W q k a v z0 A' L R6)).state ≠ leftStep.accept
        ∧ (leftStep.run i (leftStepIn W q k a v z0 A' L R6)).state ≠ leftStep.reject :=
  (leftStep_run_aux W q k a v z0 A' L R6 g L1 hq hk4 ha hv hz0 hA hAW hsplit hg).2

#print axioms PvsNP.StepLeftEnd.seg_tm3L
#print axioms PvsNP.StepLeftEnd.fiveL_run
#print axioms PvsNP.StepLeftEnd.leftStep_run
#print axioms PvsNP.StepLeftEnd.leftStep_safe


/-! ## 9. `navL` 尾部一般化（`(v,false) :: []` → 任意尾部 `B`）

左向出口头格右后带**两格**（`(a,f)`、`(v,f)`），`oneStepIn` 只要**一格**
⇒ `navL` 的入口尾部要一般化成「任意尾部（格表）」。**带长不变**（不插格）。
机器不动（`navL` 原样复用），只换入口/出口配置与证明。 -/

/-- `navL` 的入口（尾部任意：头格右边挂 `B`）。 -/
def navLInB (W q m k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg QnavL ΓL :=
  ⟨Sum.inl (0 : Fin 4), s :: L, o,
    (encCfgW W q ((m, false) :: (A' ++ (z0, false) :: (a, true) :: B))).tail
      ++ (s :: List.replicate (k + 1) o ++ z :: R6)⟩

/-- `navL` 的出口（尾部 `encCellsW W B` 顶替原来的 `encCellW W v`）。 -/
def navLOutB (W q m a z0 k : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg QnavL ΓL :=
  ⟨Sum.inr (Sum.inr (2 : Fin 4)),
    List.replicate (z0 + 1) o ++ ((encCellsW W A').reverse ++ ((encCellW W m).reverse
      ++ (s :: (List.replicate (W - (q + 2)) w
        ++ (z :: (List.replicate (q + 1) x ++ (s :: L))))))),
    x,
    List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o
      ++ z :: (List.replicate (W - (a + 2)) w ++ (encCellsW W B
        ++ s :: (List.replicate (k + 1) o ++ z :: R6))))⟩

/-- **`navL` 整趟（尾部一般化）**：入口 → 出口 + 全程不停机。 -/
theorem navL_runB_aux (W q m k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (hB : ∀ p ∈ A' ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) :
    navL.run (navLsteps W a z0 A') (navLInB W q m k a z0 A' B L R6)
        = navLOutB W q m a z0 k A' B L R6
      ∧ ∀ i < navLsteps W a z0 A',
          (navL.run i (navLInB W q m k a z0 A' B L R6)).state ≠ navL.accept
          ∧ (navL.run i (navLInB W q m k a z0 A' B L R6)).state ≠ navL.reject := by
  set cells : List (ℕ × Bool) := (m, false) :: (A' ++ [(z0, false)]) with hcells
  set vs : List (ℕ × Bool) := cells ++ (a, true) :: B with hvsq
  set Rsrc : List ΓL := s :: List.replicate (k + 1) o ++ z :: R6 with hRsrc
  set L' : List ΓL := List.replicate (W - (q + 2)) w
    ++ z :: (List.replicate (q + 1) x ++ s :: L) with hL'
  set pre : List ΓL := encCellsW W cells ++ List.replicate (a + 1) o with hpre
  set rest : List ΓL := List.replicate (W - (a + 2)) w ++ encCellsW W B with hrest
  set pre_left : List ΓL := List.replicate (z0 + 1) o
    ++ ((encCellsW W A').reverse ++ ((encCellW W m).reverse ++ (s :: L'))) with hpl
  have hcellsF : ∀ p ∈ cells, p.2 = false := by
    intro p hp
    rw [hcells] at hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]
    · rcases List.mem_append.mp h with h1 | h1
      · exact hA p h1
      rcases List.mem_cons.mp h1 with h2 | h2
      · rw [h2]
      · exact absurd h2 (by simp)
  have hcellsW : ∀ p ∈ cells, p.1 + 2 ≤ W := by
    intro p hp
    rw [hcells] at hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]; exact hm
    · rcases List.mem_append.mp h with h1 | h1
      · exact hB p (List.mem_append_left _ h1)
      rcases List.mem_cons.mp h1 with h2 | h2
      · rw [h2]; exact hz0
      · exact absurd h2 (by simp)
  -- 阶段 1：读状态
  have h1 : StepPhase.readState.run (W + 1)
      ⟨0, s :: L, o, (encCfgW W q vs).tail ++ Rsrc⟩
      = ⟨2, L', s, encCellsW W vs ++ Rsrc⟩ := by
    simpa only [hL'] using StepPhase.readState_run_cfg W q hq vs (s :: L) Rsrc
  have h1s : ∀ i < W + 1,
      (StepPhase.readState.run i ⟨0, s :: L, o, (encCfgW W q vs).tail ++ Rsrc⟩).state
          ≠ (2 : Fin 4)
      ∧ (StepPhase.readState.run i ⟨0, s :: L, o, (encCfgW W q vs).tail ++ Rsrc⟩).state
          ≠ (3 : Fin 4) := by
    intro i hi
    have h := PhaseSafe.readState_run_state W q hq (s :: L)
      (encCellsW W vs ++ Rsrc) i (by omega)
    simpa only [StepChain12.encCfgW_tail_eq, List.append_assoc, List.cons_append] using h
  -- 阶段 2：找头格子
  have hsplit : encCellsW W vs ++ Rsrc = pre ++ x :: (rest ++ Rsrc) := by
    rw [hvsq, hpre, hrest, StepChain12.encCellsW_split W a cells B]
    simp [encCellsW, List.append_assoc]
  have hx : x ∉ pre := by
    rw [hpre]
    exact StepChain12.not_mem_x_pre W a cells hcellsF
  have h2 : StepPhase.phaseFindHead.run (pre.length + 2)
      ⟨0, L', s, encCellsW W vs ++ Rsrc⟩
      = ⟨1, pre.reverse ++ s :: L', x, rest ++ Rsrc⟩ := by
    rw [hsplit]
    exact StepPhase.phaseFindHead_run_generic pre (rest ++ Rsrc) L' s (by decide) hx
  have h2s : ∀ i < pre.length + 2,
      (StepPhase.phaseFindHead.run i ⟨0, L', s, encCellsW W vs ++ Rsrc⟩).state
          ≠ (1 : Fin 3)
      ∧ (StepPhase.phaseFindHead.run i ⟨0, L', s, encCellsW W vs ++ Rsrc⟩).state
          ≠ (2 : Fin 3) := by
    intro i hi
    rw [hsplit]
    exact PhaseSafe.phaseFindHead_run_state pre (rest ++ Rsrc) L' s i (by decide) hx (by omega)
  -- 阶段 3 的关键形状
  have hpre_eq : pre = (encCellW W m ++ (encCellsW W A' ++ List.replicate (z0 + 1) o))
      ++ z :: (List.replicate (W - (z0 + 2)) w ++ List.replicate (a + 1) o) := by
    rw [hpre, hcells]
    simp only [encCellsW, List.cons_append, List.nil_append, Bool.false_eq_true, ite_false]
    rw [StepPhase.encCellsW_append]
    simp only [encCellsW, encCellW, List.cons_append, List.nil_append, List.append_assoc,
      Bool.false_eq_true, ite_false]
  have hshape : pre.reverse ++ s :: L'
      = List.replicate (a + 1) o
        ++ (List.replicate (W - (z0 + 2)) w ++ z :: pre_left) := by
    rw [hpre_eq, hpl]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.cons_append, List.nil_append]
  have h3 : StepMove.moveLeft.run (a + (W - (z0 + 2)) + 3)
      ⟨0, pre.reverse ++ s :: L', x, rest ++ Rsrc⟩
      = ⟨2, pre_left, x,
          List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o ++ z :: (rest ++ Rsrc))⟩ := by
    rw [hshape]
    rw [StepMove.moveLeft_run (W - (z0 + 2)) a pre_left (rest ++ Rsrc)]
    rw [moveLeft_out_eq a (W - (z0 + 2)) (rest ++ Rsrc)]
  have h3s : ∀ i < a + (W - (z0 + 2)) + 3,
      (StepMove.moveLeft.run i ⟨0, pre.reverse ++ s :: L', x, rest ++ Rsrc⟩).state ≠ (2 : Fin 4)
      ∧ (StepMove.moveLeft.run i ⟨0, pre.reverse ++ s :: L', x, rest ++ Rsrc⟩).state
          ≠ (3 : Fin 4) := by
    intro i hi
    rw [hshape]
    exact StepBSafe.moveLeft_run_state (W - (z0 + 2)) a pre_left (rest ++ Rsrc) i (by omega)
  -- 阶段 2 ▸ 3
  have inner := seq_round StepPhase.phaseFindHead StepMove.moveLeft rfl
    ⟨(0 : Fin 3), L', s, encCellsW W vs ++ Rsrc⟩ (pre.length + 2)
    ⟨(1 : Fin 3), pre.reverse ++ s :: L', x, rest ++ Rsrc⟩ h2 h2s rfl
    (a + (W - (z0 + 2)) + 3)
    ⟨(2 : Fin 4), pre_left, x,
      List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o ++ z :: (rest ++ Rsrc))⟩
    h3 h3s
  -- 阶段 1 ▸ 上述整台
  have h223 : StepPhase.readState.run (W + 1)
      ⟨0, s :: L, o, (encCfgW W q vs).tail ++ Rsrc⟩
      = ⟨2, L', s, encCellsW W vs ++ Rsrc⟩ := h1
  obtain ⟨hfin, hsaf⟩ := seq_round StepPhase.readState
    (StepPhase.phaseFindHead.seq StepMove.moveLeft) rfl
    ⟨(0 : Fin 4), s :: L, o, (encCfgW W q vs).tail ++ Rsrc⟩ (W + 1)
    ⟨(2 : Fin 4), L', s, encCellsW W vs ++ Rsrc⟩ h1 h1s rfl
    (pre.length + 2 + 1 + (a + (W - (z0 + 2)) + 3))
    ⟨Sum.inr (2 : Fin 4), pre_left, x,
      List.replicate (W - (z0 + 2)) w ++ (List.replicate (a + 1) o ++ z :: (rest ++ Rsrc))⟩
    inner.1 inner.2
  have hcellslen : cells.length = A'.length + 2 := by
    rw [hcells, List.length_cons, List.length_append, List.length_singleton]
  have hprelen : pre.length = W * (A'.length + 2) + (a + 1) := by
    rw [hpre, List.length_append, StepPhase.encCellsW_length W cells hcellsW, hcellslen,
      List.length_replicate, Nat.mul_comm W]
  have hsteps : navLsteps W a z0 A' = (W + 1) + 1
      + ((pre.length + 2) + 1 + (a + (W - (z0 + 2)) + 3)) := by
    rw [navLsteps, ← hprelen]
    omega
  have hentry : navLInB W q m k a z0 A' B L R6
      = ⟨Sum.inl (0 : Fin 4), s :: L, o, (encCfgW W q vs).tail ++ Rsrc⟩ := by
    simp only [navLInB, hvsq, hcells, hRsrc, List.append_assoc, List.cons_append,
      List.nil_append]
  constructor
  · rw [hsteps, hentry]
    refine hfin.trans ?_
    simp only [navLOutB, hpl, hrest, hRsrc, hL', List.append_assoc, List.cons_append]
  · intro i hi
    rw [hsteps] at hi
    rw [hentry]
    exact hsaf i hi

/-- **`navL` 整趟（尾部一般化，run 等式）。 -/
theorem navL_runB (W q m k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (hB : ∀ p ∈ A' ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) :
    navL.run (navLsteps W a z0 A') (navLInB W q m k a z0 A' B L R6)
      = navLOutB W q m a z0 k A' B L R6 :=
  (navL_runB_aux W q m k a z0 A' B L R6 hq hm hB hz0 hA).1

/-- **`navL` 全程不停机（尾部一般化）。 -/
theorem navL_runB_state (W q m k a z0 : ℕ) (A' B : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (hm : m + 2 ≤ W) (hB : ∀ p ∈ A' ++ (a, true) :: B, p.1 + 2 ≤ W)
    (hz0 : z0 + 2 ≤ W) (hA : ∀ p ∈ A', p.2 = false) :
    ∀ i < navLsteps W a z0 A',
      (navL.run i (navLInB W q m k a z0 A' B L R6)).state ≠ navL.accept
      ∧ (navL.run i (navLInB W q m k a z0 A' B L R6)).state ≠ navL.reject :=
  (navL_runB_aux W q m k a z0 A' B L R6 hq hm hB hz0 hA).2

end StepLeftEnd
end PvsNP
