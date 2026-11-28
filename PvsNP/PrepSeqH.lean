import PvsNP.CntRefill3H
import PvsNP.CarrierH
import PvsNP.RoundH
import PvsNP.NoHaltExtra

/-!
# `PrepSeqH`：prep 链的「不停机 + `seq` 串接」（P18 第三棒）

三块交付，全在新文件（不改任何已绿件）：

1. **`revTM` 的不停机伴生引理**（照 `RevCellsH` §7 的配方）：
   `swap4_nh`（一次交换 4 步内不 halt）、`walk_swap_nh`（横扫 `4·|S|` 步内不 halt）、
   `rev_halt_step`（出口 `some(0,hz)` 读 `hm` 再走 1 步落到 `none` = 接受态）、
   `revCells_noHalt`（整串版，`cellsOf` 自带 `hs ∉`）。
2. **`cntRefill3Seq_run`**：用 `TM.seq` 把 `mulTape → srTM → moveBlk → lwTM`
   串成一台机器（「前段进接受态即交接」），出口带子与 `cntRefill3_run` 的 `c3Out` 逐字相同。
   为此补 `lw_nh`（`lwTM` 不停机）与 `moveBlk_noHalt_pretty`。
3. **`prepRun_run`**：`phaseTM → skipTraceTM → revTM`（前三段真串）；
   第四段 `cntRefill3Seq` 的入口（头 `hw`、左带空）与 `revTM` 出口（头 `hs`、左带非空）
   **几何上不接**（见文末 §5 的缺口说明），所以第四段按「格局接口」单列。

通用件：`NoHaltG`（任意状态类型的 `NoHalt`）、`NoHaltG.{zero,mono,congr,add,chain}`、
`seq_run_nh`（两段 `run` + 两段 `NoHaltG` ⇒ 复合机 `run` 与 `NoHaltG`）。
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4096

namespace PvsNP
namespace PrepSeqH

open PvsNP.HeadTM3
open PvsNP.CntRefill3H

/-! ## 0. 通用件：任意状态类型的不停机谓词 -/

/-- `M` 从 `c` 跑 `n` 步，途中一步都不进停机态。 -/
def NoHaltG {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (c : Cfg Q ΓH) (n : ℕ) : Prop :=
  ∀ j < n, ¬ M.halted (M.run j c)

theorem NoHaltG.zero {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (c : Cfg Q ΓH) : NoHaltG M c 0 := by
  intro j hj; omega

theorem NoHaltG.mono {Q : Type} [DecidableEq Q] {M : TM Q ΓH} {c : Cfg Q ΓH} {n m : ℕ}
    (h : NoHaltG M c n) (hle : m ≤ n) : NoHaltG M c m :=
  fun j hj => h j (by omega)

theorem NoHaltG.congr {Q : Type} [DecidableEq Q] {M : TM Q ΓH} {c c' : Cfg Q ΓH} {n : ℕ} (hc : c = c')
    (h : NoHaltG M c n) : NoHaltG M c' n := hc ▸ h

theorem NoHaltG.add {Q : Type} [DecidableEq Q] {M : TM Q ΓH} {c c' : Cfg Q ΓH} {n1 n2 : ℕ}
    (h1 : NoHaltG M c n1) (he : M.run n1 c = c') (h2 : NoHaltG M c' n2) :
    NoHaltG M c (n1 + n2) := by
  intro j hj
  rcases lt_or_ge j n1 with hlt | hge
  · exact h1 j hlt
  · obtain ⟨k, rfl⟩ : ∃ k, j = n1 + k := ⟨j - n1, by omega⟩
    have hk : k < n2 := by omega
    have e : M.run (n1 + k) c = M.run k c' := by rw [TM.run_add, he]
    rw [e]
    exact h2 k hk

/-- 串两段（同时带上「跑到哪」的等式）。 -/
theorem NoHaltG.chain {Q : Type} [DecidableEq Q] {M : TM Q ΓH} {c c' c'' : Cfg Q ΓH} {n1 n2 : ℕ}
    (h1 : NoHaltG M c n1) (e1 : M.run n1 c = c')
    (h2 : NoHaltG M c' n2) (e2 : M.run n2 c' = c'') :
    NoHaltG M c (n1 + n2) ∧ M.run (n1 + n2) c = c'' :=
  ⟨h1.add e1 h2, by rw [TM.run_add, e1, e2]⟩

/-- 不停机 ⇒ 「状态既不是接受态也不是拒绝态」（`seq` 的前提形）。 -/
theorem NoHaltG.not_acc_not_rej {Q : Type} [DecidableEq Q] {M : TM Q ΓH} {c : Cfg Q ΓH} {n : ℕ}
    (h : NoHaltG M c n) :
    ∀ j < n, (M.run j c).state ≠ M.accept ∧ (M.run j c).state ≠ M.reject := by
  intro j hj
  have hh := h j hj
  unfold TM.halted at hh
  constructor
  · intro h1; exact hh (Or.inl h1)
  · intro h1; exact hh (Or.inr h1)

/-! ## 1. `revTM` 不停机（`RevCellsH` §7 配方的落实） -/

/-- 非停机 ⇔ 状态 ≠ `none`（`revTM.accept = revTM.reject = none`）。 -/
theorem revTM_halted_iff' (q : RevCellsH.QH) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    RevCellsH.revTM.halted ⟨q, L, g, R⟩ ↔ q = none :=
  RevCellsH.revTM_halted_iff q L g R

/-- **`swap4_nh`**：一次相邻交换的 4 步里状态恒 `≠ none`。 -/
theorem swap4_nh (b : ΓH) (L R : List ΓH) (_hb : b ≠ hs) :
    NoHaltG RevCellsH.revTM (⟨some (0, hz), L, hs, b :: R⟩ : Cfg RevCellsH.QH ΓH) 4 := by
  have h0 : (⟨some (0, hz), L, hs, b :: R⟩ : Cfg RevCellsH.QH ΓH)
      = RevCellsH.revTM.run 0 ⟨some (0, hz), L, hs, b :: R⟩ := rfl
  have h1 : RevCellsH.revTM.run 1 (⟨some (0, hz), L, hs, b :: R⟩ : Cfg RevCellsH.QH ΓH)
      = ⟨some (1, hz), hs :: L, b, R⟩ := RevCellsH.step_run hz b L R
  have h2 : RevCellsH.revTM.run 2 (⟨some (0, hz), L, hs, b :: R⟩ : Cfg RevCellsH.QH ΓH)
      = ⟨some (2, b), L, hs, b :: R⟩ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, h1]
    exact RevCellsH.step_carry hs b L R
  have h3 : RevCellsH.revTM.run 3 (⟨some (0, hz), L, hs, b :: R⟩ : Cfg RevCellsH.QH ΓH)
      = ⟨some (3, b), b :: L, b, R⟩ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run_add, h2]
    exact RevCellsH.step_atA' b L R
  intro j hj
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj4 with rfl | rfl | rfl | rfl
  · rw [← h0, revTM_halted_iff']; simp
  · rw [h1, revTM_halted_iff']; simp
  · rw [h2, revTM_halted_iff']; simp
  · rw [h3, revTM_halted_iff']; simp

/-- **`walk_swap_nh`**：横扫 `4·|S|` 步内状态恒 `≠ none`（`S` 不含 `hs`，终点 `hm ≠ hs`）。 -/
theorem walk_swap_nh (S : List ΓH) (L T : List ΓH) (hS : hs ∉ S) (_hT : hm ≠ hs) :
    NoHaltG RevCellsH.revTM
      (⟨some (0, hz), L, hs, S ++ hm :: T⟩ : Cfg RevCellsH.QH ΓH) (4 * S.length) := by
  induction S generalizing L with
  | nil => intro j hj; simp at hj
  | cons b S' ih =>
    have hb : b ≠ hs := fun h => hS (h ▸ List.mem_cons_self)
    have hS' : hs ∉ S' := fun h => hS (List.mem_cons_of_mem b h)
    rw [show 4 * (b :: S').length = 4 + 4 * S'.length by
          simp only [List.length_cons]; ring]
    rw [show (b :: S') ++ hm :: T = b :: (S' ++ hm :: T) from rfl]
    refine NoHaltG.add (swap4_nh b L (S' ++ hm :: T) hb)
      (RevCellsH.swap4 b L (S' ++ hm :: T)) ?_
    exact ih (b :: L) hS'

/-- 出口补一步：`some(0,hz)` 读 `hm`（`≠ hs`）⇒ 落到 `none`（接受态），带子不动。 -/
theorem rev_halt_step (L : List ΓH) (T : List ΓH) :
    RevCellsH.revTM.run 1 (⟨some (0, hz), L, hm, T⟩ : Cfg RevCellsH.QH ΓH)
      = ⟨none, L, hm, T⟩ := by
  show RevCellsH.revTM.step (⟨some (0, hz), L, hm, T⟩ : Cfg RevCellsH.QH ΓH) = _
  have hnh := RevCellsH.revTM_not_halted (some (0, hz)) (by simp) L hm T
  unfold TM.step
  rw [if_neg hnh]
  have h : hm ≠ hs := Ne.symm hs_ne_hm
  simp [RevCellsH.revTM, RevCellsH.revδ, TM.move, h]

/-- 出口那一步也不停机（`some(0,hz) ≠ none`）。 -/
theorem rev_halt_step_nh (L : List ΓH) (T : List ΓH) :
    NoHaltG RevCellsH.revTM (⟨some (0, hz), L, hm, T⟩ : Cfg RevCellsH.QH ΓH) 1 := by
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  rw [show RevCellsH.revTM.run 0 (⟨some (0, hz), L, hm, T⟩ : Cfg RevCellsH.QH ΓH)
      = ⟨some (0, hz), L, hm, T⟩ from rfl, revTM_halted_iff']
  simp

/-- **`revCells_noHalt`**：整串反向搬运 `4·|cells|` 步内不停机。 -/
theorem revCells_noHalt (W : ℕ) (vs : List ℕ) (L T : List ΓH) :
    NoHaltG RevCellsH.revTM
      (⟨some (0, hz), L, hs, ApplyTM.cellsOf W vs ++ hm :: T⟩ : Cfg RevCellsH.QH ΓH)
      (4 * (ApplyTM.cellsOf W vs).length) :=
  walk_swap_nh (ApplyTM.cellsOf W vs) L T (ApplyTM.hs_notMem_cellsOf W vs) (fun h => hs_ne_hm h.symm)

/-! ## 2. `lwTM` 不停机 -/

/-- `lwTM` 停机 ⇔ 状态 `0` 或 `3`（`accept = 0`、`reject = 3`）。 -/
theorem lwTM_halted_iff (q : ℕ) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    lwTM.halted (⟨q, L, g, R⟩ : Cfg ℕ ΓH) ↔ q = 0 ∨ q = 3 := by
  simp [TM.halted, lwTM]

/-- 块内走段（`m+2` 步）不停机。 -/
theorem lw_walk_gen_nh (B : List ΓH) (hB : B = [] ∨ B = [hz]) (m : ℕ) (R : List ΓH) :
    NoHaltG lwTM (⟨2, List.replicate m hw ++ B, hw, R⟩ : Cfg ℕ ΓH) (m + 2) := by
  induction m generalizing R with
  | zero =>
    rcases hB with rfl | rfl
    · -- 底 `[]`：`lw_walk_nil` 后 `lw_halt`
      intro j hj
      have h1 : lwTM.run 1 (⟨2, List.replicate 0 hw ++ [], hw, R⟩ : Cfg ℕ ΓH)
          = ⟨2, [], hz, hw :: R⟩ := lw_walk_nil hw (by decide) R
      rcases Nat.lt_or_ge j 1 with hlt | hge
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [show lwTM.run 0 (⟨2, List.replicate 0 hw ++ [], hw, R⟩ : Cfg ℕ ΓH)
            = ⟨2, List.replicate 0 hw ++ [], hw, R⟩ from rfl, lwTM_halted_iff]; simp
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [h1, lwTM_halted_iff]; simp
    · intro j hj
      have h1 : lwTM.run 1 (⟨2, List.replicate 0 hw ++ [hz], hw, R⟩ : Cfg ℕ ΓH)
          = ⟨2, [], hz, hw :: R⟩ := lw_walk_cons hz [] hw (by decide) R
      rcases Nat.lt_or_ge j 1 with hlt | hge
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [show lwTM.run 0 (⟨2, List.replicate 0 hw ++ [hz], hw, R⟩ : Cfg ℕ ΓH)
            = ⟨2, List.replicate 0 hw ++ [hz], hw, R⟩ from rfl, lwTM_halted_iff]; simp
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [h1, lwTM_halted_iff]; simp
  | succ k ih =>
    intro j hj
    have h1 : lwTM.run 1 (⟨2, List.replicate (k + 1) hw ++ B, hw, R⟩ : Cfg ℕ ΓH)
        = ⟨2, List.replicate k hw ++ B, hw, hw :: R⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact lw_walk_cons hw (List.replicate k hw ++ B) hw (by decide) R
    rcases Nat.lt_or_ge j 1 with hlt | hge
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [show lwTM.run 0 (⟨2, List.replicate (k + 1) hw ++ B, hw, R⟩ : Cfg ℕ ΓH)
          = ⟨2, List.replicate (k + 1) hw ++ B, hw, R⟩ from rfl, lwTM_halted_iff]; simp
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [show j' + 1 = 1 + j' by omega, TM.run_add, h1]
      exact ih (hw :: R) j' (by omega)

/-- **`lw_nh`**：`lw_run` 的 `n+2` 步内不停机。 -/
theorem lw_nh (B : List ΓH) (hB : B = [] ∨ B = [hz]) (n : ℕ) (T : List ΓH) :
    NoHaltG lwTM (⟨1, List.replicate n hw ++ B, hz, T⟩ : Cfg ℕ ΓH) (n + 2) := by
  intro j hj
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rcases hB with rfl | rfl
    · have h1 : lwTM.run 1 (⟨1, List.replicate 0 hw ++ [], hz, T⟩ : Cfg ℕ ΓH)
          = ⟨2, [], hz, hz :: T⟩ := lw_kick_nil hz T
      rcases Nat.lt_or_ge j 1 with hlt | hge
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [show lwTM.run 0 (⟨1, List.replicate 0 hw ++ [], hz, T⟩ : Cfg ℕ ΓH)
            = ⟨1, List.replicate 0 hw ++ [], hz, T⟩ from rfl, lwTM_halted_iff]; simp
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [h1, lwTM_halted_iff]; simp
    · have h1 : lwTM.run 1 (⟨1, List.replicate 0 hw ++ [hz], hz, T⟩ : Cfg ℕ ΓH)
          = ⟨2, [], hz, hz :: T⟩ := lw_kick_cons hz [] hz T
      rcases Nat.lt_or_ge j 1 with hlt | hge
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [show lwTM.run 0 (⟨1, List.replicate 0 hw ++ [hz], hz, T⟩ : Cfg ℕ ΓH)
            = ⟨1, List.replicate 0 hw ++ [hz], hz, T⟩ from rfl, lwTM_halted_iff]; simp
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [h1, lwTM_halted_iff]; simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hkick : lwTM.run 1 (⟨1, List.replicate (k + 1) hw ++ B, hz, T⟩ : Cfg ℕ ΓH)
        = ⟨2, List.replicate k hw ++ B, hw, hz :: T⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact lw_kick_cons hw (List.replicate k hw ++ B) hz T
    rcases Nat.lt_or_ge j 1 with hlt | hge
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [show lwTM.run 0 (⟨1, List.replicate (k + 1) hw ++ B, hz, T⟩ : Cfg ℕ ΓH)
          = ⟨1, List.replicate (k + 1) hw ++ B, hz, T⟩ from rfl, lwTM_halted_iff]; simp
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [show j' + 1 = 1 + j' by omega, TM.run_add, hkick]
      exact lw_walk_gen_nh B hB k (hz :: T) j' (by omega)

/-! ## 3. `moveBlk` 不停机（`pretty` 入口形） -/

/-- **`moveBlk_noHalt_pretty`**：`moveBlk_run_pretty` 的入口形，跑到出口之前不停机。 -/
theorem moveBlk_noHalt_pretty (p q m g : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hg : 1 ≤ g) (L0 T : List ΓH) :
    ∃ N,
      PvsNP.MoveBlkH.moveBlk.run N
        (⟨1, L0, hw,
          List.replicate (p - 1) hw ++
            (hx :: (List.replicate q hw ++
              (ho :: (List.replicate m hw ++
                (ho :: (List.replicate g hw ++ (ho :: T)))))))⟩ : Cfg ℕ ΓH)
        = (⟨0, List.replicate (p + g) hw ++ L0, hz,
            List.replicate (q + m + 2) hz ++ (ho :: T)⟩ : Cfg ℕ ΓH)
      ∧ NoHaltG PvsNP.MoveBlkH.moveBlk
        (⟨1, L0, hw,
          List.replicate (p - 1) hw ++
            (hx :: (List.replicate q hw ++
              (ho :: (List.replicate m hw ++
                (ho :: (List.replicate g hw ++ (ho :: T)))))))⟩ : Cfg ℕ ΓH) N := by
  obtain ⟨N, hrun, hnh⟩ := PvsNP.MoveBlkH.moveBlk_noHalt p q m g hp hq hm hg L0 T
  have hentry : (⟨1, L0, hw,
        List.replicate (p - 1) hw ++
          (hx :: (List.replicate q hw ++
            (ho :: (List.replicate m hw ++
              (ho :: (List.replicate g hw ++ (ho :: T)))))))⟩ : Cfg ℕ ΓH)
      = (⟨1, L0, hw,
        List.replicate (p - 1) hw ++
          (hx :: hw :: List.replicate (q - 1) hw ++
            (ho :: hw :: List.replicate (m - 1) hw ++
              (ho :: hw :: List.replicate (g - 1) hw ++ (ho :: T))))⟩ : Cfg ℕ ΓH) := by
    rw [show q = q - 1 + 1 from by omega, show m = m - 1 + 1 from by omega,
      show g = g - 1 + 1 from by omega]
    simp only [List.replicate_succ, List.cons_append, Nat.add_sub_cancel]
  exact ⟨N, by rw [hentry]; exact hrun, NoHaltG.congr hentry.symm hnh⟩

/-! ## 4. 两段 `seq` 的「跑 + 不停机」包 -/

/-- `Sum.inl` 态永不 halt（复合机的接受/拒绝都在 `Sum.inr`）。 -/
theorem seq_not_halted_inl' {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ ΓH) (N : TM Q₂ ΓH) (q : Q₁) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    ¬ (M.seq N).halted (⟨Sum.inl q, L, g, R⟩ : Cfg (Q₁ ⊕ Q₂) ΓH) := by
  unfold TM.halted
  simp [TM.seq]

/-- `Sum.inr` 态的 halt 判据。 -/
theorem seq_halted_inr {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ ΓH) (N : TM Q₂ ΓH) (q : Q₂) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    (M.seq N).halted (⟨Sum.inr q, L, g, R⟩ : Cfg (Q₁ ⊕ Q₂) ΓH)
      ↔ q = N.accept ∨ q = N.reject := by
  unfold TM.halted
  simp [TM.seq]

/-- **两段 `seq`**：`M` 跑 `t` 步接受（途中不停）→ 交接 → `N` 跑 `s` 步（途中不停）。
给出复合机的 `run` 与 `NoHaltG`。 -/
theorem seq_run_nh {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ ΓH) (N : TM Q₂ ΓH) (hbl : M.blank = N.blank)
    (c : Cfg Q₁ ΓH) (cm cn : Cfg Q₂ ΓH) (t s : ℕ)
    (hrun : M.run t c = ⟨M.accept, cm.left, cm.head, cm.right⟩)
    (hM : NoHaltG M c t)
    (hNrun : N.run s ⟨N.start, cm.left, cm.head, cm.right⟩ = cn)
    (hN : NoHaltG N ⟨N.start, cm.left, cm.head, cm.right⟩ s) :
    (M.seq N).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inr cn.state, cn.left, cn.head, cn.right⟩
    ∧ NoHaltG (M.seq N) ⟨Sum.inl c.state, c.left, c.head, c.right⟩ (t + 1 + s) := by
  have hM' := hM.not_acc_not_rej
  have hN' := hN.not_acc_not_rej
  -- 交接前的同步
  have hinl : ∀ k ≤ t, (M.seq N).run k ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (M.run k c).state, (M.run k c).left, (M.run k c).head, (M.run k c).right⟩ :=
    fun k hk => TM.seq_run_inl_from M N c k (fun i hi => hM' i (by omega))
  -- 交接那一步
  have hstep : (M.seq N).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr N.start, cm.left, cm.head, cm.right⟩ := by
    rw [TM.run_succ (M := M.seq N) t, hinl t le_rfl, hrun, TM.seq_step_accept]
  -- 交接后的同步
  have hinr : ∀ k ≤ s, (M.seq N).run k ⟨Sum.inr N.start, cm.left, cm.head, cm.right⟩
      = ⟨Sum.inr (N.run k ⟨N.start, cm.left, cm.head, cm.right⟩).state,
          (N.run k ⟨N.start, cm.left, cm.head, cm.right⟩).left,
          (N.run k ⟨N.start, cm.left, cm.head, cm.right⟩).head,
          (N.run k ⟨N.start, cm.left, cm.head, cm.right⟩).right⟩ :=
    fun k hk => TM.seq_run_inr M N hbl cm.left cm.head cm.right k (fun i hi => hN' i (by omega))
  constructor
  · rw [show t + 1 + s = (t + 1) + s by omega, TM.run_add, hstep, hinr s le_rfl, hNrun]
  · intro j hj
    rcases lt_or_ge j (t + 1) with hlt | hge
    · rw [hinl j (by omega)]
      exact seq_not_halted_inl' M N _ _ _ _
    · obtain ⟨k, rfl⟩ : ∃ k, j = (t + 1) + k := ⟨j - (t + 1), by omega⟩
      have hk : k < s := by omega
      rw [TM.run_add, hstep, hinr k (by omega)]
      rw [seq_halted_inr]
      exact fun h => h.elim (hN' k hk).1 (hN' k hk).2


/-! ## 5. ② `cntRefill3Seq_run`：四段真串（`mulTape → srTM → moveBlk → lwTM`） -/

/-- `moveBlk ▸ lwTM`。 -/
abbrev mbLw : TM (ℕ ⊕ ℕ) ΓH := PvsNP.MoveBlkH.moveBlk.seq CntRefill3H.lwTM

/-- `srTM ▸ (moveBlk ▸ lwTM)`。 -/
abbrev srMbLw : TM (ℕ ⊕ (ℕ ⊕ ℕ)) ΓH := CntRefill3H.srTM.seq mbLw

/-- ② 的整机：`mulTape ▸ (srTM ▸ (moveBlk ▸ lwTM))`。 -/
abbrev cntSeqTM : TM (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) ΓH := PvsNP.MulOnTapeH.mulTape.seq srMbLw

theorem srTM_halted_iff (q : ℕ) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    CntRefill3H.srTM.halted (⟨q, L, g, R⟩ : Cfg ℕ ΓH) ↔ q = 0 ∨ q = 2 := by
  simp [TM.halted, CntRefill3H.srTM]

/-- 乘积条件：`1 ≤ q*m`。 -/
theorem one_le_mul (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) : 1 ≤ q * m :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

/-- 段 2+3：`moveBlk ▸ lwTM`（`moveBlk` 停机即交接）。 -/
theorem mbLw_run (q m g : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hg : 1 ≤ g) (T : List ΓH) :
    ∃ t,
      mbLw.run t
          (⟨Sum.inl 1, (c3MbIn q m g T).left, (c3MbIn q m g T).head,
            (c3MbIn q m g T).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH)
        = ⟨Sum.inr 0, (c3Out q m g T).left, (c3Out q m g T).head, (c3Out q m g T).right⟩
      ∧ NoHaltG mbLw
          (⟨Sum.inl 1, (c3MbIn q m g T).left, (c3MbIn q m g T).head,
            (c3MbIn q m g T).right⟩ : Cfg (ℕ ⊕ ℕ) ΓH) t := by
  have hqm := one_le_mul q m hq hm
  obtain ⟨N, hrun, hnh⟩ := moveBlk_noHalt_pretty (q * m) q m g hqm hq hm hg [hz] T
  have hlwrun : CntRefill3H.lwTM.run (q * m + g + 2)
      (⟨CntRefill3H.lwTM.start, (c3MbOut q m g T).left, (c3MbOut q m g T).head,
        (c3MbOut q m g T).right⟩ : Cfg ℕ ΓH) = c3Out q m g T := by
    rw [show (⟨CntRefill3H.lwTM.start, (c3MbOut q m g T).left, (c3MbOut q m g T).head,
        (c3MbOut q m g T).right⟩ : Cfg ℕ ΓH) = c3LwIn q m g T from rfl]
    exact cnt3_lw q m g T
  have hlwnh : NoHaltG CntRefill3H.lwTM
      (⟨CntRefill3H.lwTM.start, (c3MbOut q m g T).left, (c3MbOut q m g T).head,
        (c3MbOut q m g T).right⟩ : Cfg ℕ ΓH) (q * m + g + 2) :=
    lw_nh [hz] (Or.inr rfl) (q * m + g) (List.replicate (q + m + 2) hz ++ (ho :: T))
  obtain ⟨hr, hnhb⟩ := seq_run_nh PvsNP.MoveBlkH.moveBlk CntRefill3H.lwTM
    (by rw [PvsNP.MoveBlkH.moveBlk_blank, CntRefill3H.lwTM_blank])
    (c3MbIn q m g T) (c3MbOut q m g T) (c3Out q m g T) N (q * m + g + 2)
    hrun hnh hlwrun hlwnh
  exact ⟨N + 1 + (q * m + g + 2), hr, hnhb⟩

/-- 段 1b+2+3：`srTM ▸ (moveBlk ▸ lwTM)`（右移一格即交接）。 -/
theorem srMbLw_run (q m g : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hg : 1 ≤ g) (T : List ΓH) :
    ∃ t,
      srMbLw.run t
          (⟨Sum.inl 1, (c3SrIn q m g T).left, (c3SrIn q m g T).head,
            (c3SrIn q m g T).right⟩ : Cfg (ℕ ⊕ (ℕ ⊕ ℕ)) ΓH)
        = ⟨Sum.inr (Sum.inr 0), (c3Out q m g T).left, (c3Out q m g T).head,
            (c3Out q m g T).right⟩
      ∧ NoHaltG srMbLw
          (⟨Sum.inl 1, (c3SrIn q m g T).left, (c3SrIn q m g T).head,
            (c3SrIn q m g T).right⟩ : Cfg (ℕ ⊕ (ℕ ⊕ ℕ)) ΓH) t := by
  have hqm := one_le_mul q m hq hm
  have hseam := cnt3_seam1 q m g hqm T
  have hnh1 : NoHaltG CntRefill3H.srTM (c3SrIn q m g T) 1 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [show CntRefill3H.srTM.run 0 (c3SrIn q m g T) = c3SrIn q m g T from rfl,
      srTM_halted_iff]
    simp [c3SrIn]
  obtain ⟨t1, hrun1, hnhb1⟩ := mbLw_run q m g hq hm hg T
  obtain ⟨hr, hnhb⟩ := seq_run_nh CntRefill3H.srTM mbLw
    (by rw [CntRefill3H.srTM_blank, show mbLw.blank = hz from rfl])
    (c3SrIn q m g T)
    (⟨Sum.inl 1, (c3MbIn q m g T).left, (c3MbIn q m g T).head, (c3MbIn q m g T).right⟩
      : Cfg (ℕ ⊕ ℕ) ΓH)
    (⟨Sum.inr 0, (c3Out q m g T).left, (c3Out q m g T).head, (c3Out q m g T).right⟩
      : Cfg (ℕ ⊕ ℕ) ΓH)
    1 t1 hseam hnh1 hrun1 hnhb1
  exact ⟨1 + 1 + t1, hr, hnhb⟩

/-- **② 主交付 `cntRefill3Seq_run`**：四段真串，出口带子与 `cntRefill3_run` 的 `c3Out` 逐字相同
（状态是复合机自己的接受态 `inr(inr(inr 0))`）。 -/
theorem cntRefill3Seq_run (q m g : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hg : 1 ≤ g) (T : List ΓH) :
    ∃ t,
      cntSeqTM.run t
          (⟨Sum.inl 1, (c3In q m g T).left, (c3In q m g T).head, (c3In q m g T).right⟩
            : Cfg (ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) ΓH)
        = ⟨Sum.inr (Sum.inr (Sum.inr 0)), (c3Out q m g T).left, (c3Out q m g T).head,
            (c3Out q m g T).right⟩ := by
  obtain ⟨t1, hrun1, hnh1⟩ := PvsNP.MulOnTapeH.mulTape_noHalt q m hq hm
    (List.replicate g hw ++ ho :: T)
  obtain ⟨t2, hrun2, hnh2⟩ := srMbLw_run q m g hq hm hg T
  obtain ⟨hr, _⟩ := seq_run_nh PvsNP.MulOnTapeH.mulTape srMbLw
    (by rw [PvsNP.MulOnTapeH.mulTape_blank, show srMbLw.blank = hz from rfl])
    (c3In q m g T)
    (⟨Sum.inl 1, (c3SrIn q m g T).left, (c3SrIn q m g T).head, (c3SrIn q m g T).right⟩
      : Cfg (ℕ ⊕ (ℕ ⊕ ℕ)) ΓH)
    (⟨Sum.inr (Sum.inr 0), (c3Out q m g T).left, (c3Out q m g T).head,
      (c3Out q m g T).right⟩ : Cfg (ℕ ⊕ (ℕ ⊕ ℕ)) ΓH)
    t1 t2 hrun1 hnh1 hrun2 hnh2
  exact ⟨t1 + 1 + t2, hr⟩


/-! ## 6. ③ `prepRun_run`：`phaseTM → skipTraceTM → revTM` 三段真串

几何（本链只走到「格串搬左」为止）：

```
入口  ⟨stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩      -- stepHTM 出口的同形（头压 hm）
出口  ⟨·, S.reverse ++ hz^steps ++ L0, hs, hm :: T⟩               -- 弃置区涂掉、格串搬左
```

「头压 `hm`」与「`trace` 之后正好是 `hs`」是**布局假设**（真实回合里 `hs` 格区标记就在那儿）。
第四段（计数器重灌）接在哪儿见 §7 的缺口说明。
-/

/-- `phaseTM ▸ (skipTraceTM N ▸ revTM)`。 -/
abbrev prepRunTM (N : ℕ) : TM (RoundH.QT ⊕ (ℕ ⊕ RevCellsH.QH)) ΓH :=
  RoundH.phaseTM.seq ((CarrierH.skipTraceTM N).seq RevCellsH.revTM)

/-- **③ `prepRun_run`**：相位改名（1 步）+ 跳弃置区（`steps` 步）+ 格串搬左（`4·|S|` 步）。

跳过区的格数取 `N = (hm :: trace.reverse).length`（= `skipTraceSteps trace`，见 `prepRun_steps`），
这样 `skipTraceTM` 的 `start = 2*N` 与入口状态逐字对齐。 -/
theorem prepRun_run (trace : List ΓH) (L0 S T : List ΓH) (hS : hs ∉ S) :
    ∃ t,
      (prepRunTM (hm :: trace.reverse).length).run t
          (⟨Sum.inl RoundH.stExit, L0, hm,
            trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg (RoundH.QT ⊕ (ℕ ⊕ RevCellsH.QH)) ΓH)
        = ⟨Sum.inr (Sum.inr (some (0, hz))),
            S.reverse ++ (List.replicate (hm :: trace.reverse).length hz ++ L0), hs, hm :: T⟩
      ∧ NoHaltG (prepRunTM (hm :: trace.reverse).length)
          (⟨Sum.inl RoundH.stExit, L0, hm,
            trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg (RoundH.QT ⊕ (ℕ ⊕ RevCellsH.QH)) ΓH) t := by
  -- 段 2+3：`skipTraceTM ▸ revTM`
  have hskiprun : (CarrierH.skipTraceTM (hm :: trace.reverse).length).run
      (hm :: trace.reverse).length
      (HeadTM3.cfH (2 * (hm :: trace.reverse).length) L0
        (hm :: (trace.reverse ++ hs :: (S ++ hm :: T))))
      = HeadTM3.cfH 0 (List.replicate (hm :: trace.reverse).length hz ++ L0)
          (hs :: (S ++ hm :: T)) := by
    simpa [CarrierH.skipTraceSteps] using CarrierH.skipTrace_run trace hs L0 (S ++ hm :: T)
  have hskipnh : NoHaltG (CarrierH.skipTraceTM (hm :: trace.reverse).length)
      (HeadTM3.cfH (2 * (hm :: trace.reverse).length) L0
        (hm :: (trace.reverse ++ hs :: (S ++ hm :: T))))
      (hm :: trace.reverse).length :=
    CarrierH.skipTrace_noHalt (hm :: trace.reverse).length (hm :: trace.reverse) L0
      (hs :: (S ++ hm :: T))
  have hrevrun : RevCellsH.revTM.run (4 * S.length)
      (⟨some (0, hz), List.replicate (hm :: trace.reverse).length hz ++ L0, hs,
        S ++ hm :: T⟩ : Cfg RevCellsH.QH ΓH)
      = ⟨some (0, hz), S.reverse ++ (List.replicate (hm :: trace.reverse).length hz ++ L0),
          hs, hm :: T⟩ :=
    RevCellsH.walk_swap S (List.replicate (hm :: trace.reverse).length hz ++ L0) T
  have hrevnh : NoHaltG RevCellsH.revTM
      (⟨some (0, hz), List.replicate (hm :: trace.reverse).length hz ++ L0, hs,
        S ++ hm :: T⟩ : Cfg RevCellsH.QH ΓH) (4 * S.length) :=
    walk_swap_nh S (List.replicate (hm :: trace.reverse).length hz ++ L0) T hS
      (fun h => hs_ne_hm h.symm)
  obtain ⟨hinrun, hinnh⟩ := seq_run_nh (CarrierH.skipTraceTM (hm :: trace.reverse).length)
    RevCellsH.revTM
    (by rw [CarrierH.skipTraceTM_blank, RevCellsH.revTM_blank])
    (HeadTM3.cfH (2 * (hm :: trace.reverse).length) L0
      (hm :: (trace.reverse ++ hs :: (S ++ hm :: T))))
    (⟨some (0, hz), List.replicate (hm :: trace.reverse).length hz ++ L0, hs,
      S ++ hm :: T⟩ : Cfg RevCellsH.QH ΓH)
    (⟨some (0, hz), S.reverse ++ (List.replicate (hm :: trace.reverse).length hz ++ L0),
      hs, hm :: T⟩ : Cfg RevCellsH.QH ΓH)
    (hm :: trace.reverse).length (4 * S.length) hskiprun hskipnh hrevrun hrevnh
  -- 段 1：`phaseTM`
  have hphaserun : RoundH.phaseTM.run 1
      (⟨RoundH.stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg RoundH.QT ΓH)
      = ⟨RoundH.stEntry, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ :=
    RoundH.phaseTM_run L0 hm _
  have hphasenh : NoHaltG RoundH.phaseTM
      (⟨RoundH.stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg RoundH.QT ΓH) 1 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [show RoundH.phaseTM.run 0
        (⟨RoundH.stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg RoundH.QT ΓH)
        = ⟨RoundH.stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ from rfl]
    exact RoundH.phaseTM_not_halted_start L0 hm _
  obtain ⟨hr, hnh⟩ := seq_run_nh RoundH.phaseTM
    ((CarrierH.skipTraceTM (hm :: trace.reverse).length).seq RevCellsH.revTM)
    (by rw [show RoundH.phaseTM.blank = hz from rfl]; rfl)
    (⟨RoundH.stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg RoundH.QT ΓH)
    (⟨Sum.inl (2 * (hm :: trace.reverse).length), L0, hm,
      trace.reverse ++ hs :: (S ++ hm :: T)⟩ : Cfg (ℕ ⊕ RevCellsH.QH) ΓH)
    (⟨Sum.inr (some (0, hz)),
      S.reverse ++ (List.replicate (hm :: trace.reverse).length hz ++ L0),
      hs, hm :: T⟩ : Cfg (ℕ ⊕ RevCellsH.QH) ΓH)
    1 ((hm :: trace.reverse).length + 1 + 4 * S.length) hphaserun hphasenh hinrun hinnh
  exact ⟨1 + 1 + ((hm :: trace.reverse).length + 1 + 4 * S.length), hr, hnh⟩

/-- `N` 用 `skipTraceSteps` 的写法（与 `cntRefill3_run` 的口径一致）。 -/
theorem prepRun_steps (trace : List ΓH) :
    (hm :: trace.reverse).length = CarrierH.skipTraceSteps trace := by
  simp [CarrierH.skipTraceSteps]

/-! ## 7. 缺口：第四段（计数器重灌）为什么没串进来

`cntRefill3Seq`（§5）的入口是 `⟨1, [], hw, hw^q ho hw^m ho hw^g ho T⟩`：**左带空、头压 `hw`**；
而 §6 的出口是 `⟨·, S.reverse ++ hz^steps ++ L0, hs, hm :: T⟩`：**左带非空、头压 `hs`**。
两侧带子不连续（`seq` 只能接同一根带子），所以第四段不能直接用 `TM.seq` 挂上去。差的中间件：

1. 一段「`hs → c0` + 沿左带走到状态块/计数器位」的搬移（见 NOTES_P14_PLAN 的 (c) 段）；
2. 计数器重灌的**落位**：`cntRefill3` 的出口把计数器放在**右带**（`hw^N ++ hz :: …`），
   而 `InterpRound` 入口（`cfgIn`）把计数器放在**左带**（`cntRev q m g ++ hctr :: …`），
   且两边格子数不同（`q*m+g` vs `g+1+q*(m+1)`）——`CntRefillH.stamp_countRun` /
`cntRefill_count_matches` 就是给这件事留的接口。
   （NOTES_P16_CNTREFILL3.md §2.2 早先给的另一条路：停在 `moveBlk` 出口、
   把 `hw^N` 留在左带，形状已接近 `skipDyn` 的计数相。）

所以本轮 ③ 交的是「前三段真串 + 出口格局」；第四段按 NOTES_P16_CNTREFILL3.md §4 已确认
需要先定 §2.2 的接法，再补一条 `prepTailTM`（状态/带子都在本文件里现成）。
-/

end PrepSeqH
end PvsNP

#print axioms PvsNP.PrepSeqH.swap4_nh
#print axioms PvsNP.PrepSeqH.walk_swap_nh
#print axioms PvsNP.PrepSeqH.revCells_noHalt
#print axioms PvsNP.PrepSeqH.lw_nh
#print axioms PvsNP.PrepSeqH.moveBlk_noHalt_pretty
#print axioms PvsNP.PrepSeqH.seq_run_nh
#print axioms PvsNP.PrepSeqH.cntRefill3Seq_run
#print axioms PvsNP.PrepSeqH.prepRun_run
