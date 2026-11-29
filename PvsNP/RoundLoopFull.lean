import PvsNP.MarkerSwapH
import PvsNP.WallHeadH
import PvsNP.RoundIterate

/-!
# P31 第十八棒 A 之二 —— `RoundLoopFull`：整圈走头机 `swapRigTM`

## 这台机干什么

一条腿从墙上出发再回到墙上，把模拟区里相邻两格 `cell a ++ headcell b` 换成 `headcell a ++ cell b`
（即「搬标记」）：墙 → 首格（`wh1TM`，见 `WallHeadH`）→ 交换（`mswapTM`，见 `MarkerSwapH`）
→ 回墙（`retTM`，见 `WallRoundH`）。三台机用 `TM.seq` 串成一台
`swapRigTM := wh1TM ▸ (mswapTM ▸ retTM)`，状态类型 `Sum WH1 (Sum ℕ RT)`。

## 步数账

`wh1Steps W nL + 1`（交棒）+ `mswapSteps W + 1`（交棒）+ `(nL + 3)`（1 步 `turn` + `|A| + 2` 左行）
= `rigSteps W nL` = `2·nL + 4W + 9`（`rigSteps_eq`）。

## 停表义务（P33 A3：已经补完，不再假设）

`TM.seq` 的拼装要求每一段都不提前停机。这三条现在都是**已证定理**（见 `WallHeadH` §8-§11）：

* `WallHeadH.wh1_noHalt`：`wh1TM` 全程不进 `done`/`bad`（`wh1_penult` + 停机吸收）；
* `WallHeadH.ms_noHalt`：`mswapTM` 全程不进 `0`/`4`（`ms_penult` + 停机吸收）；
* `WallHeadH.ret_noHalt`：`retTM` 全程不进 `done`（`rt_penult` + 停机吸收）。

所以 `mswapRet_run`、`swapRig_run` 都是**无条件**定理（`ha`/`hb` 之外没有假设）。
统一的证法：停机后 `TM.step` 不动（`TM.step_of_halted`），所以「第 `N` 步之前那一步的状态
不是停机态」⇒「前 `N` 步都没停」（`WallHeadH.not_halted_run_le`）；每台机只需证**倒数一格**。

## 循环段：标签回入口族（`loopTM`）

`swapRigTM.accept = inr (inr done)` 是**停机态**，而 `RoundIterate.wallEntry` 的 `hR` 槽位要
「入口态 → 入口态」。做法：`loopTM` 与 `swapRigTM` 逐字同表，**只多一条回标边**
`δ (inr (inr done)) _ = (inl scan, _, stay)`，并把 `accept`/`reject` 挪到不可达的 `inl bad`
（这样 `inr (inr done)` 不再是停机态，回标边才走得到）。于是「入口标签」= `inr (inr done)`
既是回合的出口、又是下一回合的入口。

* `loop_eq_swapRig`：`rigSteps` 步之内（`swapRigTM` 没停），`loopTM` 与 `swapRigTM` 逐字同步；
* `loopRound_swap`：**一回合**从入口标签出发、**回到入口标签**，带子逐字
  `cell a ++ headcell b ↦ headcell a ++ cell b` —— 这就是原来「只差交接」的那一条，现在是定理；
* `loopK_run`：`K` 回合的机器级记账（`costSum` 步），每圈的账由 `loopRound_swap` 供给。

**一处硬事实（本轮查明，写进 `NOTES_P31_ROUNDITERATE.md`）**：`RoundIterate.roundIterate_run`
的 `reg` 是**固定**的，而搬标记回合一定改右带（出口首符号 `hhd`、入口首符号 `hz`），
所以那个固定-`reg` 槽位对真回合**不可满足**；真机满足的是「右带逐圈给」的族 `reg : ℕ → List ΓH`。
连着跑第二圈还需要一台把区域**复位**成 `cell a' ++ headcell b'` 的机（区域编码，下一棒）。
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

namespace PvsNP
namespace RoundLoopFull

open PvsNP.HeadTM3
open PvsNP.ApplyTM (hhd cell headcell cbody cellsOf)
open WallHeadH (wh1TM WH1)

/-! ## 1. 整圈走头机 -/

/-- 整圈走头机：`wh1TM ▸ (mswapTM ▸ retTM)`。 -/
def swapRigTM : TM (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH :=
  WallHeadH.wh1TM.seq (MarkerSwapH.mswapTM.seq WallRoundH.retTM)

/-- 整圈步数：`wh1Steps + 1（交棒）+ mswapSteps + 1（交棒）+ (nL + 3)`。 -/
def rigSteps (W nL : ℕ) : ℕ :=
  WallHeadH.wh1Steps W nL + 1 + (MarkerSwapH.mswapSteps W + 1 + (nL + 3))

theorem swapRig_blank : swapRigTM.blank = hz := rfl

/-- `hs` 不在 `(cellsOf vsL).reverse` 里。 -/
theorem hs_notMem_rev (W : ℕ) (vsL : List ℕ) : hs ∉ (cellsOf W vsL).reverse := by
  intro h
  exact PvsNP.ApplyTM.hs_notMem_cellsOf W vsL (List.mem_reverse.mp h)

/-! ## 2. `seq` 复合体沿途不停机（两半的停表义务抬到复合体上） -/

/-- **`seq` 复合体沿途不停机**：把两半的停表义务抬到复合体上
（`i ≤ t` 时状态是 `Sum.inl`，之后是 `Sum.inr`）。 -/
theorem seq_noHalt_from {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ ΓH) (N : TM Q₂ ΓH) (hbl : M.blank = N.blank) (c c' : Cfg Q₁ ΓH)
    {t s : ℕ} (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : c'.state = M.accept)
    (hst : N.start ≠ N.accept ∧ N.start ≠ N.reject)
    (hN : ∀ i < s, (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.accept
      ∧ (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.reject) :
    ∀ i < t + 1 + s,
      ((M.seq N).run i ⟨Sum.inl c.state, c.left, c.head, c.right⟩).state
          ≠ Sum.inr N.accept
      ∧ ((M.seq N).run i ⟨Sum.inl c.state, c.left, c.head, c.right⟩).state
          ≠ Sum.inr N.reject := by
  subst hrun
  intro i hi
  have hinl : ∀ j ≤ t,
      ((M.seq N).run j ⟨Sum.inl c.state, c.left, c.head, c.right⟩)
        = ⟨Sum.inl (M.run j c).state, (M.run j c).left, (M.run j c).head,
            (M.run j c).right⟩ := by
    intro j hj
    exact TM.seq_run_inl_from M N c j (fun k hk => hM k (by omega))
  have hhand : (M.seq N).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr N.start, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩ := by
    rw [TM.run_succ, hinl t (by omega), hacc, TM.seq_step_accept]
  by_cases h1 : i ≤ t
  · rw [hinl i h1]
    exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  · by_cases h2 : i = t + 1
    · subst h2
      rw [hhand]
      exact ⟨fun h => hst.1 (Sum.inr.inj h), fun h => hst.2 (Sum.inr.inj h)⟩
    · have hi2 : i = (t + 1) + (i - (t + 1)) := by omega
      have hj : i - (t + 1) < s := by omega
      rw [hi2, TM.run_add, hhand,
        TM.seq_run_inr M N hbl _ _ _ (i - (t + 1)) (fun k hk => hN k (by omega))]
      exact ⟨fun h => (hN _ hj).1 (Sum.inr.inj h), fun h => (hN _ hj).2 (Sum.inr.inj h)⟩

/-- 字面格局的四条投影（`rfl`，当 `rw`/`simp` 规则用）。 -/
theorem state_mk {Q : Type} (q : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (⟨q, l, a, r⟩ : Cfg Q ΓH).state = q := rfl

theorem left_mk {Q : Type} (q : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (⟨q, l, a, r⟩ : Cfg Q ΓH).left = l := rfl

theorem head_mk {Q : Type} (q : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (⟨q, l, a, r⟩ : Cfg Q ΓH).head = a := rfl

theorem right_mk {Q : Type} (q : Q) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    (⟨q, l, a, r⟩ : Cfg Q ΓH).right = r := rfl

/-- 整圈步数闭式：`2·nL + 4W + 9`。 -/
theorem rigSteps_eq (W nL : ℕ) : rigSteps W nL = 2 * nL + 4 * W + 9 := by
  simp only [rigSteps, WallHeadH.wh1Steps, MarkerSwapH.mswapSteps]
  omega

/-! ## 3. 回墙腿（`turn` 一步 + `simRegion_to_wall`） -/

/-- 回墙腿：从 `turn` 出发 `nL + 3` 步站回墙上 `hs`（`1` 步交棒 + `|A| + 2` 左行）。 -/
theorem retLeg (W : ℕ) (vsL : List ℕ) (L T : List ΓH) :
    WallRoundH.retTM.run ((cellsOf W vsL).length + 3)
      ⟨WallRoundH.RT.turn, (cellsOf W vsL).reverse ++ hs :: L, hhd, T⟩
    = ⟨WallRoundH.RT.done, L, hs, cellsOf W vsL ++ hhd :: T⟩ := by
  rw [show (cellsOf W vsL).length + 3 = 1 + ((cellsOf W vsL).length + 2) from by omega,
    TM.run_add]
  rw [show (⟨WallRoundH.RT.turn, (cellsOf W vsL).reverse ++ hs :: L, hhd, T⟩ : Cfg WallRoundH.RT ΓH)
      = WallRoundH.cfR WallRoundH.RT.turn ((cellsOf W vsL).reverse ++ hs :: L) (hhd :: T) from rfl]
  rw [WallRoundH.s_turn]
  rw [show WallRoundH.cfR WallRoundH.RT.walk ((cellsOf W vsL).reverse ++ hs :: L) (hhd :: T)
      = (⟨WallRoundH.RT.walk, (cellsOf W vsL).reverse ++ hs :: L, hhd, T⟩ :
          Cfg WallRoundH.RT ΓH) from rfl]
  exact WallHeadH.simRegion_to_wall W vsL L T hhd WallHeadH.wh_hs_ne_hhd.symm

/-! ## 4. 内层复合：`mswapTM ▸ retTM`（**无条件**） -/

/-- 内层腿的停表义务：`mswap ▸ ret` 全程状态不是 `inr done`（接受 = 拒绝）。 -/
theorem mswapRet_noHalt (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) :
    ∀ i < MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3),
      ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run i
        ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩).state ≠ Sum.inr WallRoundH.RT.done
      ∧ ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run i
        ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩).state ≠ Sum.inr WallRoundH.RT.done := by
  have hbl : MarkerSwapH.mswapTM.blank = WallRoundH.retTM.blank := by
    rw [MarkerSwapH.mswap_blank]; rfl
  have h3nh := WallHeadH.ret_noHalt ((cellsOf W vsL).reverse) (hs_notMem_rev W vsL)
    hhd WallHeadH.wh_hs_ne_hhd.symm L (cbody W a ++ hz :: (cbody W b ++ rest))
  have h3nh' : ∀ i < (cellsOf W vsL).length + 3,
      (WallRoundH.retTM.run i
        ⟨WallRoundH.RT.turn, (cellsOf W vsL).reverse ++ hs :: L, hhd,
          cbody W a ++ hz :: (cbody W b ++ rest)⟩).state ≠ WallRoundH.RT.done := by
    intro i hi
    exact h3nh i (by rw [List.length_reverse]; exact hi)
  intro i hi
  exact seq_noHalt_from (M := MarkerSwapH.mswapTM) (N := WallRoundH.retTM) hbl
    (MarkerSwapH.mswapIn W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)
    (MarkerSwapH.mswapOut W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)
    (MarkerSwapH.mswap_run W a b ha hb _ rest)
    (WallHeadH.ms_noHalt W a b ha hb ((cellsOf W vsL).reverse ++ hs :: L) rest)
    rfl ⟨by decide, by decide⟩
    (fun j hj => ⟨h3nh' j (by omega), h3nh' j (by omega)⟩) i hi

/-- **内层腿主定理（无条件）**：`mswap ▸ ret` 从 `hz`（块首）出发，
`mswapSteps + 1 + (nL + 3)` 步后回到墙上，右带 = `cellsOf vsL ++ hhd :: …`。 -/
theorem mswapRet_run (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) :
    (MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
      (MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3))
      ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
        cbody W a ++ hhd :: (cbody W b ++ rest)⟩
    = ⟨Sum.inr WallRoundH.RT.done, L, hs,
        cellsOf W vsL ++ hhd :: (cbody W a ++ hz :: (cbody W b ++ rest))⟩ := by
  have hbl : MarkerSwapH.mswapTM.blank = WallRoundH.retTM.blank := by
    rw [MarkerSwapH.mswap_blank]; rfl
  have h3nh := WallHeadH.ret_noHalt ((cellsOf W vsL).reverse) (hs_notMem_rev W vsL)
    hhd WallHeadH.wh_hs_ne_hhd.symm L (cbody W a ++ hz :: (cbody W b ++ rest))
  have h3nh' : ∀ i < (cellsOf W vsL).length + 3,
      (WallRoundH.retTM.run i
        ⟨WallRoundH.RT.turn, (cellsOf W vsL).reverse ++ hs :: L, hhd,
          cbody W a ++ hz :: (cbody W b ++ rest)⟩).state ≠ WallRoundH.RT.done := by
    intro i hi
    exact h3nh i (by rw [List.length_reverse]; exact hi)
  have h2 := TM.seq_run_accept_from' (M := MarkerSwapH.mswapTM) (N := WallRoundH.retTM) hbl
    (c := MarkerSwapH.mswapIn W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)
    (c' := MarkerSwapH.mswapOut W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)
    (MarkerSwapH.mswap_run W a b ha hb _ rest)
    (WallHeadH.ms_noHalt W a b ha hb ((cellsOf W vsL).reverse ++ hs :: L) rest) rfl
    ((cellsOf W vsL).length + 3)
    (fun i hi => ⟨h3nh' i hi, h3nh' i hi⟩)
  simp only [MarkerSwapH.mswapIn, MarkerSwapH.mswapOut] at h2
  rw [show MarkerSwapH.mswapTM.start = 1 from rfl]
  rw [h2]
  rw [show WallRoundH.retTM.start = WallRoundH.RT.turn from rfl]
  rw [retLeg W vsL L (cbody W a ++ hz :: (cbody W b ++ rest))]

/-! ## 5. 整圈机主定理（**无条件**） -/

/-- **整圈主定理**：墙上出发（左带 `L`、右带 `cellsOf vsL ++ cell a ++ headcell b ++ rest`），
`rigSteps W nL` 步后回到墙上，右带变成 `cellsOf vsL ++ headcell a ++ cell b ++ rest`
（即 `cell a ++ headcell b ↦ headcell a ++ cell b`，读头回 `hs`）。

三条停表义务全部已证（`WallHeadH.wh1_noHalt`/`ms_noHalt`/`ret_noHalt`），所以除
`a + 2 ≤ W`、`b + 2 ≤ W` 两条几何前提外**没有假设**。 -/
theorem swapRig_run (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) :
    swapRigTM.run (rigSteps W (cellsOf W vsL).length)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
        cellsOf W vsL ++ hhd :: (cbody W a ++ hz :: (cbody W b ++ rest))⟩ := by
  have h1 := WallHeadH.wh1_run W a b vsL rest L ha
  have hbl : WallHeadH.wh1TM.blank
      = (MarkerSwapH.mswapTM.seq WallRoundH.retTM).blank := by
    rw [WallHeadH.wh1_blank]
    rw [show (MarkerSwapH.mswapTM.seq WallRoundH.retTM).blank = MarkerSwapH.mswapTM.blank
      from rfl, MarkerSwapH.mswap_blank]
  have h3 := TM.seq_run_accept_from' (M := WallHeadH.wh1TM)
    (N := MarkerSwapH.mswapTM.seq WallRoundH.retTM) hbl
    (c := ⟨WallHeadH.WH1.scan, L, hs,
      cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩)
    (c' := ⟨WallHeadH.WH1.done, (cellsOf W vsL).reverse ++ hs :: L, hz,
      cbody W a ++ hhd :: (cbody W b ++ rest)⟩)
    h1 (WallHeadH.wh1_noHalt W a b vsL rest L ha) rfl
    (MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3))
    (fun i hi => mswapRet_noHalt W a b vsL rest L ha hb i hi)
  have hunfold : rigSteps W (cellsOf W vsL).length
      = WallHeadH.wh1Steps W (cellsOf W vsL).length + 1
        + (MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3)) := rfl
  rw [hunfold] at *
  rw [show swapRigTM
      = WallHeadH.wh1TM.seq (MarkerSwapH.mswapTM.seq WallRoundH.retTM) from rfl]
  rw [show (⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ :
          Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH)
      = ⟨Sum.inl (⟨WallHeadH.WH1.scan, L, hs,
            cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ : Cfg WallHeadH.WH1 ΓH).state,
          (⟨WallHeadH.WH1.scan, L, hs,
            cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ : Cfg WallHeadH.WH1 ΓH).left,
          (⟨WallHeadH.WH1.scan, L, hs,
            cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ : Cfg WallHeadH.WH1 ΓH).head,
          (⟨WallHeadH.WH1.scan, L, hs,
            cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ : Cfg WallHeadH.WH1 ΓH).right⟩
      from rfl]
  rw [h3]
  have hleg' : (MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
      (MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3))
      ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
        (⟨WallHeadH.WH1.done, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩ : Cfg WallHeadH.WH1 ΓH).left,
        (⟨WallHeadH.WH1.done, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩ : Cfg WallHeadH.WH1 ΓH).head,
        (⟨WallHeadH.WH1.done, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩ : Cfg WallHeadH.WH1 ΓH).right⟩
      = ⟨Sum.inr WallRoundH.RT.done, L, hs,
          cellsOf W vsL ++ hhd :: (cbody W a ++ hz :: (cbody W b ++ rest))⟩ :=
    mswapRet_run W a b vsL rest L ha hb
  rw [hleg']

/-- 同一条主定理，出口写成格语言（`headcell a ++ cell b`）。 -/
theorem swapRig_run_cell (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) :
    swapRigTM.run (rigSteps W (cellsOf W vsL).length)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
        cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩ := by
  rw [swapRig_run W a b vsL rest L ha hb]
  simp only [headcell, cell, List.cons_append, List.append_assoc]

/-! ## 6. 整圈机不停机（给 `loopTM` 的同步引理用） -/

/-- **整圈机全程不停机**：`rigSteps` 步之内状态既不是 `inr (inr done)`（接受 = 拒绝），
也不是 `inl bad`。前半段是 `wh1` 的 `inl` 态（`wh1_noHalt`），后半段是内层腿的 `inr` 态。 -/
theorem swapRig_noHalt (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) :
    ∀ i < rigSteps W (cellsOf W vsL).length,
      (swapRigTM.run i ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩).state
        ≠ Sum.inr (Sum.inr WallRoundH.RT.done)
      ∧ (swapRigTM.run i ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩).state
        ≠ Sum.inl WallHeadH.WH1.bad := by
  have h1nh := WallHeadH.wh1_noHalt W a b vsL rest L ha
  have hinner := mswapRet_noHalt W a b vsL rest L ha hb
  have hbl : WallHeadH.wh1TM.blank
      = (MarkerSwapH.mswapTM.seq WallRoundH.retTM).blank := by
    rw [WallHeadH.wh1_blank]
    rw [show (MarkerSwapH.mswapTM.seq WallRoundH.retTM).blank = MarkerSwapH.mswapTM.blank
      from rfl, MarkerSwapH.mswap_blank]
  have hcomp : swapRigTM
      = WallHeadH.wh1TM.seq (MarkerSwapH.mswapTM.seq WallRoundH.retTM) := rfl
  -- 交棒那一步（`wh1` 接受 → 内层起点）
  have hhand : swapRigTM.run (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
      = ⟨Sum.inr (MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
          (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩ := by
    rw [hcomp, TM.run_succ,
      TM.seq_run_inl_from _ _ _ (WallHeadH.wh1Steps W (cellsOf W vsL).length)
        (fun k hk => ⟨(h1nh k hk).1, (h1nh k hk).2⟩),
      WallHeadH.wh1_run W a b vsL rest L ha, state_mk, left_mk, head_mk, right_mk,
      show (Sum.inl WallHeadH.WH1.done : Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT))
        = Sum.inl WallHeadH.wh1TM.accept from rfl, TM.seq_step_accept]
  intro i hi
  have hi' : i < WallHeadH.wh1Steps W (cellsOf W vsL).length + 1
      + (MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3)) := hi
  by_cases hi1 : i ≤ WallHeadH.wh1Steps W (cellsOf W vsL).length
  · -- 前半段：状态是 `inl`
    rw [hcomp,
      TM.seq_run_inl_from _ _ _ i
        (fun k hk => ⟨(h1nh k (by omega)).1, (h1nh k (by omega)).2⟩),
      state_mk]
    rcases lt_or_eq_of_le hi1 with hlt | heq
    · exact ⟨Sum.inl_ne_inr, fun h => (h1nh i hlt).2 (Sum.inl.inj h)⟩
    · subst heq
      rw [WallHeadH.wh1_run W a b vsL rest L ha, state_mk]
      exact ⟨Sum.inl_ne_inr, fun h => by cases h⟩
  · -- 后半段：状态是 `inr`
    have hi2 : i = (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1)
        + (i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1)) := by omega
    have hj : i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1)
        < MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3) := by omega
    have hcfg : swapRigTM.run i
        ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
          cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
        = ⟨Sum.inr ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
              (i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1))
              ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
                (cellsOf W vsL).reverse ++ hs :: L, hz,
                cbody W a ++ hhd :: (cbody W b ++ rest)⟩).state,
            ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
              (i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1))
              ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
                (cellsOf W vsL).reverse ++ hs :: L, hz,
                cbody W a ++ hhd :: (cbody W b ++ rest)⟩).left,
            ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
              (i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1))
              ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
                (cellsOf W vsL).reverse ++ hs :: L, hz,
                cbody W a ++ hhd :: (cbody W b ++ rest)⟩).head,
            ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
              (i - (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1))
              ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
                (cellsOf W vsL).reverse ++ hs :: L, hz,
                cbody W a ++ hhd :: (cbody W b ++ rest)⟩).right⟩ := by
      rw [hi2, TM.run_add, hhand, hcomp,
        TM.seq_run_inr _ _ hbl _ _ _ _ (fun k hk => hinner k (by omega))]
      rw [Nat.add_sub_cancel_left]
    rw [congrArg Cfg.state hcfg, state_mk]
    exact ⟨fun h => (hinner _ hj).1 (Sum.inr.inj h), fun h => by cases h⟩

/-! ## 7. 循环段：标签回入口族（`loopTM`） -/

/-- **回合机**：与 `swapRigTM` 逐字同表，只多一条**回标边**
`inr (inr done) → inl scan`（带子不动）；接受/拒绝挪到不可达的 `inl bad`。
于是「入口标签」= `inr (inr done)` 既是回合的出口、又是下一个回合的入口（非停机态，跑得动）。 -/
def loopTM : TM (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH where
  start := Sum.inr (Sum.inr WallRoundH.RT.done)
  accept := Sum.inl WallHeadH.WH1.bad
  reject := Sum.inl WallHeadH.WH1.bad
  blank := hz
  inp := inpB
  δ := fun q g =>
    if q = Sum.inr (Sum.inr WallRoundH.RT.done) then
      (Sum.inl WallHeadH.WH1.scan, g, Dir.stay)
    else swapRigTM.δ q g

theorem loop_blank : loopTM.blank = hz := rfl

theorem loop_start : loopTM.start = Sum.inr (Sum.inr WallRoundH.RT.done) := rfl

/-- 一步 = `step`（定义展开，`rfl`）。 -/
theorem loop_run_one (c : Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH) :
    loopTM.run 1 c = loopTM.step c := rfl

/-- `inr (inr done)` 不是 `loopTM` 的停机态（它只是回合的接缝）。 -/
theorem loop_not_halted (c : Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH)
    (h : c.state ≠ Sum.inl WallHeadH.WH1.bad) : ¬ loopTM.halted c := by
  intro hh
  rcases hh with h' | h'
  · exact h h'
  · exact h h'

/-- 两条机在「不是接缝、不是 `bad`」的格局上**一步一致**。 -/
theorem loop_step_eq (c : Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH)
    (hne : c.state ≠ Sum.inr (Sum.inr WallRoundH.RT.done))
    (hbad : c.state ≠ Sum.inl WallHeadH.WH1.bad) :
    loopTM.step c = swapRigTM.step c := by
  have hn1 : ¬ loopTM.halted c := loop_not_halted c hbad
  have hn2 : ¬ swapRigTM.halted c := by
    intro hh
    rcases hh with h' | h'
    · exact hne h'
    · exact hne h'
  have hδ : loopTM.δ c.state c.head = swapRigTM.δ c.state c.head := by
    show (if c.state = Sum.inr (Sum.inr WallRoundH.RT.done) then
        (Sum.inl WallHeadH.WH1.scan, c.head, Dir.stay)
      else swapRigTM.δ c.state c.head) = swapRigTM.δ c.state c.head
    rw [if_neg hne]
  unfold TM.step
  rw [if_neg hn1, if_neg hn2, hδ]
  obtain ⟨s', a', dd⟩ := swapRigTM.δ c.state c.head
  cases dd <;> simp only [TM.move] <;> rfl

/-- **桥**：接缝之前没停过，`loopTM` 与 `swapRigTM` 逐字同步。 -/
theorem loop_eq_swapRig (c : Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH) (n : ℕ)
    (h : ∀ j < n, ¬ swapRigTM.halted (swapRigTM.run j c)
      ∧ (swapRigTM.run j c).state ≠ Sum.inl WallHeadH.WH1.bad) :
    ∀ i ≤ n, loopTM.run i c = swapRigTM.run i c := by
  intro i hi
  induction i with
  | zero => rfl
  | succ k ih =>
    have hk : k < n := by omega
    rw [TM.run_succ, TM.run_succ, ih (by omega),
      loop_step_eq _ (fun hh => (h k hk).1 (Or.inl hh)) (h k hk).2]

/-- **一回合：标签回入口族**（这是 `hR` 槽位里原先缺的那一条）。
从入口标签 `inr (inr done)` 出发，`1 + rigSteps` 步后**回到同一个标签**，
带子逐字 `cellsOf vsL ++ cell a ++ headcell b ++ rest ↦ cellsOf vsL ++ headcell a ++ cell b ++ rest`。 -/
theorem loopRound_swap (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) :
    loopTM.run (1 + rigSteps W (cellsOf W vsL).length)
      ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
        cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩ := by
  -- ① 回标一步：带子不动、状态回 `scan`
  have hstep1 : loopTM.run 1
      ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
      = ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
          cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ := by
    rw [loop_run_one]
    have hnh : ¬ loopTM.halted
        (⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
          cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ :
            Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH) := by
      intro hh
      rcases hh with h' | h'
      · have h2 : (Sum.inr (Sum.inr WallRoundH.RT.done)
            : Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) = Sum.inl WallHeadH.WH1.bad := h'
        cases h2
      · have h2 : (Sum.inr (Sum.inr WallRoundH.RT.done)
            : Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) = Sum.inl WallHeadH.WH1.bad := h'
        cases h2
    unfold TM.step
    rw [if_neg hnh]
    show loopTM.move (Sum.inl WallHeadH.WH1.scan) L hs
      (cellsOf W vsL ++ cell W a ++ headcell W b ++ rest) Dir.stay = _
    rfl
  -- ② 整圈（真机同步）
  have hbr := loop_eq_swapRig
    (c := ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
      cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩)
    (n := rigSteps W (cellsOf W vsL).length)
    (fun j hj => by
      obtain ⟨h1, h2⟩ := swapRig_noHalt W a b vsL rest L ha hb j hj
      exact ⟨fun hh => hh.elim h1 h1, h2⟩)
  have heq : loopTM.run (rigSteps W (cellsOf W vsL).length)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
      = swapRigTM.run (rigSteps W (cellsOf W vsL).length)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩ :=
    hbr (rigSteps W (cellsOf W vsL).length) (le_refl _)
  rw [TM.run_add, hstep1, heq, swapRig_run_cell W a b vsL rest L ha hb]

/-- **`K` 回合的记账骨架（右带逐圈给）**：给定每圈的「入口带子 → 出口带子」账
（每条都由 `loopRound_swap` 供给 —— 见下面的 `loopRound_swap`），`K` 圈共 `costSum` 步。

**注意（本轮新查明的硬事实）**：连续两圈要求第 `r+1` 圈入口仍是 `cell a' ++ headcell b'` 形状，
而 `loopTM` 自己只保证**一回合**（搬完标记后带子是 `headcell a ++ cell b`，首符号 `hhd ≠ hz`）——
所以搬标记回合**不可能**在固定右带 `reg` 上连跑两圈（`RoundIterate.roundIterate_run` 的
`reg` 槽位对它严格不可满足）。把形状**复位**是区域编码那台机（`UniformCell` 那套，下一棒）的事。 -/
theorem loopK_run (W : ℕ) (K : ℕ) (L : List ΓH) (reg : ℕ → List ΓH) (cost : ℕ → ℕ)
    (hstep : ∀ r < K, loopTM.run (cost r)
        ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs, reg r⟩
      = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs, reg (r + 1)⟩) :
    loopTM.run (PvsNP.StepLoopH.costSum cost K)
      ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs, reg 0⟩
    = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs, reg K⟩ := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [show PvsNP.StepLoopH.costSum cost (K + 1)
        = PvsNP.StepLoopH.costSum cost K + cost K from rfl,
      TM.run_add, ih (fun r hr => hstep r (by omega)), hstep K (by omega)]

/-- `k` 圈骨架（`RoundIterate.roundIterate_run` 的直接收口，保留原签名）。 -/
theorem roundLoop_run {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (s : Q) (reg : List ΓH)
    (n q k : ℕ) (cost : ℕ → ℕ)
    (hR : ∀ r, R.run (cost r) (RoundIterate.wallEntry s (RoundIterate.roundIterate r (n, q, k)) reg)
      = RoundIterate.wallEntry s (RoundIterate.roundIterate (r + 1) (n, q, k)) reg)
    (K : ℕ) :
    R.run (PvsNP.StepLoopH.costSum cost K) (RoundIterate.wallEntry s (n, q, k) reg)
      = RoundIterate.wallEntry s (RoundIterate.roundIterate K (n, q, k)) reg :=
  RoundIterate.roundIterate_run R s reg n q k cost hR K

/-! ## 8. 最小义务版 + 真机复验 -/

/-- **整圈主定理（格语言、`2·nL + 4W + 9` 步）**：`swapRig_run_cell` 的步数闭式改写。 -/
theorem swapRig_run_hnh (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) :
    swapRigTM.run (2 * (cellsOf W vsL).length + 4 * W + 9)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
        cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩ := by
  rw [← rigSteps_eq]
  exact swapRig_run_cell W a b vsL rest L ha hb

/-- **真机复验**：`W = 2`、`a = b = 0`、`vsL = []`（`cell 2 0 = [hz, ho]`、
`headcell 2 0 = [hhd, ho]`），真跑 `17 = 2·0 + 4·2 + 9` 步。 -/
theorem swapRig_demo :
    swapRigTM.run 17
        (⟨Sum.inl WallHeadH.WH1.scan, [], hs, [hz, ho, hhd, ho]⟩ :
          Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH)
      = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), [], hs, [hhd, ho, hz, ho]⟩ := by
  decide

/-- 同一实例写成格语言：`cell 0 ++ headcell 0 ↦ headcell 0 ++ cell 0`。 -/
theorem swapRig_demo_cell :
    swapRigTM.run 17
        (⟨Sum.inl WallHeadH.WH1.scan, [], hs, cell 2 0 ++ headcell 2 0⟩ :
          Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH)
      = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), [], hs, headcell 2 0 ++ cell 2 0⟩ := by
  decide

/-- **整回合真机复验**（`loopTM`，`18 = 1 + 17` 步）：入口标签 = 出口标签。 -/
theorem loopRound_demo :
    loopTM.run 18
        (⟨Sum.inr (Sum.inr WallRoundH.RT.done), [], hs, [hz, ho, hhd, ho]⟩ :
          Cfg (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH)
      = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), [], hs, [hhd, ho, hz, ho]⟩ := by
  decide

end RoundLoopFull
end PvsNP

#print axioms PvsNP.RoundLoopFull.seq_noHalt_from
#print axioms PvsNP.RoundLoopFull.retLeg
#print axioms PvsNP.RoundLoopFull.mswapRet_noHalt
#print axioms PvsNP.RoundLoopFull.mswapRet_run
#print axioms PvsNP.RoundLoopFull.swapRig_run
#print axioms PvsNP.RoundLoopFull.swapRig_run_cell
#print axioms PvsNP.RoundLoopFull.swapRig_noHalt
#print axioms PvsNP.RoundLoopFull.loopRound_swap
#print axioms PvsNP.RoundLoopFull.loopK_run
#print axioms PvsNP.RoundLoopFull.roundLoop_run
#print axioms PvsNP.RoundLoopFull.swapRig_run_hnh
#print axioms PvsNP.RoundLoopFull.swapRig_demo
#print axioms PvsNP.RoundLoopFull.loopRound_demo
