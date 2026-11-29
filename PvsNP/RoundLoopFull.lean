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
= `rigSteps W nL`。

## 如实报缺（不硬凑）

`TM.seq` 的拼装需要**每一段都不提前停机**。本文件把三条都作为**假设**收进来：

* `h1nh`：腿① 全程 `wh1TM` 不进 `done`/`bad`（`WallHeadH` 里只证了解块体两相位的状态不变式；
  右扫段来自通用 `walkHit`，没有现成的安全引理，与 `roundFull3_run` 的 `h1nh` 先例同类）；
* `h2nh`：`mswapTM` 全程不进 `0`/`4`（`MarkerSwapH.mswap_not_halted` 只给单步形态，未做成全程引理）；
* `h3nh`：`retTM` 全程不进 `done`（`retWalk` 同样只有「走了多少步」没有「途中不停」）。

这不是新窟窿，是既有三件交付里同一类未做的停表义务一次性摊在装配处；下一棒可以由
`stepR`/`mswap_not_halted`/`stepOf` 逐段归纳补齐后，把这三条假设从签名里删掉。

## 循环段

`roundLoop_run` 直接把 `RoundIterate.roundIterate_run` 的 `hR` 槽位收进来说明「整圈机怎么吃
`k` 圈」；`roundLoop_iterate` 给出 `k` 圈后的入口带形。**per-round 的 `h` 还需把
`cellsOf vsL`/`rest` 与 `stateIn`/`roundIterate` 的区域编码对上**（`UniformCell` 那套），
本文件不假装已经做完 —— 这是下一棒。
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

namespace PvsNP
namespace RoundLoopFull

open PvsNP.HeadTM3
open PvsNP.ApplyTM (hhd cell headcell cbody cellsOf)

/-! ## 1. 整圈走头机 -/

/-- 整圈走头机：`wh1TM ▸ (mswapTM ▸ retTM)`。 -/
def swapRigTM : TM (Sum WallHeadH.WH1 (Sum ℕ WallRoundH.RT)) ΓH :=
  WallHeadH.wh1TM.seq (MarkerSwapH.mswapTM.seq WallRoundH.retTM)

/-- 整圈步数：`wh1Steps + 1（交棒）+ mswapSteps + 1（交棒）+ (nL + 3)`。 -/
def rigSteps (W nL : ℕ) : ℕ :=
  WallHeadH.wh1Steps W nL + 1 + (MarkerSwapH.mswapSteps W + 1 + (nL + 3))

theorem swapRig_blank : swapRigTM.blank = hz := rfl

/-! ## 2. 回墙腿（`turn` 一步 + `simRegion_to_wall`） -/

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

/-! ## 3. 内层复合：`mswapTM ▸ retTM` -/

theorem mswapRet_run (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (h2nh : ∀ i < MarkerSwapH.mswapSteps W,
      (MarkerSwapH.mswapTM.run i
        (MarkerSwapH.mswapIn W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)).state ≠ 0
      ∧ (MarkerSwapH.mswapTM.run i
        (MarkerSwapH.mswapIn W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)).state ≠ 4)
    (h3nh : ∀ i < (cellsOf W vsL).length + 3,
      (WallRoundH.retTM.run i
        ⟨WallRoundH.RT.turn, (cellsOf W vsL).reverse ++ hs :: L, hhd,
          cbody W a ++ hz :: (cbody W b ++ rest)⟩).state ≠ WallRoundH.RT.done) :
    (MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
      (MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3))
      ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
        cbody W a ++ hhd :: (cbody W b ++ rest)⟩
    = ⟨Sum.inr WallRoundH.RT.done, L, hs,
        cellsOf W vsL ++ hhd :: (cbody W a ++ hz :: (cbody W b ++ rest))⟩ := by
  have hbl : MarkerSwapH.mswapTM.blank = WallRoundH.retTM.blank := by
    rw [MarkerSwapH.mswap_blank]; rfl
  have h2 := TM.seq_run_accept_from' (M := MarkerSwapH.mswapTM) (N := WallRoundH.retTM) hbl
    (c := MarkerSwapH.mswapIn W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)
    (c' := MarkerSwapH.mswapOut W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)
    (MarkerSwapH.mswap_run W a b ha hb _ rest) h2nh rfl ((cellsOf W vsL).length + 3)
    (fun i hi => ⟨h3nh i hi, h3nh i hi⟩)
  simp only [MarkerSwapH.mswapIn, MarkerSwapH.mswapOut] at h2
  rw [show MarkerSwapH.mswapTM.start = 1 from rfl]
  rw [h2]
  rw [show WallRoundH.retTM.start = WallRoundH.RT.turn from rfl]
  rw [retLeg W vsL L (cbody W a ++ hz :: (cbody W b ++ rest))]

/-! ## 4. 整圈机主定理 -/

/-- **整圈主定理**：墙上出发（左带 `L`、右带 `cellsOf vsL ++ cell a ++ headcell b ++ rest`），
`rigSteps W nL` 步后回到墙上，右带变成 `cellsOf vsL ++ headcell a ++ cell b ++ rest`
（即 `cell a ++ headcell b ↦ headcell a ++ cell b`，读头回 `hs`）。

三条停表义务 `h1nh`/`h2nh`/`h3nh` 如文件头所述，作为假设收进来。 -/
theorem swapRig_run (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (h1nh : ∀ i < WallHeadH.wh1Steps W (cellsOf W vsL).length,
      (WallHeadH.wh1TM.run i ⟨WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩).state ≠ WallHeadH.WH1.done
      ∧ (WallHeadH.wh1TM.run i ⟨WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩).state ≠ WallHeadH.WH1.bad)
    (hleg : (MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
        (MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3))
        ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩
      = ⟨Sum.inr WallRoundH.RT.done, L, hs,
          cellsOf W vsL ++ hhd :: (cbody W a ++ hz :: (cbody W b ++ rest))⟩)
    (hNnh : ∀ i < MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3),
      ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run i
        ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩).state ≠ Sum.inr WallRoundH.RT.done) :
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
    h1 h1nh rfl
    (MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3))
    (fun i hi => ⟨hNnh i hi, hNnh i hi⟩)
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
      ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start, (⟨WallHeadH.WH1.done, (cellsOf W vsL).reverse ++ hs :: L, hz, cbody W a ++ hhd :: (cbody W b ++ rest)⟩ : Cfg WallHeadH.WH1 ΓH).left, (⟨WallHeadH.WH1.done, (cellsOf W vsL).reverse ++ hs :: L, hz, cbody W a ++ hhd :: (cbody W b ++ rest)⟩ : Cfg WallHeadH.WH1 ΓH).head, (⟨WallHeadH.WH1.done, (cellsOf W vsL).reverse ++ hs :: L, hz, cbody W a ++ hhd :: (cbody W b ++ rest)⟩ : Cfg WallHeadH.WH1 ΓH).right⟩
      = ⟨Sum.inr WallRoundH.RT.done, L, hs,
          cellsOf W vsL ++ hhd :: (cbody W a ++ hz :: (cbody W b ++ rest))⟩ := hleg
  rw [hleg']

/-! ## 5. 循环段：怎样吃 `RoundIterate.roundIterate_run` -/

/-- **`k` 圈骨架**：整圈机 `R` 每圈从第 `r` 圈入口走 `cost r` 步到第 `r+1` 圈入口，
则 `costSum cost K` 步后停在第 `K` 圈入口（`RoundIterate.roundIterate_run` 的直接收口）。 -/
theorem roundLoop_run {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (s : Q) (reg : List ΓH)
    (n q k : ℕ) (cost : ℕ → ℕ)
    (hR : ∀ r, R.run (cost r) (RoundIterate.wallEntry s (RoundIterate.roundIterate r (n, q, k)) reg)
      = RoundIterate.wallEntry s (RoundIterate.roundIterate (r + 1) (n, q, k)) reg)
    (K : ℕ) :
    R.run (PvsNP.StepLoopH.costSum cost K) (RoundIterate.wallEntry s (n, q, k) reg)
      = RoundIterate.wallEntry s (RoundIterate.roundIterate K (n, q, k)) reg :=
  RoundIterate.roundIterate_run R s reg n q k cost hR K

end RoundLoopFull
end PvsNP

#print axioms PvsNP.RoundLoopFull.retLeg
#print axioms PvsNP.RoundLoopFull.mswapRet_run
#print axioms PvsNP.RoundLoopFull.swapRig_run
#print axioms PvsNP.RoundLoopFull.roundLoop_run

/-! ## 6. 加固（A2 独立线）：把 `swapRig_run` 的义务收敛成「三台子机各自不停机」

上节的 `swapRig_run` 收了两条「整段式」义务：`hleg`（内层 `mswap ▸ ret` 的整段 run）和
`hNnh`（内层复合体沿途不停机）。但 `hleg` 恰好就是本节上面的 `mswapRet_run`，
`hNnh` 可以由「两台子机各自不停机」+ `seq_noHalt_from` 提出——所以真正需要的只有
`h1nh` / `h2nh` / `h3nh` 三条（P33 下一棒要补的就是这三条本身）。
-/

namespace PvsNP
namespace RoundLoopFull

open PvsNP.HeadTM3
open PvsNP.ApplyTM (hhd headcell cell cbody cellsOf)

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
      rw [show ((N.run (i - (t + 1)) ⟨N.start, (M.run t c).left, (M.run t c).head,
          (M.run t c).right⟩).state) = (N.run (i - (t + 1))
            ⟨N.start, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩).state
          from rfl]
      exact ⟨fun h => (hN _ hj).1 (Sum.inr.inj h), fun h => (hN _ hj).2 (Sum.inr.inj h)⟩

/-- 整圈步数闭式：`2·nL + 4W + 9`（与 `rigSteps` 的定义展开逐字一致）。 -/
theorem rigSteps_eq (W nL : ℕ) : rigSteps W nL = 2 * nL + 4 * W + 9 := by
  simp only [rigSteps, WallHeadH.wh1Steps, MarkerSwapH.mswapSteps]
  omega

/-- **整圈主定理（最小义务版）**：只要三台子机各自逐相位不停机（`h1nh`/`h2nh`/`h3nh`），
整圈机就把 `cell a ++ headcell b ++ rest` 换成 `headcell a ++ cell b ++ rest`，
并 `2·nL + 4W + 9` 步回到墙上。出口带形用格语言写，和入口逐字对仗。 -/
theorem swapRig_run_hnh (W a b : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hb : b + 2 ≤ W)
    (h1nh : ∀ i < WallHeadH.wh1Steps W (cellsOf W vsL).length,
      (WallHeadH.wh1TM.run i ⟨WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩).state ≠ WallHeadH.wh1TM.accept
      ∧ (WallHeadH.wh1TM.run i ⟨WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩).state ≠ WallHeadH.wh1TM.reject)
    (h2nh : ∀ i < MarkerSwapH.mswapSteps W,
      (MarkerSwapH.mswapTM.run i
        (MarkerSwapH.mswapIn W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)).state ≠ 0
      ∧ (MarkerSwapH.mswapTM.run i
        (MarkerSwapH.mswapIn W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)).state ≠ 4)
    (h3nh : ∀ i < (cellsOf W vsL).length + 3,
      (WallRoundH.retTM.run i
        ⟨WallRoundH.RT.turn, (cellsOf W vsL).reverse ++ hs :: L, hhd,
          cbody W a ++ hz :: (cbody W b ++ rest)⟩).state ≠ WallRoundH.RT.done) :
    swapRigTM.run (2 * (cellsOf W vsL).length + 4 * W + 9)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W b ++ rest⟩
    = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
        cellsOf W vsL ++ headcell W a ++ cell W b ++ rest⟩ := by
  have hbl : MarkerSwapH.mswapTM.blank = WallRoundH.retTM.blank := by
    rw [MarkerSwapH.mswap_blank]; rfl
  have hNnh : ∀ i < MarkerSwapH.mswapSteps W + 1 + ((cellsOf W vsL).length + 3),
      ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run i
        ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W b ++ rest)⟩).state
        ≠ Sum.inr WallRoundH.RT.done := by
    intro i hi
    exact (seq_noHalt_from (M := MarkerSwapH.mswapTM) (N := WallRoundH.retTM) hbl
      (MarkerSwapH.mswapIn W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)
      (MarkerSwapH.mswapOut W a b ((cellsOf W vsL).reverse ++ hs :: L) rest)
      (MarkerSwapH.mswap_run W a b ha hb _ rest) h2nh rfl ⟨by decide, by decide⟩
      (fun j hj => ⟨h3nh j hj, h3nh j hj⟩) i hi).1
  rw [← rigSteps_eq]
  refine (swapRig_run W a b vsL rest L ha hb h1nh
    (mswapRet_run W a b vsL rest L ha hb h2nh h3nh) hNnh).trans ?_
  simp only [headcell, cell, List.cons_append, List.append_assoc]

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

end RoundLoopFull
end PvsNP

#print axioms PvsNP.RoundLoopFull.seq_noHalt_from
#print axioms PvsNP.RoundLoopFull.swapRig_run_hnh
#print axioms PvsNP.RoundLoopFull.swapRig_demo
