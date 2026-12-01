import PvsNP.WallHeadH
import PvsNP.RoundIterate

/-!
# P33 `RoundLoopFull`：一回合整机（走位 ▸ 搬标记 ▸ 回墙）+ k 圈迭代

## 一回合 = 三台已有机器串起来

`PvsNP/WallHeadH.lean` 交了两条腿（墙 ⇄ 模拟区首格），`PvsNP/MarkerSwapH.lean` 交了
搬标记机（`cell a ++ headcell b ↦ headcell a ++ cell b`），本文件把三台用 `TM.seq` 串成
**一台整圈机**，再接回 `RoundIterate` 的 `hR` 槽位：

```
swapRigTM := wh1TM.seq (mswapTM.seq retTM)
  ① wh1   墙 → 模拟区首格      wh1Steps  = nL + 2W + 2
  ② mswap 换标记                mswapSteps = 2W + 2
  ③ ret   空手回墙             wallSteps + 1 = nL + 3
  （两个 `seq` 交接各 1 步）
  合计 swapRigSteps = 2·nL + 4W + 9
```

**与 `scratch/diff_A.md` §3 的一步之差（如实）**：diff 里写 `2|vsL| + 4W + 8`，是按
`retTM` 从 `RT.walk` 起步算的（`simRegion_to_wall` 的 `|A| + 2`）。`TM.seq` 交接总把后机
放在 `N.start = RT.turn`，`turn → walk` 是**额外 1 步**，所以真实闭式是 `2nL + 4W + 9`。
要么接受 `+9`，要么把 `retTM` 的 `start` 改成 `walk`（那要动已绿的 `WallRoundH`，本文件不动）。

## 交付

| 内容 | 定理 |
|---|---|
| 整圈机 / 空白一致 / 步数闭式 | `swapRigTM`、`swapRig_blank`、`swapRigSteps` |
| 回墙腿（`turn` 起步 = 1 步 + `retWalk`） | `ret_from_turn_run` |
| `seq` 复合体沿途不停机（把两半的不停机抬到复合体上） | `seq_noHalt_from` |
| 整圈主定理（墙 → 墙，换标记） | `swapRig_run` |
| 真机复验（`decide`，17 步） | `swapRig_demo`、`swapRig_demo_cell` |
| k 圈迭代（吃 `roundIterate_run` 的 `hR` 槽位） | `roundLoop_run`、`roundLoop_swapRig` |

## 还差什么（唯一阻塞点，如实）

`swapRig_run` 走 `TM.seq` 的 `seq_run_accept_from'`，它要求**前段沿途一步不停机**
（`CntRefill3H` 头注列了同一堵墙）。仓库里 `wh1TM` / `mswapTM` / `retTM` 都还没有
配套的「逐相位不停机」引理，所以本文件把这三条**作为假设**（`hnh1` / `hnh2` / `hnh3`）收下——
这不是假声称，是 `WallRoundH.wallToWall_run`（`h1nh` / `h2nh`）用的同款写法。

补齐它们各自需要的料（已盘好，供下一棒）：
* `wh1TM`：`wh1_dec_hz_aux` / `wh1_dec_ho_aux` 的**第一合取项已经把「沿途不停机」证好了**
  （状态 ∈ {`scan`,`dec1`} / {`dec1`,`dec2`}）；只差**右扫相位**的一条 `scan` 状态不变式
  （照 `ApplyTMWalk.walkHit` 的归纳骨架照抄，~15 行）；
* `mswapTM`：差 `ms_scan_right_aux`（状态恒 `2`）与 `ms_scan_left_aux`（状态恒 `3`）
  两条状态不变式（各 ~18 行列表归纳）；
* `retTM`：差 `RT.walk` 相位状态恒 `walk`（~15 行）与 `RT.turn` 那一步（现成 `s_turn`）。
补完三条即可把 `hnh1/hnh2/hnh3` 删掉、`swapRig_run` 变无条件陈述（其余一字不改）。

## 与 k 圈迭代的接法

`roundLoop_run` 不碰任何机器细节：它吃 `R.run (cost r) (wallEntry r) = wallEntry (r+1)`
这个槽位，给 `K` 圈 + 闭式总步数 `K · cost`。把 `R := swapRigTM`、`cost := swapRigSteps W nL`
（再补一个「标签回入口族」的收尾段）就得到 P31 的「k 圈 = k 次搬标记」。
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

namespace PvsNP
namespace RoundLoopFull

open PvsNP.HeadTM3
open PvsNP.ApplyTM (hhd headcell cell cbody cellsOf)

/-! ## 0. 整圈机与步数闭式 -/

/-- 整圈机的状态类型：走位 `WH1` ⊕（搬标记 `ℕ` ⊕ 回墙 `RT`）。 -/
abbrev SwapQ : Type := WallHeadH.WH1 ⊕ (ℕ ⊕ WallRoundH.RT)

/-- **一回合整机**：① 墙 → 模拟区首格 ▸ ② 搬标记 ▸ ③ 空手回墙。
三台都是已有机器，`TM.seq` 只管把带子（和停机态）交下去。 -/
def swapRigTM : TM SwapQ ΓH :=
  WallHeadH.wh1TM.seq (MarkerSwapH.mswapTM.seq WallRoundH.retTM)

theorem swapRig_blank : swapRigTM.blank = hz := rfl

/-- 一回合的步数闭式 `2·nL + 4W + 9`：走位 `nL + 2W + 2` + 搬标记 `2W + 2`
+ 回墙 `nL + 3`（`turn` 1 步 + `retWalk` `nL + 2` 步 + 两个 `seq` 交接 2 步）。 -/
def swapRigSteps (W nL : ℕ) : ℕ := 2 * nL + 4 * W + 9

/-! ## 1. 回墙腿：`RT.turn` 起步（1 步 + `retWalk`） -/

/-- **回墙（`turn` 起步）**：`wallSteps + 1` 步后头回到墙上 `hs`，一字不写；
左带回 `L`、右带 = `cellsOf vsL ++ x :: T`。`retWalk` 是 `RT.walk` 起步的说法，
复合体交接进来的是 `RT.turn`，所以补这 1 步。 -/
theorem ret_from_turn_run (W : ℕ) (vsL : List ℕ) (L T : List ΓH) (x : ΓH) (hx : x ≠ hs) :
    WallRoundH.retTM.run (WallHeadH.wallSteps (cellsOf W vsL).length + 1)
      ⟨WallRoundH.RT.turn, (cellsOf W vsL).reverse ++ hs :: L, x, T⟩
    = ⟨WallRoundH.RT.done, L, hs, cellsOf W vsL ++ x :: T⟩ := by
  rw [show WallHeadH.wallSteps (cellsOf W vsL).length + 1
      = 1 + WallHeadH.wallSteps (cellsOf W vsL).length from by omega, TM.run_add]
  rw [show WallRoundH.retTM.run 1
      ⟨WallRoundH.RT.turn, (cellsOf W vsL).reverse ++ hs :: L, x, T⟩
      = ⟨WallRoundH.RT.walk, (cellsOf W vsL).reverse ++ hs :: L, x, T⟩ from
    WallRoundH.s_turn x ((cellsOf W vsL).reverse ++ hs :: L) T]
  exact WallHeadH.simRegion_to_wall W vsL L T x hx

/-! ## 2. `seq` 复合体沿途不停机 -/

/-- **把两半的不停机抬到 `seq` 复合体上**：`i ≤ t` 时复合体状态是 `Sum.inl`，
之后是 `Sum.inr`（先 `N.start` 一步，再按 `N` 的规则跑）。 -/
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

/-! ## 3. 整圈主定理 -/

/-- **一回合（墙 → 墙）**：入口头压墙 `hs`、右带 `cellsOf vsL ++ cell a ++ headcell u ++ rest`
（`mswapTM` 的入口带形），`2·|cellsOf| + 4W + 9` 步后头回墙上 `hs`、带子变成
`cellsOf vsL ++ headcell a ++ cell u ++ rest` —— 即**带子层面**
`cell a ++ headcell u ↦ headcell a ++ cell u`（`MarkerSwapH.cell_headcell_shape`）。

三个 `hnh*` 是逐相位不停机（见文件头「还差什么」）；除此之外无条件。 -/
theorem swapRig_run (W a u : ℕ) (vsL : List ℕ) (rest L : List ΓH)
    (ha : a + 2 ≤ W) (hu : u + 2 ≤ W)
    (hnh1 : ∀ i < WallHeadH.wh1Steps W (cellsOf W vsL).length,
      (WallHeadH.wh1TM.run i
        ⟨WallHeadH.WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩).state
          ≠ WallHeadH.wh1TM.accept
      ∧ (WallHeadH.wh1TM.run i
        ⟨WallHeadH.WH1.scan, L, hs, cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩).state
          ≠ WallHeadH.wh1TM.reject)
    (hnh2 : ∀ i < MarkerSwapH.mswapSteps W,
      (MarkerSwapH.mswapTM.run i
        (MarkerSwapH.mswapIn W a u ((cellsOf W vsL).reverse ++ hs :: L) rest)).state
          ≠ MarkerSwapH.mswapTM.accept
      ∧ (MarkerSwapH.mswapTM.run i
        (MarkerSwapH.mswapIn W a u ((cellsOf W vsL).reverse ++ hs :: L) rest)).state
          ≠ MarkerSwapH.mswapTM.reject)
    (hnh3 : ∀ i < WallHeadH.wallSteps (cellsOf W vsL).length + 1,
      (WallRoundH.retTM.run i
        ⟨WallRoundH.RT.turn, (cellsOf W vsL).reverse ++ hs :: L, hhd,
          cbody W a ++ hz :: (cbody W u ++ rest)⟩).state ≠ WallRoundH.retTM.accept
      ∧ (WallRoundH.retTM.run i
        ⟨WallRoundH.RT.turn, (cellsOf W vsL).reverse ++ hs :: L, hhd,
          cbody W a ++ hz :: (cbody W u ++ rest)⟩).state ≠ WallRoundH.retTM.reject) :
    swapRigTM.run (swapRigSteps W (cellsOf W vsL).length)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩
    = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
        cellsOf W vsL ++ headcell W a ++ cell W u ++ rest⟩ := by
  -- ② 内层：`mswap.seq ret` 里的 `mswap` 段（把投影消掉，好让 `seq` 接力）
  have hlift_in : (MarkerSwapH.mswapTM.seq WallRoundH.retTM).run (MarkerSwapH.mswapSteps W)
      ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
        cbody W a ++ hhd :: (cbody W u ++ rest)⟩
      = ⟨Sum.inl MarkerSwapH.mswapTM.accept, (cellsOf W vsL).reverse ++ hs :: L, hhd,
          cbody W a ++ hz :: (cbody W u ++ rest)⟩ := by
    have h := TM.seq_run_inl_from (M := MarkerSwapH.mswapTM) (N := WallRoundH.retTM)
      (c := MarkerSwapH.mswapIn W a u ((cellsOf W vsL).reverse ++ hs :: L) rest)
      (MarkerSwapH.mswapSteps W) hnh2
    refine h.trans ?_
    rw [MarkerSwapH.mswap_run W a u ha hu ((cellsOf W vsL).reverse ++ hs :: L) rest]
    rfl
  -- ② 内层的交棒一步（`mswap` 接受 → `ret` 起步）
  have hstep_in : (MarkerSwapH.mswapTM.seq WallRoundH.retTM).run (MarkerSwapH.mswapSteps W + 1)
      ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
        cbody W a ++ hhd :: (cbody W u ++ rest)⟩
      = ⟨Sum.inr WallRoundH.retTM.start,
          (cellsOf W vsL).reverse ++ hs :: L, hhd,
          cbody W a ++ hz :: (cbody W u ++ rest)⟩ := by
    rw [TM.run_succ, hlift_in, TM.seq_step_accept]
  -- ② 内层整段（搬标记 + 交棒 + 回墙），入口就写成 `seq` 交进来的形态
  have hinnerRun : (MarkerSwapH.mswapTM.seq WallRoundH.retTM).run
      (MarkerSwapH.mswapSteps W + 1 + (WallHeadH.wallSteps (cellsOf W vsL).length + 1))
      ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
        (cellsOf W vsL).reverse ++ hs :: L, hz,
        cbody W a ++ hhd :: (cbody W u ++ rest)⟩
      = ⟨Sum.inr WallRoundH.RT.done, L, hs,
          cellsOf W vsL ++ hhd :: (cbody W a ++ hz :: (cbody W u ++ rest))⟩ := by
    rw [show MarkerSwapH.mswapSteps W + 1 + (WallHeadH.wallSteps (cellsOf W vsL).length + 1)
        = (MarkerSwapH.mswapSteps W + 1) + (WallHeadH.wallSteps (cellsOf W vsL).length + 1)
        from rfl,
      TM.run_add,
      show (MarkerSwapH.mswapTM.seq WallRoundH.retTM).run (MarkerSwapH.mswapSteps W + 1)
        ⟨(MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
          (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W u ++ rest)⟩
        = ⟨Sum.inr WallRoundH.retTM.start,
            (cellsOf W vsL).reverse ++ hs :: L, hhd,
            cbody W a ++ hz :: (cbody W u ++ rest)⟩ from hstep_in,
      TM.seq_run_inr (M := MarkerSwapH.mswapTM) (N := WallRoundH.retTM) rfl _ _ _
        (WallHeadH.wallSteps (cellsOf W vsL).length + 1) hnh3,
      show WallRoundH.retTM.run (WallHeadH.wallSteps (cellsOf W vsL).length + 1)
        ⟨WallRoundH.retTM.start, (cellsOf W vsL).reverse ++ hs :: L, hhd,
          cbody W a ++ hz :: (cbody W u ++ rest)⟩
        = ⟨WallRoundH.RT.done, L, hs,
          cellsOf W vsL ++ hhd :: (cbody W a ++ hz :: (cbody W u ++ rest))⟩
        from ret_from_turn_run W vsL L (cbody W a ++ hz :: (cbody W u ++ rest)) hhd
          (fun h => WallHeadH.wh_hs_ne_hhd h.symm)]
  -- ① 的走位段（同样消投影）+ 交棒一步
  have hlift_out : swapRigTM.run (WallHeadH.wh1Steps W (cellsOf W vsL).length)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩
      = ⟨Sum.inl WallHeadH.wh1TM.accept, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W u ++ rest)⟩ := by
    have h := TM.seq_run_inl_from (M := WallHeadH.wh1TM)
      (N := (MarkerSwapH.mswapTM.seq WallRoundH.retTM))
      (c := ⟨WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩)
      (WallHeadH.wh1Steps W (cellsOf W vsL).length) hnh1
    refine h.trans ?_
    rw [WallHeadH.wh1_run W a u vsL rest L ha]
    rfl
  have hstep_out : swapRigTM.run (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1)
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩
      = ⟨Sum.inr (MarkerSwapH.mswapTM.seq WallRoundH.retTM).start,
          (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W u ++ rest)⟩ := by
    rw [TM.run_succ, hlift_out]
    simp only [swapRigTM]
    rw [TM.seq_step_accept]
  -- 内层整段的不停机（由 `hnh2` / `hnh3` 提出）
  have hinner : ∀ i < MarkerSwapH.mswapSteps W + 1
      + (WallHeadH.wallSteps (cellsOf W vsL).length + 1),
      ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run i
        ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W u ++ rest)⟩).state
          ≠ (MarkerSwapH.mswapTM.seq WallRoundH.retTM).accept
      ∧ ((MarkerSwapH.mswapTM.seq WallRoundH.retTM).run i
        ⟨Sum.inl MarkerSwapH.mswapTM.start, (cellsOf W vsL).reverse ++ hs :: L, hz,
          cbody W a ++ hhd :: (cbody W u ++ rest)⟩).state
          ≠ (MarkerSwapH.mswapTM.seq WallRoundH.retTM).reject :=
    seq_noHalt_from MarkerSwapH.mswapTM WallRoundH.retTM rfl
      (MarkerSwapH.mswapIn W a u ((cellsOf W vsL).reverse ++ hs :: L) rest)
      (MarkerSwapH.mswapOut W a u ((cellsOf W vsL).reverse ++ hs :: L) rest)
      (MarkerSwapH.mswap_run W a u ha hu ((cellsOf W vsL).reverse ++ hs :: L) rest)
      hnh2 rfl ⟨by decide, by decide⟩ hnh3
  -- 拼：`t1 + 1 + (t2 + 1 + t3)`
  have hmain : swapRigTM.run
      ((WallHeadH.wh1Steps W (cellsOf W vsL).length + 1)
        + (MarkerSwapH.mswapSteps W + 1
          + (WallHeadH.wallSteps (cellsOf W vsL).length + 1)))
      ⟨Sum.inl WallHeadH.WH1.scan, L, hs,
        cellsOf W vsL ++ cell W a ++ headcell W u ++ rest⟩
      = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), L, hs,
          cellsOf W vsL ++ hhd :: (cbody W a ++ hz :: (cbody W u ++ rest))⟩ := by
    rw [TM.run_add, hstep_out]
    simp only [swapRigTM]
    rw [TM.seq_run_inr (M := WallHeadH.wh1TM) (N := (MarkerSwapH.mswapTM.seq WallRoundH.retTM))
        rfl _ _ _ _ hinner, hinnerRun]
  rw [show swapRigSteps W (cellsOf W vsL).length
      = (WallHeadH.wh1Steps W (cellsOf W vsL).length + 1)
        + (MarkerSwapH.mswapSteps W + 1
          + (WallHeadH.wallSteps (cellsOf W vsL).length + 1)) from by
    simp only [swapRigSteps, WallHeadH.wh1Steps, MarkerSwapH.mswapSteps, WallHeadH.wallSteps]
    omega,
    hmain]
  simp only [headcell, cell, List.cons_append, List.append_assoc]

/-! ## 4. 真机复验（`decide`） -/

/-- `W = 2`、`a = u = 0`、`vsL = []`：`cell 2 0 = [hz, ho]`、`headcell 2 0 = [hhd, ho]`，
真跑 `17 = 2·0 + 4·2 + 9` 步。 -/
theorem swapRig_demo :
    swapRigTM.run 17
        (⟨Sum.inl WallHeadH.WH1.scan, [], hs, [hz, ho, hhd, ho]⟩ : Cfg SwapQ ΓH)
      = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), [], hs, [hhd, ho, hz, ho]⟩ := by
  decide

/-- 同一实例，写成格语言：`cell 0 ++ headcell 0 ↦ headcell 0 ++ cell 0`。 -/
theorem swapRig_demo_cell :
    swapRigTM.run 17
        (⟨Sum.inl WallHeadH.WH1.scan, [], hs, cell 2 0 ++ headcell 2 0⟩ : Cfg SwapQ ΓH)
      = ⟨Sum.inr (Sum.inr WallRoundH.RT.done), [], hs, headcell 2 0 ++ cell 2 0⟩ := by
  decide

/-! ## 5. k 圈迭代（吃 `roundIterate_run` 的 `hR` 槽位） -/

/-- 常数代价的累加：`costSum (fun _ => c) K = K · c`。 -/
theorem costSum_const (c : ℕ) : ∀ K, PvsNP.StepLoopH.costSum (fun _ => c) K = K * c
  | 0 => (Nat.zero_mul c).symm
  | K + 1 => by
    show PvsNP.StepLoopH.costSum (fun _ => c) K + c = (K + 1) * c
    rw [costSum_const c K]; ring

/-- **k 圈迭代**：`hR` 槽位是「第 `r` 圈入口走 `cost r` 步到第 `r+1` 圈入口」。
`s = s'` 的 `wallEntry` 家族原样带着 `reg` 走，所以 `K` 圈后带子形状逐字不变，
只有状态段三元组滚动（`K ≥ 1` 时 = `stateIn (n+q-k) k k`）。 -/
theorem roundLoop_run {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (s : Q) (reg : List ΓH)
    (n q k c : ℕ)
    (hR : ∀ r, R.run c (RoundIterate.wallEntry s (RoundIterate.roundIterate r (n, q, k)) reg)
      = RoundIterate.wallEntry s (RoundIterate.roundIterate (r + 1) (n, q, k)) reg)
    (K : ℕ) (hK : 1 ≤ K) :
    R.run (K * c) (RoundIterate.wallEntry s (n, q, k) reg)
      = ⟨s, PvsNP.RoundDrv.stateIn (n + q - k) k k, hs, reg⟩ := by
  have h := RoundIterate.roundIterate_run_closed R s reg n q k (fun _ => c) hR K hK
  rwa [costSum_const c K] at h

/-- **P33 专用形**：把 `cost` 定为整圈机的 `swapRigSteps W nL`，`reg` 定为
「模拟区 ++ 标记 `hm` ++ 参数区（`pRegionC`）++ 尾部」，与
`WallRoundH.wallToWall_run` 的出口带形对齐。出口参数区写成 `pRegion W g' k`——
它与入口的 `pRegionC W g' 0 k` 逐字相等（`RearmCountLoop.pRegionC_zero`），
即「出口带形 = 入口带形族」。 -/
theorem roundLoop_swapRig {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (s : Q)
    (W g' u nL : ℕ) (vsL vsR : List ℕ) (rest : List ΓH) (n q k : ℕ)
    (hR : ∀ r, R.run (swapRigSteps W nL)
      (RoundIterate.wallEntry s (RoundIterate.roundIterate r (n, q, k))
        (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (PvsNP.RearmCountLoop.pRegionC W g' 0 k Dir.right ++ hz :: rest)))
      = RoundIterate.wallEntry s (RoundIterate.roundIterate (r + 1) (n, q, k))
        (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (PvsNP.RearmCountLoop.pRegionC W g' 0 k Dir.right ++ hz :: rest)))
    (K : ℕ) (hK : 1 ≤ K) :
    R.run (K * (2 * nL + 4 * W + 9))
      (RoundIterate.wallEntry s (n, q, k)
        (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (PvsNP.RearmCountLoop.pRegionC W g' 0 k Dir.right ++ hz :: rest)))
      = ⟨s, PvsNP.RoundDrv.stateIn (n + q - k) k k, hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (PvsNP.UniformStep.pRegion W g' k Dir.right ++ hz :: rest)⟩ := by
  have h := RoundIterate.rounds_full_shape R s W g' u vsL vsR rest n q k
    (fun _ => swapRigSteps W nL) hR K hK
  rwa [costSum_const (swapRigSteps W nL) K] at h

end RoundLoopFull
end PvsNP

#print axioms PvsNP.RoundLoopFull.swapRig_run
#print axioms PvsNP.RoundLoopFull.seq_noHalt_from
#print axioms PvsNP.RoundLoopFull.ret_from_turn_run
#print axioms PvsNP.RoundLoopFull.swapRig_demo
#print axioms PvsNP.RoundLoopFull.roundLoop_run
