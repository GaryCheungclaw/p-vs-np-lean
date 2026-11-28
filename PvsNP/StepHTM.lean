import PvsNP.PatchStateTM
import PvsNP.CarryBackH

/-!
# P5 `stepHTM`：动态单步机总装（五件串成「模拟一步」）

本文件把 P1–P4 的五件接成一条流水线，主定理给「一步」的入口▸出口逐字规格：

```
fetch3H（计数器定位 ▸ 读三元组） ▸ s1cTail（读表段尾 hw^g z） ▸ cbTM（回填到配置段右墙 hs）
  ▸ patchSym（写符号 + 挪头标） ▸ patchState（改写状态段）
```

即 `stepHTM = ((skipMul ▸ read3) ▸ s1cTail) ▸ (cbTM ▸ patchState)`（`TM.seq` 串联，
机器本体一件不造）。

## 关于 `holdCfgH`（交接卡把它排在第一位，**实测接不上**）

`HoldCfgH.holdCfgH_spec` 的出口是

    ⟨0, (A ++ hs :: (src ++ hs :: src)).reverse, hz, []⟩      -- 右带 = []

而 `Fetch3H.fetch3H_run` 的入口是

    ⟨1, cntRev q m g ++ hctr :: L0, hz, segsH tbl ++ rest⟩   -- 右带 = 整张表

两者状态不同（`Fin 6` 的 `0` vs `ℕ` 的 `1`）且**右带一个是空、一个是整张表**：
`[] = segsH tbl ++ rest` 只有 `tbl = rest = []` 才成立。`holdCfgH` 是设计稿
`NOTES_STEPMACHINE_DESIGN.md` 路线 B（「把配置整段复制到临时区再改」）的遗留件；
S4 定稿改成哨兵法（`PatchSymTM` §0）后，配置区不再需要复制 ⇒ **本链不含它**。
理由写在这里，不假装接上。

## 判据

零 sorry、零 admit；步数闭式写死；出口逐字（`stepH_run` 的右端就是
`patchState_run` 的出口，一个字不改）；`stepH_exit_is_entry` 给出「出口 = 下一步入口」
的逐字对齐；`stepHTM_demo` 用 `decide` 真跑一台具体机器的一整步。
-/

set_option autoImplicit false

namespace PvsNP
namespace StepH

open PvsNP.HeadTM3
open PvsNP.SpaceBound (totalLen run_totalLen_le)

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

/-! ## 1. 机器：五件串成一台 -/

/-- 前三件：`skipMul ▸ read3 ▸ s1cTail`（状态 `((ℕ⊕ℕ)⊕ℕ)`）。 -/
abbrev readChainTM : TM ((ℕ ⊕ ℕ) ⊕ ℕ) ΓH :=
  (PvsNP.SkipMul.skipMulTM.seq PvsNP.Read3TM.read3TM).seq PvsNP.S1cTail.s1cTailTM

/-- 后两件：`cbTM ▸ patchState（= applyTM ▸ setStateTM）`（状态 `ℕ ⊕ (St ⊕ St')`）。 -/
abbrev carryPatchTM (q' W g' : ℕ) (d : Dir) :
    TM (ℕ ⊕ (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St)) ΓH :=
  PvsNP.CarryBack.cbTM.seq (PvsNP.PatchState.patchStateTM q' W g' d)

/-- **`stepHTM`：一台机器，五段**（`q'` 新状态、`W` 格宽、`g'` 待写符号、`d` 头标挪向）。 -/
abbrev stepHTM (q' W g' : ℕ) (d : Dir) :
    TM (((ℕ ⊕ ℕ) ⊕ ℕ) ⊕ (ℕ ⊕ (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St))) ΓH :=
  readChainTM.seq (carryPatchTM q' W g' d)

theorem stepHTM_blank (q' W g' : ℕ) (d : Dir) : (stepHTM q' W g' d).blank = hz := rfl

/-- 段间交接处的状态垫片：`cbTM` 出口（状态 `2`）交给 `patchStateTM` 的起始态。 -/
def handPS (c : Cfg ℕ ΓH) : Cfg (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St) ΓH :=
  ⟨Sum.inl PvsNP.ApplyTM.St.scan, c.left, c.head, c.right⟩

/-! ## 2. 带子几何速记 -/

/-- 读链留在 `hm` 左边的痕迹：`z o^g` ++ 三元组读痕 ++ 去程轨迹（逐字 = cbTM 的 `A`）。 -/
def readTrace (a b c sg q m g : ℕ) (pre : List ℕ) : List ΓH :=
  hz :: (List.replicate sg ho
    ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre))

theorem cellsOf_append (W : ℕ) (a b : List ℕ) :
    PvsNP.ApplyTM.cellsOf W (a ++ b) = PvsNP.ApplyTM.cellsOf W a ++ PvsNP.ApplyTM.cellsOf W b := by
  simp [PvsNP.ApplyTM.cellsOf, List.flatMap_append]

theorem cellsOf_cons (W : ℕ) (u : ℕ) (vs : List ℕ) :
    PvsNP.ApplyTM.cellsOf W (u :: vs) = PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vs := by
  simp [PvsNP.ApplyTM.cellsOf]

theorem cellsOf_nil (W : ℕ) : PvsNP.ApplyTM.cellsOf W [] = [] := rfl

theorem cellsOf_single (W : ℕ) (u : ℕ) :
    PvsNP.ApplyTM.cellsOf W [u] = PvsNP.ApplyTM.cell W u := by
  simp [PvsNP.ApplyTM.cellsOf]

/-! ## 3. 步数闭式（五段相加，右结合，写死） -/

/-- **五段步数**：计数器定位 + 跳项 + 读三元组 ++（读尾巴 ++（回填 ++（写符号/挪头标 ++ 1 ++ 改状态）））。 -/
def stepHSteps (q m g : ℕ) (pre : List ℕ) (a b c sg : ℕ)
    (W : ℕ) (d : Dir) (q' : ℕ) (S C : ℕ) : ℕ :=
  PvsNP.SkipMul.cntSteps q m g
    + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g)))
    + (((a + 1) + (b + 1) + (c + 1))
        + ((sg + 1)
            + ((sg + (PvsNP.CarryBackRead3.pre3 a b c
                  ++ PvsNP.CarryBackH.trailH q m g pre).length + C + 5)
                + (PvsNP.PatchSym.patchSymSteps W d S + 1 + (2 * q + 2 * q' + 14)))))

theorem stepHSteps_eq (q m g : ℕ) (pre : List ℕ) (a b c sg : ℕ)
    (W : ℕ) (d : Dir) (q' : ℕ) (S C : ℕ) :
    stepHSteps q m g pre a b c sg W d q' S C
      = PvsNP.SkipMul.cntSteps q m g
        + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g)))
        + (a + 1) + (b + 1) + (c + 1) + (sg + 1)
        + (sg + (PvsNP.CarryBackRead3.pre3 a b c
              ++ PvsNP.CarryBackH.trailH q m g pre).length + C + 5)
        + (PvsNP.PatchSym.patchSymSteps W d S + 1 + (2 * q + 2 * q' + 14)) := by
  simp only [stepHSteps]
  omega

/-! ## 4. 前三段 + 回填：`fetch3H ▸ s1cTail ▸ cbTM` 到配置段右墙 `hs` -/

/-- **读链到配置段右墙**：`fetch3H ▸ s1cTail ▸ cbTM` 之后读头压在 `hs`、状态 `2`，
配置区在右带上原样（`C.reverse ++ [c0] = 格数组`），表区痕迹退到 `hm` 右边。

入口逐字 = `Fetch3H.fetch3H_run` 的入口；前半段逐字 = `CarryBackH.s1cTail_after_fetch3H_carry`；
唯一的加法是把它的 `C.reverse ++ (c0 :: …)` 写成 `格数组 ++ hm :: …`（用 `hcell` 换一次）。 -/
theorem stepH_read_to_cfg (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (a b c sg : ℕ)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C) (L1 : List ΓH)
    (hd : ΓH) (hd_ne : hd ≠ hm) (rest : List ΓH)
    (W : ℕ) (v u : ℕ) (vsL vsR : List ℕ)
    (hcell : C.reverse ++ [c0]
      = PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v
        ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR) :
    PvsNP.CarryBack.cbTM.run
        (sg + (PvsNP.CarryBackRead3.pre3 a b c
          ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5)
      (PvsNP.CarryBackRead3.hand 0
        (PvsNP.S1cTail.s1cTailTM.run (PvsNP.S1cTail.s1cTailSteps sg)
          (PvsNP.Read3TM.read3TM.run (((a + 1) + (b + 1) + (c + 1)))
            (PvsNP.SkipMul.skipMulTM.run
              (PvsNP.SkipMul.cntSteps q m g
                + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))
              ⟨1, PvsNP.SkipMul.cntRev q m g
                  ++ (PvsNP.SkipDyn.hctr :: (c0 :: C ++ hs :: L1)), hz,
                PvsNP.SkipMul.segsH (pre ++ [a, b, c])
                  ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩))))
      = ⟨2, L1, hs,
          PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v
            ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR
            ++ hm :: ((readTrace a b c sg q m g pre).reverse ++ hd :: rest)⟩ := by
  have h := PvsNP.CarryBackH.s1cTail_after_fetch3H_carry q m g hk pre hpre a b c sg
    c0 hc0 C hC L1 hd hd_ne rest
  rw [h]
  rw [show hz :: (List.replicate sg ho
        ++ (PvsNP.CarryBackRead3.pre3 a b c ++ PvsNP.CarryBackH.trailH q m g pre))
      = readTrace a b c sg q m g pre from rfl]
  rw [show C.reverse ++ (c0 :: (hm :: ((readTrace a b c sg q m g pre).reverse
          ++ hd :: rest)))
        = (C.reverse ++ [c0]) ++ (hm :: ((readTrace a b c sg q m g pre).reverse
            ++ hd :: rest)) from by simp [List.append_assoc]]
  rw [hcell]

/-! ## 5. 主定理：一整步 -/

/-- **主定理 `stepH_run`**：入口 = `fetch3H` 的入口（读头压在 `hz`、计数器 `(hw^m z)^q hw^g z`
在左带上、左边是配置区 `状态段 hs 格数组 hm`、右边是表 `pre ++ [a,b,c] ++ blk sg`）；
五段跑完 = 配置区**模拟一步**之后：状态段写成 `o^(q'+1) z`（`BL` 部分留 `hz` 余量）、
头格写成 `cell W g'`、头标挪到邻格（`dir = right` 时）、表区痕迹与其余格区一个字不动。

步数：`stepHSteps`（五段相加，写死）。出口逐字 = `PatchState.patchState_run` 的右端。 -/
theorem stepH_run (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (a b c sg : ℕ)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C)
    (BL : List ΓH) (hl : ∀ b ∈ BL, b = hz) (q' : ℕ) (hlen : q' + 1 ≤ BL.length)
    (W g' v u : ℕ) (vsL vsR : List ℕ) (hd : ΓH) (hd_ne : hd ≠ hm) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W)
    (hcell : C.reverse ++ [c0]
      = PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v
        ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR) :
    (PvsNP.PatchState.patchStateTM q' W g' Dir.right).run
        (PvsNP.PatchState.patchStateSteps W Dir.right (PvsNP.ApplyTM.cellsOf W vsL).length q q')
      (handPS (PvsNP.CarryBack.cbTM.run
        (sg + (PvsNP.CarryBackRead3.pre3 a b c
          ++ PvsNP.CarryBackH.trailH q m g pre).length + C.length + 5)
        (PvsNP.CarryBackRead3.hand 0
          (PvsNP.S1cTail.s1cTailTM.run (PvsNP.S1cTail.s1cTailSteps sg)
            (PvsNP.Read3TM.read3TM.run (((a + 1) + (b + 1) + (c + 1)))
              (PvsNP.SkipMul.skipMulTM.run
                (PvsNP.SkipMul.cntSteps q m g
                  + PvsNP.SkipTM.skipSteps (pre.take (3 * (q * m + g))))
                ⟨1, PvsNP.SkipMul.cntRev q m g
                    ++ (PvsNP.SkipDyn.hctr :: (c0 :: C ++ hs
                        :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))), hz,
                  PvsNP.SkipMul.segsH (pre ++ [a, b, c])
                    ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest))⟩))))))
      = ⟨Sum.inr PvsNP.SetStateTM.St.halt,
          List.reverse (List.replicate (BL.length + q - q') hz
            ++ List.replicate (q' + 1) ho ++ [hz]), hs,
          PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g'
            ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR
            ++ hm :: ((readTrace a b c sg q m g pre).reverse ++ hd :: rest)⟩ := by
  -- 前三段 + 回填：把 cbTM 的出口写成 patchState_run 的入口
  rw [stepH_read_to_cfg q m g hk pre hpre a b c sg c0 hc0 C hC
    (List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])) hd hd_ne rest
    W v u vsL vsR hcell]
  dsimp only [handPS]
  -- 后两段：patchState_run 原样（步数闭式先摊开）
  rw [PvsNP.PatchState.patchStateSteps_right]
  exact PvsNP.PatchState.patchState_run q q' W g' v u BL vsL vsR
    ((readTrace a b c sg q m g pre).reverse ++ hd :: rest) hl hlen hW hWg hv

/-! ## 6. 出口 = 下一步入口（逐字） -/

/-- 一步入口的**标准形状**（`patchSym` / `patchState` 的共同入口）：读头压在 `hs`，
右带 = 格数组 `格区左 ▸ 头格 v ▸ 右邻格 u ▸ 格区右`，再 `hm`。 -/
def cfgIn (W v u : ℕ) (vsL vsR : List ℕ) (L1 : List ΓH) (rest : List ΓH) :
    Cfg (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St) ΓH :=
  ⟨Sum.inl PvsNP.ApplyTM.St.scan, L1, hs,
    PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v
      ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: rest⟩

/-- **`exit = next entry`（逐字）**：`stepH_run` 的出口 =
下一入口 `cfgIn`（`格区左` 多写进去一格 `g'`、头格挪到旧右邻 `u`），只差相位重置
（`Sum.inr halt` → `Sum.inl scan`，由循环的相位调度器做）与计数器重新装填（本链不负责）。
`vsR = u2 :: vsR'` 是「头格右边还有一格」——不然新头格没有右邻格可指。 -/
theorem stepH_exit_is_entry (q q' W g' u u2 : ℕ) (vsL vsR' : List ℕ) (BL : List ΓH)
    (rest : List ΓH) :
    (⟨Sum.inr PvsNP.SetStateTM.St.halt,
        List.reverse (List.replicate (BL.length + q - q') hz
          ++ List.replicate (q' + 1) ho ++ [hz]), hs,
        PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g'
          ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W (u2 :: vsR')
          ++ hm :: rest⟩ : Cfg (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St) ΓH)
      = { cfgIn W u u2 (vsL ++ [g']) vsR'
            (List.reverse (List.replicate (BL.length + q - q') hz
              ++ List.replicate (q' + 1) ho ++ [hz])) rest with
          state := Sum.inr PvsNP.SetStateTM.St.halt } := by
  simp [cfgIn, cellsOf_append, cellsOf_cons, cellsOf_nil, List.append_assoc]

/-! ## 7. 空间界（一台机器，`∀ t ≤ T`） -/

/-- **空间界**：`stepHTM` 跑 `t ≤ T` 步，带长 `≤ 入口 + T`（`totalLen` 每步至多 `+1`）。 -/
theorem stepH_space (q' W g' : ℕ) (d : Dir) (T : ℕ)
    (e : Cfg (((ℕ ⊕ ℕ) ⊕ ℕ) ⊕ (ℕ ⊕ (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St))) ΓH) :
    ∀ t, t ≤ T → totalLen ((stepHTM q' W g' d).run t e) ≤ totalLen e + T := by
  intro t ht
  have h := run_totalLen_le (stepHTM q' W g' d) t e
  omega

/-! ## 8. `decide` 实例：真跑一台具体机器的一整步

参数：`q = m = g = 1`（`idx = 2`）、`pre = 六块`（索引 0/1 两项）、三元组 `(1,1,1)`、
表尾 `sg = 1`、`W = 4`、`g' = ho`、`q = 1 → q' = 0`、`BL = [hz,hz]`、`vsL = []`、`vsR = [0]`。

- 五段闭式：`stepHSteps … = 101`；
- 单机上再加 4 个 `seq` 交接步（四处接头各 1 步）⇒ **105 步**。
-/

/-- 实例入口（状态 = `skipMul` 的起始态，三层 `inl`）。 -/
def demoIn : Cfg (((ℕ ⊕ ℕ) ⊕ ℕ) ⊕ (ℕ ⊕ (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St))) ΓH :=
  let cells := PvsNP.ApplyTM.cellsOf 4 [] ++ PvsNP.ApplyTM.headcell 4 0
    ++ PvsNP.ApplyTM.cell 4 0 ++ PvsNP.ApplyTM.cellsOf 4 [0]
  let C := cells.dropLast.reverse
  let BL : List ΓH := [hz, hz]
  let L1 := List.reverse (BL ++ List.replicate 2 ho ++ [hz])
  ⟨Sum.inl (Sum.inl (Sum.inl 1)),
   PvsNP.SkipMul.cntRev 1 1 1 ++ (PvsNP.SkipDyn.hctr :: (hz :: C ++ hs :: L1)), hz,
   PvsNP.SkipMul.segsH ([1,1,1,1,1,1] ++ [1,1,1])
     ++ (PvsNP.SkipMul.blk 1 ++ (ho :: []))⟩

/-- 实例出口（逐字 = `stepH_run` 右端在该参数上的样子）。 -/
def demoOut : Cfg (((ℕ ⊕ ℕ) ⊕ ℕ) ⊕ (ℕ ⊕ (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St))) ΓH :=
  ⟨Sum.inr (Sum.inr (Sum.inr PvsNP.SetStateTM.St.halt)),
   List.reverse (List.replicate 3 hz ++ List.replicate 1 ho ++ [hz]), hs,
   PvsNP.ApplyTM.cell 4 1 ++ PvsNP.ApplyTM.headcell 4 0 ++ PvsNP.ApplyTM.cellsOf 4 [0]
     ++ hm :: ((readTrace 1 1 1 1 1 1 1 [1,1,1,1,1,1]).reverse ++ ho :: [])⟩

/-- **真跑一步（`decide`）**：`stepHTM 0 4 1 right` 从 `demoIn` 走 **105** 步到 `demoOut`，
出口逐字（状态段 `hz^3 ho z`、头格写成 `cell 4 1`、头标落到下一格 `headcell 4 0`、
表区痕迹与 `L1` 不动）。 -/
theorem stepHTM_demo :
    (stepHTM 0 4 1 Dir.right).run 105 demoIn = demoOut := by
  decide

/-- 同一条步数闭式落地：`stepHSteps + 4 = 105`。 -/
theorem stepHSteps_demo :
    stepHSteps 1 1 1 [1,1,1,1,1,1] 1 1 1 1 4 Dir.right 0 0 11 + 4 = 105 := by
  decide

/-- 五段（不含 `seq` 交接）的闭式在实例上的值：`101`。 -/
theorem stepHSteps_demo_pieces :
    stepHSteps 1 1 1 [1,1,1,1,1,1] 1 1 1 1 4 Dir.right 0 0 11 = 101 := by
  decide

end StepH
end PvsNP

#print axioms PvsNP.StepH.cellsOf_append
#print axioms PvsNP.StepH.stepHSteps_eq
#print axioms PvsNP.StepH.stepH_read_to_cfg
#print axioms PvsNP.StepH.stepH_run
#print axioms PvsNP.StepH.stepH_exit_is_entry
#print axioms PvsNP.StepH.stepH_space
#print axioms PvsNP.StepH.stepHTM_demo
#print axioms PvsNP.StepH.stepHSteps_demo
