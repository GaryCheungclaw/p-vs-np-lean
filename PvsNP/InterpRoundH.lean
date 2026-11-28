import PvsNP.StepHSafe

/-!
# P9 `InterpRoundH` 第一段：回合接口 + 出口逐字 + 「出口 = 下一入口」

把 `stepHTM` 当成一个「仿真回合」（不重造任何机器）：本文件只交接口与对齐。

* `interpRoundH`：回合机 = `stepHTM`（定义上相等）；
* `interpRound_run`：回合的逐字出口 + 步数闭式（`stepHSteps … + 4`，参数全留）；
* `interpRound_exit_is_entry`：出口左带/右带逐字等于下一回合的 `cfgIn` 形态，
  只差相位改名与计数器重灌（这两件见 `../NOTES_P9_PLAN.md` Q1）；
* `blkState`：预算+状态子块 `reverse(hz^c ++ ho^(q+1) ++ [hz])` 的不变量族，
  下一回合的 `hl`（预算全是 `hz`）与 `q` 自动接班；
* `interpRound_budget_next`：回合后预算块仍是纯 `hz` 串；
* `interpRound_demo`：`decide` 实例（105 步的整一步）在回合口径下复验。

侦察结论（为什么这一轮没直接拼回合）：格串反向、计数器重灌、弃置区跳过三台搬运机
仓库里都没有，见 `NOTES_P9_PLAN.md`。

零 sorry、零 admit；不改任何已绿文件。
-/

set_option autoImplicit false

namespace PvsNP
namespace InterpRound

open PvsNP.HeadTM3
open PvsNP.StepH (cfgIn)
open PvsNP.SkipDyn (hctr)

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

/-! ## 1. 回合机与逐字出口 -/

/-- 一个仿真回合 = `stepHTM`（新状态 `q'`、格宽 `W`、待写符号 `g'`、头标挪向 `d`）。 -/
abbrev interpRoundH (q' W g' : ℕ) (d : Dir) := PvsNP.StepH.stepHTM q' W g' d

/-- **回合逐字出口**：入口 = `fetch3H` 入口（三层 `inl`），`stepHSteps … + 4` 步后
落在 `inr (inr (inr halt))`；左带 = 新状态段 `reverse(hz^(|BL|+q−q') ++ ho^(q'+1) ++ [hz])`，
右带 = 新格区 ++ `hm` ++ 读痕倒序 ++ `hd :: rest`。 -/
theorem interpRound_run (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (a b c sg : ℕ)
    (c0 : ΓH) (hc0 : c0 ≠ hs) (C : List ΓH) (hC : hs ∉ C)
    (BL : List ΓH) (hl : ∀ b ∈ BL, b = hz) (q' : ℕ) (hlen : q' + 1 ≤ BL.length)
    (W g' v u : ℕ) (vsL vsR : List ℕ) (hd : ΓH) (hd_ne : hd ≠ hm) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W)
    (hcell : C.reverse ++ [c0]
      = PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.headcell W v
        ++ PvsNP.ApplyTM.cell W u ++ PvsNP.ApplyTM.cellsOf W vsR) :
    (interpRoundH q' W g' Dir.right).run
      (PvsNP.StepH.stepHSteps q m g pre a b c sg W Dir.right q' (PvsNP.ApplyTM.cellsOf W vsL).length
        C.length + 4)
      ⟨Sum.inl (Sum.inl (Sum.inl 1)), (PvsNP.SkipMul.cntRev q m g ++ (hctr :: c0 :: C ++ hs :: List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]))), hz, (PvsNP.SkipMul.segsH (pre ++ [a, b, c]) ++ (PvsNP.SkipMul.blk sg ++ (hd :: rest)))⟩
    = ⟨Sum.inr (Sum.inr (Sum.inr PvsNP.SetStateTM.St.halt)), (List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz])), hs, (PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g' ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR ++ hm :: ((PvsNP.StepH.readTrace a b c sg q m g pre).reverse ++ hd :: rest))⟩ :=
  PvsNP.StepHSafe.stepHTM_run q m g hk pre hpre a b c sg c0 hc0 C hC BL hl q' hlen
    W g' v u vsL vsR hd hd_ne rest hW hWg hv hcell

/-! ## 2. 出口 = 下一回合入口（`cfgIn` 形态） -/

/-- **出口逐字 = 下一回合入口形态**：`stepHTM` 的出口正好是 `cfgIn`（读头压 `hs`、
格区在右、`hm` 桥接、尾巴 `hd :: rest`），左带只剩新的「预算+状态」子块；
与下一回合入口只差相位改名（`inr halt` → `inl scan`）与计数器重灌（本链不负责）。 -/
theorem interpRound_exit_is_entry (q q' W g' u u2 : ℕ) (vsL vsR' : List ℕ) (BL : List ΓH)
    (trace : List ΓH) (hd : ΓH) (rest : List ΓH) :
    (⟨Sum.inr PvsNP.SetStateTM.St.halt,
        List.reverse (List.replicate (BL.length + q - q') hz
          ++ List.replicate (q' + 1) ho ++ [hz]), hs,
        PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g'
          ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W (u2 :: vsR')
          ++ hm :: (trace ++ hd :: rest)⟩ : Cfg (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St) ΓH)
      = { cfgIn W u u2 (vsL ++ [g']) vsR'
            (List.reverse (List.replicate (BL.length + q - q') hz
              ++ List.replicate (q' + 1) ho ++ [hz])) (trace ++ hd :: rest) with
          state := Sum.inr PvsNP.SetStateTM.St.halt } :=
  PvsNP.StepH.stepH_exit_is_entry q q' W g' u u2 vsL vsR' BL (trace ++ hd :: rest)

/-! ## 3. 预算+状态子块的不变量：纯 `hz` 传下去 -/

/-- 「预算+状态」子块（带上正向）：预算块 ++ `ho^(q+1)` ++ `hz`，入口左带是它的倒序。 -/
def blkState (BL : List ΓH) (q : ℕ) : List ΓH :=
  List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz])

/-- 入口左带里的子块就是 `blkState`（定义即等式）。 -/
theorem blkState_entry (BL : List ΓH) (q : ℕ) :
    List.reverse (BL ++ List.replicate (q + 1) ho ++ [hz]) = blkState BL q := rfl

/-- 出口左带就是下一回合的子块：预算计数换成 `|BL| + q − q'`、状态换成 `q'`。 -/
theorem blkState_next (BL : List ΓH) (q q' : ℕ) :
    List.reverse (List.replicate (BL.length + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz])
      = blkState (List.replicate (BL.length + q - q') hz) q' := rfl

/-- **回合后预算还是纯 `hz`**：下一回合的 `hl` 自动接班（尺寸 `c + q − q'`）。 -/
theorem interpRound_budget_next (c q q' : ℕ) :
    ∀ b ∈ List.replicate (c + q - q') hz, b = hz := fun b hb =>
  List.eq_of_mem_replicate hb

/-! ## 4. `decide` 实例：回合口径复验 105 步整一步 -/

/-- **真跑一回合（`decide`＝实例来自 `stepHTM_demo`）**：`interpRoundH 0 4 1 right` 从
`demoIn` 走 105 步到 `demoOut`。 -/
theorem interpRound_demo :
    (interpRoundH 0 4 1 Dir.right).run 105 PvsNP.StepH.demoIn = PvsNP.StepH.demoOut :=
  PvsNP.StepH.stepHTM_demo

end InterpRound
end PvsNP

#print axioms PvsNP.InterpRound.interpRound_run
#print axioms PvsNP.InterpRound.interpRound_exit_is_entry
#print axioms PvsNP.InterpRound.blkState_entry
#print axioms PvsNP.InterpRound.blkState_next
#print axioms PvsNP.InterpRound.interpRound_budget_next
#print axioms PvsNP.InterpRound.interpRound_demo
