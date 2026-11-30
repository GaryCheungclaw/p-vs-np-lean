import PvsNP.MulVarHalt
import PvsNP.AddU

/-!
# L151 · 把 `AddU.addU_run` 抬到块编码带上（`mulRound` 的另一半零件）

L145/L149 把 `mulU` 抬上了块编码带（`mulU_onBlocks_run`，`hhalt` 已由
`MulVarHalt.mulU_onBlocks_run'` 内消）。本文件对 `AddU.addU` 做同一件事，
且 **`hhalt` 也零前提消掉**（走 L149 的终点法框架 B，不碰带子形状）。

## 交付

| 定理 | 内容 |
|---|---|
| `startCfg` / `endCfg` | `addU` 的入口 / 出口配置（逐字照 `AddU.addU_run`） |
| `addU_blockSim_full` | `blockSim_run_full` 实例化到 `addU` |
| `addU_onBlocks_run` | `11 * addSteps p q` 步块机 = `bz` 编码后的 `addU` 出口（显式 `hhalt`） |
| `phaseB_pred` | 纯状态引理：相 B 走完 `s+1` 步（差最后一步）仍在状态 `2` |
| `addSteps_pred` | 倒数第二步状态 = `2`（`p=0` / `p≥1` 两分支） |
| `addU_hhalt` | **零前提** `hhalt`（终点法，`2 ≠ 9, 99`） |
| `addU_onBlocks_run'` | **无条件**块带模拟 |
| `addU_onBlocks_run_dec` / `_dec'` | 解码回 `ΓH` 带（左/右带 = 出口带 ++ `hz` 补白） |

## 出口带形（给 `mulRound` 的接口）

`addU` 从 `cfH 0 L (hw^p ++ hx :: hw^q ++ [hz])` 跑 `addSteps p q = 2*(p+q)+3` 步，
到 `cfH 9 (hz :: L) (hw^{p+q} ++ [hz])`：输出块一整段连续 `hw`，读头停块首，
左带只多一格空白（被吃掉的 `hx`/块首格）。块编码带上只多出 `i' j' ≤ addSteps p q`
格补白，解码后全是 `hz`。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace AddUEnc

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.HeadTM3
open PvsNP.BlankNorm
open PvsNP.BlankNorm.Enc10
open PvsNP.AddU

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 入口 / 出口配置（照抄 `AddU.addU_run` 的逐字陈述） -/

/-- `addU` 的入口配置：`cfH 0 L (hw^p ++ hx :: hw^q ++ [hz])`。 -/
def startCfg (p q : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz])))

/-- `addU` 的出口配置：`cfH 9 (hz :: L) (hw^{p+q} ++ [hz])`。 -/
def endCfg (p q : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  cfH 9 (hz :: L) (List.replicate (p + q) hw ++ [hz])

theorem startCfg_def (p q : ℕ) (L : List ΓH) :
    startCfg p q L =
      cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))) := rfl

theorem endCfg_def (p q : ℕ) (L : List ΓH) :
    endCfg p q L = cfH 9 (hz :: L) (List.replicate (p + q) hw ++ [hz]) := rfl

/-! ## 2. `blockSim_run_full` 实例化到 `addU` -/

/-- `addU` 的块带模拟（起止两侧各补 `n` 格空白，不需要内部安全前提）。 -/
theorem addU_blockSim_full (n : ℕ) (c : Cfg ℕ ΓH)
    (hhalt : ∀ k, k < n → ¬ addU.halted (addU.run k c)) :
    ∃ i' j', i' ≤ n ∧ j' ≤ n ∧
      (blockSim addU encBlk decBlk).run (11 * n)
          (bz addU encBlk (padCfg addU c n n))
        = bz addU encBlk (padCfg addU (addU.run n c) i' j') :=
  blockSim_run_full addU encBlk decBlk decBlk_encBlk n c hhalt

/-! ## 3. 主定理：块带上的 `addU` 精确模拟（`hhalt` 显式保留） -/

/-- **`addU_onBlocks_run`**：`addU` 从 `startCfg` 跑 `addSteps p q` 步到达 `endCfg`；
块机从（两侧各补 `addSteps p q` 格空白的）编码起点跑 `11 * addSteps p q` 步，
到达编码后的 `endCfg`，只多出 `i' j' ≤ addSteps p q` 格补白。 -/
theorem addU_onBlocks_run (p q : ℕ) (L : List ΓH)
    (hhalt : ∀ k, k < addSteps p q →
      ¬ addU.halted (addU.run k (startCfg p q L))) :
    ∃ i' j', i' ≤ addSteps p q ∧ j' ≤ addSteps p q ∧
      (blockSim addU encBlk decBlk).run (11 * addSteps p q)
          (bz addU encBlk
            (padCfg addU (startCfg p q L) (addSteps p q) (addSteps p q)))
        = bz addU encBlk (padCfg addU (endCfg p q L) i' j') := by
  obtain ⟨i', j', hi, hj, hrun⟩ :=
    addU_blockSim_full (addSteps p q) (startCfg p q L) hhalt
  refine ⟨i', j', hi, hj, ?_⟩
  rw [hrun]
  simp only [startCfg, endCfg, addU_run]

/-! ## 4. 终点法：倒数第二步的状态（纯状态，不碰带子形状） -/

/-- 相 B 走完 `s+1` 步（差最后一步进终端态）仍在状态 `2`：
`hw^s ++ hz :: L | [hz]` 先转身（1 步）再左行 `s` 步回被吃格。 -/
theorem phaseB_pred (s : ℕ) (L : List ΓH) :
    (addU.run (s + 1) (cfH 1 (List.replicate s hw ++ hz :: L) [hz])).state = 2 := by
  rcases Nat.eq_zero_or_pos s with hs0 | hs
  · subst hs0
    -- 只有转身一步：状态 1 撞 `hz`，改 `hz` 左移进状态 2
    rw [show 0 + 1 = 1 from rfl, run_one]
    rw [show addU.step (cfH 1 (List.replicate 0 hw ++ hz :: L) [hz])
          = cfH 2 L (hz :: hz :: []) from by
          simp only [List.replicate_zero, List.nil_append]
          exact step_left 1 2 hz hz (by decide) (by decide) d1_hz hz L []]
    rfl
  · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [show s' + 1 + 1 = 1 + (s' + 1) from by omega, TM.run_add (m := 1), run_one]
    rw [List.replicate_succ, List.cons_append]
    -- 转身：状态 1 撞 `hz`，改 `hz` 左移进状态 2
    rw [show addU.step (cfH 1 (hw :: (List.replicate s' hw ++ hz :: L)) [hz])
          = cfH 2 (List.replicate s' hw ++ hz :: L) (hw :: hz :: []) from
          step_left 1 2 hz hz (by decide) (by decide) d1_hz hw
            (List.replicate s' hw ++ hz :: L) []]
    -- 左行 `s'` 个 `hw` 再吃掉被占的那格 `hz`（`s'+1` 步），仍在状态 2
    rw [walkL_hz L s' [hz]]
    rfl

/-- **`addSteps_pred`**：`addU` 从入口跑 `addSteps p q - 1` 步时状态仍是 `2`
（下一步才进 accept `9`）。`p = 0` 与 `p ≥ 1` 两支，分别接 `phaseA` 与 `phaseB_pred`。 -/
theorem addSteps_pred (p q : ℕ) (L : List ΓH) :
    (addU.run (addSteps p q - 1) (startCfg p q L)).state = 2 := by
  rcases Nat.eq_zero_or_pos p with hp0 | hp
  · subst hp0
    rw [show startCfg 0 q L = cfH 0 L (hx :: (List.replicate q hw ++ [hz])) from by
          simp [startCfg]]
    rw [show addSteps 0 q - 1 = (1 + q) + (q + 1) from by unfold addSteps; omega,
        TM.run_add (m := 1 + q)]
    rw [phaseA_p0 q L]
    exact phaseB_pred q L
  · obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [startCfg]
    rw [show addSteps (p' + 1) q - 1
          = (1 + ((p' + 1) + q)) + (((p' + 1) + q) + 1) from by
          unfold addSteps; omega,
        TM.run_add (m := 1 + ((p' + 1) + q))]
    rw [phaseA_p1 (p' + 1) q L (by omega)]
    exact phaseB_pred ((p' + 1) + q) L

/-! ## 5. 消掉 `hhalt`：`addU` 跑 `addSteps` 步之内中途不停机（零前提） -/

/-- **`addU_hhalt`**：框架 B（终点法）。倒数第二步状态 `2`，`2 ≠ 9, 99` ⇒ 前 `addSteps` 步都不停机。 -/
theorem addU_hhalt (p q : ℕ) (L : List ΓH) :
    ∀ k, k < addSteps p q → ¬ addU.halted (addU.run k (startCfg p q L)) := by
  have hN : 1 ≤ addSteps p q := by unfold addSteps; omega
  refine PvsNP.MulVarHalt.no_halt_of_endpoint addU (startCfg p q L) (addSteps p q) hN ?_
  have hpred := addSteps_pred p q L
  intro hh
  rcases hh with h | h
  · rw [hpred] at h; exact absurd h (by decide)
  · rw [hpred] at h; exact absurd h (by decide)

/-- **`addU_onBlocks_run'`**：`addU_onBlocks_run` 的**无条件版**（`hhalt` 已内消）。 -/
theorem addU_onBlocks_run' (p q : ℕ) (L : List ΓH) :
    ∃ i' j', i' ≤ addSteps p q ∧ j' ≤ addSteps p q ∧
      (blockSim addU encBlk decBlk).run (11 * addSteps p q)
          (bz addU encBlk
            (padCfg addU (startCfg p q L) (addSteps p q) (addSteps p q)))
        = bz addU encBlk (padCfg addU (endCfg p q L) i' j') :=
  addU_onBlocks_run p q L (addU_hhalt p q L)

/-! ## 6. 解码：块带 → `ΓH` 带（复用 `MulUEnc` 的 `decTape` / `decTapeL`） -/

open PvsNP.MulUEnc (decTape decTapeL decTape_blk decTapeL_blk decBlk_encBlk'
  encList4_append encLeft4_append decTape_encList4 decTapeL_encLeft4
  decTape_encList4_append decTapeL_encLeft4_append)

/-- **`addU_onBlocks_run_dec`**：解码后左带 = `hz :: L ++ hz^{i'}`，右带 = `hw^{p+q} ++ hz^{j'+1}`。 -/
theorem addU_onBlocks_run_dec (p q : ℕ) (L : List ΓH)
    (hhalt : ∀ k, k < addSteps p q →
      ¬ addU.halted (addU.run k (startCfg p q L))) :
    ∃ i' j', i' ≤ addSteps p q ∧ j' ≤ addSteps p q ∧
      let cfg := (blockSim addU encBlk decBlk).run (11 * addSteps p q)
        (bz addU encBlk
          (padCfg addU (startCfg p q L) (addSteps p q) (addSteps p q)))
      decTapeL cfg.left = (endCfg p q L).left ++ List.replicate i' hz ∧
      decTape (cfg.head :: cfg.right)
        = ((endCfg p q L).head :: (endCfg p q L).right) ++ List.replicate j' hz := by
  obtain ⟨i', j', hi, hj, hrun⟩ := addU_onBlocks_run p q L hhalt
  refine ⟨i', j', hi, hj, ?_⟩
  rw [hrun]
  refine ⟨?_, ?_⟩
  · show decTapeL
        (encLeft4 encBlk ((endCfg p q L).left ++ List.replicate i' addU.blank))
      = (endCfg p q L).left ++ List.replicate i' hz
    rw [encLeft4_append, decTapeL_encLeft4_append, decTapeL_encLeft4]
    rfl
  · show decTape
        ((encBlk (endCfg p q L).head).c0 :: (encBlk (endCfg p q L).head).c1 ::
          (encBlk (endCfg p q L).head).c2 :: (encBlk (endCfg p q L).head).c3 ::
          encList4 encBlk ((endCfg p q L).right ++ List.replicate j' addU.blank))
      = ((endCfg p q L).head :: (endCfg p q L).right) ++ List.replicate j' hz
    rw [decTape_blk (encBlk (endCfg p q L).head), decBlk_encBlk, encList4_append,
      decTape_encList4_append, decTape_encList4]
    rfl

/-- **`addU_onBlocks_run_dec'`**：解码版，`hhalt` 已内消。 -/
theorem addU_onBlocks_run_dec' (p q : ℕ) (L : List ΓH) :
    ∃ i' j', i' ≤ addSteps p q ∧ j' ≤ addSteps p q ∧
      let cfg := (blockSim addU encBlk decBlk).run (11 * addSteps p q)
        (bz addU encBlk
          (padCfg addU (startCfg p q L) (addSteps p q) (addSteps p q)))
      decTapeL cfg.left = (endCfg p q L).left ++ List.replicate i' hz ∧
      decTape (cfg.head :: cfg.right)
        = ((endCfg p q L).head :: (endCfg p q L).right) ++ List.replicate j' hz :=
  addU_onBlocks_run_dec p q L (addU_hhalt p q L)

/-! ## 7. 非空洞性：具体实例（`hhalt` 零前提，直接接 `addU_hhalt`） -/

theorem addSteps_0_0 : addSteps 0 0 = 3 := by decide
theorem addSteps_1_1 : addSteps 1 1 = 7 := by decide
theorem addSteps_2_2 : addSteps 2 2 = 11 := by decide

/-- `p = 1, q = 1`：`addU` 跑 7 步、块机跑 77 步，落点 = 编码后的出口配置。 -/
theorem addU_onBlocks_run_1_1 :
    ∃ i' j', i' ≤ addSteps 1 1 ∧ j' ≤ addSteps 1 1 ∧
      (blockSim addU encBlk decBlk).run (11 * addSteps 1 1)
          (bz addU encBlk
            (padCfg addU (startCfg 1 1 []) (addSteps 1 1) (addSteps 1 1)))
        = bz addU encBlk (padCfg addU (endCfg 1 1 []) i' j') :=
  addU_onBlocks_run' 1 1 []

/-- `p = 2, q = 2`：同上，`addU` 跑 11 步、块机跑 121 步。 -/
theorem addU_onBlocks_run_2_2 :
    ∃ i' j', i' ≤ addSteps 2 2 ∧ j' ≤ addSteps 2 2 ∧
      (blockSim addU encBlk decBlk).run (11 * addSteps 2 2)
          (bz addU encBlk
            (padCfg addU (startCfg 2 2 []) (addSteps 2 2) (addSteps 2 2)))
        = bz addU encBlk (padCfg addU (endCfg 2 2 []) i' j') :=
  addU_onBlocks_run' 2 2 []

end AddUEnc
end PvsNP
