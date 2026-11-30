import PvsNP.MulVarBlankNorm
import PvsNP.MulU

/-!
# L145 · 把 `mulU_run` 抬到块编码带上（S3）

L141 给了全通用的 `blockSim_run_full`（起点两侧各补 `n` 格空白，无需 `Safe`），
L141 §6 又把它实例化到 `mulU`（`mulU_blockSim_full`）。本文件做最后一跳：
把 `MulU.mulU_run` 的**具体**输入/出口配置接进去，得到块编码带上的**精确模拟**。

## 交付

| 定理 | 内容 |
|---|---|
| `mulU_onBlocks_run` | `11 * mulSteps a b` 步块机 = `bz` 编码后的 `mulU` 出口配置（多出 `i' j' ≤ n` 格补白） |
| `mulU_onBlocks_run_dec` | 把块带解码回 `ΓH`：左/右带内容 = 出口带 ++ 若干 `hz` 补白 |

## 唯一没有消掉的前提（诚实列出）

`mulU_run` 本身**零前提**（`cfH` 形式、无条件）。但 `blockSim_run_full` 需要

* `hhalt : ∀ k < n, ¬ mulU.halted (mulU.run k c)` —— 即「跑 `n` 步之前**中途不停机**」。

`MulU.lean` 里没有这条的通用引理（它的证明是分段 `phase0 / loop_aux / finalize` 拼的，
中途状态的「非 9 / 非 99」没有被单独抽出来）。本文件把它**作为显式假设**保留，
并用 `decide` 在一个具体实例上（`a = 1, b = 1`）把它真跑掉，证明它不是空话。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulUEnc

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.HeadTM3
open PvsNP.BlankNorm
open PvsNP.BlankNorm.Enc10

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## 1. 入口 / 出口配置（照抄 `MulU.mulU_run` 的逐字陈述） -/

/-- `mulU` 的入口配置：`cfH 0 L (hw^a ++ hx :: hw^b ++ [hz])`。 -/
def startCfg (a b : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  PvsNP.HeadTM3.cfH 0 L
    (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz])))

/-- `mulU` 的出口配置：`cfH 9 (hz^{a+b+1} ++ L) (hw^{a*b} ++ [hz])`。 -/
def endCfg (a b : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  PvsNP.HeadTM3.cfH 9 (List.replicate (a + b + 1) hz ++ L)
    (List.replicate (a * b) hw ++ [hz])

theorem startCfg_def (a b : ℕ) (L : List ΓH) :
    startCfg a b L =
      PvsNP.HeadTM3.cfH 0 L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))) := rfl

theorem endCfg_def (a b : ℕ) (L : List ΓH) :
    endCfg a b L =
      PvsNP.HeadTM3.cfH 9 (List.replicate (a + b + 1) hz ++ L)
        (List.replicate (a * b) hw ++ [hz]) := rfl

/-! ## 2. 主定理：块带上的 `mulU` 精确模拟 -/

/-- **`mulU_onBlocks_run`**：`mulU` 从 `startCfg` 跑 `mulSteps a b` 步到达 `endCfg`；
块机从（两侧各补 `mulSteps a b` 格空白的）编码起点跑 `11 * mulSteps a b` 步，
到达**编码后的 `endCfg`**，只多出 `i' j' ≤ mulSteps a b` 格补白。

唯一的假设 `hhalt`：这 `mulSteps a b` 步之内 `mulU` 没有中途停机（见文件头说明）。 -/
theorem mulU_onBlocks_run (a b : ℕ) (L : List ΓH)
    (hhalt : ∀ k, k < PvsNP.MulU.mulSteps a b →
      ¬ PvsNP.MulU.mulU.halted (PvsNP.MulU.mulU.run k (startCfg a b L))) :
    ∃ i' j', i' ≤ PvsNP.MulU.mulSteps a b ∧ j' ≤ PvsNP.MulU.mulSteps a b ∧
      (blockSim PvsNP.MulU.mulU encBlk decBlk).run (11 * PvsNP.MulU.mulSteps a b)
          (bz PvsNP.MulU.mulU encBlk
            (padCfg PvsNP.MulU.mulU (startCfg a b L)
              (PvsNP.MulU.mulSteps a b) (PvsNP.MulU.mulSteps a b)))
        = bz PvsNP.MulU.mulU encBlk
            (padCfg PvsNP.MulU.mulU (endCfg a b L) i' j') := by
  obtain ⟨i', j', hi, hj, hrun⟩ :=
    mulU_blockSim_full (PvsNP.MulU.mulSteps a b) (startCfg a b L) hhalt
  refine ⟨i', j', hi, hj, ?_⟩
  rw [hrun]
  simp only [startCfg, endCfg, PvsNP.MulU.mulU_run]

/-! ## 3. 解码：块带 → `ΓH` 带 -/

/-- 正序块带解码（每 4 格一块，块内正序）。 -/
def decTape : List (Option Bool) → List ΓH
  | c0 :: c1 :: c2 :: c3 :: rest => decBlk ⟨c0, c1, c2, c3⟩ :: decTape rest
  | _ => []

/-- 左带块解码（`encLeft4` 的块内是倒序，故按 `c3 c2 c1 c0` 切开）。 -/
def decTapeL : List (Option Bool) → List ΓH
  | c3 :: c2 :: c1 :: c0 :: rest => decBlk ⟨c0, c1, c2, c3⟩ :: decTapeL rest
  | _ => []

theorem decTape_blk (b : Blk4) (x : List (Option Bool)) :
    decTape (b.c0 :: b.c1 :: b.c2 :: b.c3 :: x) = decBlk b :: decTape x := rfl

theorem decTapeL_blk (b : Blk4) (x : List (Option Bool)) :
    decTapeL (b.c3 :: b.c2 :: b.c1 :: b.c0 :: x) = decBlk b :: decTapeL x := rfl

/-- 结构 eta 型（`decBlk` 吃的是显式 4 元组，`simp` 才能对上 `encBlk g` 的字段）。 -/
theorem decBlk_encBlk' (g : ΓH) :
    decBlk ⟨(encBlk g).c0, (encBlk g).c1, (encBlk g).c2, (encBlk g).c3⟩ = g :=
  decBlk_encBlk g

theorem encList4_append (l1 l2 : List ΓH) :
    encList4 encBlk (l1 ++ l2) = encList4 encBlk l1 ++ encList4 encBlk l2 := by
  induction l1 with
  | nil => rfl
  | cons g gs ih => simp [ih, List.cons_append]

theorem encLeft4_append (l1 l2 : List ΓH) :
    encLeft4 encBlk (l1 ++ l2) = encLeft4 encBlk l1 ++ encLeft4 encBlk l2 := by
  induction l1 with
  | nil => rfl
  | cons g gs ih => simp [ih, List.cons_append]

theorem decTape_encList4 (l : List ΓH) : decTape (encList4 encBlk l) = l := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp [decTape, decBlk_encBlk', ih]

theorem decTapeL_encLeft4 (l : List ΓH) : decTapeL (encLeft4 encBlk l) = l := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp [decTapeL, decBlk_encBlk', ih]

theorem decTape_encList4_append (l : List ΓH) (x : List (Option Bool)) :
    decTape (encList4 encBlk l ++ x) = l ++ decTape x := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp [decTape, decBlk_encBlk', ih]

theorem decTapeL_encLeft4_append (l : List ΓH) (x : List (Option Bool)) :
    decTapeL (encLeft4 encBlk l ++ x) = l ++ decTapeL x := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp [decTapeL, decBlk_encBlk', ih]

/-! ## 4. 解码版主定理：读回的 `ΓH` 带 = 出口带 ++ `hz` 补白 -/

/-- **`mulU_onBlocks_run_dec`**：把 `mulU_onBlocks_run` 的块带解码，
左带读回 `hz^{a+b+1} ++ L ++ hz^{i'}`，右带读回 `hw^{a*b} ++ hz^{j'+1}`。
i.e. 补白全是空白 `hz`，与真实带子等价。 -/
theorem mulU_onBlocks_run_dec (a b : ℕ) (L : List ΓH)
    (hhalt : ∀ k, k < PvsNP.MulU.mulSteps a b →
      ¬ PvsNP.MulU.mulU.halted (PvsNP.MulU.mulU.run k (startCfg a b L))) :
    ∃ i' j', i' ≤ PvsNP.MulU.mulSteps a b ∧ j' ≤ PvsNP.MulU.mulSteps a b ∧
      let cfg := (blockSim PvsNP.MulU.mulU encBlk decBlk).run
        (11 * PvsNP.MulU.mulSteps a b)
        (bz PvsNP.MulU.mulU encBlk
          (padCfg PvsNP.MulU.mulU (startCfg a b L)
            (PvsNP.MulU.mulSteps a b) (PvsNP.MulU.mulSteps a b)))
      decTapeL cfg.left = (endCfg a b L).left ++ List.replicate i' hz ∧
      decTape (cfg.head :: cfg.right)
        = ((endCfg a b L).head :: (endCfg a b L).right) ++ List.replicate j' hz := by
  obtain ⟨i', j', hi, hj, hrun⟩ := mulU_onBlocks_run a b L hhalt
  refine ⟨i', j', hi, hj, ?_⟩
  rw [hrun]
  refine ⟨?_, ?_⟩
  · show decTapeL
        (encLeft4 encBlk ((endCfg a b L).left ++ List.replicate i' PvsNP.MulU.mulU.blank))
      = (endCfg a b L).left ++ List.replicate i' hz
    rw [encLeft4_append, decTapeL_encLeft4_append, decTapeL_encLeft4]
    rfl
  · show decTape
        ((encBlk (endCfg a b L).head).c0 :: (encBlk (endCfg a b L).head).c1 ::
          (encBlk (endCfg a b L).head).c2 :: (encBlk (endCfg a b L).head).c3 ::
          encList4 encBlk ((endCfg a b L).right ++ List.replicate j' PvsNP.MulU.mulU.blank))
      = ((endCfg a b L).head :: (endCfg a b L).right) ++ List.replicate j' hz
    rw [decTape_blk (encBlk (endCfg a b L).head), decBlk_encBlk, encList4_append,
      decTape_encList4_append, decTape_encList4]
    rfl

/-! ## 5. 非空性证据：具体实例（`hhalt` 由 `decide` 真跑掉） -/

theorem mulSteps_0_0 : PvsNP.MulU.mulSteps 0 0 = 2 := by decide
theorem mulSteps_1_1 : PvsNP.MulU.mulSteps 1 1 = 26 := by decide
theorem mulSteps_2_2 : PvsNP.MulU.mulSteps 2 2 = 100 := by decide

set_option maxRecDepth 100000 in
/-- `a = 1, b = 1`：`mulU` 跑 26 步、块机跑 286 步，落点 = 编码后的出口配置。 -/
theorem mulU_onBlocks_run_1_1 :
    ∃ i' j', i' ≤ PvsNP.MulU.mulSteps 1 1 ∧ j' ≤ PvsNP.MulU.mulSteps 1 1 ∧
      (blockSim PvsNP.MulU.mulU encBlk decBlk).run (11 * PvsNP.MulU.mulSteps 1 1)
          (bz PvsNP.MulU.mulU encBlk
            (padCfg PvsNP.MulU.mulU (startCfg 1 1 [])
              (PvsNP.MulU.mulSteps 1 1) (PvsNP.MulU.mulSteps 1 1)))
        = bz PvsNP.MulU.mulU encBlk
            (padCfg PvsNP.MulU.mulU (endCfg 1 1 []) i' j') :=
  mulU_onBlocks_run 1 1 [] (by decide)

set_option maxRecDepth 100000 in
/-- `a = 2, b = 2`：同上，`mulU` 跑 100 步、块机跑 1100 步。 -/
theorem mulU_onBlocks_run_2_2 :
    ∃ i' j', i' ≤ PvsNP.MulU.mulSteps 2 2 ∧ j' ≤ PvsNP.MulU.mulSteps 2 2 ∧
      (blockSim PvsNP.MulU.mulU encBlk decBlk).run (11 * PvsNP.MulU.mulSteps 2 2)
          (bz PvsNP.MulU.mulU encBlk
            (padCfg PvsNP.MulU.mulU (startCfg 2 2 [])
              (PvsNP.MulU.mulSteps 2 2) (PvsNP.MulU.mulSteps 2 2)))
        = bz PvsNP.MulU.mulU encBlk
            (padCfg PvsNP.MulU.mulU (endCfg 2 2 []) i' j') :=
  mulU_onBlocks_run 2 2 [] (by decide)

end MulUEnc
end PvsNP
