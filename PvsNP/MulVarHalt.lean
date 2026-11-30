import PvsNP.MulVarUEnc
import PvsNP.MulUHsafe

/-!
# L149 · 通用「中途不停机」框架 + 消掉 `MulVarUEnc` 的 `hhalt`

## 0. 结论先说

`MulVarUEnc.mulU_onBlocks_run` 的唯一前提 `hhalt` **已经消掉**：

* `MulUHsafe.mulU_hsafe`（L45 已绿、264 行）证的正是
  `∀ j < mulSteps a b, ¬ mulU.halted (mulU.run j (entry a b L))`，
  而 `MulUHsafe.entry` 与 `MulUEnc.startCfg` **定义上逐字相同**（`startCfg_eq_entry := rfl`）。
* 于是 `mulU_hhalt`（本文件 §4）**零前提**给出 `hhalt`，
  §5 的 `mulU_onBlocks_run'` / `mulU_onBlocks_run_dec'` 是**去掉 `hhalt` 的无条件版**。

## 1. 框架：两条，用途不同

| 框架 | 陈述 | 何时可用 |
|---|---|---|
| A `no_halt_of_inv` | 不变量集 `P`：初值满足、对 `step` 封闭、且 `P` 里没有停机态 ⇒ `NoHaltG` | 机器**永不**停机时（严格封闭集存在） |
| A' `no_halt_of_phase_inv` | A 的**相位划分**接口：`P = Qsh ∘ ph`，逐相给不变量 | 同上，但按相位给 `Qsh` |
| B `no_halt_of_endpoint` | 「第 `N-1` 步没停机」⇒ 前 `N` 步都不停 | **任何**机器（含会停机的），**本任务用的就是这条** |

**为什么 `mulU` 只能用 B 不能用 A/A'**：`mulU` 每一条分支最后一步都**确实**进
`9`（`13→9` / `30→9` / `21→9`），所以「不含终止态的严格封闭集」在整趟上不存在
（`δ` 在末步把状态送到 `9`）。所以相位封闭框架**永远**只能证到「停机步之前」，
而那正是 B（等价于 L45 的 `no_halt_upto`）。A/A' 只对**不停机**的自旋机有用，
§6 给了自旋机实例证其非空洞。

A' 的复用条件（`addU` / `mulRound` 若走相位路）：提供
(1) 相位函数 `ph : Cfg → ι`；(2) 每相状态集/形状不变量 `Qsh i : Cfg → Prop`；
(3) `Qsh` 在 `step` 下封闭；(4) 每相不变量都排除 `accept`/`reject`。
但——**注意**：对会停机的机器 (3) 必然在末步失败，别指望走 A'。
对会停机的机器，正确工具是 B：只需一条「`N-1` 步处的状态 ≠ accept ∧ ≠ reject」
（`mulU` 就是 L45 的 `finalize_pred` / `zero_a_pred` / `zero_b_pred` 三条纯状态引理）。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulVarHalt

open PvsNP.TM
open PvsNP.HeadTM3
open PvsNP.BlockSim
open PvsNP.BlankNorm
open PvsNP.BlankNorm.Enc10

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.deprecated false

/-! ## 1. 通用框架 A：不变量集合闭包 -/

/-- **`no_halt_of_inv`**：若 `P c` 成立、`P` 对单步 `step` 封闭、且 `P` 中无停机态，
则从 `c` 跑 `n` 步（任意 `n`）都不停机。

证明：对 `k` 归纳证明 `P (M.run k c)`（`run (k+1) c = run k (step c)` 是定义式），
再对每个 `j < n` 用 `hterm`。 -/
theorem no_halt_of_inv {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (c : Cfg Q ΓH) (n : ℕ)
    (P : Cfg Q ΓH → Prop) (h0 : P c)
    (hstep : ∀ cfg, P cfg → P (M.step cfg))
    (hterm : ∀ cfg, P cfg → ¬ M.halted cfg) :
    (∀ j, j < n → ¬ M.halted (M.run j c)) := by
  have hinv : ∀ k (c' : Cfg Q ΓH), P c' → P (M.run k c') := by
    intro k
    induction k with
    | zero => intro c' hc; exact hc
    | succ k ih => intro c' hc; exact ih (M.step c') (hstep c' hc)
  intro j _
  exact hterm _ (hinv j c h0)

/-- **`no_halt_of_phase_inv`**：框架 A 的**相位划分**接口。
`ph cfg` 给当前相位，`Qsh i` 是第 `i` 相的状态集/形状不变量；
`P := fun cfg => Qsh (ph cfg) cfg`。逐相给 `Qsh`（`hstep`、`hterm`）。 -/
theorem no_halt_of_phase_inv {Q ι : Type} [DecidableEq Q]
    (M : TM Q ΓH) (c : Cfg Q ΓH) (n : ℕ)
    (ph : Cfg Q ΓH → ι) (Qsh : ι → Cfg Q ΓH → Prop)
    (h0 : Qsh (ph c) c)
    (hstep : ∀ cfg, Qsh (ph cfg) cfg → Qsh (ph (M.step cfg)) (M.step cfg))
    (hterm : ∀ cfg, Qsh (ph cfg) cfg → ¬ M.halted cfg) :
    (∀ j, j < n → ¬ M.halted (M.run j c)) :=
  no_halt_of_inv M c n (fun cfg => Qsh (ph cfg) cfg) h0 hstep hterm

/-! ## 2. 通用框架 B：终点法（对会停机的机器唯一可用） -/

/-- **`no_halt_of_endpoint`**：若第 `N-1` 步的状态既不是 `accept` 也不是 `reject`，
则前 `N` 步（`j < N`）都不停机。靠「停机后 `step` 恒等」（`TM.not_halted_run_le`）。

这是本任务真正用到的框架，也是 `MulUHsafe` 三条纯状态引理的抽象化。 -/
theorem no_halt_of_endpoint {Q : Type} [DecidableEq Q]
    (M : TM Q ΓH) (c : Cfg Q ΓH) (N : ℕ) (hN : 1 ≤ N)
    (h : ¬ M.halted (M.run (N - 1) c)) :
    ∀ j, j < N → ¬ M.halted (M.run j c) := by
  intro j hj hh
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j ≤ N - 1 by omega)
  -- 停机后 `step` 恒等 ⇒ `run (N-1) c = run j c`
  have hfix : M.run (N - 1) c = M.run j c := by
    rw [hd, TM.run_add, TM.run_of_halted M hh]
  exact h (hfix.symm ▸ hh)

/-! ## 3. `startCfg = entry`（定义上逐字相同） -/

theorem startCfg_eq_entry (a b : ℕ) (L : List ΓH) :
    PvsNP.MulUEnc.startCfg a b L = PvsNP.MulUHsafe.entry a b L := rfl

/-! ## 4. 消掉 `hhalt`：`mulU` 从 `startCfg` 跑 `mulSteps` 步中途不停机 -/

/-- **`mulU_hhalt`**：`MulVarUEnc.mulU_onBlocks_run` 的那条 `hhalt`，**零前提**。
直接取自 L45 的 `mulU_hsafe`（终点法），`startCfg` 与 `entry` 定义相同。 -/
theorem mulU_hhalt (a b : ℕ) (L : List ΓH) :
    ∀ k, k < PvsNP.MulU.mulSteps a b →
      ¬ PvsNP.MulU.mulU.halted (PvsNP.MulU.mulU.run k (PvsNP.MulUEnc.startCfg a b L)) := by
  intro k hk
  rw [startCfg_eq_entry]
  exact PvsNP.MulUHsafe.mulU_hsafe a b L k hk

/-- 同一件事的 `NoHaltG` 形状（便于和仓库其它相位账对接；不引入重依赖）。 -/
theorem mulU_NoHalt (a b : ℕ) (L : List ΓH) :
    ∀ j, j < PvsNP.MulU.mulSteps a b →
      ¬ PvsNP.MulU.mulU.halted (PvsNP.MulU.mulU.run j (PvsNP.MulUEnc.startCfg a b L)) :=
  mulU_hhalt a b L

/-! ## 5. 无条件的块带模拟（`hhalt` 已内消） -/

/-- **`mulU_onBlocks_run'`**：`MulVarUEnc.mulU_onBlocks_run` 的**无条件版**。 -/
theorem mulU_onBlocks_run' (a b : ℕ) (L : List ΓH) :
    ∃ i' j', i' ≤ PvsNP.MulU.mulSteps a b ∧ j' ≤ PvsNP.MulU.mulSteps a b ∧
      (blockSim PvsNP.MulU.mulU encBlk decBlk).run (11 * PvsNP.MulU.mulSteps a b)
          (bz PvsNP.MulU.mulU encBlk
            (padCfg PvsNP.MulU.mulU (PvsNP.MulUEnc.startCfg a b L)
              (PvsNP.MulU.mulSteps a b) (PvsNP.MulU.mulSteps a b)))
        = bz PvsNP.MulU.mulU encBlk
            (padCfg PvsNP.MulU.mulU (PvsNP.MulUEnc.endCfg a b L) i' j') :=
  PvsNP.MulUEnc.mulU_onBlocks_run a b L (mulU_hhalt a b L)

/-- **`mulU_onBlocks_run_dec'`**：解码版，`hhalt` 已内消。 -/
theorem mulU_onBlocks_run_dec' (a b : ℕ) (L : List ΓH) :
    ∃ i' j', i' ≤ PvsNP.MulU.mulSteps a b ∧ j' ≤ PvsNP.MulU.mulSteps a b ∧
      let cfg := (blockSim PvsNP.MulU.mulU encBlk decBlk).run
        (11 * PvsNP.MulU.mulSteps a b)
        (bz PvsNP.MulU.mulU encBlk
          (padCfg PvsNP.MulU.mulU (PvsNP.MulUEnc.startCfg a b L)
            (PvsNP.MulU.mulSteps a b) (PvsNP.MulU.mulSteps a b)))
      PvsNP.MulUEnc.decTapeL cfg.left
        = (PvsNP.MulUEnc.endCfg a b L).left ++ List.replicate i' hz ∧
      PvsNP.MulUEnc.decTape (cfg.head :: cfg.right)
        = ((PvsNP.MulUEnc.endCfg a b L).head :: (PvsNP.MulUEnc.endCfg a b L).right)
            ++ List.replicate j' hz :=
  PvsNP.MulUEnc.mulU_onBlocks_run_dec a b L (mulU_hhalt a b L)

/-! ## 6. 非空洞性：框架 A/A' 的自旋机实例 -/

/-- 演示机：任何输入都永远停在状态 `0`、头不动（`δ` 恒 `(0, g, stay)`）。 -/
def spin : TM ℕ ΓH where
  start := 0
  accept := 9
  reject := 99
  blank := hz
  inp := fun _ => hz
  δ := fun _ g => (0, g, Dir.stay)

theorem spin_not_halted (cfg : Cfg ℕ ΓH) (h : cfg.state = 0) : ¬ spin.halted cfg := by
  show ¬ (cfg.state = spin.accept ∨ cfg.state = spin.reject)
  rw [h]; decide

theorem spin_step_state (cfg : Cfg ℕ ΓH) (h : cfg.state = 0) : (spin.step cfg).state = 0 := by
  have hnh : ¬ spin.halted cfg := spin_not_halted cfg h
  have hs : spin.step cfg = ⟨0, cfg.left, cfg.head, cfg.right⟩ := by
    unfold TM.step
    rw [if_neg hnh]
    show spin.move 0 cfg.left cfg.head cfg.right Dir.stay
        = ⟨0, cfg.left, cfg.head, cfg.right⟩
    rfl
  rw [hs]

/-- 自旋机：任意 `n` 步都不停机（框架 A' 实例，`ph` 取单相、`Qsh` 取状态集 `{0}`）。 -/
theorem spin_noHalt (n : ℕ) :
    ∀ j, j < n → ¬ spin.halted (spin.run j ⟨0, [], hz, []⟩) :=
  no_halt_of_phase_inv spin ⟨0, [], hz, []⟩ n
    (fun _ => ()) (fun _ cfg => cfg.state = 0)
    rfl
    (fun cfg h => spin_step_state cfg h)
    (fun cfg h => spin_not_halted cfg h)

/-- `decide` 级核对：自旋机跑 7 步仍不停机。 -/
example : ¬ spin.halted (spin.run 7 ⟨0, [], hz, []⟩) := spin_noHalt 100 7 (by decide)

end MulVarHalt
end PvsNP
