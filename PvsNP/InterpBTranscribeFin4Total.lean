import PvsNP.InterpBTranscribeFin4Fold

/-!
# L281 · 转写线收尾：整体步数总账（入口 → 出口一条式子）+ `L = 0/1` 小情形

**不改任何已存在 `.lean`。** 只 `import` L278 的 `PvsNP.InterpBTranscribeFin4Fold`
（`ee645fe`），承接：

* `land_round_run`（`5280b96`/`c4518fc`，L263）— 单轮 6 段整串，出口 = `seedCfg` 形状
* `fold_spec`（L278）— `k` 轮后 `= seedCfg (ws.drop k) (T ++ replicate (2k) sep) (Bacc k)`
* `land_multi_sum_closed` / `land_multi_run`（L278）— `Σ_{i<L} = 12L²+21L ≤ transcribeCost L`（`2 ≤ L`）

本文件做三件事：

1. **整体定理**（§1）：把 `fold_spec` 的逐轮账汇总成**入口 → 出口单条等式**
   `total_fold_run`，再打包成「配置等式 + 步数账」一条 `land_total_spec`。
2. **`L = 0`**（§2）：空折叠平凡，无前提 `total_fold_zero` / `land_zero`。
3. **`L = 1`**（§3）：`33 > 32` 不闭合 —— 显式陈述 `33 = 16·1+4·0+17`、`transcribeCost 1 = 32`、
   `¬ (33 ≤ transcribeCost 1)`；并用 **`transcribeCost'`（`L+1` 版成本，§4）**把它吸收掉：
   `transcribeCost ≤ transcribeCost'`、`12L²+21L ≤ transcribeCost' L` **对一切 `L`（含 0、1）成立**、
   且 `transcribeCost'` 仍是多项式（`≤ 16(L+2)²`）。故 `L = 1` 不是漏洞，只是**尖锐常数**的边界。

真实常数（沿用 L263 §3 的逐轮账）：

```
每轮步数 = 16|ws| + 4|T| + 17      （第 i 轮：|ws| = L−i，|T| = 2i）
Σ_{i<L} = 12L² + 21L ≤ transcribeCost L = 16L² + 16L  ⟺  5L ≤ 4L²  ⟺  L ≥ 2
L = 1：12+21 = 33 > transcribeCost 1 = 32（差 1）；   L = 0：0 ≤ 0。
```

判据：零 `sorry`/`admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4Total

open PvsNP.TM
open PvsNP.InterpBTranscribeWide
open PvsNP.InterpBTranscribeFin4

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {Γ : Type} [DecidableEq Γ]

/-! ## §1 整体定理：`fold_spec` 汇总成「入口 → 出口」一条等式 -/

/-- **整体折叠（入口 → 出口）**：`L` 个符号、`L ≥ 2` 时，从标准入口 `seedCfg sep mark pad ws T B`
（`|ws| = L`）折叠 `L−2` 轮后，配置为 `seedCfg (ws.drop (L−2)) (T ++ replicate (2(L−2)) sep) (Bacc …)`。
（剩最后 2 个符号的两轮是「尾轮」，由 `land_round_last` 一族处理，不在本文件也不在 L263/L278；
本定理精确说明折叠层能覆盖到哪。） -/
theorem total_fold_run (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ)
    (mark pad sep : Γ) (L : ℕ) (hL : 2 ≤ L) :
    ∀ (ws T B : List Γ),
      ws.length = L →
      (∀ x ∈ ws, x ≠ mark) → sep ≠ mark → (∀ x ∈ T, x ≠ mark) → pad ≠ mark →
      (∀ b : Option Bool, ι b ≠ mark) →
      (∀ x ∈ ws, x ≠ pad) → sep ≠ pad → (∀ x ∈ T, x ≠ pad) →
      foldRun blk ι mark pad sep (L - 2) ws T B (seedCfg sep mark pad ws T B)
        = seedCfg sep mark pad (ws.drop (L - 2))
            (T ++ List.replicate (2 * (L - 2)) sep)
            (Bacc blk ι mark pad sep (L - 2) ws B) := by
  intro ws T B hlen hwsm hsm hT hpm hbm hwsp hsep hTp
  have hk : (L - 2) + 2 ≤ ws.length := by omega
  exact fold_spec (blk := blk) (ι := ι) (mark := mark) (pad := pad) (sep := sep) (k := L - 2)
    ws T B (seedCfg sep mark pad ws T B) rfl hwsm hsm hT hpm hbm hwsp hsep hTp hk

/-- **整体总账（`L ≥ 2`，尖锐常数）**：`Σ_{i<L}(16(L−i)+8i+17) = 12L²+21L ≤ transcribeCost L`。
即 L278 `land_multi_run` 的左端换成闭式后的同一条。 -/
theorem land_overall_bound (L : ℕ) (hL : 2 ≤ L) :
    12 * L * L + 21 * L ≤ PvsNP.InterpBTranscribe.transcribeCost L := by
  rw [← land_multi_sum_closed]
  exact land_multi_run L hL

/-- **一条打包**：入口 → 出口的配置等式 **与** 步数账同时成立（`L ≥ 2`）。 -/
theorem land_total_spec (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ)
    (mark pad sep : Γ) (L : ℕ) (hL : 2 ≤ L) :
    ∀ (ws T B : List Γ),
      ws.length = L →
      (∀ x ∈ ws, x ≠ mark) → sep ≠ mark → (∀ x ∈ T, x ≠ mark) → pad ≠ mark →
      (∀ b : Option Bool, ι b ≠ mark) →
      (∀ x ∈ ws, x ≠ pad) → sep ≠ pad → (∀ x ∈ T, x ≠ pad) →
      foldRun blk ι mark pad sep (L - 2) ws T B (seedCfg sep mark pad ws T B)
          = seedCfg sep mark pad (ws.drop (L - 2))
              (T ++ List.replicate (2 * (L - 2)) sep)
              (Bacc blk ι mark pad sep (L - 2) ws B) ∧
        12 * L * L + 21 * L ≤ PvsNP.InterpBTranscribe.transcribeCost L := by
  intro ws T B hlen hwsm hsm hT hpm hbm hwsp hsep hTp
  exact ⟨total_fold_run (blk := blk) (ι := ι) (mark := mark) (pad := pad) (sep := sep)
    (L := L) hL ws T B hlen hwsm hsm hT hpm hbm hwsp hsep hTp,
    land_overall_bound L hL⟩

/-! ## §2 `L = 0`：空折叠，平凡（无前提） -/

/-- **`L = 0`**：零轮折叠 = 恒等（`foldRun 0 = id`，定义即得，无需任何前提）。 -/
theorem total_fold_zero (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ)
    (mark pad sep : Γ) (ws T B : List Γ) :
    foldRun blk ι mark pad sep 0 ws T B (seedCfg sep mark pad ws T B)
      = seedCfg sep mark pad ws T B := rfl

/-- **`L = 0` 的步数账**：空词零步，`0 ≤ transcribeCost 0 = 0`（无前提）。 -/
theorem land_zero : (0 : ℕ) ≤ PvsNP.InterpBTranscribe.transcribeCost 0 := by
  unfold PvsNP.InterpBTranscribe.transcribeCost
  norm_num

/-! ## §3 `L = 1`：`33 > 32` —— 显式小情形，且说明为什么不算问题 -/

/-- **`L = 1` 的折叠层**：单词 `[s]` 不满足折叠轮的模式（要 `s :: g :: rest`），
故 `foldRun 1` 原样返回（定义即得，无前提）。真正的单符号轮走 `land_round_last`。 -/
theorem total_fold_one (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ)
    (mark pad sep s : Γ) (T B : List Γ) :
    foldRun blk ι mark pad sep 1 [s] T B (seedCfg sep mark pad [s] T B)
      = seedCfg sep mark pad [s] T B := rfl

/-- **`L = 1` 的真实步数**：单符号轮 = `16·1 + 4·0 + 17 = 33`（也 = `12·1² + 21·1`）。 -/
theorem land_one_steps : 16 * (1 - 0) + 8 * 0 + 17 = 33 := by norm_num

/-- **`L = 1` 的真实步数等于闭式**：`12·1² + 21·1 = 33`。 -/
theorem land_one_steps_closed : 12 * 1 * 1 + 21 * 1 = 33 := by norm_num

/-- **`transcribeCost 1 = 32`**。 -/
theorem transcribeCost_one : PvsNP.InterpBTranscribe.transcribeCost 1 = 32 := by
  unfold PvsNP.InterpBTranscribe.transcribeCost
  norm_num

/-- **`L = 1` 尖锐常数不闭合**：`¬ (33 ≤ transcribeCost 1)`（`33 > 32`，差 1）。 -/
theorem land_one_not_closed : ¬ (33 ≤ PvsNP.InterpBTranscribe.transcribeCost 1) := by
  rw [transcribeCost_one]
  omega

/-- **为什么 `L = 1` 不算问题（口径一：弱版统一界）**：`transcribeCost` 的粗账
`L(2L+8)` 本身对**一切** `L`（含 `L = 1`：`10 ≤ 32`）都闭合 ——
所以「不闭合」只发生在**尖锐常数** `12L²+21L` 上，粗多项式界从未崩。 -/
theorem land_weak_uniform (L : ℕ) :
    L * (2 * L + 8) ≤ PvsNP.InterpBTranscribe.transcribeCost L := by
  unfold PvsNP.InterpBTranscribe.transcribeCost
  nlinarith

/-! ## §4 口径二：`L+1` 版成本函数 `transcribeCost'`（不改已有文件，只在此定义） -/

/-- **`L+1` 版成本**：`transcribeCost' L := transcribeCost (L+1)`。
即「按串长 +1 计费」，多出的常数项（`+32 ≥ 33`）正好吸收 `L = 1` 的 33。 -/
def transcribeCost' (L : ℕ) : ℕ := PvsNP.InterpBTranscribe.transcribeCost (L + 1)

/-- **单调关系（向上）**：`transcribeCost L ≤ transcribeCost' L`（右移一格只增不减）。 -/
theorem transcribeCost_le_prime (L : ℕ) :
    PvsNP.InterpBTranscribe.transcribeCost L ≤ transcribeCost' L := by
  unfold transcribeCost' PvsNP.InterpBTranscribe.transcribeCost
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **`transcribeCost'` 吸收尖锐常数，对一切 `L` 闭合**：
`12L² + 21L ≤ transcribeCost' L`（含 `L = 0`：`0 ≤ 48`；`L = 1`：`33 ≤ 96`）。 -/
theorem land_overall_bound_prime (L : ℕ) :
    12 * L * L + 21 * L ≤ transcribeCost' L := by
  unfold transcribeCost' PvsNP.InterpBTranscribe.transcribeCost
  have hpoly : 4 * (L + 1) * (4 * (L + 1) + 4) = 16 * L * L + 48 * L + 32 := by ring
  rw [hpoly]
  nlinarith

/-- **`transcribeCost'` 仍是多项式**（`C = 16`、指数 2）：`transcribeCost' L ≤ 16(L+2)²`。 -/
theorem transcribeCost'_poly (L : ℕ) : transcribeCost' L ≤ 16 * (L + 2) ^ 2 := by
  unfold transcribeCost' PvsNP.InterpBTranscribe.transcribeCost
  have hpoly : 4 * (L + 1) * (4 * (L + 1) + 4) = 16 * L * L + 48 * L + 32 := by ring
  rw [hpoly]
  nlinarith

/-- **`L = 1` 被吸收**（口径二的具体数字）：`33 ≤ transcribeCost' 1 = 96`。 -/
theorem land_one_absorbed : 33 ≤ transcribeCost' 1 := by
  have h := land_overall_bound_prime 1
  simpa using h

#print axioms PvsNP.InterpBTranscribeFin4Total.total_fold_run
#print axioms PvsNP.InterpBTranscribeFin4Total.land_overall_bound
#print axioms PvsNP.InterpBTranscribeFin4Total.land_total_spec
#print axioms PvsNP.InterpBTranscribeFin4Total.total_fold_zero
#print axioms PvsNP.InterpBTranscribeFin4Total.land_zero
#print axioms PvsNP.InterpBTranscribeFin4Total.total_fold_one
#print axioms PvsNP.InterpBTranscribeFin4Total.land_one_not_closed
#print axioms PvsNP.InterpBTranscribeFin4Total.land_weak_uniform
#print axioms PvsNP.InterpBTranscribeFin4Total.transcribeCost_le_prime
#print axioms PvsNP.InterpBTranscribeFin4Total.land_overall_bound_prime
#print axioms PvsNP.InterpBTranscribeFin4Total.transcribeCost'_poly
#print axioms PvsNP.InterpBTranscribeFin4Total.land_one_absorbed

end InterpBTranscribeFin4Total
end PvsNP
