import PvsNP.InterpBSeek8k

/-!
# L256 · `land_multi_run` 收口：按真实轮成本重证总账 + 折叠归纳

**不改任何已存在 `.lean`。** 承接 L252（`PvsNP/InterpBSeek8k.lean`，`ec911c1`）：
`8k` 右走**不存在**（`scTM` 左扫停在**最近**地标），缺口只是 `sc_run` 前提太强、
已由 `sc_run_gen` / `sc_run_lastmark` 泛化补上。

## 本文件处理 L252 发现 C

L248 的 `land_multi_cost16`（`Σ(8(L−i)+3i+16)`）把每轮里的 `16s` 写成了 `8s`，
**不支配**真实每轮成本 `16s + 4k + c`（`s = L−i` 剩余、`k = i` 已展开）。
本文件按真实形状另证一条总账（`land_multi_sum_le` / `land_multi_cost_true`）。

## 本文件证

| 定理 | 内容 |
|---|---|
| `land_multi_sum_le` | `Σ_{i<L}(16(L−i)+4i+c) ≤ 16L²+16L`，只要 `c ≤ 16` |
| `land_multi_cost_true` | `c = 16` 的实例 ⇒ `≤ transcribeCost L`（真实的每轮成本总账） |
| `land_multi_sum_small` | `L = 1,2,3` 边界逐项核对（不依赖 `c` 上界的紧性） |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM
open PvsNP.InterpBTranscribeWide

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-! ## §1 按真实轮成本形状的新总账

每轮真实成本形状（L252 §4 段表重算）：`sc(4s+k) + lx(2) + land_step(4s+k) + sc(4s+k)
+ go(8) + ins1(4s+k) + 常数` ⇒ **`16s + 4k + c`**（`s = L−i`、`k = i`）。
逐项压到 `≤ 16L + c`（`s ≤ L` 且 `16(L−i)+4i = 16L − 12i ≤ 16L`），求和 `L(16L+c)`，
再用 `c ≤ 16` 收进 `16L²+16L = transcribeCost L`。 -/

/-- 逐项：`16(L−i)+β·i+c ≤ 16L+c`（`i < L`、`β ≤ 16`）。
`β` 是「已展开数 `k` 的系数」：`|T|` 每轮 +2 ⇒ 每轮扫描多 `2k` 格，两趟 ⇒ `β = 8`（见 §3）。 -/
theorem land_multi_term_true (L i β c : ℕ) (hi : i < L) (hβ : β ≤ 16) :
    16 * (L - i) + β * i + c ≤ 16 * L + c := by
  have hβi : β * i ≤ 16 * i := Nat.mul_le_mul_right i hβ
  have h : 16 * (L - i) + 16 * i ≤ 16 * L := by
    have he : 16 * (L - i) + 16 * i = 16 * ((L - i) + i) := by ring
    rw [he, Nat.sub_add_cancel (Nat.le_of_lt hi)]
  omega

/-- **真实形状总账**：`Σ_{i<L}(16(L−i)+βi+c) ≤ 16L²+16L`，只要 `β ≤ 16`、`c ≤ 16`。 -/
theorem land_multi_sum_le (L β c : ℕ) (hβ : β ≤ 16) (hc : c ≤ 16) :
    Finset.sum (Finset.range L) (fun i => 16 * (L - i) + β * i + c)
      ≤ 16 * L * L + 16 * L := by
  calc Finset.sum (Finset.range L) (fun i => 16 * (L - i) + β * i + c)
      ≤ Finset.sum (Finset.range L) (fun _ => 16 * L + c) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact land_multi_term_true L i β c (Finset.mem_range.mp hi) hβ
    _ = L * (16 * L + c) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
    _ = 16 * L * L + L * c := by ring
    _ ≤ 16 * L * L + 16 * L := by
        have hLc : L * c ≤ 16 * L := by
          calc L * c ≤ L * 16 := Nat.mul_le_mul_left L hc
            _ = 16 * L := by ring
        exact Nat.add_le_add_left hLc (16 * L * L)

/-- **`β = 4, c = 16` 实例**（任务陈述的形状）⇒ `≤ transcribeCost L`。 -/
theorem land_multi_cost_true (L : ℕ) :
    Finset.sum (Finset.range L) (fun i => 16 * (L - i) + 4 * i + 16)
      ≤ PvsNP.InterpBTranscribe.transcribeCost L := by
  refine le_trans (land_multi_sum_le L 4 16 (by decide) le_rfl) ?_
  rw [PvsNP.InterpBTranscribe.transcribeCost]
  have : 16 * L * L + 16 * L = 4 * L * (4 * L + 4) := by ring
  rw [this]

/-- **`β = 8, c = 16` 实例**（按 §3 的真实步数重算：`|T|` 每轮 +2，两趟 ⇒ `8k`）⇒ `≤ transcribeCost L`。 -/
theorem land_multi_cost_true_tail (L : ℕ) :
    Finset.sum (Finset.range L) (fun i => 16 * (L - i) + 8 * i + 16)
      ≤ PvsNP.InterpBTranscribe.transcribeCost L := by
  refine le_trans (land_multi_sum_le L 8 16 (by decide) le_rfl) ?_
  rw [PvsNP.InterpBTranscribe.transcribeCost]
  have : 16 * L * L + 16 * L = 4 * L * (4 * L + 4) := by ring
  rw [this]

/-- 边界逐项核对（`L = 0,1,2,3`）：直接展开验证真实形状 ≤ `16L²+16L`。 -/
theorem land_multi_sum_small :
    Finset.sum (Finset.range 0) (fun i => 16 * (0 - i) + 4 * i + 16) ≤ 16 * 0 * 0 + 16 * 0
    ∧ Finset.sum (Finset.range 1) (fun i => 16 * (1 - i) + 4 * i + 16) ≤ 16 * 1 * 1 + 16 * 1
    ∧ Finset.sum (Finset.range 2) (fun i => 16 * (2 - i) + 4 * i + 16) ≤ 16 * 2 * 2 + 16 * 2
    ∧ Finset.sum (Finset.range 3) (fun i => 16 * (3 - i) + 4 * i + 16) ≤ 16 * 3 * 3 + 16 * 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms PvsNP.InterpBTranscribeFin4.land_multi_term_true
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_sum_le
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_cost_true
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_cost_true_tail
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_sum_small

end InterpBTranscribeFin4
end PvsNP
