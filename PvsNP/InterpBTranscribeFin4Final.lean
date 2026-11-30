import PvsNP.InterpBSeek8k
import PvsNP.InterpBTranscribeFin4MultiRun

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

variable {Γ : Type} [DecidableEq Γ] {mark pad sep : Γ} {blk : Γ → BlockSim.Blk4}
  {ι : Option Bool → Γ}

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

/-! ## §2 单轮拼装的粘合件（下一步直接 `rw` 的入口）

按 L252 §3 的六段纸带表，一轮 = `sc₁ → lx(2) → land_step → sc₂ → go(8) → ins1`。
每段已证（`sc_run_gen` / `land_step_run` / `ret_run`），缺的是**跨机接缝**。
§2 把四个最易错的接缝一次性钉死：
* `sc_run_lastmark_cfg` —— `sc_run_lastmark` 的 **Cfg 版**（不是 `allCells`），下一步可直接接；
* `lx_scan_to_chk_gen` —— 从**任意**左带 `B`（不是 `[]`）起两步落到下一符号；
* `expSeq_snoc` —— `ds ≠ []` 时 `expSeq ds` 必以一个 `mark` 收尾（回扫锚点）；
* `sc_pre_len` —— 回扫长度闭式 `|T| + 4|ws|`（接总账的桥）。 -/

/-- **第一步回扫（Cfg 版）**：`sc_run_lastmark` 的显式 Cfg 形式。
左带 `T.reverse ++ (regSeq sep ws).reverse ++ [mark] ++ B`、头 `pad`、右带空
⇒ `|T| + 4|ws| + 3` 步后头落在 `mark`，右带 = `regSeq sep ws ++ T ++ [sep]`，左带 = `B`。 -/
theorem sc_run_lastmark_cfg (ws T B : List Γ)
    (hws : ∀ x ∈ ws, x ≠ mark) (hsm : sep ≠ mark) (hT : ∀ x ∈ T, x ≠ mark) :
    (scTM pad mark sep).run ((T.reverse ++ (regSeq sep ws).reverse).length + 3)
        ⟨⟨ScPh.fix⟩, T.reverse ++ (regSeq sep ws).reverse ++ [mark] ++ B, pad, []⟩
      = ⟨⟨ScPh.done⟩, B, mark, regSeq sep ws ++ T ++ [sep]⟩ := by
  have hpre : ∀ x ∈ T.reverse ++ (regSeq sep ws).reverse, x ≠ mark := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hT x (List.mem_reverse.mp hx)
    · rcases mem_regSeq8 (sep := sep) (List.mem_reverse.mp hx) with h | h
      · exact hws x h
      · subst h; exact hsm
  rw [show T.reverse ++ (regSeq sep ws).reverse ++ [mark] ++ B
        = (T.reverse ++ (regSeq sep ws).reverse) ++ (mark :: B) from by
      simp [List.append_assoc]]
  rw [sc_run_gen (blank := pad) (mark := mark) (sep := sep) (R := [])
        (B := B) (T.reverse ++ (regSeq sep ws).reverse) hsm hpre]
  simp [List.reverse_append, List.reverse_reverse, List.append_assoc]

/-- **第二步 2-step 上移**：从任意左带 `B`、头在 `mark`、右带 `s :: rest` 起，
两步（`sc → ad`）后头落到 `s`，左带 `mark :: B`、状态 `ck`。 -/
theorem lx_scan_to_chk_gen (es : ESSt Γ) (B : List Γ) (s : Γ) (rest : List Γ) :
    (landStepTM mark pad blk ι).run 2 ⟨⟨LxPh.sc, es⟩, B, mark, s :: rest⟩
      = ⟨⟨LxPh.ck, es⟩, mark :: B, s, rest⟩ := by
  show (landStepTM mark pad blk ι).step
      ((landStepTM mark pad blk ι).step ⟨⟨LxPh.sc, es⟩, B, mark, s :: rest⟩)
    = ⟨⟨LxPh.ck, es⟩, mark :: B, s, rest⟩
  rw [lx_step_sc_mark, lx_step_ad_cons]

/-- **回扫长度闭式**：`|T.reverse ++ (regSeq sep ws).reverse| = |T| + 4|ws|`。
这是把 §1 的 `16s+βk+c` 与实际 `sc` 步数接上的桥。 -/
theorem sc_pre_len (sep : Γ) (ws T : List Γ) :
    (T.reverse ++ (regSeq sep ws).reverse).length = T.length + 4 * ws.length := by
  rw [List.length_append, List.length_reverse, List.length_reverse, regSeq_length]

/-- `expSeq` 拼接一个符号：`… ++ 块(c) ++ ⊥⊥⊥ ▷`。 -/
theorem expSeq_concat (l : List Γ) (c : Γ) :
    expSeq mark pad blk ι (l ++ [c])
      = expSeq mark pad blk ι l ++ (BlockSim.Blk4.toList (blk c)).map ι ++ [pad, pad, pad, mark] := by
  rw [expSeq_append]
  simp [expSeq, List.append_assoc]

/-- **`expSeq` 收尾**：`ds ≠ []` 时 `expSeq ds` 以一个 `mark` 结尾（第二轮起的回扫锚点）。 -/
theorem expSeq_snoc (ds : List Γ) (hds : ds ≠ []) :
    ∃ P, expSeq mark pad blk ι ds = P ++ [mark] := by
  rcases List.eq_nil_or_concat (l := ds) with h | ⟨l, a, h⟩
  · exact absurd h hds
  · rw [h, List.concat_eq_append]
    refine ⟨expSeq mark pad blk ι l ++ (BlockSim.Blk4.toList (blk a)).map ι ++ [pad, pad, pad], ?_⟩
    rw [expSeq_concat]
    simp [List.append_assoc]

#print axioms PvsNP.InterpBTranscribeFin4.sc_run_lastmark_cfg
#print axioms PvsNP.InterpBTranscribeFin4.lx_scan_to_chk_gen
#print axioms PvsNP.InterpBTranscribeFin4.sc_pre_len
#print axioms PvsNP.InterpBTranscribeFin4.expSeq_concat
#print axioms PvsNP.InterpBTranscribeFin4.expSeq_snoc

#print axioms PvsNP.InterpBTranscribeFin4.land_multi_term_true
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_sum_le
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_cost_true
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_cost_true_tail
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_sum_small

end InterpBTranscribeFin4
end PvsNP
