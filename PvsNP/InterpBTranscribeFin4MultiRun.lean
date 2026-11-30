import PvsNP.InterpBTranscribeFin4Multi

/-!
# L248 · `land_multi_run` 的记账层：步数总账 + 带长闭式

**不改任何已存在的 `.lean`。** 承接 L240（`PvsNP/InterpBTranscribeFin4Multi.lean`）。

L240 NOTES §4 的每轮步数账（`s` = 该轮未展开尾长度，`k` = 已展开数）：

```text
sc_run(回扫+fix)      1 + (4s + |T| + 2)
lx 两步               2
land_step_run         1 + (4 + 1 + (|R₂|+1+3))，|R₂| ≈ 4(H−1)+|T|
sc_run(回位回扫)      1 + (7 + |v| + 2)，      |v| ≈ 4s+|T|
go_run8               8
ins1_run              |v| + 1 + 1
```

每轮 `≈ 16s + 3k + c`，`Σ_{k=1..L}(16(L−k+1)+3k) ≈ 9.5L² ≤ transcribeCost L`。

本文件先落地**最容易出错的那本账**（纯算术 + 带长闭式），并给出 `regSeq`/`expSeq`
的长度闭式 —— 后续折叠归纳的每轮步数代换直接调用它们。

## 本文件证

| 定理 | 内容 |
|---|---|
| `regSeq_length` | `\|regSeq sep ws\| = 4·\|ws\|` |
| `expSeq_length` | `\|expSeq mark pad blk ι ds\| = 8·\|ds\|` |
| **`land_multi_cost16`** | `Σ_{i<L}(8(L−i)+3i+16) ≤ transcribeCost L`（新总账，替代 L240 的 `Σ(2s+8)`） |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM
open PvsNP.InterpBTranscribeWide

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

/-! ## §1 带长闭式

未展开区每符号 4 格（`s sep sep sep`），已展开区每符号 8 格（`块4 ++ ⊥⊥⊥ ++ ▷`）。
这两条是每轮步数代换的基础（`|v| = 4s + |T|` 之类）。 -/

variable {Γ : Type} [DecidableEq Γ] {mark pad sep : Γ} {blk : Γ → BlockSim.Blk4}
  {ι : Option Bool → Γ}

/-- 未展开区长度：每符号 4 格。 -/
theorem regSeq_length (sep : Γ) (ws : List Γ) :
    (regSeq sep ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons s ss ih =>
      simp only [regSeq, List.length_cons, ih]
      omega

/-- 已展开区长度：每符号 8 格（块 4 + 三个 `pad` + 一个 `mark`）。 -/
theorem expSeq_length (mark pad : Γ) (blk : Γ → BlockSim.Blk4) (ι : Option Bool → Γ)
    (ds : List Γ) :
    (expSeq mark pad blk ι ds).length = 8 * ds.length := by
  induction ds with
  | nil => rfl
  | cons c cs ih =>
      unfold expSeq
      rw [List.length_append, List.length_append, List.length_map, ih]
      simp [BlockSim.Blk4.toList]
      omega

/-- `regSeq` 的成员要么来自 `ws`，要么就是 `sep`。 -/
theorem mem_regSeq {x : Γ} {ws : List Γ} (hx : x ∈ regSeq sep ws) :
    x ∈ ws ∨ x = sep := by
  induction ws with
  | nil => simp [regSeq] at hx
  | cons s ss ih =>
      rw [regSeq_cons] at hx
      simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | hx
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · rcases ih hx with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-- 未展开区全非空白：`ws` 符号与 `sep` 都 `≠ pad` ⇒ `regSeq` 每格 `≠ pad`。
（这是 `exStep_run` / `ins1_run` 的 `hR` 前提，折叠归纳每轮都要用。） -/
theorem regSeq_all_ne (sep : Γ) (ws : List Γ) (hpad : sep ≠ pad)
    (hws : ∀ x ∈ ws, x ≠ pad) :
    ∀ x ∈ regSeq sep ws, x ≠ pad := by
  intro x hx
  rcases mem_regSeq (sep := sep) hx with h | h
  · exact hws x h
  · rw [h]; exact hpad

/-! ## §2 新步数总账

每轮步数 `≤ 16s + 3k + c`，取保守形式 `8(L−i) + 3i + 16`（`i` = 已展开数 `k`，
`L−i` = 该轮剩余 `s`，`16` 吸收常数项 `c`）。逐项 `≤ 11L+16`，求和 `≤ L(11L+16)`，
而 `transcribeCost L = 16L² + 16L`。 -/

/-- 每项 `8(L−i)+3i+16 ≤ 11L+16`（`i < L`）。 -/
theorem land_multi_term_le (L i : ℕ) (hi : i < L) :
    8 * (L - i) + 3 * i + 16 ≤ 11 * L + 16 := by
  have h1 : L - i ≤ L := Nat.sub_le L i
  have h2 : i ≤ L := by omega
  nlinarith [Nat.mul_le_mul_left 8 h1, Nat.mul_le_mul_left 3 h2]

/-- **新总账**：`Σ_{i<L}(8(L−i)+3i+16) ≤ transcribeCost L`。 -/
theorem land_multi_cost16 (L : ℕ) :
    Finset.sum (Finset.range L) (fun i => 8 * (L - i) + 3 * i + 16) ≤
      PvsNP.InterpBTranscribe.transcribeCost L := by
  have hle : Finset.sum (Finset.range L) (fun i => 8 * (L - i) + 3 * i + 16)
      ≤ Finset.sum (Finset.range L) (fun _ => 11 * L + 16) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact land_multi_term_le L i (Finset.mem_range.mp hi)
  have hconst : Finset.sum (Finset.range L) (fun _ => 11 * L + 16) = L * (11 * L + 16) := by
    simp
  have htc : L * (11 * L + 16) ≤ PvsNP.InterpBTranscribe.transcribeCost L := by
    unfold PvsNP.InterpBTranscribe.transcribeCost
    nlinarith
  exact le_trans hle (le_trans (le_of_eq hconst) htc)

#print axioms PvsNP.InterpBTranscribeFin4.mem_regSeq
#print axioms PvsNP.InterpBTranscribeFin4.regSeq_all_ne
#print axioms PvsNP.InterpBTranscribeFin4.regSeq_length
#print axioms PvsNP.InterpBTranscribeFin4.expSeq_length
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_cost16

end InterpBTranscribeFin4
end PvsNP
