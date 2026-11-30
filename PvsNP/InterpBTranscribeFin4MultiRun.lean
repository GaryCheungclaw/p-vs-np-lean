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
| `mem_regSeq` / `regSeq_all_ne` | 未展开区成员来源 + 全非空白（`hR` 前提） |
| `append_sep_all_ne` / `Cfg.castState` / **`ret_run`** | 回位尾段串接：`go_run8` → `ins1_run`，纸带效果闭式 |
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

/-! ## §2 回位尾段串接：`go_run8` → `ins1_run`

§2 的几何：`▷` 之后恰好 7 格（块4 + 3 个工作格），第 8 格是该轮符号 `s`，再之后是
`rest ++ [sep]`（`rest` = 未展开尾剩余符号，末尾 `sep` 是本轮 `fix` 沉积的分隔格）。
盲走 8 格到 `s` 上，再用 `ins1_run (a := ▷)` 把 `▷` 插到 `s` 前 ⇒ 不变量恢复
（`ds ↦ ds ++ [s]`，`T ↦ T ++ [sep]`）。这就是 §2 第 5、6 段的串接。 -/

/-- `rest ++ [sep]` 全非空白。 -/
theorem append_sep_all_ne (rest : List Γ) (hrest : ∀ x ∈ rest, x ≠ pad) (hsep : sep ≠ pad) :
    ∀ x ∈ rest ++ [sep], x ≠ pad := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hrest x h
  · rw [List.mem_singleton.mp h]
    exact hsep

/-- 改状态、不动带子（把一台机的出口配置接到另一台机的状态空间）。 -/
def Cfg.castState {Q Q' Γ : Type} (c : Cfg Q Γ) (q : Q') : Cfg Q' Γ :=
  ⟨q, c.left, c.head, c.right⟩

@[simp] theorem Cfg.castState_left {Q Q' Γ : Type} (c : Cfg Q Γ) (q : Q') :
    (Cfg.castState c q).left = c.left := rfl

@[simp] theorem Cfg.castState_head {Q Q' Γ : Type} (c : Cfg Q Γ) (q : Q') :
    (Cfg.castState c q).head = c.head := rfl

@[simp] theorem Cfg.castState_right {Q Q' Γ : Type} (c : Cfg Q Γ) (q : Q') :
    (Cfg.castState c q).right = c.right := rfl

/-- **回位尾段串接**：`goTM` 盲走 8 格后，`ins1TM` 把 `▷` 插到该轮符号 `s` 前。
纸带效果：`J.reverse ++ [▷] ++ 块4 ++ [⊥,⊥,⊥] ++ [▷, s] ++ rest ++ [sep] ++ [pad]`。 -/
theorem ret_run (J : List Γ) (m b1 b2 b3 b4 c1 c2 c3 s : Γ) (rest : List Γ)
    (hs : s ≠ pad) (hrest : ∀ x ∈ rest, x ≠ pad) (hsep : sep ≠ pad) :
    PvsNP.InterpBTranscribe.allCells
        ((ins1TM pad).run ((rest ++ [sep]).length + 1 + 1)
          (Cfg.castState
            ((goTM pad).run 8 ⟨0, J, m, b1 :: b2 :: b3 :: b4 :: c1 :: c2 :: c3 :: s :: (rest ++ [sep])⟩)
            ⟨m, In1Ph.run⟩))
      = J.reverse ++ [m] ++ [b1, b2, b3, b4] ++ [c1, c2, c3] ++ [m, s] ++ rest ++ [sep, pad] := by
  rw [go_run8]
  simp only [Cfg.castState]
  rw [ins1_run (blank := pad) m (c3 :: c2 :: c1 :: b4 :: b3 :: b2 :: b1 :: m :: J) s (rest ++ [sep])
        hs (append_sep_all_ne (pad := pad) (sep := sep) rest hrest hsep)]
  simp [PvsNP.InterpBTranscribe.allCells]

/-! ## §3 新步数总账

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

#print axioms PvsNP.InterpBTranscribeFin4.ret_run
#print axioms PvsNP.InterpBTranscribeFin4.mem_regSeq
#print axioms PvsNP.InterpBTranscribeFin4.regSeq_all_ne
#print axioms PvsNP.InterpBTranscribeFin4.regSeq_length
#print axioms PvsNP.InterpBTranscribeFin4.expSeq_length
#print axioms PvsNP.InterpBTranscribeFin4.land_multi_cost16

end InterpBTranscribeFin4
end PvsNP
