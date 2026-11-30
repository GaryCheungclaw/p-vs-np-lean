import PvsNP.InterpBMachineWrite

/-!
# L220 · 5′ 源字母表扩展：判定卡（`Option Bool` → 4 符号）

**不改任何已存在的 `.lean`。** 详见 `NOTES_L220_WIDEN.md`。

## 背景（L218 `37c8914` 已钉死）

`no_band_with_content`：`pack t` 非空（含两位格）时，5′→6′ 路由
`l.map ι = wmL :: pack t ++ wmR :: tl` 需要 **4 个互异格值**
（`wmL` / `wmR` / `bitEmbed false` / `bitEmbed true`），而 5′ 的源字母表
`Option Bool` 只有 3 个元素 ⇒ 任何 `ι : Option Bool → Γ` 都拼不出带形。

## 本文件交什么（只钉「判定」，不动机器）

| 名字 | 内容 |
|---|---|
| `four_le_altCount` | 目标字母表 `Fin (altCount m B)` 在 `m ≥ 1, B ≥ 1` 时**至少 4 个符号** |
| `optionBool_card` | `\|Option Bool\| = 3`（源字母表基数） |
| `four_marker_vals` | 四个必需值在 `Fin (altCount m B)` 里的精确下标 `m, m+1, m+2, m+3`（两两互异） |
| `not_surj_of_card_lt` | **抽象下界**：源基数 `< 4` ⇒ 任何 4 个互异值不被单射像覆盖（L218 的一般化） |
| `no_injective_fin_four_optionBool` | `Fin 4 ↛ Option Bool` 单射（鸽笼） |
| `exists_injective_fin_four` | `Fin 4 ↪ Fin (altCount m B)` **构造性存在**（4 符号够用） |
| `widen_verdict` | 合取：3 符号**不行** ∧ 4 符号**可行** ⇒ 下界恰为 4 |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBAlphabetWiden

open PvsNP.InterpBSeg2
open PvsNP.InterpBMachineWrite

variable {m B : ℕ}

/-! ## §1 目标字母表有足够多的符号 -/

/-- `altCount m B = m + 2 + B`；`m, B ≥ 1` 时至少 4 个符号（`wmL`/`wmR`/两位格占满）。 -/
theorem four_le_altCount (hm : 1 ≤ m) (hB : 1 ≤ B) : 4 ≤ altCount m B := by
  unfold altCount
  omega

/-- 源字母表 `Option Bool` 的基数恰为 3。 -/
theorem optionBool_card : Fintype.card (Option Bool) = 3 := by
  simp

/-- 四个**必需**格值在目标字母表里的精确下标：`m`、`m+1`、`m+2`、`m+3`（严格递增 ⇒ 互异）。 -/
theorem four_marker_vals (B2 : 2 ≤ B) :
    (bitEmbed (m := m) (B := B) false).val = m
      ∧ (bitEmbed (m := m) (B := B) true).val = m + 1
      ∧ (wmL (m := m) (B := B) B2).val = m + 2
      ∧ (wmR (m := m) (B := B) B2).val = m + 3 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [wmL, wmR, markEmbed]

/-! ## §2 抽象下界：`< 4` 个符号覆盖不了 4 个互异值

这正是 L218 `no_band_with_content` 的骨架，抽成「只跟基数有关」的一般形式。 -/

/-- 若源类型基数 `< 4`，则任何 `ι : α → β` 的像都**不能**含 `c : Fin 4 → β` 的全部
（`c` 单射 = 4 个互异值）。等价地：覆盖 4 个互异值 ⇒ `4 ≤ |α|`。 -/
theorem not_surj_of_card_lt {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α < 4) {ι : α → β} {c : Fin 4 → β}
    (hc : Function.Injective c) (h : ∀ i, ∃ a, ι a = c i) : False := by
  classical
  choose f hf using h
  have hf' : Function.Injective f := by
    intro i j hij
    apply hc
    rw [← hf i, ← hf j, hij]
  have hle : Fintype.card (Fin 4) ≤ Fintype.card α := Fintype.card_le_of_injective f hf'
  simp only [Fintype.card_fin] at hle
  omega

/-! ## §3 3 符号不行、4 符号可行 -/

/-- 鸽笼：`Fin 4` 不能单射进 `Option Bool`（3 元素）。 -/
theorem no_injective_fin_four_optionBool :
    ¬ ∃ ι : Fin 4 → Option Bool, Function.Injective ι := by
  rintro ⟨ι, hι⟩
  have hle : Fintype.card (Fin 4) ≤ Fintype.card (Option Bool) :=
    Fintype.card_le_of_injective ι hι
  have h4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have h3 : Fintype.card (Option Bool) = 3 := optionBool_card
  omega

/-- 构造性存在：`m, B ≥ 1` 时 `Fin 4 ↪ Fin (altCount m B)`（4 符号源**装得下**）。 -/
theorem exists_injective_fin_four (hm : 1 ≤ m) (hB : 1 ≤ B) :
    ∃ ι : Fin 4 → Fin (altCount m B), Function.Injective ι :=
  ⟨Fin.castLE (four_le_altCount hm hB), by
    intro a b h
    exact Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- **判定（一句话）**：5′ 源字母表 3 符号**不行**、4 符号**可行** ⇒ 扩展下界恰为 4。 -/
theorem widen_verdict (hm : 1 ≤ m) (hB : 1 ≤ B) :
    (¬ ∃ ι : Fin 4 → Option Bool, Function.Injective ι)
      ∧ (∃ ι : Fin 4 → Fin (altCount m B), Function.Injective ι) :=
  ⟨no_injective_fin_four_optionBool, exists_injective_fin_four hm hB⟩

end InterpBAlphabetWiden
end PvsNP

#print axioms PvsNP.InterpBAlphabetWiden.four_le_altCount
#print axioms PvsNP.InterpBAlphabetWiden.four_marker_vals
#print axioms PvsNP.InterpBAlphabetWiden.not_surj_of_card_lt
#print axioms PvsNP.InterpBAlphabetWiden.no_injective_fin_four_optionBool
#print axioms PvsNP.InterpBAlphabetWiden.exists_injective_fin_four
#print axioms PvsNP.InterpBAlphabetWiden.widen_verdict
