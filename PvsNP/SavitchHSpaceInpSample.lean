/-
# L10g · `hspaceInp_of_layers` 的非空转见证（具体数：13 / 14 / 52 / 56）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 这是什么、不是什么

* **是**：`hspaceInp_of_layers`（L10a §7）的一个**非空转样板**。用完全具体的
  实例 `n = 4, d = 1, x = [true, true, true, true], start = emptyTape`、
  单层 `[List.replicate 13 Move.right]`，把主验收定理**真调用一遍**，
  证明它不是「前提永不成立」的空命题。
* **不是**：Savitch 定理。这里**没有真机器轨迹**：层迹是人为写死的
  `List.replicate 13 Move.right`（`13 = frameWidth 4 = 3·W 4 + 1 = 3·4 + 1`），
  `back` 相真机（25 相）的层迹还没接上；也不声称任何 TM 满足 `HSpaceInp`。

## 数字（全部写死）

| 量 | 值 | 来历 |
|---|---|---|
| `frameWidth 4` | **13** | `3 * W 4 + 1 = 3 * 4 + 1` |
| 终点空间 | **14** | `emptyTape.space + 13 = 1 + 13` |
| `spaceBudget 4` | **52** | `W 4 * (3 * W 4 + 1) = 4 * 13` |
| 界 `4 + spaceBudget 4` | **56** | `4 + 52` |

要点：`14 ≠ 13`（起点那 1 格不是 0，故常数 0 的界可达），
且 `14 ≤ 56`（号位可达但没破界）。
-/

import PvsNP.SavitchHSpaceInput

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchHSpaceInpSample

open SavitchStackTM SavitchSpaceCount SavitchGapBridge2 SavitchHSpaceInput

/-! ## §1 先把数字钉住：13 / 52 / 56 -/

/-- `frameWidth 4 = 13`（转述 L10a §8，供本文件的 `hframe` 直接引用）。 -/
theorem sample_frameWidth : frameWidth 4 = 13 := frameWidth_four

/-- **`sample_budget`**：`spaceBudget 4 = W 4 · (3W 4 + 1) = 4 · 13 = 52`。 -/
theorem sample_budget : spaceBudget 4 = 52 := by decide

/-- **界就是 56**：`4 + spaceBudget 4 = 4 + 52 = 56`。 -/
theorem sample_bound : 4 + spaceBudget 4 = 56 := by
  rw [sample_budget]

/-! ## §2 主验收：真调用 `hspaceInp_of_layers`（`n=4, d=1`，一层整帧） -/

/-- **`sample_hspaceInp`（主验收）**：`n = 4, d = 1, x = [true,true,true,true]`、
`start = emptyTape`、`layers = [List.replicate 13 Move.right]` —— **真调用**
`hspaceInp_of_layers`，得到任意前缀 `j ≤ 13` 的带面 ≤ `4 + spaceBudget 4`。

四个前提逐条落地：
* `hstart`：`emptyTape.space = 1 ≤ 4 = |x|`；
* `hlen`：`layers.length = 1 ≤ d = 1`；
* `hframe`：`rightMoves (replicate 13 .right) = 13 ≤ frameWidth 4 = 13`；
* `hd`：`1 ≤ Nat.log2 4 + 1 = 3`。

`layers.flatten = replicate 13 .right`，所以 `take j` 就是 `replicate j`。 -/
theorem sample_hspaceInp :
    ∀ j ≤ 13, (tapeRun emptyTape (List.replicate j Move.right)).space
      ≤ 4 + spaceBudget 4 := by
  have hmain := hspaceInp_of_layers 4 1 emptyTape [List.replicate 13 Move.right]
    [true, true, true, true]
    (by rw [emptyTape_space]; norm_num)
    (by simp)
    (by
      intro L hL
      simp only [List.mem_singleton] at hL
      subst hL
      rw [rightMoves_replicate_right, sample_frameWidth])
    (by decide)
  have hflat : List.flatten [List.replicate 13 Move.right]
      = List.replicate 13 Move.right := rfl
  intro j hj
  have h := hmain j (by rw [hflat]; simpa using hj)
  rw [hflat, List.take_replicate, Nat.min_eq_left hj] at h
  exact h

/-- 同一件事的 `56` 写法（把 §1 的 `4 + spaceBudget 4 = 56` 代进去）。 -/
theorem sample_hspaceInp_56 :
    ∀ j ≤ 13, (tapeRun emptyTape (List.replicate j Move.right)).space ≤ 56 := by
  intro j hj
  have h := sample_hspaceInp j hj
  rw [sample_bound] at h
  exact h

/-! ## §3 终点：空间恰 14，且 14 ≠ 13 -/

/-- **终点带面 = 14**：`emptyTape.space + 13 = 1 + 13`（每步右移恰加一格）。 -/
theorem sample_at_end_space :
    (tapeRun emptyTape (List.replicate 13 Move.right)).space = 14 := by
  rw [tapeRun_replicate_right, emptyTape_space]

/-- **`sample_at_end`**：终点空间 `14`，仍 ≤ 界 `56`，且 `14 ≠ 13`
（松紧证据：起点 1 格使终点不是 13，常数 0 的界是可达的）。 -/
theorem sample_at_end :
    (tapeRun emptyTape (List.replicate 13 Move.right)).space = 14
      ∧ 14 ≤ 4 + spaceBudget 4
      ∧ (14 : ℕ) ≠ 13 := by
  refine ⟨sample_at_end_space, ?_, by norm_num⟩
  have h : (14 : ℕ) ≤ 4 + spaceBudget 4 := by
    rw [sample_budget]
    norm_num
  exact h

/-- 同一条，用 `56` 写：`14 ≤ 56`。 -/
theorem sample_at_end_le_56 :
    14 ≤ 56 ∧ (tapeRun emptyTape (List.replicate 13 Move.right)).space = 14 := by
  refine ⟨by norm_num, sample_at_end_space⟩

/-! ## §4 空层也非空转：`d = 0, layers = []`，空间 = 1 ≤ 56 -/

/-- **`empty_layers`**：`d = 0`、`layers = []`、同样 `x = [true,true,true,true]`、
`start = emptyTape`。**再真调用一次** `hspaceInp_of_layers`（`hd : 0 ≤ log₂4+1`
照样成立），并且直接算出空间 = `1 ≤ 56`：空层实例也不是「前提永不满足」。 -/
theorem empty_layers :
    (tapeRun emptyTape (List.flatten ([] : List (List Move)))).space = 1
      ∧ (tapeRun emptyTape (List.flatten ([] : List (List Move)))).space ≤ 56 := by
  have hnonvac := hspaceInp_of_layers 4 0 emptyTape [] [true, true, true, true]
    (by rw [emptyTape_space]; norm_num)
    (by simp)
    (by intro L hL; simp at hL)
    (by simp)
  refine ⟨?_, ?_⟩
  · rw [show List.flatten ([] : List (List Move)) = [] from rfl]
    simp [tapeRun, emptyTape_space]
  · simpa [sample_bound] using hnonvac 0 (by simp)

/-! ## §5 公理自检 -/

#print axioms sample_frameWidth
#print axioms sample_budget
#print axioms sample_bound
#print axioms sample_hspaceInp
#print axioms sample_hspaceInp_56
#print axioms sample_at_end_space
#print axioms sample_at_end
#print axioms sample_at_end_le_56
#print axioms empty_layers

end SavitchHSpaceInpSample
end PvsNP
