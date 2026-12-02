/-
# L9c · `SliceGapFor` 收口：三项 + 两个外部假设 → 条件式定理

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 干什么

前面几份把 `SliceGapFor` 拆成三项、把空间/步数口径算到真机器与预算形态、
把空间账算到 `savitch_space_bound`、把 δ 表相位/状态钉成 8/32。
唯一缺的是**组装**：把三项 + 外部假设拼成一条条件式定理。本文件做这件事。

## 两个前提（**都在定理签名上**，具名 `def`，不藏进别的 `def`）

* `HSpace M n x` —— 机器 `M` 在输入 `x` 上跑满 `configCount k m (spaceBudget n)` 步，
  全程带面 ≤ `spaceBudget n`（`spaceBudget` 出自 `SavitchGapBridge2`）。
* `NSize n x` —— 图规模不超过输入长度：`n ≤ x.length`。

`conditional_is_not_vacuous` 给**具体 `n, x`**（`n = 0, x = []`）证明两前提**同时可满足**，
所以主定理不是空转。

## 引用，不重证

* `space_shape_slice`（`SavitchGapBridge2`）：`n ≤ m → 4 W n * W n ≤ m^16 + 16`。
* `savitch_machine_gap`（`SavitchGapClose`）：`SliceGapFor A ↔ SavitchDeltaTable A`。
* `spaceBudget` / `configCount_spaceBudget`（`SavitchGapBridge2`）。
* `stateCountFor_eq = 32` / `phaseCountFor_eq = 8`（`SavitchNoPend`），只用来点名 δ 表层。
-/

import PvsNP.SavitchGapBridge2
import PvsNP.SavitchNoPend

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchSliceGapFinal

open Polynomial
open SavitchStackTM SavitchSpaceBridge SavitchGapClose SavitchGapBridge2
open SavitchNoPend SavitchPushExit

/-! ## §1 两个具名前提 -/

/-- **`RunsInSpace`**：机器 `M` 从 `x` 起跑、`configCount k m S` 步内全程带面 ≤ `S`。
口径 = `Cfg.space`（`left + 1 + right`，见 `SavitchSpaceBridge.spaceOfStack_eq`）。 -/
def RunsInSpace {k m : ℕ} (M : TM (Fin k) (Fin m)) (S : ℕ) (x : List Bool) : Prop :=
  ∀ i, i ≤ configCount k m S → (M.run i (M.init x)).space ≤ S

/-- **前提 1（空间）**：机器 `M` 在 `spaceBudget n` 格内跑完判停预算。
`spaceBudget n = doublingSpace (doublingDepth n) n`，见 `spaceBudget_eq_doublingSpace`。 -/
def HSpace {k m : ℕ} (M : TM (Fin k) (Fin m)) (n : ℕ) (x : List Bool) : Prop :=
  RunsInSpace M (spaceBudget n) x

/-- **前提 2（规模）**：图规模 `n` 不超过输入长度 `|x|`（`SliceGapFor` 预算形态的前提）。 -/
def NSize (n : ℕ) (x : List Bool) : Prop := n ≤ x.length

/-! ## §2 前提 ③：预算覆盖（两个前提都真用上） -/

/-- **`spaceBudget n ≤ |x|^16 + 16`**：只靠 `NSize` 就够 ——
`spaceBudget n = W·(3W+1) ≤ 4W²`（因 `W n ≥ 2`），后半是 `space_shape_slice`（引用不重证）。 -/
theorem spaceBudget_le_slice {n : ℕ} {x : List Bool} (hns : NSize n x) :
    spaceBudget n ≤ x.length ^ 16 + 16 := by
  have hW : 2 ≤ W n := by unfold W; omega
  have hstep : spaceBudget n ≤ 4 * W n * W n := by
    unfold spaceBudget
    have h4 : 3 * W n + 1 ≤ 4 * W n := by omega
    calc W n * (3 * W n + 1) ≤ W n * (4 * W n) := Nat.mul_le_mul_left _ h4
      _ = 4 * W n * W n := by ring
  exact le_trans hstep (space_shape_slice hns)

/-- **前提 ③ 的核算（`HSpace` + `NSize` 都在签名上）**：在 `spaceBudget n` 内跑的机器，
    其判停预算内每一步带面也不超过 `SliceGapFor` 要的 `|x|^16 + 16`。
    `HSpace` 给「≤ `spaceBudget n`」，`NSize` 给「`spaceBudget n` ≤ `|x|^16+16`」。 -/
theorem space_item {k m : ℕ} (M : TM (Fin k) (Fin m)) {n : ℕ} {x : List Bool}
    (hsp : HSpace M n x) (hns : NSize n x) {i : ℕ}
    (hi : i ≤ configCount k m (spaceBudget n)) :
    (M.run i (M.init x)).space ≤ x.length ^ 16 + 16 :=
  le_trans (hsp i hi) (spaceBudget_le_slice hns)

/-- **`NSize` 永不空转**：`n := |x|` 总满足（所以只有 `HSpace` 是真外部假设）。 -/
theorem nsize_free (x : List Bool) : ∃ n : ℕ, NSize n x :=
  ⟨x.length, le_rfl⟩

/-! ## §3 唯一验收：条件式定理 -/

/-- **`slice_gap_for_conditional`（唯一验收）**。三个前提全在签名上：

    * `s` / `hd`：① 机器存在性 —— 每格切片一台 `d = 16` 的 `SpaceDecider`；
    * `hspace`：③ 空间 —— 对每 `x` 有 admissible `n` 使 `NSize n x`（`NSize`）且
      机器在该 `n` 的 `spaceBudget` 内跑（`HSpace`）；
    * `hcorr`：② 双向正确性 —— 在 admissible `n` 下机器于 `|x|^16+16` 预算与切片语言双向一致。

    结论：`SliceGapFor A`。`HSpace` 与 `NSize` 都是**具名前提**，出现在签名上。 -/
theorem slice_gap_for_conditional (A : List Bool → Bool)
    (s : ∀ (j : ℕ) (q : Polynomial ℕ), SpaceDecider)
    (hd : ∀ (j : ℕ) (q : Polynomial ℕ), (s j q).d = 16)
    (hspace : ∀ (j : ℕ) (q : Polynomial ℕ) (x : List Bool),
      ∃ n : ℕ, NSize n x ∧ HSpace (s j q).M n x)
    (hcorr : ∀ (j : ℕ) (q : Polynomial ℕ) (x : List Bool) (n : ℕ),
      NSize n x → HSpace (s j q).M n x →
        (acceptsInSpace (s j q).M x (x.length ^ 16 + 16) = true ↔ x ∈ oracleSliceLang A j q)) :
    SliceGapFor A := by
  intro j q
  refine ⟨s j q, fun x => ?_⟩
  obtain ⟨n, hns, hsp⟩ := hspace j q x
  rw [hd j q]
  exact hcorr j q x n hns hsp

/-- **同一件事的「缺口形」写法**：①② 打包成 δ 表义务（`SavitchDeltaTable`）时，
条件式退化为 `savitch_machine_gap`（引用不重证），③ 的预算覆盖由 §2 保证。 -/
theorem slice_gap_for_conditional_deltaTable (A : List Bool → Bool)
    (hδ : SavitchDeltaTable A) : SliceGapFor A :=
  (savitch_machine_gap A).1 hδ

/-! ## §4 非空转：具体 `n, x` 使两前提同时成立 -/

/-- 平凡机器：`start = accept = 0`，δ 留在原地（立即停机）。 -/
def trivialTM : TM (Fin 1) (Fin 1) :=
  { start := 0, accept := 0, reject := 0, blank := 0, inp := fun _ => 0,
    δ := fun _ _ => (0, 0, Dir.stay) }

theorem trivialTM_halted (x : List Bool) : trivialTM.halted (trivialTM.init x) := by
  unfold TM.halted
  left
  cases x <;> simp [TM.init, trivialTM]

theorem trivialTM_run_eq (i : ℕ) (x : List Bool) :
    trivialTM.run i (trivialTM.init x) = trivialTM.init x :=
  TM.run_of_halted trivialTM (trivialTM_halted x) i

theorem trivial_space_init_nil : Cfg.space (trivialTM.init ([] : List Bool)) = 1 := by
  simp [TM.init, trivialTM, Cfg.space]

theorem spaceBudget_zero : spaceBudget 0 = 14 := by decide

/-- **`conditional_is_not_vacuous`**：具体 `n = 0`、`x = []` 上，`NSize 0 []`
    （`0 ≤ 0`）与 `HSpace trivialTM 0 []`（带面 1 ≤ `spaceBudget 0 = 14`，且机器立即停机、
    原地不动）**同时成立**。⇒ 前提对不空转。 -/
theorem conditional_is_not_vacuous :
    NSize 0 ([] : List Bool) ∧ HSpace trivialTM 0 ([] : List Bool) := by
  refine ⟨by simp [NSize], ?_⟩
  intro i _
  rw [trivialTM_run_eq i ([] : List Bool), trivial_space_init_nil, spaceBudget_zero]
  norm_num

/-- 规模前提在**非空**输入上也可满足的数值自检：`n = 4`，`|x| = 4`。 -/
example : NSize 4 [true, true, true, true] := by unfold NSize; decide

/-- 同一个 `x` 上 `spaceBudget 0 = 14 ≤ 4^16 + 16` 的直接数值自检（`n = 4, |x| = 4`）。 -/
example : spaceBudget 4 ≤ 4 ^ 16 + 16 :=
  spaceBudget_le_slice (n := 4) (x := [true, true, true, true]) (by unfold NSize; decide)

/-! ## §5 `what_is_missing`：还缺的逐条形式化 -/

/-- ① 机器存在性（d = 16 版）。 -/
def GapMachine (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : Polynomial ℕ), ∃ s : SpaceDecider, s.d = 16

/-- ② 双向正确性（d = 16 版）：机器于 `|x|^16+16` 与切片语言双向一致。 -/
def GapCorrectness (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : Polynomial ℕ), ∃ s : SpaceDecider, s.d = 16 ∧ SliceDecidedBy A j q s

/-- ③ 真机器 `realTM11` 的空间界：每个输入都有 admissible 图规模。 -/
def GapHSpaceReal (x : List Bool) : Prop :=
  ∃ n : ℕ, NSize n x ∧ HSpace realTM11 n x

/-- 一条缺口：编号 + 名字 + 命题 + 为什么缺（一句）。 -/
structure MissingItem where
  id : ℕ
  name : String
  prop : Prop
  why : String

/-- **`what_is_missing`**：还缺的**三条**，逐条形式化成 `Prop`，各带一句「为什么缺」。 -/
def what_is_missing (A : List Bool → Bool) : List MissingItem :=
  [ { id := 1, name := "machineExistence", prop := GapMachine A,
      why := "realTM11 的相位 δ 表（8 相位 / 32 状态，SavitchNoPend）尚未封装成 TM (Fin k) (Fin m) 实例" },
    { id := 2, name := "correctness", prop := GapCorrectness A,
      why := "栈机语义层有 downRun_semantics_agree，但未接到 acceptsInSpace 的双向桥" },
    { id := 3, name := "hspaceReal", prop := ∀ x : List Bool, GapHSpaceReal x,
      why := "savitch_space_bound 是 MSt 抽象机的，不是 realTM11 δ 轨迹；真机器的空间界未证" } ]

/-- 表形状机检：三条，名字逐字。 -/
theorem what_is_missing_names (A : List Bool → Bool) :
    (what_is_missing A).map (·.name) = ["machineExistence", "correctness", "hspaceReal"] := rfl

theorem what_is_missing_count (A : List Bool → Bool) :
    (what_is_missing A).length = 3 := rfl

/-- ①② 一起就够 `SliceGapFor`（③ 由 §2 的预算覆盖承担）——「缺口只有这几条」的机检。 -/
theorem gap_correctness_gives_sliceGapFor (A : List Bool → Bool)
    (h : GapCorrectness A) : SliceGapFor A := by
  intro j q
  obtain ⟨s, _hd, hs⟩ := h j q
  exact ⟨s, hs⟩

/-- δ 表相位/状态常数（引用 `SavitchNoPend` 的两条定理，不重证）。 -/
theorem delta_layer_shape (n : ℕ) :
    phaseCountFor n = 8 ∧ stateCountFor n = 32 :=
  ⟨phaseCountFor_eq n, stateCountFor_eq n⟩

/-! ## §6 公理自检 -/

#print axioms spaceBudget_le_slice
#print axioms space_item
#print axioms nsize_free
#print axioms slice_gap_for_conditional
#print axioms slice_gap_for_conditional_deltaTable
#print axioms conditional_is_not_vacuous
#print axioms what_is_missing_names
#print axioms gap_correctness_gives_sliceGapFor
#print axioms delta_layer_shape

end SavitchSliceGapFinal
end PvsNP
