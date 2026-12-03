/-
  PvsNP/SliceGapCharacterization.lean  （CARD A27 · `UpspaceSliceGap` 的等价刻画）

  问题：审稿人第一句会问「`UpspaceSliceGap` 到底有多强？」。
  本文件逐条检验候选刻画，**证得动就证，证不动的写明缺哪一半**，绝不把 `→` 写成 `↔`。

  ## §0 原定义抄录（`PvsNP/Collapse.lean:109`）

      def UpspaceSliceGap : Prop :=
        ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
          ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q

  ## 候选与结论（摘要）

  * **C1（集合形）** `SliceGapSetForm`：逐切片「语言 = 某台空间判定器接受的语言」。
    **`↔ UpspaceSliceGap`（已证）**——但这只是把定义换个写法，不是新数学。
  * **C2（集合包含形）** `SliceMemPSPACE`：每个切片都落在 `OracleP upspaceOracle` 里。
    **只有 `UpspaceSliceGap → C2`**；反向缺 `OraclePSpaceWitness`（`P^PSPACE` 的
    机器形 ⊆ 显式空间判定器形，本库没有）。
  * **C3（Savitch 相对化形）** `SavitchRel`：`NP^PSPACE ⊆ P^PSPACE`。
    **只有 `UpspaceSliceGap → C3`**；反向在 A5 已拆成
    `SliceMemInNP + OraclePSpaceWitness` 两块条件式（本库都未无条件证）。
    ⚠️ 本文件**不**声称「`UpspaceSliceGap` 显然等价于 Savitch 定理」。
  * **C4（朴素呈现形，失败）** 「`upspaceOracle` 落在 `algOracleBit` 的像里」。
    由 A2 的 `upspace_not_in_image` **直接否掉**（`no_naive_consistent`）：
    这确认本前提没有偷偷塞进「朴素呈现存在」这种已在 A2 被排除的强条件。

  零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ {propext, Classical.choice, Quot.sound}。
-/
import PvsNP.UpspaceGapShape
import PvsNP.AlgImageUpspace
import PvsNP.OraclePresentation

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## §1 候选 C1：集合形（真 `↔`，但是定义重写）

「对每个 `(j,q)`，切片语言恰是某台固定指数空间判定器接受的语言」。 -/

/-- 候选 C1：逐切片的集合相等形。 -/
def SliceGapSetForm : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
    sliceLang j q = {x : List Bool | acceptsInSpace s.M x (x.length ^ s.d + s.d) = true}

/-- **C1 `↔ UpspaceSliceGap`（已证）**：两边只差 `Iff` 与 `Set.ext` 的写法。 -/
theorem sliceGapSetForm_iff : SliceGapSetForm ↔ UpspaceSliceGap := by
  constructor
  · rintro h j q
    obtain ⟨s, hs⟩ := h j q
    refine ⟨s, fun x => ?_⟩
    have hx : x ∈ sliceLang j q ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true := by
      rw [hs]
      exact Iff.rfl
    exact hx.symm
  · intro h j q
    obtain ⟨s, hs⟩ := h j q
    exact ⟨s, Set.ext (fun x => by simpa using (hs x).symm)⟩

/-- C1 只是换写法的证据：`UpspaceSliceGap` 本身就**是**机器形态，
    不引入也不消除任何义务。 -/
theorem sliceGap_iff_setForm : UpspaceSliceGap ↔ SliceGapSetForm :=
  sliceGapSetForm_iff.symm

/-! ## §2 候选 C2：集合包含形（只有 `→`）

「每个切片都落在 `OracleP upspaceOracle` 里」——比 C1 弱（丢了显式空间判定器）。 -/

/-- **C2 的 `→`（已证）**：`UpspaceSliceGap` 直接给出每个切片进 `P^PSPACE`。 -/
theorem sliceGap_imp_sliceMem (h : UpspaceSliceGap) : SliceMemPSPACE :=
  sliceMemPSPACE_of_upspaceSliceGap h

/-- **C2 的反向缺的那一半**：`P^PSPACE` 的机器形要能收成显式空间判定器。
    本库只有反方向 `PSPACE ⊆ P^PSPACE`（`PSPACE_subset_OracleP_tqbf`）。 -/
theorem sliceMem_plus_witness_imp_sliceGap
    (h : SliceMemPSPACE) (hw : OraclePSpaceWitness) : UpspaceSliceGap := by
  intro j q
  exact hw _ (h j q)

/-- 未证方向登记（**不断言**）：`C2 → UpspaceSliceGap` 无条件形式。 -/
def UnprovenSliceMemToGap : Prop := SliceMemPSPACE → UpspaceSliceGap

/-! ## §3 候选 C3：Savitch 相对化形（只有 `→`）

`SavitchRel` 就是 `NP^PSPACE ⊆ P^PSPACE`（`UpspaceGapShape.lean:60`）。 -/

/-- **C3 的 `→`（已证）**：A5 的 `savitchRel_of_upspaceSliceGap`。 -/
theorem sliceGap_imp_savitch (h : UpspaceSliceGap) : SavitchRel :=
  savitchRel_of_upspaceSliceGap h

/-- **C3 的反向**：A5 已证条件式
    `SavitchRel → SliceMemInNP → OraclePSpaceWitness → UpspaceSliceGap`；
    两块前提本库都**未**无条件成立。这里原样转述，不新增假设。 -/
theorem savitch_plus_imp_sliceGap
    (h : SavitchRel) (hsl : SliceMemInNP) (hw : OraclePSpaceWitness) :
    UpspaceSliceGap :=
  upspaceSliceGap_of_savitchRel_plus h hsl hw

/-- 未证方向登记（**不断言**）：`SavitchRel → UpspaceSliceGap`。 -/
def UnprovenSavitchToGap : Prop := SavitchRel → UpspaceSliceGap

/-! ## §4 候选 C4：「朴素呈现存在」——被 A2 直接否掉（失败）

若有人把「`upspaceOracle` 有朴素（代数位串）呈现」写进刻画，则与 A2 冲突。 -/

/-- 朴素代数呈现：`upspaceOracle` 是某个 `algOracleBit p nbits m f`。 -/
def NaiveAlgebraicPresentation : Prop :=
  ∃ (p nbits m : ℕ) (inst : Fact p.Prime) (f : (Fin m → Bool) → Bool),
    @algOracleBit p nbits m inst f = upspaceOracle

/-- **验收 2**：`no_naive_consistent`。直接由 A2 的 `upspace_not_in_image` 得到。 -/
theorem no_naive_consistent : NaiveAlgebraicPresentation → False :=
  upspace_not_in_image

/-- 第二道旁证：任何「有界呈现」也救不回原生 `upspaceOracle`（A8 `bounded_not_free`）。 -/
theorem no_bounded_presentation : (∃ D : ℕ, BoundedPresentation D) → False := by
  rintro ⟨D, hD⟩
  exact bounded_not_free D hD

/-- **与 A2 一致性**：`UpspaceSliceGap` 与「朴素呈现不存在」可以同时持有——
    前提里没有偷偷夹带朴素呈现（否则直接被 `no_naive_consistent` 打掉）。 -/
theorem sliceGap_consistent_with_A2 (h : UpspaceSliceGap) :
    ¬ NaiveAlgebraicPresentation := fun hn => no_naive_consistent hn

/-! ## §5 强度总账（验收 3） -/

/-- **`UpspaceSliceGap` 蕴含什么（全部已证）**：
    ① `SavitchRel`（`NP^PSPACE ⊆ P^PSPACE`）；
    ② 每个切片进 `P^PSPACE`；
    ③ 存在坍缩世界（`bgs_collapse`）；
    ④ `upspaceOracle` 那一处真的坍缩 `P = NP`。

    **不蕴含 / 未证**（见 `UnprovenSliceMemToGap` / `UnprovenSavitchToGap`）：
    - `P^PSPACE ⊆ PSPACE`（即 `OraclePSpaceWitness`，A5 记的缺口）；
    - 朴素呈现存在（A2 已证为假，本前提不需要它）。
    本库**不**声称本前提「等价于 Savitch 定理」：只有 `→` 那一层机检过，
    反向仍被上面两块挡住。 -/
theorem strength_of_sliceGap (h : UpspaceSliceGap) :
    SavitchRel ∧ SliceMemPSPACE ∧
      (∃ A : List Bool → Bool, OracleP A = OracleNP A) ∧
      OracleP upspaceOracle = OracleNP upspaceOracle :=
  ⟨sliceGap_imp_savitch h, sliceGap_imp_sliceMem h,
    bgs_collapse h, upspace_collapse_of_sliceGap h⟩

/-! ## §6 数字 -/

#eval (List.replicate 3 true).length     -- 3：C1 演示片 x 的长度
#eval Fintype.card (Fin 3 → Bool)        -- 8：C2 长度 3 的词数
#eval (3 : ℕ) ^ 2                        -- 9：C3 预算 |x|^d（d=2）

theorem demo_len : (List.replicate 3 true).length = 3 := by simp
theorem demo_words : Fintype.card (Fin 3 → Bool) = 8 := by simp
theorem demo_budget : (3 : ℕ) ^ 2 = 9 := by decide

/-- **具体 `≠`**：长度 3 的词数（8）≠ 预算（9）——两个口径不是同一个数。 -/
theorem demo_ne : Fintype.card (Fin 3 → Bool) ≠ (3 : ℕ) ^ 2 := by
  rw [demo_words, demo_budget]; decide

theorem one_ne_two : (1 : ℕ) ≠ 2 := by decide

/-! ## §7 公理自检 -/

#print axioms sliceGapSetForm_iff
#print axioms sliceGap_iff_setForm
#print axioms sliceGap_imp_sliceMem
#print axioms sliceMem_plus_witness_imp_sliceGap
#print axioms sliceGap_imp_savitch
#print axioms savitch_plus_imp_sliceGap
#print axioms no_naive_consistent
#print axioms no_bounded_presentation
#print axioms sliceGap_consistent_with_A2
#print axioms strength_of_sliceGap
#print axioms demo_ne
#print axioms one_ne_two

end PvsNP
