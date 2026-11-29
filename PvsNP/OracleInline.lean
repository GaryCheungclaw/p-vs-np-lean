/-
# G7 · oracle 内联：判定与不可能性（`OracleInline`）

详见 `NOTES_G7_INLINE.md`。一句话：

* 「对任意 oracle `A` 存在无 oracle 的 `SpaceDecider` 判定其切片」**不成立**
  （`not_forall_sliceGapStrictFor`，Cantor + `SpaceDecider` 可数）。
* 所以 `SliceGapStrictFor` 的正确形式要么加可计算性前提，要么把见证换成
  `SpaceDeciderWith A`（本文件给出定义 `SliceGapStrictForO`）。

零 sorry / 零 admit。公理只 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.SliceStrict
import PvsNP.OracleVerifiers
import PvsNP.Enumeration

namespace PvsNP

open Polynomial Function

/-! ## 1. 「问 `A` 整串」的机器：`askDecider` -/

/-- 把已证的 `queryOTM`（预算 `|y|+2`）放成 `OracleDecider`，预算抬到 `|y|+3`。 -/
noncomputable def askDecider : OracleDecider :=
  { k := 4, m := 3, M := queryOTM, p := X + C 3 }

/-- 点值等式：这台机在 oracle `A` 上运行，就是「问 `A y`」。 -/
theorem askDecider_orun (A : List Bool → Bool) (y : List Bool) :
    (queryOTM.orun A (((X + C 3 : ℕ[X])).eval y.length) (queryOTM.oinit y)).cfg.state
      = queryOTM.accept ↔ A y = true := by
  have hdec := queryOTM_decides A y
  have hHalt : queryOTM.toTM.halted (queryOTM.orun A (y.length + 2) (queryOTM.oinit y)).cfg :=
    hdec.1
  have hAcc : (queryOTM.orun A (y.length + 2) (queryOTM.oinit y)).cfg.state = queryOTM.accept
      ↔ A y = true := by
    simpa [queryLang] using hdec.2
  have hev : ((X + C 3 : ℕ[X])).eval y.length = (y.length + 2) + 1 := by
    simp [eval_add, eval_X]
  rw [hev, OTM.orun_add queryOTM A (y.length + 2) 1 (queryOTM.oinit y)]
  rw [OTM.orun_of_halted queryOTM A hHalt 1]
  exact hAcc

/-! ## 2. 切片语言在 `askDecider` 上退化成 BGS 测试语言 -/

/-- 取编号使 `enumDecider j = askDecider` 时，`q = X` 的切片**就是** `testLang A`。 -/
theorem oracleSliceLang_ask (A : List Bool → Bool) {j : ℕ} (hj : enumDecider j = askDecider) :
    oracleSliceLang A j X = testLang A := by
  classical
  ext x
  have hx : x ∈ oracleSliceLang A j X ↔
      ∃ y : List Bool, y.length = x.length ∧ A y = true := by
    show QueryKind.eval A (.slice j X) x = true ↔
      ∃ y : List Bool, y.length = x.length ∧ A y = true
    simp only [QueryKind.eval]
    rw [hj]
    constructor
    · intro hd
      obtain ⟨y, hlen, hacc⟩ := of_decide_eq_true hd
      rw [Polynomial.eval_X] at hlen
      exact ⟨y, hlen, (askDecider_orun A y).1 hacc⟩
    · rintro ⟨y, hlen, hAy⟩
      refine decide_eq_true ⟨y, ?_, (askDecider_orun A y).2 hAy⟩
      rw [Polynomial.eval_X]
      exact hlen
  rw [hx]
  rfl

/-- 「长度集」：`n` 处存在 `A`-接受的串。 -/
def lenSet (A : List Bool → Bool) : Set ℕ :=
  {n | ∃ y : List Bool, y.length = n ∧ A y = true}

theorem mem_testLang_unary (A : List Bool → Bool) (n : ℕ) :
    List.replicate n true ∈ testLang A ↔ n ∈ lenSet A := by
  show (∃ y : List Bool, y.length = (List.replicate n true).length ∧ A y = true) ↔
    (∃ y : List Bool, y.length = n ∧ A y = true)
  simp [List.length_replicate]

/-- 任意 `S ⊆ ℕ` 都能编成某个 oracle `A` 的长度集。 -/
theorem lenSet_code (S : Set ℕ) :
    lenSet (fun w : List Bool => @decide (w.length ∈ S) (Classical.propDecidable _)) = S := by
  classical
  ext n
  constructor
  · rintro ⟨y, hy, hAy⟩
    rw [← hy]
    exact of_decide_eq_true hAy
  · intro hn
    exact ⟨List.replicate n true, List.length_replicate, decide_eq_true (by simpa using hn)⟩

/-! ## 3. 不可能性：不存在「对任意 `A` 的内联」 -/

/-- **`∀ A` 的内联引理是假的**：可数多台 `SpaceDecider` 不可能判定不可数多条切片语言。

证明：取 `j₀` 使 `enumDecider j₀ = askDecider`。对任意 `S ⊆ ℕ`，
把 `S` 编成 `A_S`（`lenSet_code`），则 `oracleSliceLang A_S j₀ X = {x | |x| ∈ S}`；
若 `SliceGapStrictFor A_S` 成立，就有一台 `SpaceDecider` 判定 `S`。
于是 `SpaceDecider → Set ℕ` 满射，复合 `enumSpaceDecider` 得 `ℕ → Set ℕ` 满射，违反 Cantor。 -/
theorem not_forall_sliceGapStrictFor : ¬ (∀ A : List Bool → Bool, SliceGapStrictFor A) := by
  intro h
  obtain ⟨j₀, hj₀⟩ := enumDecider_surjective askDecider
  have hSurj : Surjective (fun s : SpaceDecider =>
      {n : ℕ | acceptsInSpace s.M (List.replicate n true) (n ^ s.d + s.d) = true}) := by
    intro S
    obtain ⟨s, -, hs⟩ :=
      h (fun w : List Bool => @decide (w.length ∈ S) (Classical.propDecidable _)) j₀ X
    refine ⟨s, ?_⟩
    have hkey : ∀ n : ℕ, acceptsInSpace s.M (List.replicate n true) (n ^ s.d + s.d) = true
        ↔ n ∈ S := by
      intro n
      have h := hs (List.replicate n true)
      simp only [List.length_replicate] at h
      rw [h, oracleSliceLang_ask _ hj₀, mem_testLang_unary, lenSet_code]
    ext n
    simp only [Set.mem_ofPred_eq]
    exact hkey n
  have hcomp : Surjective (fun n : ℕ => {m : ℕ |
      acceptsInSpace (enumSpaceDecider n).M (List.replicate m true)
        (m ^ (enumSpaceDecider n).d + (enumSpaceDecider n).d) = true}) :=
    hSurj.comp enumSpaceDecider_surjective
  exact Function.cantor_surjective _ hcomp

/-! ## 4. 正确形式（定义，不含假证明） -/

/-- 带 oracle 的空间判定器：`SliceGapStrictFor` 的正确见证类型。 -/
structure SpaceDeciderWith (A : List Bool → Bool) where
  k : ℕ
  m : ℕ
  M : OTM (Fin k) (Fin m)
  d : ℕ

/-- oracle 运行的空间有界接受：跑到 `T` 步接受，且每步带长 ≤ `S`。 -/
def OAcceptsInSpace {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (x : List Bool) (S T : ℕ) : Prop :=
  (M.orun A T (M.oinit x)).cfg.state = M.accept ∧
    ∀ t ≤ T, (M.orun A t (M.oinit x)).cfg.space ≤ S

/-- **正确形式**：见证允许带 oracle（`SpaceDeciderWith`），空间口径仍是 `|x|^d + d`。 -/
def SliceGapStrictForO (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ),
    ∀ x, OAcceptsInSpace M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))
      ↔ x ∈ oracleSliceLang A j q

end PvsNP
