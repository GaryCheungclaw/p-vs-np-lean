import PvsNP.SliceSpaceDeciderScratch

/-!
# L254 · A 路线第一步：**固定判定器 oracle**（经典 BGS 形状）

L239 判定（`NOTES_L239_COLLAPSEGAP.md`）：`upspaceOracle` 是**宇宙量词** oracle
（`∃ i, ∃ x`），其每个询问 `spaceLang i` 需要的空间次数 `d_i` **无上界**
（`no_uniform_degree_bound`），所以 `NP^{upspaceOracle} ⊆ PSPACE` 的前提不成立。

A 路线：把 `∃ i` 砍成「**只认一台固定 `i₀`**」。本文件只做前半——

* `fixedOracle i₀`：查询 `tagEncode i₀ x` 时才认，其余 tag 一律 `false`；
* `fixedOracle_decidable_in_space` / `fixedOracle_uniform_degree`：**单一固定次数**
  `d_{i₀}` 就能自答查询（与 `no_uniform_degree_bound` 形成正反对照）；
* `fixedOracle_lang_mem_PSPACE`：`fixedOracle i₀` 在 `i₀`-tag 上判的语言 ∈ `PSPACE`；
* `fixedOracle_not_universal`：与 `upspaceOracle` 不等价（反例机制显式化）；
* `np_fixedOracle_subset_pspace`：`NP^{fixedOracle i₀} ⊆ PSPACE` 的组装，
  把「还差一台内联模拟机」写成显式假设（见文末 NOTES 指向）。

不改任何已存在 `.lean`；零 `sorry`/`admit`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP

open Polynomial

/-! ## 1. 固定判定器 oracle -/

/-- 固定判定器 oracle：`tagEncode i₀ x` 只认 `i₀`，`i ≠ i₀` 的 tag 一律 `false`。
与 `upspaceOracle` 的类型一致（`List Bool → Bool`），只把 `∃ i` 换成「`i = i₀`」。 -/
noncomputable def fixedOracle (i₀ : ℕ) : List Bool → Bool := fun w =>
  @decide (∃ x : List Bool, w = tagEncode i₀ x ∧
      acceptsInSpace (enumSpaceDecider i₀).M x
        (x.length ^ (enumSpaceDecider i₀).d + (enumSpaceDecider i₀).d) = true)
    (Classical.propDecidable _)

/-- 命中固定 tag：与 `upspaceOracle_tag_iff` 同形（但只用 `i₀`，没有宇宙量词）。 -/
theorem fixedOracle_tag_self (i₀ : ℕ) (x : List Bool) :
    fixedOracle i₀ (tagEncode i₀ x) = true ↔
      acceptsInSpace (enumSpaceDecider i₀).M x
        (x.length ^ (enumSpaceDecider i₀).d + (enumSpaceDecider i₀).d) = true := by
  classical
  constructor
  · intro h
    obtain ⟨x', hw, hacc⟩ := of_decide_eq_true (by simpa [fixedOracle] using h)
    obtain ⟨-, rfl⟩ := tagEncode_injective hw
    exact hacc
  · intro hacc
    exact decide_eq_true ⟨x, rfl, hacc⟩

/-- 非固定 tag：`i ≠ i₀` 时恒 `false`（这是与宇宙量词 oracle 的关键分歧点）。 -/
theorem fixedOracle_tag_other {i₀ i : ℕ} (h : i ≠ i₀) (x : List Bool) :
    fixedOracle i₀ (tagEncode i x) = false := by
  classical
  unfold fixedOracle
  rw [decide_eq_false_iff_not]
  rintro ⟨x', hw, -⟩
  exact h (tagEncode_injective hw).1

/-! ## 2. 单次查询可在**固定次数**空间内自答 -/

/-- **关键**：`fixedOracle i₀` 在 `tagEncode i₀ x` 上一次询问的答案，
恰好等于「跑 `enumSpaceDecider i₀` 在空间 `|x|^{d_{i₀}} + d_{i₀}` 内的接受结果」。
固定次数 `d_{i₀}` —— 这正是 `upspaceOracle`（次数无上界）做不到的。 -/
theorem fixedOracle_decidable_in_space (i₀ : ℕ) (x : List Bool) :
    fixedOracle i₀ (tagEncode i₀ x) =
      acceptsInSpace (enumSpaceDecider i₀).M x
        (x.length ^ (enumSpaceDecider i₀).d + (enumSpaceDecider i₀).d) := by
  rw [Bool.eq_iff_iff]
  exact fixedOracle_tag_self i₀ x

/-- **正反对照**：固定 oracle 有**统一**次数 `d_{i₀}`（对 `i₀`-tag 全体一致），
而 `upspaceOracle` 的 `no_uniform_degree_bound` 说没有任何统一次数。 -/
theorem fixedOracle_uniform_degree (i₀ : ℕ) :
    ∃ d : ℕ, ∀ x : List Bool, fixedOracle i₀ (tagEncode i₀ x) = true ↔
      acceptsInSpace (enumSpaceDecider i₀).M x (x.length ^ d + d) = true :=
  ⟨(enumSpaceDecider i₀).d, fun x => fixedOracle_tag_self i₀ x⟩

/-! ## 3. `i₀`-tag 上判的语言 = `spaceLang i₀`，从而 ∈ `PSPACE` -/

/-- `fixedOracle i₀` 在 `i₀`-tag 上判的「内层语言」正是 `spaceLang i₀`。 -/
theorem fixedOracle_tag_eq_spaceLang (i₀ : ℕ) :
    {x : List Bool | fixedOracle i₀ (tagEncode i₀ x) = true} = spaceLang i₀ := by
  ext x
  simp only [Set.mem_setOf_eq, spaceLang]
  exact fixedOracle_tag_self i₀ x

/-- **固定 oracle 在 `i₀`-tag 上的语言 ∈ `PSPACE`**（用单一次数 `d_{i₀}`）。
这是 A 路线能成立、而 `upspaceOracle` 不能的根本原因：宇宙量词被消掉了。 -/
theorem fixedOracle_lang_mem_PSPACE (i₀ : ℕ) :
    {x : List Bool | fixedOracle i₀ (tagEncode i₀ x) = true} ∈ PSPACE := by
  rw [fixedOracle_tag_eq_spaceLang]
  exact spaceLang_mem_PSPACE i₀

/-! ## 4. 与 `upspaceOracle` 不等价（分歧机制显式化） -/

/-- **分歧机制**：任一在 `i ≠ i₀` 的 tag 上「被接受」的询问，两个 oracle 答案相反。
`fixedOracle` 恒 `false`（`fixedOracle_tag_other`），`upspaceOracle` 为 `true`
（`upspaceOracle_tag_iff`）。注：这是 `fixedOracle_not_universal` 的核心，
把「需要哪条反例」摊开成显式条件（见文末说明）。 -/
theorem fixedOracle_upspace_disagree_of_accepted {i₀ i : ℕ} (h : i ≠ i₀) (x : List Bool)
    (hacc : acceptsInSpace (enumSpaceDecider i).M x
      (x.length ^ (enumSpaceDecider i).d + (enumSpaceDecider i).d) = true) :
    fixedOracle i₀ (tagEncode i x) ≠ upspaceOracle (tagEncode i x) := by
  rw [fixedOracle_tag_other h x]
  have hu : upspaceOracle (tagEncode i x) = true :=
    (upspaceOracle_tag_iff i x).2 hacc
  rw [hu]
  exact Bool.false_ne_true

/-! ## 4b. 一台「开局即接受」的见证机（把 `not_universal` 的存在性落实） -/

/-- 空机：`start = accept`（`Fin 1` 上均为 `0`），任何输入上即刻接受。 -/
def acceptAllTM : TM (Fin 1) (Fin 1) :=
  TM.ofData (0, 0, 0, 0, (fun _ => 0), (fun _ _ => (0, 0, Dir.stay)))

theorem acceptAllTM_halted_init :
    acceptAllTM.halted (acceptAllTM.init ([] : List Bool)) := Or.inl rfl

theorem acceptAllTM_init_space : (acceptAllTM.init ([] : List Bool)).space = 1 := rfl

/-- `acceptAllTM` 在空输入上、任何空间界 `S ≥ 1` 下都接受（`|[]| = 0`，初始格局空间 = 1）。 -/
theorem acceptAllTM_accepts_nil (S : ℕ) (hS : 1 ≤ S) :
    acceptsInSpace acceptAllTM ([] : List Bool) S = true := by
  have hsp : (acceptAllTM.init ([] : List Bool)).space ≤ S := by
    rw [acceptAllTM_init_space]; exact hS
  have hall : ∀ i ≤ configCount 1 1 S,
      (acceptAllTM.run i (acceptAllTM.init [])).space ≤ S := by
    intro i _
    rw [TM.run_of_halted acceptAllTM acceptAllTM_halted_init i]
    exact hsp
  have hrun : acceptAllTM.runInSpace S (configCount 1 1 S) (acceptAllTM.init []) =
      some (acceptAllTM.init []) := by
    rw [TM.runInSpace_eq_run acceptAllTM S (configCount 1 1 S) (acceptAllTM.init []) hall]
    rw [TM.run_of_halted acceptAllTM acceptAllTM_halted_init]
  unfold acceptsInSpace TM.acceptsInSpaceBound
  rw [hrun]
  simp [acceptAllTM, TM.ofData, TM.init]

/-- 两个「接受一切」的判定器，仅次数 `d` 不同 ⇒ 值不同。 -/
def accAll1 : SpaceDecider := ⟨1, 1, acceptAllTM, 1⟩
def accAll2 : SpaceDecider := ⟨1, 1, acceptAllTM, 2⟩

theorem accAll1_ne_accAll2 : accAll1 ≠ accAll2 := by
  intro h
  have hd : (1 : ℕ) = 2 := congrArg SpaceDecider.d h
  omega

theorem accAll1_accepts_nil :
    acceptsInSpace accAll1.M ([] : List Bool)
      (((0 : ℕ) ^ accAll1.d) + accAll1.d) = true := by
  simpa [accAll1] using acceptAllTM_accepts_nil 1 (by decide)

theorem accAll2_accepts_nil :
    acceptsInSpace accAll2.M ([] : List Bool)
      (((0 : ℕ) ^ accAll2.d) + accAll2.d) = true := by
  simpa [accAll2] using acceptAllTM_accepts_nil 2 (by decide)

/-- **`fixedOracle i₀` 与 `upspaceOracle` 不等价**（存在性，落地分歧机制）。
两个 `acceptAll` 判定器给出两个**不同**下标 `i₁ ≠ i₂`，故至少一个 `≠ i₀`；
在该下标上对空串 `[]` 二者答案相反（`false` vs `true`）。 -/
theorem fixedOracle_not_universal (i₀ : ℕ) : fixedOracle i₀ ≠ upspaceOracle := by
  intro heq
  obtain ⟨i₁, h1⟩ := enumSpaceDecider_surjective accAll1
  obtain ⟨i₂, h2⟩ := enumSpaceDecider_surjective accAll2
  have hne12 : i₁ ≠ i₂ := fun hij =>
    accAll1_ne_accAll2 (by rw [← h1, ← h2]; exact congrArg enumSpaceDecider hij)
  have hsome : i₁ ≠ i₀ ∨ i₂ ≠ i₀ := by
    by_contra hc
    push_neg at hc
    exact hne12 (by rw [hc.1, hc.2])
  rcases hsome with hne | hne
  · have hacc := accAll1_accepts_nil
    rw [← h1] at hacc
    exact fixedOracle_upspace_disagree_of_accepted hne [] hacc (by rw [heq])
  · have hacc := accAll2_accepts_nil
    rw [← h2] at hacc
    exact fixedOracle_upspace_disagree_of_accepted hne [] hacc (by rw [heq])

/-! ## 5. `NP^{fixedOracle i₀} ⊆ PSPACE` 的组装 -/

/-- **组装**：`NP^{fixedOracle i₀} ⊆ PSPACE` 只需两项（都已把 oracle 换成了固定判定器）：

* `OracleP (fixedOracle i₀) ⊆ PSPACE` —— 多项式时间模拟，每步询问按 `fixedOracle_decidable_in_space`
  在固定次数 `d_{i₀}` 内自答；
* `OracleNPSlice (fixedOracle i₀) ⊆ PSPACE` —— 多项式多台候选证书，各按上一条自答。

这两项是把「内联模拟机」显式留下（本卡不造那台机，见 NOTES）。 -/
theorem np_fixedOracle_subset_pspace (i₀ : ℕ)
    (hP : OracleP (fixedOracle i₀) ⊆ PSPACE)
    (hS : OracleNPSlice (fixedOracle i₀) ⊆ PSPACE) :
    OracleNP (fixedOracle i₀) ⊆ PSPACE := by
  intro L hL
  rcases hL with hL | hL
  · exact hP hL
  · exact hS hL

end PvsNP

#print axioms PvsNP.fixedOracle_tag_self
#print axioms PvsNP.fixedOracle_tag_other
#print axioms PvsNP.fixedOracle_decidable_in_space
#print axioms PvsNP.fixedOracle_uniform_degree
#print axioms PvsNP.fixedOracle_tag_eq_spaceLang
#print axioms PvsNP.fixedOracle_lang_mem_PSPACE
#print axioms PvsNP.fixedOracle_upspace_disagree_of_accepted
#print axioms PvsNP.acceptAllTM_accepts_nil
#print axioms PvsNP.fixedOracle_not_universal
#print axioms PvsNP.np_fixedOracle_subset_pspace
