/-
  PvsNP/ResolutionSizeWidth.lean — 列表式 dag-like resolution 的「规模-宽度」权衡：
  真正能机检的那几层，以及卡住的那条组合不等式

  ## 这块补的是什么
  `ResolutionWidth.lean` 把 BW（Ben-Sasson–Wigderson 2001）的宽度-规模权衡
  `|π| ≥ 2^(w(π) − w(φ))` 在 PHP 上机检成**退化**：`php n` 的公理宽度就是 `n`，故
  `w(π) − w(φ) ≥ 0` 只能给出常数 1。这份文件不再纠缠退化，而是正面搭 BW 的**无条件**
  骨架（对任意 CNF、任意宽度），按任务书要求拆成三层：

  * **第 1 层（已证）**：规模压得住子句数与宽度。
      - `stepCount_le_proofSize`：反驳的步数 `π.length ≤ proofSize π`（每步必有两个非空
        父句，故每步符号数 ≥ 1）。
      - `width_le_size`：`proofWidth π ≤ proofSize π`（复用 `ResolutionWidth`）。
      - `distinctOut_le`：证明里**不同**的结论句个数 ≤ 步数。

  * **第 2 层（已证，本文件的真骨架）**：关键计数。
      - `card_powerset_filter_le`：`n` 元有限宇宙里不同子集（大小 ≤ w）的个数
        `= Σ_{i≤w} C(n,i)`（纯 `Finset.card`，不引概率）。
      - `card_litclauses_le`：**带极性的子句**（`2n` 个字面量里选 ≤ w 个的字面量集）
        的个数 `= Σ_{i≤w} C(2n,i)`；这是「宽 ≤ w 的不同子句数」的**精确值**。
      - `card_varsets_le`：只看变元集合（丢掉极性）时 `= Σ_{i≤w} C(n,i)`。
        任务书写的是这条；前者才是「带符号子句」的真值，故两条都给并说明差异。
      - `clauseWidth_le_litCount`：`clauseWidth`（不同变元数）≤ 字面量集大小，
        把 `ResolutionWidth.clauseWidth` 与本文件的字面量计数接上。

  * **第 3 层（做到「窄证明步数上界」，卡在指数下界那一半）**：
      - `length_le_card_of_nodup` + `narrow_distinct_steps_le`：**若**一条宽 ≤ w 的证明
        其结论句两两不同（clause-distinct），则它的步数 `≤ Σ_{i≤w} C(2n,i)`。这就是任务书
        说的「窄证明的步数上界」——真正机检了。
      - **卡住的地方**（下面详述，也写在这里）：BW 要把「宽下界」变成「指数规模下界」，
        缺的是**反方向**——「小证明 ⇒ 窄」——而这不是计数能给的，它要随机限制
        `ρ` 的（i）限制引理（`π|ρ` 仍是 `φ|ρ` 的反驳、规模不增）与（ii）生存计数
        （宽 ≤ w 子句在 `3^n` 个限制里被「放过」的比例 `≤ 2^w·3^(n−w)/3^n`）。这两件在
        本仓库都还是**未证的接口**（`ResolutionWidth.RestrictionLemma` /
        `ResolutionWidth.HakenSurvivalEstimate`），本文件不证、不当定理引用。

  ## 诚实的失败点（按任务书要求写进文件头）
  第 3 步要的指数下界 `2^(c·(w(π)−k)^2/n) ≤ |π|`（`k = w(φ)`）**没证出来**。卡死的不是
  某一步算术，而是**整条随机限制归纳**：它需要下面三条同时成立，缺一不可——
    1. 限制引理：对随机 `ρ`，`π|ρ` 是 `φ|ρ` 的反驳且 `|π|ρ| ≤ |π|`；（本仓库未证）
    2. 生存计数：宽 ≤ w 的子句在 `ρ` 下「不被满足」的概率 `≤ (1−p)^w`，且不同子句
       总数 `≤ Σ_{i≤w'} C(2n,i)`（第 2 层给了后者，前者是 `HakenSurvivalEstimate` 的活）；
    3. 参数夹逼：要同时使 `p ≤ (w−k)/k`（宽度不降到 `k` 以下）与 `|π|·(1−p)^w < |π|`，
       解得 `|π| ≥ 2^{Ω((w−k)^2/n)}`——**这正是要证的结论**，所以第 3 条不是可分离的
       算术，而是与 1、2 缠在一起的归纳主循环。
  一句话：计数半边（第 2 层 + 步数上界）已落地；概率/限制半边没有，故没有指数下界。
  本文件**不**声明 `BWSizeWidthTradeoff` 为定理，只把它作为**未证目标**登记（见 §4）。

  口径沿用 `ProofAnalysis`（`Clause = List Lit`、`Lit = ℕ × Bool`、`proofSize` 为总符号数、
  `IsRefutation = ValidFrom ∧ lastOut = []`）与 `ResolutionWidth`（`clauseWidth`/`stepWidth`/
  `proofWidth`/`axiomWidth`）。零 `sorry` / 零 `admit` / 零新增 `axiom`；只写本文件，
  只读 import `ResolutionWidth` / `HakenStructWidth`。
-/
import PvsNP.ResolutionWidth
import PvsNP.HakenStructWidth
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace PvsNP.ResolutionSizeWidth

open PvsNP.ProofAnalysis PvsNP.PHP PvsNP.ResolutionWidth

/-! ## §1 第 1 层：规模压得住子句数与宽度

`proofSize` 是总符号数；一个合法步的两个父句都含 pivot 字面量，必非空，故每步贡献
`≥ 2` 个符号。于是「步数 ≤ 规模」和「宽度 ≤ 规模」都成立。 -/

/-- 一步的「符号数」：与 `proofSize` 里每步的被加数一致。 -/
def stepSize (s : ResStep) : ℕ := s.left.length + s.right.length + s.out.length

/-- 合法步的符号数 ≥ 1（其实 ≥ 2：两父句都非空）。 -/
theorem one_le_stepSize_of_legal {s : ResStep} (h : s.Legal) : 1 ≤ stepSize s := by
  have hmem : (s.pivot, true) ∈ s.left := h.1
  have hne : s.left ≠ [] := by
    intro hnil; rw [hnil] at hmem; simp at hmem
  have hpos : 0 < s.left.length := List.length_pos_iff.mpr hne
  unfold stepSize
  omega

/-- `ValidFrom` 里每一步都合法（沿递归结构把头部 `Legal` 取出来）。 -/
theorem validFrom_legal {φ : CNF} {π : ResProof} (h : ValidFrom φ π) :
    ∀ s ∈ π, s.Legal := by
  induction π generalizing φ with
  | nil => intro s hs; simp at hs
  | cons t rest ih =>
      intro s hs
      obtain ⟨hleg, -, -, hvrest⟩ := h
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hleg
      · exact ih hvrest s hs'

/-- **第 1 层主定理 A：反驳的步数 ≤ 证明规模。**
每个合法步贡献 ≥ 1 个符号（其实 ≥ 2），求和即得 `π.length ≤ proofSize π`。 -/
theorem stepCount_le_proofSize {φ : CNF} {π : ResProof} (h : IsRefutation π φ) :
    π.length ≤ proofSize π := by
  have hlegal : ∀ s ∈ π, s.Legal := validFrom_legal h.1
  unfold proofSize
  conv_lhs => rw [← List.length_map (f := fun s : ResStep => stepSize s)]
  apply List.length_le_sum_of_one_le
  intro i hi
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
  exact one_le_stepSize_of_legal (hlegal s hs)

/-- **第 1 层：宽度 ≤ 规模**（复用 `ResolutionWidth`；此处再导出一次以便本文件内使用）。 -/
theorem width_le_size (π : ResProof) : proofWidth π ≤ proofSize π :=
  proofWidth_le_proofSize π

/-- 证明里**不同**的结论句（按 `List.toFinset` 去重）个数 ≤ 步数。 -/
theorem distinctOut_le (π : ResProof) :
    (π.map ResStep.out).toFinset.card ≤ π.length := by
  have h : (π.map ResStep.out).toFinset.card ≤ (π.map ResStep.out).length :=
    List.toFinset_card_le (π.map ResStep.out)
  simpa using h

/-! ## §2 第 2 层：关键计数 `宽 ≤ w 的不同子句数 ≤ Σ_{i≤w} C(n,i)`

全部是 `Finset.card` 的组合恒等式，不引概率、不引测度。

先证**抽象版**：`n` 元有限宇宙里「大小 ≤ w 的子集」恰好是各 `powersetCard i`（`i ≤ w`）的
不交并，故个数是 `Σ_{i≤w} C(n,i)`。 -/

/-- **抽象计数恒等式**：`α` 有限，则 `α` 的大小 ≤ w 的子集个数 = `Σ_{i≤w} C(|α|,i)`。 -/
theorem card_powerset_filter_le (α : Type) [Fintype α] [DecidableEq α] (w : ℕ) :
    ((Finset.univ : Finset α).powerset.filter (fun s => s.card ≤ w)).card
      = ∑ i ∈ Finset.range (w + 1), (Fintype.card α).choose i := by
  have hset : (Finset.univ : Finset α).powerset.filter (fun s => s.card ≤ w)
      = (Finset.range (w + 1)).biUnion
          (fun i => (Finset.univ : Finset α).powersetCard i) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨-, hw⟩
      exact ⟨s.card, Nat.lt_succ_of_le hw, Finset.subset_univ s, rfl⟩
    · rintro ⟨i, hi, -, hcard⟩
      exact ⟨Finset.subset_univ s, by omega⟩
  rw [hset]
  rw [Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · -- 两两不交：不同 `i` 的 `powersetCard i` 不可能共用元素
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hsi hsj
    rw [Finset.mem_powersetCard] at hsi hsj
    exact hij (by rw [← hsi.2, ← hsj.2])

/-- **带极性的子句计数**：`n` 个变元有 `2n` 个字面量；宽 ≤ w 的不同子句（字面量集）
个数 = `Σ_{i≤w} C(2n,i)`。这是「宽 ≤ w 的不同子句数」的**精确值**。 -/
theorem card_litclauses_le (n w : ℕ) :
    ((Finset.univ : Finset (Fin n × Bool)).powerset.filter (fun s => s.card ≤ w)).card
      = ∑ i ∈ Finset.range (w + 1), (n * 2).choose i := by
  rw [card_powerset_filter_le]
  have hcard : Fintype.card (Fin n × Bool) = n * 2 := by simp
  simp only [hcard]

/-- **只看变元集合的计数**（任务书的 `Σ C(n,i)` 形状）：丢掉极性后，宽 ≤ w 的不同
**变元集**个数 = `Σ_{i≤w} C(n,i)`。这是 `card_litclauses_le` 里 `2n` 换成 `n` 的版本。 -/
theorem card_varsets_le (n w : ℕ) :
    ((Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card ≤ w)).card
      = ∑ i ∈ Finset.range (w + 1), n.choose i := by
  rw [card_powerset_filter_le]
  simp

/-- `clauseVars` 是字面量集在「取变元」下的像（本文件落地计数用）。 -/
theorem clauseVars_eq_image (c : Clause) :
    clauseVars c = c.toFinset.image (fun l => l.1) := by
  ext v
  simp [clauseVars, Finset.mem_image, List.mem_toFinset, List.mem_map]

/-- **变元数 ≤ 字面量数**：`clauseWidth`（不同变元数）≤ 子句字面量集大小。
    这把 `ResolutionWidth.clauseWidth` 与本文件的字面量计数接起来：
    字面量数 ≤ w ⇒ `clauseWidth` ≤ w。 -/
theorem clauseWidth_le_litCount (c : Clause) : clauseWidth c ≤ c.toFinset.card := by
  unfold clauseWidth
  rw [clauseVars_eq_image]
  exact Finset.card_image_le

/-! ## §3 第 3 层：窄证明的步数上界（真机检的那一半）

一条「宽 ≤ w 且结论句两两不同（clause-distinct）」的证明，最多只有
`Σ_{i≤w} C(2n,i)` 步——因为每步的结论句（字面量集）落进第 2 层的有限族，去重后不超过族的大小。
这是任务书「用窄证明的步数上界」里**能证出来**的那一半。 -/

/-- **去重计数引理**：若每个 `f b`（`b ∈ π`）都落在有限族 `S` 里，则 `π.map f` 去重后
的个数 ≤ `S.card`。 -/
theorem distinct_values_le {β α : Type} [DecidableEq α] (π : List β) (f : β → Finset α)
    (S : Finset (Finset α)) (hmem : ∀ b ∈ π, f b ∈ S) :
    (π.map f).toFinset.card ≤ S.card := by
  apply Finset.card_le_card
  intro x hx
  rw [List.mem_toFinset] at hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  exact hmem b hb

/-- **步数上界（clause-distinct 版）**：若 `π.map f` 无重复（结论句两两不同）且每步的 `f`
落在 `S` 里，则 `π.length ≤ S.card`。 -/
theorem length_le_card_of_nodup {β α : Type} [DecidableEq α] (π : List β) (f : β → Finset α)
    (S : Finset (Finset α)) (hnd : (π.map f).Nodup) (hmem : ∀ b ∈ π, f b ∈ S) :
    π.length ≤ S.card := by
  have hsub : (π.map f).toFinset ⊆ S := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact hmem b hb
  calc π.length = (π.map f).length := (List.length_map (f := f)).symm
    _ = (π.map f).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- **窄证明步数上界（结论句是 `Fin n × Bool` 字面量集）**：clause-distinct、每步结论句
字面量数 ≤ w 的证明，步数 `≤ Σ_{i≤w} C(2n,i)`。这是 §2 `card_litclauses_le` 的直接落地：
把 `S` 取成「宽（字面量数）≤ w 的子集族」即可。 -/
theorem narrow_distinct_steps_le {β : Type} (n w : ℕ) (π : List β)
    (f : β → Finset (Fin n × Bool))
    (hwide : ∀ b ∈ π, (f b).card ≤ w)
    (hnd : (π.map f).Nodup) :
    π.length ≤ ∑ i ∈ Finset.range (w + 1), (n * 2).choose i := by
  have h1 : π.length ≤
      ((Finset.univ : Finset (Fin n × Bool)).powerset.filter (fun s => s.card ≤ w)).card := by
    apply length_le_card_of_nodup π f _ hnd
    intro b hb
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _, hwide b hb⟩
  calc π.length ≤ _ := h1
    _ = ∑ i ∈ Finset.range (w + 1), (n * 2).choose i := card_litclauses_le n w

/-! ## §4 第 3 层没做到的那一半：从「宽下界」到「指数规模下界」

BW 的完整权衡（本文件**不证**，只登记为未证目标）：

  `|π| ≥ 2^(c·(w(π) − w(φ))² / n)`。

它需要「小证明 ⇒ 窄」这条**反方向**，而这是计数给不出的。真正的机制是随机限制，
缺的三件（见文件头）在本仓库里分别是 `ResolutionWidth.RestrictionLemma`、
`ResolutionWidth.HakenSurvivalEstimate`（都还是未证接口），以及把它们与第 2 层缠在
一起的归纳主循环。所以这里只把目标写成 `Prop`，**不当定理用**。 -/

/-- **BW 宽度-规模权衡（无条件目标，未证）**。`k` 是公理宽度，`n` 是变元数。
用 `log2` 写是为了避开实数取幂的开销：`(w(π)−k)² ≤ log2(|π|+1)·n` 是
`|π|+1 ≥ 2^((w−k)²/n)` 的整数友好版。`+1` 只为避免 `|π| = 0` 的空洞；
本仓库不证它，也不据此下任何结论。 -/
def BWSizeWidthTradeoff : Prop :=
  ∀ (n k : ℕ) (φ : CNF) (π : ResProof),
    (∀ c ∈ φ, clauseWidth c ≤ k) → IsRefutation π φ →
    (proofWidth π - k) ^ 2 ≤ (proofSize π + 1).log2 * n

/-- 该目标在「证明不比公理宽」时退化——与 `ResolutionWidth.tradeoff_trivial_of_width_le`
同一现象，换了个写法机检：此时 `(w−k) = 0`，右边自动 `≥ 0`。 -/
theorem bw_tradeoff_trivial_of_width_le {π : ResProof} {k n : ℕ}
    (h : proofWidth π ≤ k) : (proofWidth π - k) ^ 2 ≤ (proofSize π + 1).log2 * n := by
  have hz : proofWidth π - k = 0 := Nat.sub_eq_zero_of_le h
  rw [hz]
  simp

/-- **信息量判定**：权衡左边严格正 ⟺ 证明比公理宽。把「有没有规模后果」压成一个条件：
    只有 `k < proofWidth π` 时才可能有非平凡的规模下界。 -/
theorem bw_informative_iff {π : ResProof} {k : ℕ} :
    0 < (proofWidth π - k) ^ 2 ↔ k < proofWidth π := by
  have hsq : 0 < (proofWidth π - k) ^ 2 ↔ 0 < proofWidth π - k := by
    constructor
    · intro h
      by_contra hle
      have h0 : proofWidth π - k = 0 := Nat.eq_zero_of_not_pos hle
      rw [h0] at h; simp at h
    · intro h; exact pow_pos h 2
  rw [hsq, Nat.sub_pos_iff_lt]

/-! ## §5 具体读数（`#eval`，不放定理，仅供对照） -/

-- `n = 8`、宽度界 `w = 4`：宽 ≤ 4 的字面量子句族 = Σ_{i≤4} C(16,i) = 1+16+120+560+1820 = 2517。
#eval ∑ i ∈ Finset.range 5, (8 * 2).choose i
-- 同 `n = 8` 只看变元集：Σ_{i≤4} C(8,i) = 1+8+28+56+70 = 163。
#eval ∑ i ∈ Finset.range 5, (8 : ℕ).choose i
-- 宽度界放到 `w = 8`：Σ_{i≤8} C(16,i) = 39203（略多于 2^16 = 65536 的一半）。
#eval ∑ i ∈ Finset.range 9, (8 * 2).choose i
-- `php 1` 的两步反驳：证明宽度 = 公理宽度（gap 0），权衡退化。
#eval (proofWidth phpOneProof, axiomWidth (php 1))
-- 一步归约的结论句宽（`php 3` 消 `phpVar 0 0`）仍是 3——宽度不因归约而涨。
#eval clauseWidth (ResStep.resolventLits
  { pivot := phpVar 0 0, left := pigeonClause 3 0, right := holeClause 0 1 0, out := [] })

end PvsNP.ResolutionSizeWidth
