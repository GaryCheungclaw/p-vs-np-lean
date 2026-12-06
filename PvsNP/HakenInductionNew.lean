/-
  PvsNP/HakenInductionNew.lean — 归纳重跑：`GoodStep2` 关系、显式链、宽度/规模接线

  ## 这块在主线第 3 步的位置（诚实版）

  `HakenIterate` 给了「一步」的算术核心 `size_lower_of_iteration`（条件式），但它的
  `hwidth` 是「残余公式的宽度下界」而没说这个下界随层级怎么变；`HakenGoodRestrict`
  给了「单步好限制」`GoodStep`（μ 从 n+1 恰降 1、无同洞双真、残差嵌入 `php (n-1)`）；
  `HakenStructRestrict`/`HakenStructWidth` 给了结构限制 `ρS k` 与宽度下界
  `struct_width_ge_k : k ≤ proofWidthW σ`。本文件把三者接起来，并**真的造出链**：

  * `EmbedsPhp n k ρ`：残差逐字包含 `php k`（`PhpEmbeds` 的带层级版）。
  * `SizeNonIncreasing ρ`：限制后 `proofSizeW ≤ proofSize`（无条件，来自
    `proofSizeW_restrictProofW_le` + `proofSizeW_annotate`）。
  * `GoodStep2 n ρ ρ'`：`μ` 恰降 1 + 无同洞双真 + 残差嵌入 `php (μ ρ' - 1)` + 规模不增。
  * `lvl n t = ρS (n-t)`：第 `t` 层限制（留 `n-t+1` 只鸽子、`n-t` 个洞）。
  * `iterate_to_k`：`μ (lvl 0) = n+1`；每层 `μ` 恰降 1（`GoodStep2` 逐步成立）；
    `t ≤ n` 时 `μ (lvl t) = n+1-t`；限制到 `k` 层时 `μ = k+1`、嵌入 `php k`、
    每层规模不增。**链是构造出来的，不是假设。**
  * `restrict_to_k`：任何 `php n` 的反驳 `π`，限制到 `k` 层后是残差公式的 W 反驳、
    残差含 `php k`、宽 `≥ k`、规模不增。
  * `size_lower_of_badCountGap`：把 `HakenIterate` 主定理照抄一遍，让**剩下没证的
    假设**以显式名字出现在签名里（不是新结论）。

  ## 诚实条款

  1. **层级的 `-1`**：任务书写 `EmbedsPhp n (mu n ρ') ρ'`。`μ` 数的是存活鸽子数，
     而 `php j` 有 `j+1` 只鸽子，所以残差嵌入的是 `php (μ-1)`，不是 `php μ`
     （`php μ` 要多一只鸽子和一个洞，残差里没有）。本文件按 `μ-1` 落地。
  2. **步数**：`μ = n+1` 到 `μ = k+1` 是 `n-k` 步；任务书的 `n+1-k` 步对应
     `μ = k`（那时残差嵌入 `php (k-1)`、宽界 `k-1`）。两种写法都给了
     （`iterate_to_k` 与 `iterate_to_mu_k`），差 1 已写明，不硬凑。
  3. **「限制后仍是对 php k 的反驳」这句话是反的**：`restrictCNF (ρS k) (php n)`
     **⊇** `php k`（残差更强），所以残差的反驳不是 `php k` 的反驳；`k ≤ 宽度`
     不是在 `php k` 上搬定理，而是对残差直接证（`struct_width_ge_k` 的 `Good` 不变式）。
     本文件只断言真方向：残差有反驳、宽 `≥ k`、且逐字含 `php k`。
  4. **size 下界仍缺的那一层**：`HakenIterate.size_lower_of_iteration` 要的三条
     计数假设 `hB`（每条子句的 `wideSet k` 基数 ≤ B）、`hcard`（`4B2^t ≤ |ι|`）、
     `hnotbad`（宽度下界把坏集打满）**没有任何一条在结构族上被证明**。
     仓库里 `HakenWideSetCount.hB_wideSet` 算的是全族 `rhoOf`、阈值 `W = n`；
     这里要的是**结构族**、阈值 `W = k`，不是同一个 `ι`。形状见 §6 的 `BadCountGap`
     与 `#check` 注释。本文件不证明它、不从它推任何无条件结论。
  5. **并行落盘的邻居**：本文件开工时 `HakenResidualInv.lean` 尚未落盘，收工时它已出现
     （独立得到同一条「`μ = k+1` ⟺ 嵌 `php k`」的差 1 结论与 `ρS` 链）；
     `HakenBadBoundCore.lean` 同日把坏集谓词收紧成「μ 恰降 1」版，但它自己也写明
     `BadBound2` 没证。本文件不依赖这两份（只 import `HakenIterate` + `HakenGoodRestrict`），
     两份可互为对账。`HakenStructWidth`/`HakenWidthInjective` 经后者传递可见，`#check` 已验。
  零 `sorry` / `admit` / 新 `axiom`；只写本文件。
-/
import PvsNP.HakenIterate
import PvsNP.HakenGoodRestrict

set_option linter.unusedSectionVars false

namespace PvsNP.HakenInductionNew

open PvsNP.ProofAnalysis (ResProof IsRefutation proofSize Clause CNF)
open PvsNP.PHP (php phpVar)
open PvsNP.ResolutionWidth (clauseWidth stepWidth)
open PvsNP.ResolutionRestriction (restrictClause restrictCNF)
open PvsNP.RestrictRefutation
  (WStep IsRefutationW proofWidthW proofSizeW annotate restrictProofW
   proofSizeW_restrictProofW_le annotate_isRefutation restriction_of_refutationW)
open PvsNP.HakenMeasure (Partial mu alive mem_alive mu_empty mu_le_succ wideSet clausesOf)
open PvsNP.HakenStructRestrict (ρS ρS_mem ρS_mem_ge ρS_extra_true php_k_embeds)
open PvsNP.HakenGoodRestrict (GoodStep PhpEmbeds noDoubleTrue)
open PvsNP.HakenIterate (proofSizeW_annotate)

/-! ## §1 两个定义：带层级的嵌入、限制不增规模 -/

/-- **残差嵌入 `php k`**：`php k` 的每条公理都逐字出现在 `restrictCNF ρ (php n)` 里。
    `HakenGoodRestrict.PhpEmbeds` 固定 `k = n-1`；归纳每一层的残差是 `php k`，
    `k = μ ρ - 1`，故要带层级参数。 -/
def EmbedsPhp (n k : ℕ) (ρ : Partial) : Prop := ∀ c ∈ php k, c ∈ restrictCNF ρ (php n)

/-- `PhpEmbeds n ρ` 就是 `k = n-1` 的 `EmbedsPhp`（定义上同一件事）。 -/
theorem embedsPhp_of_phpEmbeds {n : ℕ} {ρ : Partial} (h : PhpEmbeds n ρ) :
    EmbedsPhp n (n - 1) ρ := h

/-- **限制不增加证明规模**（`ResProof` 口径）：限制后的 W 证明规模 ≤ 原证明规模。 -/
def SizeNonIncreasing (ρ : Partial) : Prop :=
  ∀ π : ResProof, proofSizeW (restrictProofW ρ (annotate π)) ≤ proofSize π

/-- 无条件成立：`restrictProofW` 只丢步不删字面量，`annotate` 不改规模。 -/
theorem sizeNonIncreasing_all (ρ : Partial) : SizeNonIncreasing ρ := by
  intro π
  exact le_trans (proofSizeW_restrictProofW_le ρ (annotate π))
    (le_of_eq (proofSizeW_annotate π))

/-- **好步（关系版）**：`ρ'` 把测度从 `ρ` 恰降 1、无同洞双真、残差仍嵌入
    `php (μ ρ' - 1)`、且限制不增规模。对照 `GoodStep`（固定从 `μ = n+1` 起跳），
    这里把「一步」写成任意两层之间的关系，归纳链才能逐层对上。 -/
def GoodStep2 (n : ℕ) (ρ ρ' : Partial) : Prop :=
  mu n ρ' + 1 = mu n ρ ∧
  noDoubleTrue n ρ' ∧
  EmbedsPhp n (mu n ρ' - 1) ρ' ∧
  SizeNonIncreasing ρ'

/-! ## §2 与 `HakenGoodRestrict.GoodStep` 的兼容：旧单步是新关系的首步 -/

/-- `GoodStep n ρ`（μ 从 `n+1` 恰降到 `n`）⇒ `None → ρ` 是一个 `GoodStep2`。 -/
theorem goodStep_goodStep2 {n : ℕ} {ρ : Partial} (h : GoodStep n ρ) :
    GoodStep2 n (fun _ => none) ρ := by
  obtain ⟨hmu, hnd, hemb⟩ := h
  refine ⟨?_, hnd, ?_, sizeNonIncreasing_all ρ⟩
  · rw [hmu, mu_empty]
  · rw [hmu]
    exact hemb

/-! ## §3 结构层：`ρS k` 的读数（测度、无同洞双真、嵌入） -/

/-- `ρS k` 取 `some true` 只可能是「多余鸽子的专属洞」（写成 `h + 1 = p`，
    避免 Nat 截断减法在后续 `omega` 里丢信息）。 -/
theorem ρS_true_inv {k p h : ℕ} (hv : ρS k (phpVar p h) = some true) :
    k < p ∧ h + 1 = p := by
  have hk : ¬ p ≤ k := by
    intro hp
    have hval : ρS k (phpVar p h) = (if h < k then none else some false) := by
      simp [ρS, phpVar, PvsNP.HakenStructRestrict.mem_Pset.mpr hp,
        PvsNP.HakenStructRestrict.mem_Hset]
    rw [hval] at hv
    split_ifs at hv
    all_goals simp at hv
  have hval : ρS k (phpVar p h) = (if h = p - 1 then some true else some false) := by
    simp [ρS, phpVar, PvsNP.HakenStructRestrict.mem_Pset, hk]
  rw [hval] at hv
  by_cases he : h = p - 1
  · exact ⟨by omega, by omega⟩
  · simp [he] at hv

/-- **`ρS k` 无同洞双真**（`php` 盒子里）。 -/
theorem noDoubleTrue_ρS {n k : ℕ} (_hkn : k ≤ n) : noDoubleTrue n (ρS k) := by
  intro h _ p q _ _ hv1 hv2
  obtain ⟨-, he1⟩ := ρS_true_inv hv1
  obtain ⟨-, he2⟩ := ρS_true_inv hv2
  omega

/-- **`μ (ρS k) = k + 1`**：存活的恰是前 `k+1` 只鸽子（`p ≤ k`）。 -/
theorem mu_ρS {n k : ℕ} (hkn : k ≤ n) : mu n (ρS k) = k + 1 := by
  unfold mu
  have halive : alive n (ρS k) = Finset.range (k + 1) := by
    ext p
    rw [mem_alive, Finset.mem_range]
    constructor
    · rintro ⟨hp, hnp⟩
      by_contra hpk
      have hkp : k < p := by omega
      exact hnp ⟨p - 1, by omega, ρS_extra_true hkp⟩
    · intro hpk
      have hpk' : p ≤ k := by omega
      refine ⟨by omega, ?_⟩
      rintro ⟨h, hh, hv⟩
      rcases Nat.lt_or_ge h k with hlt | hge
      · rw [ρS_mem hpk' hlt] at hv
        simp at hv
      · rw [ρS_mem_ge hpk' hge] at hv
        simp at hv
  rw [halive, Finset.card_range]

/-- **残差嵌入 `php k`**：结构限制的直接结果（`2 ≤ k ≤ n`）。 -/
theorem embedsPhp_ρS {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    EmbedsPhp n k (ρS k) :=
  php_k_embeds hk2 hkn

/-! ## §4 归纳链：`lvl n t = ρS (n - t)`，从 `μ = n+1` 逐层降 1 -/

/-- 第 `t` 层结构限制：留 `n-t+1` 只鸽子、`n-t` 个洞。`t = 0` 是空限制。 -/
def lvl (n t : ℕ) : Partial := ρS (n - t)

/-- 每层的测度读数：`μ (lvl n t) = (n-t)+1`。 -/
theorem lvl_mu {n t : ℕ} (ht : t ≤ n) : mu n (lvl n t) = (n - t) + 1 :=
  mu_ρS (by omega)

/-- **归纳主引理（链是造出来的）**：从 `μ = n+1` 出发，
    * 每一步 `lvl t → lvl (t+1)` 都满足 `GoodStep2`（μ 恰降 1）；
    * `t ≤ n` 时 `μ (lvl t) = n+1-t`；
    * 限制到 `k` 层：`μ = k+1`、残差嵌入 `php k`；
    * 每一层的限制都不增规模。
    `n-k` 步到 `μ = k+1`（`php k` 有 `k+1` 只鸽子）；`n+1-k` 步到 `μ = k`
    的字面形状见 `iterate_to_mu_k`。 -/
theorem iterate_to_k (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    mu n (lvl n 0) = n + 1 ∧
    (∀ t, t < n - k → GoodStep2 n (lvl n t) (lvl n (t + 1))) ∧
    (∀ t, t ≤ n → mu n (lvl n t) = n + 1 - t) ∧
    mu n (lvl n (n - k)) = k + 1 ∧
    EmbedsPhp n k (lvl n (n - k)) ∧
    (∀ t, SizeNonIncreasing (lvl n t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun t => sizeNonIncreasing_all (lvl n t)⟩
  · show mu n (ρS (n - 0)) = n + 1
    rw [Nat.sub_zero, mu_ρS (le_refl n)]
  · intro t ht
    have ht1 : t + 1 ≤ n := by omega
    have htle : t ≤ n := by omega
    have hmu_t : mu n (lvl n t) = n + 1 - t := by
      rw [lvl_mu htle]; omega
    have hmu_t1 : mu n (lvl n (t + 1)) = n - t := by
      rw [lvl_mu ht1]; omega
    refine ⟨?_, ?_, ?_, sizeNonIncreasing_all (lvl n (t + 1))⟩
    · rw [hmu_t1, hmu_t]; omega
    · show noDoubleTrue n (ρS (n - (t + 1)))
      exact noDoubleTrue_ρS (by omega)
    · rw [hmu_t1]
      have he : n - (t + 1) = n - t - 1 := by omega
      show EmbedsPhp n (n - t - 1) (ρS (n - (t + 1)))
      rw [he]
      exact embedsPhp_ρS (by omega) (by omega)
  · intro t ht
    rw [lvl_mu ht]; omega
  · have h1 : mu n (lvl n (n - k)) = (n - (n - k)) + 1 := lvl_mu (by omega)
    omega
  · have he : n - (n - k) = k := by omega
    show EmbedsPhp n k (ρS (n - (n - k)))
    rw [he]
    exact embedsPhp_ρS hk2 hkn

/-- **任务书的字面形状**：`n+1-k` 步后 `μ = k`、残差嵌入 `php (k-1)`。
    与主引理差一层：`php j` 有 `j+1` 只鸽子，`μ = j+1` ⇔ 层级 `j`。 -/
theorem iterate_to_mu_k (n k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    mu n (lvl n 0) = n + 1 ∧
    (∀ t, t < n + 1 - k → GoodStep2 n (lvl n t) (lvl n (t + 1))) ∧
    mu n (lvl n (n + 1 - k)) = k ∧
    EmbedsPhp n (k - 1) (lvl n (n + 1 - k)) := by
  obtain ⟨h0, hstep, -, hmu, hemb, -⟩ := iterate_to_k n (k - 1) (by omega) (by omega)
  have he : n - (k - 1) = n + 1 - k := by omega
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro t ht
    exact hstep t (by omega)
  · have h := hmu
    rw [he] at h
    rw [h]
    omega
  · have h := hemb
    rw [show n + 1 - k = n - (k - 1) by omega]
    exact h

/-! ## §5 接线：反驳 → 限制 → 宽度 ≥ k → 规模不增 -/

/-- **接线（主结果，无条件）**：任何 `php n` 的反驳 `π`，限制到 `k` 层后
    1. 仍是残差公式 `restrictCNF (ρS k) (php n)` 的 W 反驳；
    2. 残差逐字包含 `php k`；
    3. 限制后的证明宽度 `≥ k`（`HakenStructWidth.struct_width_ge_k`）；
    4. 限制后的证明规模 `≤ proofSize π`。
    注意方向：残差 ⊇ `php k`，所以 (1) 不是「`php k` 的反驳」；宽下界是对残差直接证的。 -/
theorem restrict_to_k (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {π : ResProof} (href : IsRefutation π (php n)) :
    IsRefutationW (restrictProofW (ρS k) (annotate π)) (restrictCNF (ρS k) (php n)) ∧
    EmbedsPhp n k (ρS k) ∧
    k ≤ proofWidthW (restrictProofW (ρS k) (annotate π)) ∧
    proofSizeW (restrictProofW (ρS k) (annotate π)) ≤ proofSize π := by
  have hrefW : IsRefutationW (restrictProofW (ρS k) (annotate π))
      (restrictCNF (ρS k) (php n)) :=
    restriction_of_refutationW (annotate_isRefutation href)
  refine ⟨hrefW, embedsPhp_ρS hk2 hkn, ?_, ?_⟩
  · exact PvsNP.HakenStructWidth.struct_width_ge_k (by omega) hkn hrefW
  · exact le_trans (proofSizeW_restrictProofW_le _ _) (le_of_eq (proofSizeW_annotate π))

/-- **链尾版本**：把 §5 主结果搬到 `iterate_to_k` 的终点 `lvl n (n-k)` 上。 -/
theorem restrict_to_final (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {π : ResProof} (href : IsRefutation π (php n)) :
    mu n (lvl n (n - k)) = k + 1 ∧
    IsRefutationW (restrictProofW (lvl n (n - k)) (annotate π))
      (restrictCNF (lvl n (n - k)) (php n)) ∧
    k ≤ proofWidthW (restrictProofW (lvl n (n - k)) (annotate π)) ∧
    proofSizeW (restrictProofW (lvl n (n - k)) (annotate π)) ≤ proofSize π := by
  have he : n - (n - k) = k := by omega
  obtain ⟨-, -, hw, hs⟩ := restrict_to_k n k hk2 hkn href
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : mu n (lvl n (n - k)) = (n - (n - k)) + 1 := lvl_mu (by omega)
    omega
  · simpa [lvl, he] using (restrict_to_k n k hk2 hkn href).1
  · simpa [lvl, he] using hw
  · simpa [lvl, he] using hs

/-! ## §6 诚实账：size 下界还缺的那一条（只陈述形状，不证明） -/

/-- **缺口（`BadCountGap`）**：`HakenIterate.size_lower_of_iteration` 要的三条计数假设，
    对**同一个**结构限制族 `ρf : ι → Partial` 同时成立：
    * `hB`：每条子句的 `wideSet k` 基数 ≤ `B`；
    * `hdrop`：全族 μ 都低于空限制（`< n+1`）；
    * `hnotbad`：`¬ BadBound`（坏集不满，即存在好限制）。
    仓库现状：`HakenWideSetCount.hB_wideSet` 只算全族 `rhoOf`、阈值 `W = n`；
    这里要结构族、阈值 `W = k`。两者不是同一个 `ι`，故这条链没合上。
    （`HakenBadBoundCore.BadBound2` 把谓词换成「恰降 1」，可它只给接口，没证坏界；
    定量计数仍缺。）
    本文件**不证明**它，也不从它推无条件结论；只是把缺口的签名钉死。 -/
def BadCountGap (n k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρf : ι → Partial) (π : ResProof) (B : ℕ) : Prop :=
  (∀ c ∈ clausesOf π, (wideSet k ρf c).card ≤ B) ∧
  (∀ i : ι, mu n (ρf i) < mu n (fun _ => none)) ∧
  ¬ PvsNP.HakenIterate.BadBound n (fun _ => none) k π ρf

/-- **照抄 `HakenIterate` 的主定理**：把所有计数假设显式留在签名里。
    这不是新结论，只是把「还缺什么」摆到台面上——`BadCountGap` 本身没有证明。 -/
theorem size_lower_of_badCountGap {ι : Type} [Fintype ι] [DecidableEq ι]
    {n k t B : ℕ} {ρf : ι → Partial} {π : ResProof}
    (href : IsRefutation π (php n))
    (hB : ∀ c ∈ clausesOf π, (wideSet k ρf c).card ≤ B)
    (hdrop : ∀ i : ι, mu n (ρf i) < mu n (fun _ => none))
    (hcard : 4 * B * 2 ^ t ≤ Fintype.card ι)
    (hpos : 0 < B)
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n (fun _ => none) k π ρf) :
    2 ^ t ≤ proofSize π :=
  PvsNP.HakenIterate.size_lower_of_iteration n (fun _ => none) k (php n) π ρf
    href hdrop hB hcard hpos hnotbad

/-! ## §7 机检读数（数字，不是证明） -/

-- 层级测度：`ρS 4` 在 `n = 8` 上 `μ = 5`（留 5 只鸽子、4 个洞）
#eval mu 8 (ρS 4)
-- 空限制 `lvl 8 0 = ρS 8` 的 `μ`：应为 9
#eval mu 8 (lvl 8 0)
-- 连降两层：`ρS 8 → ρS 7 → ρS 6`，μ 应为 9 → 8 → 7
#eval (mu 8 (lvl 8 1), mu 8 (lvl 8 2))
-- 残差条数对照：`php 8` 原公式 vs `ρS 4` 的残差 vs `php 4`
#eval ((php 8).length, (restrictCNF (ρS 4) (php 8)).length, (php 4).length)

/-- `n = 8, k = 4`：链的两步都是 `GoodStep2`（非空真见证，`decide` 不了 `Prop`，
    故走 `iterate_to_k` 的证明；这里只把实例摆出来）。 -/
example : GoodStep2 8 (lvl 8 0) (lvl 8 1) :=
  (iterate_to_k 8 4 (by norm_num) (by norm_num)).2.1 0 (by norm_num)

/-- `n = 8, k = 4`：限制到 4 层的接线实例（宽 ≥ 4）。 -/
example {π : ResProof} (h : IsRefutation π (php 8)) :
    4 ≤ proofWidthW (restrictProofW (ρS 4) (annotate π)) :=
  (restrict_to_k 8 4 (by norm_num) (by norm_num) h).2.2.1

/-! **缺口签名复校**：`BadCountGap` 是个 `Prop`（未证），`size_lower_of_badCountGap`
    只把它拆成三条显式假设。`#check` 输出即缺口的准确形状。 -/
#check @BadCountGap
#check @size_lower_of_badCountGap
-- 下面这行**故意注释掉**：缺口没有证明，不许拿它当结论。
-- #check @PvsNP.HakenMain

end PvsNP.HakenInductionNew
