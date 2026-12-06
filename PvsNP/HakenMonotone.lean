/-
  PvsNP/HakenMonotone.lean — 用结构等式把规模下界**沿着鸽子塔搬上去**

  ## 这一份补的是什么

  `HakenStructureProof` 证了逐字等式

      restrictCNF (ρS k) (php n) = php k        (k ≤ n)

  意思是：把 `php n` 的鸽子 `p > k` 全部钉死、洞 `h ≥ k` 全部钉死之后，剩下的公式**就是**
  小一号的 `php k`，不是「包含」、不是「同构」，是列表逐字相等。

  有了这条等式，`RestrictionLemma_W`（W 口径的限制引理，`PvsNP.RestrictRefutation`）立刻
  给一条**免费**的搬运：`php n` 的任何反驳一限制，就变成 `php k` 的反驳，且规模不增
  （`proofSizeW_restrictProofW_le`）。于是「`php k` 的规模下界」自动是「`php n` 的规模下界」——
  **一层钉死，整座塔都压住**。

  ## 三个口径（本文件全部机检）

  1. **`RefutableWithin φ s`**：存在一条规模 `≤ s` 的 W 反驳（纯存在量，不引 `ℕ` 上的
     `sInf` —— 因为 `ℕ` 的 `sInf ∅ = 0` 会把「不可反驳」误当「规模 0」，让单调性在空集
     那一支假掉）。

  2. **`minRefSize φ : WithTop ℕ`（即 `ℕ∞`）**：最小 W 反驳规模，`⊤` = 不可反驳。
     用 `ℕ∞` 而不是 `ℕ` 正是为了让 §3 的单调性**无条件**成立：`Set.sInf_le_sInf`
     对 `A ⊆ B` 给 `sInf B ≤ sInf A`，空集那支 `sInf ∅ = ⊤` 自然吃满，不需要额外假设。

  3. **普通口径**（`IsRefutation` / `proofSize`）：`HakenBWAssembly.restricted_refutation_and_size`
     把限制引理接力到普通证明，§5 再把它和 `minRefSize` 接成一条可消费的定理
     ——`BadCountGap.no_threshold_at_Wk` 那样「吃 `IsRefutation π (php n)`、吐
     `t ≤ proofSize π`」的形状。

  ## 诚实边界（重要）

  搬运**保持指数不动**：`2^(k/20) ≤ minRefSize (php k)` 搬到 `php n` 上仍是 `2^(k/20)`，
  不会自己涨成 `2^(n/20)`。所以「顶层 `2^(n/20)` 下界」依然只能在 `k = n` 那层拿到。
  这条推论真正买到的是两件事：

  * **塔是单调的**：`minRefSize (php 1) ≤ minRefSize (php 2) ≤ …`，任何一层闭合，
    它上面所有层都自动不低于它（`level_floors_tower`）；
  * **多项式强度的目标只需一层**：要压过任意固定多项式 `n^c`，只需在
    `k ≈ 20·c·log n` 那一层拿到 `2^(k/20)`，再沿塔搬上去——不必在顶层 `n` 那层
    和退化的计数硬碰（见 §7 与 `HakenBadCountGap.no_threshold_at_Wk`）。

  口径：`php` 沿用 `PHP.lean`；`ρS` / `restrictCNF_ρS_eq_php` 沿用 `HakenStructureProof`；
  `IsRefutationW` / `proofSizeW` / `restrictProofW` / `restriction_of_refutationW` /
  `proofSizeW_restrictProofW_le` 沿用 `RestrictRefutation`；
  `restricted_refutation_and_size` 沿用 `HakenBWAssembly`。
  零 `sorry` / 零 `admit` / 零新增 `axiom`；只写本文件。
-/
import PvsNP.HakenStructureProof
import PvsNP.HakenBWAssembly
import PvsNP.HakenResidualInv

set_option linter.unusedVariables false

namespace PvsNP.HakenMonotone

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.RestrictRefutation (WStep IsRefutationW proofSizeW restrictProofW annotate)
open PvsNP.ResolutionRestriction (Assignment restrictCNF)
open PvsNP.HakenStructRestrict (ρS)

/-! ## §0 `minRefSize`：W 口径的最小反驳规模（值在 `ℕ∞`） -/

/-- **规模 ≤ `s` 可反驳**：存在一条 W 反驳，符号数 `≤ s`。纯存在量口径，不碰 `sInf`。 -/
def RefutableWithin (φ : CNF) (s : ℕ) : Prop :=
  ∃ π : List WStep, IsRefutationW π φ ∧ proofSizeW π ≤ s

/-- **最小 W 反驳规模**，取值 `ℕ∞ = WithTop ℕ`。
    集合是「能被 `≤ s` 的某条反驳盖住的所有 `s`」；`sInf` 即最小可达规模。
    `⊤` 表示「根本不可反驳」（集合为空）。

    为什么不用 `ℕ`：`(sInf : Set ℕ → ℕ) ∅ = 0`，会把「不可反驳」读成「规模 0」，
    于是 `php k ≤ php n` 的单调性在「`php n` 不可反驳」那一支直接为假。`ℕ∞` 的
    `sInf ∅ = ⊤`、`⊤` 又是最大元，单调性便无需任何非空假设。 -/
noncomputable def minRefSize (φ : CNF) : WithTop ℕ :=
  sInf {s : WithTop ℕ | ∃ π : List WStep, IsRefutationW π φ ∧ (proofSizeW π : WithTop ℕ) ≤ s}

/-- **成员给上界**：`minRefSize φ` 不超过任何一条反驳的符号数。 -/
theorem minRefSize_le_size {φ : CNF} {π : List WStep} (hπ : IsRefutationW π φ) :
    minRefSize φ ≤ (proofSizeW π : WithTop ℕ) := by
  unfold minRefSize
  exact sInf_le ⟨π, hπ, le_rfl⟩

/-- **反向解读**：`minRefSize φ ≤ ↑s`（`s : ℕ`）就**真的存在**一条 `≤ s` 的反驳。
    证明要点：`sInf ∅ = ⊤` 不可能 `≤ ↑s`，故集合非空；非空时 `csInf_mem` 给出
    `sInf` 本身是集合里的元素，即某条反驳的规模。 -/
theorem refutableWithin_of_minRefSize_le {φ : CNF} {s : ℕ}
    (h : minRefSize φ ≤ ((s : ℕ) : WithTop ℕ)) : RefutableWithin φ s := by
  unfold minRefSize at h
  set A : Set (WithTop ℕ) :=
    {s | ∃ π : List WStep, IsRefutationW π φ ∧ (proofSizeW π : WithTop ℕ) ≤ s} with hA
  have hne : A.Nonempty := by
    rcases Set.eq_empty_or_nonempty A with he | hne
    · rw [he, sInf_empty] at h
      exact absurd h (WithTop.not_top_le_coe s)
    · exact hne
  obtain ⟨π, hπ, hle⟩ := csInf_mem hne
  exact ⟨π, hπ, WithTop.coe_le_coe.mp (le_trans hle h)⟩

/-! ## §1 核心搬运：`php n` 的反驳限制成 `php k` 的反驳，规模不增

只用两件：`restriction_of_refutationW`（限制保持反驳）与
`proofSizeW_restrictProofW_le`（限制不增符号数），中间一次改写用结构等式
`restrictCNF (ρS k) (php n) = php k`。 -/

/-- **存在量搬运**：`php n` 有规模 `≤ s` 的反驳 ⟹ `php k` 也有（`k ≤ n`）。
    见证是 `π ↦ restrictProofW (ρS k) π`。 -/
theorem refutableWithin_transfer {k n : ℕ} (hkn : k ≤ n) {s : ℕ}
    (h : RefutableWithin (php n) s) : RefutableWithin (php k) s := by
  obtain ⟨π, hπ, hsz⟩ := h
  refine ⟨restrictProofW (ρS k) π, ?_, ?_⟩
  · have h1 : IsRefutationW (restrictProofW (ρS k) π) (restrictCNF (ρS k) (php n)) :=
      PvsNP.RestrictRefutation.restriction_of_refutationW hπ
    rwa [PvsNP.HakenStructureProof.restrictCNF_ρS_eq_php hkn] at h1
  · exact le_trans (PvsNP.RestrictRefutation.proofSizeW_restrictProofW_le (ρS k) π) hsz

/-- **数值搬运（W 口径）**：`php k` 的每条 W 反驳都 `≥ t` ⟹ `php n` 的每条 W 反驳都 `≥ t`
    （`k ≤ n`）。这就是 BW 归纳要的「下界沿塔上搬」。 -/
theorem w_lower_bound_transfers {k n t : ℕ} (hkn : k ≤ n)
    (hk : ∀ πw : List WStep, IsRefutationW πw (php k) → t ≤ proofSizeW πw) :
    ∀ πw : List WStep, IsRefutationW πw (php n) → t ≤ proofSizeW πw := by
  intro πw hπw
  have hσ : IsRefutationW (restrictProofW (ρS k) πw) (php k) := by
    have h1 : IsRefutationW (restrictProofW (ρS k) πw) (restrictCNF (ρS k) (php n)) :=
      PvsNP.RestrictRefutation.restriction_of_refutationW hπw
    rwa [PvsNP.HakenStructureProof.restrictCNF_ρS_eq_php hkn] at h1
  have hle : proofSizeW (restrictProofW (ρS k) πw) ≤ proofSizeW πw :=
    PvsNP.RestrictRefutation.proofSizeW_restrictProofW_le (ρS k) πw
  exact le_trans (hk _ hσ) hle

/-! ## §2 `minRefSize` 的单调性（`ℕ∞` 里无条件成立） -/

/-- **集合包含 ⟹ `sInf` 反向**：把 `ψ` 的「可反驳规模」全体塞进 `φ` 的全体里，
    则 `minRefSize φ ≤ minRefSize ψ`。直接是 `Set.sInf_le_sInf`。 -/
theorem minRefSize_mono_of_subset {φ ψ : CNF}
    (h : ∀ s : WithTop ℕ,
      (∃ π : List WStep, IsRefutationW π ψ ∧ (proofSizeW π : WithTop ℕ) ≤ s) →
      (∃ π : List WStep, IsRefutationW π φ ∧ (proofSizeW π : WithTop ℕ) ≤ s)) :
    minRefSize φ ≤ minRefSize ψ := by
  unfold minRefSize
  exact sInf_le_sInf h

/-- **主引理 `phpSize_mono`**：`k ≤ n ⟹ minRefSize (php k) ≤ minRefSize (php n)`。
    直觉：`php n` 能压到 `s`，则限制后 `php k` 也能压到 `s`；故 `php n` 的可达规模集
    含于 `php k` 的，`sInf` 取反。 -/
theorem phpSize_mono {k n : ℕ} (hkn : k ≤ n) :
    minRefSize (php k) ≤ minRefSize (php n) := by
  refine minRefSize_mono_of_subset ?_
  intro s hs
  obtain ⟨π, hπ, hsz⟩ := hs
  refine ⟨restrictProofW (ρS k) π, ?_, ?_⟩
  · have h1 : IsRefutationW (restrictProofW (ρS k) π) (restrictCNF (ρS k) (php n)) :=
      PvsNP.RestrictRefutation.restriction_of_refutationW hπ
    rwa [PvsNP.HakenStructureProof.restrictCNF_ρS_eq_php hkn] at h1
  · exact le_trans (Nat.cast_le.mpr
      (PvsNP.RestrictRefutation.proofSizeW_restrictProofW_le (ρS k) π)) hsz

/-- `minRefSize (php ·)` 沿自然序单调：塔是一根不减的柱子。 -/
theorem phpSize_mono_nat : ∀ a b : ℕ, a ≤ b → minRefSize (php a) ≤ minRefSize (php b) :=
  fun _ _ hab => phpSize_mono hab

/-! ## §3 推论：任意一层的指数下界，对整座塔成立

`2^(k/20) ≤ minRefSize (php k)` 与单调性复合，就得到同一个指数在所有 `n ≥ k` 的层上都成立。
注意指数**仍是 `k`**（搬运不改指数），这点在 §7 讲清楚。 -/

/-- **指数下界攀升**：`2^(k/20) ≤ minRefSize (php k)` ⟹ 对任意 `n ≥ k`，
    `2^(k/20) ≤ minRefSize (php n)`。即「任何一层闭合，上面全闭」。 -/
theorem php_exp_lower_bound_climbs {k n : ℕ} (hkn : k ≤ n)
    (h : ((2 ^ (k / 20) : ℕ) : WithTop ℕ) ≤ minRefSize (php k)) :
    ((2 ^ (k / 20) : ℕ) : WithTop ℕ) ≤ minRefSize (php n) :=
  le_trans h (phpSize_mono hkn)

/-- **一层钉死，整塔压住**（无量词版）：给定一层 `k` 的下界 `t`，它对其上所有层都是下界。 -/
theorem level_floors_tower {k t : ℕ}
    (h : ((t : ℕ) : WithTop ℕ) ≤ minRefSize (php k)) :
    ∀ n : ℕ, k ≤ n → ((t : ℕ) : WithTop ℕ) ≤ minRefSize (php n) :=
  fun _ hkn => le_trans h (phpSize_mono hkn)

/-! ## §4 从 `minRefSize` 读回「每条反驳都够大」（W 口径） -/

/-- **`minRefSize` 下界 = 每条 W 反驳的规模下界**。这是把 §3 的抽象下界变成
    「任何一个反驳都跑不掉」的具体口径。 -/
theorem w_lower_bound_of_minRefSize {φ : CNF} {t : ℕ}
    (h : ((t : ℕ) : WithTop ℕ) ≤ minRefSize φ) {π : List WStep}
    (hπ : IsRefutationW π φ) : t ≤ proofSizeW π := by
  have h1 : minRefSize φ ≤ (proofSizeW π : WithTop ℕ) := minRefSize_le_size hπ
  have h2 : ((t : ℕ) : WithTop ℕ) ≤ ((proofSizeW π : ℕ) : WithTop ℕ) := le_trans h h1
  exact WithTop.coe_le_coe.mp h2

/-! ## §5 普通口径：接到 `IsRefutation` / `proofSize`（`BadCountGap` 的消费形状）

`HakenBWAssembly.restricted_refutation_and_size` 已经机检：普通反驳 `π` 经 `ρ` 限制后
仍是 W 反驳、且 `proofSizeW ≤ proofSize`。这里把它和结构等式、`minRefSize` 串成一条：
**输入是 `IsRefutation π (php n)`，输出是 `t ≤ proofSize π`**——正是 `HakenBadCountGap`
里 `href : IsRefutation π (php n)` 那种前提能直接喂的形状。 -/

/-- **普通口径搬运**：`php k` 的每条 W 反驳都 `≥ t` ⟹ `php n` 的每条普通反驳都 `≥ t`。 -/
theorem ordinary_lower_bound_transfers {k n t : ℕ} (hkn : k ≤ n)
    (hk : ∀ πw : List WStep, IsRefutationW πw (php k) → t ≤ proofSizeW πw) :
    ∀ π : ResProof, IsRefutation π (php n) → t ≤ proofSize π := by
  intro π hπ
  obtain ⟨hW, hle⟩ :=
    PvsNP.HakenBWAssembly.restricted_refutation_and_size (ρ := ρS k) hπ
  rw [PvsNP.HakenStructureProof.restrictCNF_ρS_eq_php hkn] at hW
  exact le_trans (hk _ hW) hle

/-- **`minRefSize` ⟹ 普通反驳规模下界**（一条龙）：
    `2^(k/20) ≤ minRefSize (php k)`，则 `php n`（`n ≥ k`）的**每个普通反驳**都有
    `2^(k/20) ≤ proofSize π`。这是 §3 推论的可消费版。 -/
theorem php_ordinary_lower_bound_of_minRefSize {k n : ℕ} (hkn : k ≤ n) {t : ℕ}
    (h : ((t : ℕ) : WithTop ℕ) ≤ minRefSize (php k)) :
    ∀ π : ResProof, IsRefutation π (php n) → t ≤ proofSize π :=
  ordinary_lower_bound_transfers hkn (fun πw hπw => w_lower_bound_of_minRefSize h hπw)

/-! ## §6 `n = 8` 读数（数字，不是证明）

塔的骨架：`php 8`（297 句）经 `ρS 4` 逐字化成 `php 4`（45 句），再经 `ρS 2` 化成
`php 2`（9 句）。规模单调在数字上表现为 `minRefSize (php 2) ≤ minRefSize (php 4) ≤
minRefSize (php 8)`。注意 `2^(k/20)` 在 `k ≤ 19` 时恒为 `1`——这正是 §7 说的
「靠一层闭合压多项式，要挑 `k ≈ 20·c·log n` 的层」在数字上的影子。 -/

#eval (php 8).length
#eval (php 4).length
#eval (php 2).length
#eval (restrictCNF (ρS 4) (php 8)).length
#eval (restrictCNF (ρS 2) (php 4)).length
#eval (2 : ℕ) ^ (4 / 20)
#eval (2 : ℕ) ^ (8 / 20)

/-- `php 8` 恰 297 条子句（`2|php 8| = 9·66`）。 -/
example : (php 8).length = 297 := by
  have h := PvsNP.HakenStructureProof.php_length_twice 8
  norm_num at h
  omega

/-- `php 4` 恰 45 条（`2|php 4| = 5·18`）。 -/
example : (php 4).length = 45 := by
  have h := PvsNP.HakenStructureProof.php_length_twice 4
  norm_num at h
  omega

/-- 结构等式在 `n = 8, k = 4` 上的逐字实例：`php 8|ρS 4 = php 4`。 -/
example : restrictCNF (ρS 4) (php 8) = php 4 :=
  PvsNP.HakenStructureProof.restrictCNF_ρS_eq_php (by norm_num)

/-- 同上，`n = 4, k = 2`。 -/
example : restrictCNF (ρS 2) (php 4) = php 2 :=
  PvsNP.HakenStructureProof.restrictCNF_ρS_eq_php (by norm_num)

/-- 主引理在 `n = 8` 的读数：`minRefSize (php 4) ≤ minRefSize (php 8)`。 -/
example : minRefSize (php 4) ≤ minRefSize (php 8) := phpSize_mono (by norm_num)

/-- 三层的链：`minRefSize (php 2) ≤ minRefSize (php 8)`（两步搬运的复合）。 -/
example : minRefSize (php 2) ≤ minRefSize (php 8) :=
  le_trans (phpSize_mono (by norm_num : 2 ≤ 4)) (phpSize_mono (by norm_num : 4 ≤ 8))

/-- 指数推论在 `n = 8, k = 4` 的实例：`2^(4/20) = 1 ≤ minRefSize (php 4)`（前提）
    立即给出 `≤ minRefSize (php 8)`。 -/
example (h : ((2 ^ (4 / 20) : ℕ) : WithTop ℕ) ≤ minRefSize (php 4)) :
    ((2 ^ (4 / 20) : ℕ) : WithTop ℕ) ≤ minRefSize (php 8) :=
  php_exp_lower_bound_climbs (by norm_num) h

/-! ## §7 为什么这条推论正好补在 `BadCountGap` 的失败点上

`HakenBadCountGap.no_threshold_at_Wk` 的结论是：
在结构族 `ρFam`（`W = k`，即留在顶层）上，一步并集界**走不通**——
鸽句强迫坏集 `B ≥ C(n,k)^2`，而索引集只有 `|Idx n k| = C(n+1,k+1)·C(n,k)`，
比值 `ratio_identity` 给出的 `|ι|/B ≈ n(n+1)/(kw)` 压不住 `4·2^t`（`t ≥ 1`），
于是 `¬ (4·B·2^t ≤ |ι|)`。换句话说：**「在顶层用计数直接抠出指数下界」这条路，
在结构族上被证明是堵死的**，不是没做完，是真堵。

`phpSize_mono` 把义务换了个形状：
顶层（`n`）抠不出来不要紧，只要**任何一层** `k ≤ n` 上有
`2^(k/20) ≤ minRefSize (php k)`，整座塔（含顶层）都自动不低于它。
于是「必须在顶层一次性证明」变成「挑一层可做的证明」——而小层 `k` 上
结构族小、比值 `n/k` 可控，计数恰好不退化。要压过固定多项式 `n^c`，
取 `k ≈ 20·c·log n` 这一层即可：`2^(k/20) ≥ n^c`，再沿塔搬到 `n`。

一句话：**它把「顶层 ⇒ 全塔」的硬要求，换成「存在一层 ⇒ 全塔」的软口径；
失败点（顶层计数退化）被绕开，而不是被重复正面硬撞。**

（严格提醒：搬运保持指数，所以「`2^(n/20)` 在顶层成立」仍需 `k = n` 那层闭合；
本文件给的是塔的单调性与「单层充分」口径，不是无条件指数下界本身。） -/

end PvsNP.HakenMonotone
