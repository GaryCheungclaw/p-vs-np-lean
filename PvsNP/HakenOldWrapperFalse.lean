/-
  PvsNP/HakenOldWrapperFalse.lean — 旧 `HakenIterate` 包装的空真：在 Haken 域内也假

  ## 背景

  `HakenIterate.php_size_lower_conditional`（旧包装）的假设里有
  ```
  hwidth : ∀ (i : Fin (3^n)) (σ : List WStep),
             IsRefutationW σ (restrictCNF (ρ i) (php n)) → n ≤ proofWidthW σ
  ```
  `HakenWidthWFix` 已在 **n = 2** 给出机检反例（同洞双钉 ⇒ 残余含空句 ⇒
  `σ = []` 是 W 反驳、`proofWidthW [] = 0 < 2`），并由此说明 `hwidth` 不是
  `hdrop` 的推论。本文件把同一反例**搬到旧包装真正声称的域**
  `n = 4k, k ≥ 2`（即 `n ≥ 8`），证明它不是 n = 2 的边角特例。

  ## 结论（先看这里）

  1. `rhoTwo`：把鸽子 0、1 **都**钉进洞 0（其余变元不动），与 n 无关。
  2. 对一切 `n ≥ 1`：`[] ∈ restrictCNF rhoTwo (php n)`，故
     `IsRefutationW [] (restrictCNF rhoTwo (php n))`，且 `proofWidthW [] = 0`，
     于是 `¬ (n ≤ proofWidthW [])`。空句来自洞句 `¬(0,0) ∨ ¬(1,0)`：
     两端都被证伪（同为 `some true`），整句不被「满足」而过滤成空句。
  3. 对**任何**含下标 `i` 带 `ρ i = rhoTwo` 的限制族，
     旧包装的 `hwidth` 都**不能被满足**（`σ = []` 即反例）：
     `old_hwidth_false_of_index`。特别地，形状与旧包装一致的族
     `rhoFamily : Fin (3^n) → Partial`（恒为 `rhoTwo`）也推翻旧 `hwidth`
     （`php_wrapper_hwidth_false`）。
  4. 域内落点：`n = 4k, k ≥ 2` 时同时有 `[] ∈ 残余`、`IsRefutationW [] 残余`、
     `¬ (4k ≤ proofWidthW [])`、`8 ≤ 4k`（`counterexample_in_haken_domain`）。
  5. `n = 8`（`k = 2`）显式 `#eval` + 机检定理（`n8_empty_mem_decide` 等），
     并给出「不是 n = 2 特例」的存在命题（`not_special_to_n2`）。

  测度侧补一条：`mu_rhoTwo_lt` 证 `mu n rhoTwo < mu n (none)`，
  说明 `rhoTwo` 是**真实的一步限制**（μ 严格降），不是 `hdrop` 已排除的假赋值。

  ## 口径说明

  `rhoTwo` 只是「决定性计数」反例：它同时钉死两只鸽子、把洞 0 占满。
  Haken 的良基迭代要求「每步钉一只、μ 降 1」，而 `rhoTwo` 一步钉两只、
  μ 降 2；它仍然 μ 严格降（`mu_rhoTwo_lt`），所以它落在 W 口径允许的
  「任意部分赋值限制」范围里，只是不落在「每次只钉一只」的纯钉族里。
  空句已进残余这件事与钉几下无关，只取决于「同一洞上两只鸽子都被赋值」。

  零 `sorry` / 零 `admit` / 零新 `axiom`；只 import 三个既有文件，只写本文件。
-/
import PvsNP.HakenIterate
import PvsNP.HakenWidthWFix
import PvsNP.PHPRestriction

namespace PvsNP.HakenOldWrapperFalse

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionWidth (clauseWidth)
open PvsNP.ResolutionRestriction (restrictClause restrictCNF ClauseKilled mem_restrictCNF)
open PvsNP.RestrictRefutation (WStep IsRefutationW proofWidthW)

/-! ## §1 定义：鸽子 0、1 同钉洞 0 -/

/-- 与 n 无关的限制：把鸽子 0、1 **都** 钉进洞 0，其余变元不动。
    正因为它不看 n，n = 2 的反例可以原封不动搬到任意 n ≥ 1。 -/
def rhoTwo : PvsNP.Partial :=
  fun v => if v = phpVar 0 0 then some true
           else if v = phpVar 1 0 then some true else none

/-- `phpVar 0 0 ≠ phpVar 1 0`：由 `phpVar` 逐分量单射（0 ≠ 1）。 -/
theorem phpVar_zero_ne_one : phpVar 0 0 ≠ phpVar 1 0 := by
  intro h
  have := phpVar_inj h
  omega

theorem rhoTwo_zero : rhoTwo (phpVar 0 0) = some true := by
  simp [rhoTwo]

theorem rhoTwo_one : rhoTwo (phpVar 1 0) = some true := by
  have h : phpVar 1 0 ≠ phpVar 0 0 := Ne.symm phpVar_zero_ne_one
  simp [rhoTwo, h]

/-! ## §2 洞句 `¬(0,0) ∨ ¬(1,0)` 的三个命运：不被满足、缩成空句 -/

/-- 洞句在 `php n` 中（`n ≥ 1`：洞 0 存在，鸽子 0、1 都在 `range (n+1)` 里）。 -/
theorem holeClause_mem_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    holeClause 0 1 0 ∈ php n :=
  holeClause_mem_php (by omega) (by omega) (by norm_num) (by omega)

/-- 两个文字都被 `rhoTwo` 证伪，故整句**不被满足** ⇒ 不进「被杀」那一支。 -/
theorem not_clauseKilled_rhoTwo : ¬ ClauseKilled rhoTwo (holeClause 0 1 0) := by
  rintro ⟨l, hl, hv⟩
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · rw [rhoTwo_zero] at hv
    exact Bool.noConfusion (Option.some.inj hv)
  · rw [rhoTwo_one] at hv
    exact Bool.noConfusion (Option.some.inj hv)

/-- 两个文字都为 `some true`（非 `none`），`restrictClause` 把它们全滤掉 ⇒ **空句**。 -/
theorem restrictClause_rhoTwo_holeClause :
    restrictClause rhoTwo (holeClause 0 1 0) = [] := by
  simp [restrictClause, holeClause, rhoTwo_zero, rhoTwo_one]

/-! ## §3 空句进残余，于是空证明就是 W 反驳 -/

/-- **核心事实**：对一切 `n ≥ 1`，残余公式里出现空句。 -/
theorem emptyClause_mem_restrictCNF_rhoTwo {n : ℕ} (hn : 1 ≤ n) :
    [] ∈ restrictCNF rhoTwo (php n) := by
  refine (mem_restrictCNF rhoTwo (php n) []).mpr
    ⟨holeClause 0 1 0, holeClause_mem_of_one_le hn, not_clauseKilled_rhoTwo, ?_⟩
  exact restrictClause_rhoTwo_holeClause.symm

/-- 空句在公式里 ⇒ W 口径的**空证明** `[]` 就是反驳（`Or.inr` 那一支）。 -/
theorem empty_isRefutationW_rhoTwo {n : ℕ} (hn : 1 ≤ n) :
    IsRefutationW ([] : List WStep) (restrictCNF rhoTwo (php n)) :=
  ⟨trivial, Or.inr (emptyClause_mem_restrictCNF_rhoTwo hn)⟩

/-- 空证明宽度为 0。 -/
theorem proofWidthW_nil : proofWidthW ([] : List WStep) = 0 := rfl

/-- 因此旧 `hwidth` 右端的下界 `n ≤ proofWidthW []` 对任何 `n ≥ 1` 都为假。 -/
theorem not_n_le_proofWidthW_nil {n : ℕ} (hn : 1 ≤ n) :
    ¬ (n ≤ proofWidthW ([] : List WStep)) := by
  rw [proofWidthW_nil]; omega

/-! ## §4 `rhoTwo` 是真实的 μ-下降步（不是 `hdrop` 早排除的假赋值） -/

/-- `none` 赋值下 μ = n + 1（没有鸽子被钉）。 -/
theorem mu_none_eq (n : ℕ) :
    PvsNP.HakenMeasure.mu n (fun _ => (none : Option Bool)) = n + 1 := by
  have halive : PvsNP.HakenMeasure.alive n (fun _ => (none : Option Bool))
      = Finset.range (n + 1) := by
    unfold PvsNP.HakenMeasure.alive
    apply Finset.filter_true_of_mem
    intro p _
    rw [PvsNP.HakenMeasure.pinnedB_eq_false_iff]
    rintro ⟨h, _, hv⟩
    simp at hv
  unfold PvsNP.HakenMeasure.mu
  rw [halive, Finset.card_range]

/-- **`rhoTwo` 让 μ 严格下降**（鸽子 0 在洞 0 被钉 ⇒ 存活数 ≤ n < n+1）。 -/
theorem mu_rhoTwo_lt {n : ℕ} (hn : 1 ≤ n) :
    PvsNP.HakenMeasure.mu n rhoTwo
      < PvsNP.HakenMeasure.mu n (fun _ => (none : Option Bool)) := by
  have hpinned : PvsNP.HakenMeasure.pinned n rhoTwo 0 := ⟨0, hn, rhoTwo_zero⟩
  have hle : PvsNP.HakenMeasure.mu n rhoTwo ≤ n :=
    PvsNP.HakenMeasure.mu_le_of_pinned (by omega) hpinned
  rw [mu_none_eq n]
  omega

/-! ## §5 旧包装的 `hwidth` 在任何含 `rhoTwo` 的族上都假 -/

/-- **任何含 `rhoTwo` 的族都不满足旧 `hwidth`**：
    取族里那个 `ρ i = rhoTwo` 的下标，`σ = []` 即给出 `n ≤ 0`，矛盾。 -/
theorem old_hwidth_false_of_index {ι : Type} {n : ℕ} (hn : 1 ≤ n)
    (ρ : ι → PvsNP.Partial) (i : ι) (hρi : ρ i = rhoTwo) :
    ¬ (∀ (j : ι) (σ : List WStep),
        IsRefutationW σ (restrictCNF (ρ j) (php n)) → n ≤ proofWidthW σ) := by
  intro h
  have hinst : n ≤ proofWidthW ([] : List WStep) :=
    h i [] (by rw [hρi]; exact empty_isRefutationW_rhoTwo hn)
  exact not_n_le_proofWidthW_nil hn hinst

/-- 与旧包装同形状的族：`ι = Fin (3^n)`，恒取 `rhoTwo`。 -/
def rhoFamily (n : ℕ) : Fin (3 ^ n) → PvsNP.Partial := fun _ => rhoTwo

/-- `Fin (3^n)` 非空（`3^n ≥ 1`），用显式下标 `⟨0, _⟩` 避开 `NeZero` 实例。 -/
theorem three_pow_pos (n : ℕ) : 0 < 3 ^ n := pow_pos (by norm_num) n

/-- **旧包装 `php_size_lower_conditional` 的 `hwidth` 对本族不可满足**
    （域内 `n ≥ 1`，当然覆盖 `n = 4k, k ≥ 2`）。 -/
theorem php_wrapper_hwidth_false {n : ℕ} (hn : 1 ≤ n) :
    ¬ (∀ (i : Fin (3 ^ n)) (σ : List WStep),
        IsRefutationW σ (restrictCNF (rhoFamily n i) (php n)) → n ≤ proofWidthW σ) := by
  intro h
  have hproof : IsRefutationW ([] : List WStep)
      (restrictCNF (rhoFamily n ⟨0, three_pow_pos n⟩) (php n)) :=
    empty_isRefutationW_rhoTwo hn
  have hinst : n ≤ proofWidthW ([] : List WStep) := h ⟨0, three_pow_pos n⟩ [] hproof
  exact not_n_le_proofWidthW_nil hn hinst

/-! ## §6 域内落点：`n = 4k, k ≥ 2`（即 `n ≥ 8`） -/

/-- **域内反例（Haken 域）**：`n = 4k, k ≥ 2` 时
    空句进残余、空证明是 W 反驳、`¬ (n ≤ proofWidthW [])`，且 `n ≥ 8`。 -/
theorem counterexample_in_haken_domain (k : ℕ) (hk : 2 ≤ k) :
    [] ∈ restrictCNF rhoTwo (php (4 * k)) ∧
    IsRefutationW ([] : List WStep) (restrictCNF rhoTwo (php (4 * k))) ∧
    ¬ (4 * k ≤ proofWidthW ([] : List WStep)) ∧
    8 ≤ 4 * k := by
  have hn : 1 ≤ 4 * k := by omega
  exact ⟨emptyClause_mem_restrictCNF_rhoTwo hn,
         empty_isRefutationW_rhoTwo hn,
         not_n_le_proofWidthW_nil hn,
         by omega⟩

/-- **不是 n = 2 的特例**：存在一个 `n ≥ 8` 的实例同时具备三条反例性质。 -/
theorem not_special_to_n2 :
    ∃ n, 8 ≤ n ∧
      [] ∈ restrictCNF rhoTwo (php n) ∧
      IsRefutationW ([] : List WStep) (restrictCNF rhoTwo (php n)) ∧
      ¬ (n ≤ proofWidthW ([] : List WStep)) :=
  ⟨8, by norm_num,
   emptyClause_mem_restrictCNF_rhoTwo (by norm_num),
   empty_isRefutationW_rhoTwo (by norm_num),
   not_n_le_proofWidthW_nil (by norm_num)⟩

/-! ## §7 `n = 8` 的显式机检（`#eval` + `decide` 定理） -/

/-- `n = 8`：空句确实出现在残余里（直接对 `php 8` 计算）。 -/
theorem n8_empty_mem_decide : [] ∈ restrictCNF rhoTwo (php 8) := by decide

/-- `n = 8`：空证明就是 W 反驳（由上面的 `decide` 事实拼出）。 -/
theorem n8_empty_isRefutationW :
    IsRefutationW ([] : List WStep) (restrictCNF rhoTwo (php 8)) :=
  ⟨trivial, Or.inr n8_empty_mem_decide⟩

/-- `n = 8`：`¬ (8 ≤ proofWidthW [])`。 -/
theorem n8_not_le : ¬ (8 ≤ proofWidthW ([] : List WStep)) :=
  not_n_le_proofWidthW_nil (by norm_num)

-- `n = 8` 的数值读数（非证明）：残余里有没有空句、空证明宽度、μ 读数
#eval (decide ([] ∈ restrictCNF rhoTwo (php 8)),
       proofWidthW ([] : List WStep),
       PvsNP.HakenMeasure.mu 8 rhoTwo,
       PvsNP.HakenMeasure.mu 8 (fun _ => (none : Option Bool)))
-- `n = 12`（`k = 3`）：同一反例继续成立
#eval (decide ([] ∈ restrictCNF rhoTwo (php 12)),
       PvsNP.HakenMeasure.mu 12 rhoTwo)
-- `rhoTwo` 的 μ-下降：php 8 上 9 → 7（一步钉两只，降 2）
#eval (PvsNP.HakenMeasure.mu 8 (fun _ => (none : Option Bool)),
       PvsNP.HakenMeasure.mu 8 rhoTwo)

end PvsNP.HakenOldWrapperFalse
