/-
  PvsNP/HakenWideTail.lean — 补 `haken_bad_event_bound` 真正需要的二项尾界（不是生存估计）

  ## 为什么需要这个文件

  `HakenMeasure.wideSet W ρ c` 数的是「限制后子句 `c` 仍宽 ≥ W」的限制，即
  「`c` 的变元里至少 `W` 个读作 `none`」。`HakenSurvivalProof` 的修正版界
  `survCount v c ≤ 2^W·3^(v-W)` 数的是**另一个事件**（「`c` 里没有任何文字被满足」），
  两者互不包含（`HakenSurvivalImpact.wide_exceeds_corrected_bound` 机检 19 > 18）。
  要用修正版给 `hB` 是原理上不行的；对的工具是**二项尾计数**：

    |wideSet| = Σ_{j=0}^{cw-W} C(cw,j)·2^j·3^(v-cw),

  其中 `cw = clauseWidth c`、`j` = 子句里被赋值的变元数（`cw - j` 个未定 ⇒ 宽 `cw-j ≥ W`）。

  ## 本文件做什么

  1. `wideTerm` / `wideCount`：把上式定义成纯算术量（§1）；
  2. `wideCount_eq_mul_tail`：精确纤维分解
     `wideCount v cw W = 3^(v-cw) · tail cw W`，其中 `tail` 是 `HakenTailBound` 已有的
     二项尾和 `Σ_{m=W}^{cw} C(cw,m)·2^(cw-m)`（§2）；
  3. `wideCount_le_two_term` / `hB_tail`：接 `HakenTailBound.perClause` 的 `c = 19/20`
     常数，得 `wideCount v cw W · 20^W ≤ 3^v · 19^W`（§3）——这就是给
     `haken_bad_event_bound` 的 `hB` 供给的可用上界（有效 `B = 3^v·(19/20)^W`）；
  4. 接口 `hB_from_fiber`：把「`|wideSet| ≤ wideCount`（纤维桥）」翻译回
     `HakenMeasure` 的 `hB : ∀ c ∈ clausesOf π, |wideSet W ρ c| ≤ B` 形状（§4）；
  5. 读数（§5）：`v = cw = 3, W = 1` 时 `wideCount = 19`（= 仓库实测 `|wideSet|`），
     旧 `B = 2^1·3^2 = 18` 不够，新 `B ≥ 19`。

  ## 诚实条款

  * 本文件**不证** Haken size 下界，只交「正确事件（宽存活）的二项尾计数 + 常数对齐」。
  * 纤维桥 `|wideSet| ≤ wideCount v (clauseWidth c) W`（把真实限制族映到本计数模型）
    由消费方提供：`hB_from_fiber` 的形状即为此；本文件不重推限制族 `ρ` 的编码。
  * 零 `sorry` / 零 `admit` / 零新增 `axiom`；只读 import 既有文件，只写本文件。
-/
import PvsNP.HakenMeasure
import PvsNP.HakenSurvivalProof
import PvsNP.HakenTailBound

namespace PvsNP.HakenWideTail

open PvsNP.ProofAnalysis
open PvsNP.HakenMeasure (Partial clausesOf wideSet)
open PvsNP.ResolutionWidth (clauseWidth)
open PvsNP.HakenTailBound (term tail tail_le_two_term perClause)

/-! ## §1 定义：宽存活的二项尾计数 -/

/-- 单个「赋值数恰为 `j`」纤维的权重：从 `cw` 个变元里挑 `j` 个被赋值
    （`2^j` 种极性），其余 `v - cw` 个变元自由（各 `3` 选）。 -/
def wideTerm (v cw j : ℕ) : ℕ := cw.choose j * 2 ^ j * 3 ^ (v - cw)

/-- **宽计数**：`v` 个三值坐标的限制里，宽 `cw` 的子句限制后仍宽 `≥ W`
    （即 `cw` 个变元里至多 `cw - W` 个被赋值）的条数：

      `wideCount v cw W = Σ_{j=0}^{cw-W} C(cw,j)·2^j·3^(v-cw)`。

    约定 `W ≤ cw`（否则子句不够 `W` 宽，事件为空；见 §5 末尾说明）。 -/
def wideCount (v cw W : ℕ) : ℕ := ∑ j ∈ Finset.range (cw - W + 1), wideTerm v cw j

/-! ## §2 精确纤维分解：`wideCount = 3^(v-cw) · tail`

`HakenTailBound.tail cw W = Σ_{m=W}^{cw} C(cw,m)·2^(cw-m)`（`m` = 未定变元数）。
把 `j = cw - m` 代入即得本文件的 `wideCount`；这里用 `Finset.sum_range_reflect`
把和式反向，再用 `Nat.choose_symm` 对齐。 -/

/-- 内部和式（提出 `3^(v-cw)` 后）恰为 `tail cw W`。 -/
theorem inner_eq_tail (cw W : ℕ) (hW : W ≤ cw) :
    (∑ j ∈ Finset.range (cw - W + 1), cw.choose j * 2 ^ j) = tail cw W := by
  rw [PvsNP.HakenTailBound.tail]
  -- 反向和：Σ_j f(cw-W-j) = Σ_j f(j)
  have hreflect := Finset.sum_range_reflect
    (fun j => cw.choose j * 2 ^ j) (cw - W + 1)
  rw [← hreflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  unfold PvsNP.HakenTailBound.term
  -- 下标：cw - W + 1 - 1 - j = cw - W - j，且 cw - (W + j) = cw - W - j
  have hidx : cw - W + 1 - 1 - j = cw - W - j := by omega
  rw [hidx]
  have hWj : W + j ≤ cw := by omega
  have hexp : cw - (W + j) = cw - W - j := by omega
  rw [hexp]
  have hch : cw.choose (cw - W - j) = cw.choose (W + j) := by
    have h := Nat.choose_symm hWj
    rw [← Nat.sub_sub] at h
    exact h
  rw [hch]

/-- **精确纤维分解等式**：`wideCount v cw W = 3^(v-cw) · tail cw W`。 -/
theorem wideCount_eq_mul_tail (v cw W : ℕ) (hW : W ≤ cw) :
    wideCount v cw W = 3 ^ (v - cw) * tail cw W := by
  unfold wideCount wideTerm
  rw [← Finset.sum_mul]
  rw [inner_eq_tail cw W hW]
  exact Nat.mul_comm _ _

/-- 展开成显式求和（与 `wideCount` 定义逐字一致，方便核对读数）。 -/
theorem wideCount_eq_sum (v cw W : ℕ) :
    wideCount v cw W
      = ∑ j ∈ Finset.range (cw - W + 1), cw.choose j * 2 ^ j * 3 ^ (v - cw) := rfl

/-- **纤维和（按 `none` 集分层）**：每个「未定集」`S ⊆ Fin cw`（`W ≤ |S|`）贡献
    `2^(cw-|S|)` 种极性赋值，合计 `= tail cw W`。这是精确纤维分解的另一面。 -/
theorem sum_powerset_weight_eq_tail (cw W : ℕ) (hW : W ≤ cw) :
    (∑ S ∈ (Finset.univ : Finset (Fin cw)).powerset.filter (fun S => W ≤ S.card),
        2 ^ (cw - S.card)) = tail cw W := by
  rw [Finset.sum_filter]
  rw [Finset.sum_powerset_apply_card (f := fun k => if W ≤ k then 2 ^ (cw - k) else 0)]
  simp only [Finset.card_univ, Fintype.card_fin]
  trans ∑ m ∈ Finset.range (cw + 1), (if W ≤ m then term cw m else 0)
  · apply Finset.sum_congr rfl
    intro m _
    rw [show (if W ≤ m then term cw m else 0)
        = cw.choose m • (if W ≤ m then 2 ^ (cw - m) else 0) by
      by_cases h : W ≤ m
      · rw [if_pos h, if_pos h, nsmul_eq_mul]; rfl
      · rw [if_neg h, if_neg h, nsmul_eq_mul, Nat.mul_zero]]
  · exact PvsNP.HakenTailBound.sum_range_ite_eq_tail cw W hW

/-- **精确纤维分解等式（按未定集展开）**：`wideCount` = `3^(v-cw)` ×（未定集纤维和），
    其中每个未定集 `S` 有 `2^(cw-|S|)` 种极性。 -/
theorem wideCount_eq_fiberSum (v cw W : ℕ) (hW : W ≤ cw) :
    wideCount v cw W
      = 3 ^ (v - cw) *
          (∑ S ∈ (Finset.univ : Finset (Fin cw)).powerset.filter (fun S => W ≤ S.card),
              2 ^ (cw - S.card)) := by
  rw [wideCount_eq_mul_tail v cw W hW, sum_powerset_weight_eq_tail cw W hW]

/-! ## §3 二项尾上界与 `c = 19/20` 常数对齐

`HakenTailBound.tail_le_two_term`：`tail cw W ≤ 2·term cw W`（`W ≥ (cw-1)/2`）。
`HakenTailBound.perClause`：`2·term cw W·20^W ≤ 3^cw·19^W`。
把两者接到 `wideCount = 3^(v-cw)·tail` 上即得可用上界。

**公理口径**：`wideCount_le_two_term` 只用 `tail_le_two_term`（`#print axioms` 为
`propext / Classical.choice / Quot.sound` 三条）。`hB_tail` 按任务要求**只接**
`HakenTailBound.perClause`、不重证二项式界；`perClause` 的小 `W` 分支现已由内核
`decide` 收盘（`interval_cases … <;> decide`），故 `hB_tail` 只依赖标准三公理，
不再继承任何 `native_decide` 公理。本文件自身**不声明任何 `axiom`**。 -/

/-- **几何级数上界**：`wideCount ≤ 3^(v-cw)·(2·term cw W)`（`W ≤ cw ≤ 2W+1`）。 -/
theorem wideCount_le_two_term (v cw W : ℕ) (hW : W ≤ cw) (hcond : cw ≤ 2 * W + 1) :
    wideCount v cw W ≤ 3 ^ (v - cw) * (2 * term cw W) := by
  rw [wideCount_eq_mul_tail v cw W hW]
  exact Nat.mul_le_mul_left _ (tail_le_two_term hcond hW)

/-- **`hB_tail`（主上界）**：`wideCount v cw W · 20^W ≤ 3^v · 19^W`
    （`1 ≤ W ≤ cw ≤ 2W+1`、`cw ≤ v`）。有效 `B = 3^v·(19/20)^W`。 -/
theorem hB_tail (v cw W : ℕ) (hv : cw ≤ v) (hW1 : 1 ≤ W) (hW : W ≤ cw)
    (hcond : cw ≤ 2 * W + 1) :
    wideCount v cw W * 20 ^ W ≤ 3 ^ v * 19 ^ W := by
  have h1 := wideCount_le_two_term v cw W hW hcond
  calc wideCount v cw W * 20 ^ W
      ≤ (3 ^ (v - cw) * (2 * term cw W)) * 20 ^ W := Nat.mul_le_mul_right _ h1
    _ = 3 ^ (v - cw) * (2 * term cw W * 20 ^ W) := Nat.mul_assoc _ _ _
    _ ≤ 3 ^ (v - cw) * (3 ^ cw * 19 ^ W) :=
          Nat.mul_le_mul_left _ (perClause hW1 hW hcond)
    _ = 3 ^ v * 19 ^ W := by
          rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hv]

/-- **`3^(v-W)` 形状的上界**（任务书要求的形状）：
    `wideCount v cw W ≤ 3^(v-W)·(2·C(cw,W)·2^(cw-W))`（`W ≤ cw ≤ 2W+1`）。
    这里把 `3^(v-cw)` 放宽到 `3^(v-W)`（因 `W ≤ cw`），只需标准三公理。 -/
theorem hB_tail_pow (v cw W : ℕ) (hW : W ≤ cw) (hcond : cw ≤ 2 * W + 1) :
    wideCount v cw W ≤ 3 ^ (v - W) * (2 * cw.choose W * 2 ^ (cw - W)) := by
  have h1 := wideCount_le_two_term v cw W hW hcond
  have hle : 3 ^ (v - cw) ≤ 3 ^ (v - W) := Nat.pow_le_pow_right (by decide) (by omega)
  calc wideCount v cw W
      ≤ 3 ^ (v - cw) * (2 * term cw W) := h1
    _ = 3 ^ (v - cw) * (2 * cw.choose W * 2 ^ (cw - W)) := by
          unfold PvsNP.HakenTailBound.term; ring
    _ ≤ 3 ^ (v - W) * (2 * cw.choose W * 2 ^ (cw - W)) := Nat.mul_le_mul_right _ hle

/-- `3^(v-W)` 形状在 `v = cw = 3, W = 1` 的实例：`19 ≤ 9·24 = 216`。 -/
example : wideCount 3 3 1 ≤ 3 ^ (3 - 1) * (2 * Nat.choose 3 1 * 2 ^ (3 - 1)) :=
  hB_tail_pow 3 3 1 (by decide) (by decide)

/-! ## §4 接回 `HakenMeasure.haken_bad_event_bound` 的 `hB`

`haken_bad_event_bound` 需要 `hB : ∀ c ∈ clausesOf π, |wideSet W ρ c| ≤ B`。
本文件把「真实宽集 ≤ 二项尾计数」这一步交成接口假设 `hfiber`（纤维桥），
再把它并到统一的 `B` 上。 -/

/-- **`hB` 供给（接口）**：给定逐子句纤维桥 `|wideSet| ≤ wideCount` 与统一上界
    `wideCount ≤ B`，即得 `haken_bad_event_bound` 所需的 `hB`。 -/
theorem hB_from_fiber {ι : Type} [Fintype ι] (ρ : ι → Partial) (v W : ℕ)
    (π : ResProof) (B : ℕ)
    (hfiber : ∀ c ∈ clausesOf π, (wideSet W ρ c).card ≤ wideCount v (clauseWidth c) W)
    (hunif : ∀ c ∈ clausesOf π, wideCount v (clauseWidth c) W ≤ B) :
    ∀ c ∈ clausesOf π, (wideSet W ρ c).card ≤ B :=
  fun c hc => le_trans (hfiber c hc) (hunif c hc)

/-- **`hB` 供给（乘 `20^W` 形式）**：若每条子句宽都在 `[W, 2W+1]` 内、变量数 `≤ v`，
    则由 `hB_tail` 得统一（乘 `20^W` 后）界 `3^v·19^W`——
    这正是 `HakenTailBound` 做 union bound 时用的形状。 -/
theorem hB_from_fiber_tail {ι : Type} [Fintype ι] (ρ : ι → Partial) (v W : ℕ)
    (π : ResProof)
    (hfiber : ∀ c ∈ clausesOf π, (wideSet W ρ c).card ≤ wideCount v (clauseWidth c) W)
    (hW1 : 1 ≤ W)
    (hlo : ∀ c ∈ clausesOf π, W ≤ clauseWidth c)
    (hhi : ∀ c ∈ clausesOf π, clauseWidth c ≤ 2 * W + 1)
    (hv : ∀ c ∈ clausesOf π, clauseWidth c ≤ v) :
    ∀ c ∈ clausesOf π, (wideSet W ρ c).card * 20 ^ W ≤ 3 ^ v * 19 ^ W := by
  intro c hc
  calc (wideSet W ρ c).card * 20 ^ W
      ≤ wideCount v (clauseWidth c) W * 20 ^ W :=
          Nat.mul_le_mul_right _ (hfiber c hc)
    _ ≤ 3 ^ v * 19 ^ W := hB_tail v (clauseWidth c) W (hv c hc) hW1 (hlo c hc) (hhi c hc)

/-! ## §5 读数：`v = cw = 3, W = 1` 时 `wideCount = 19`

仓库 `HakenSurvivalImpact.wide_exceeds_corrected_bound` 实测 `|wideSet| = 19`
（反例 A：`v = 3`、宽 `3` 全正子句、`W = 1`）。本文件的计数给出同一个数：
`wideCount 3 3 1 = 1 + 6 + 12 = 19`。旧修正版界 `2^1·3^2 = 18` 不够，新 `B ≥ 19`。
（任务卡里把这条读数记作 `n = 8`；数值本身是 `v = 3` 的实例。） -/

/-- `W = 1`：`1 + 6 + 12 = 19`。 -/
theorem wideCount_three_three_one : wideCount 3 3 1 = 19 := by decide

/-- `W = 2`：`1 + 6 = 7`。 -/
theorem wideCount_three_three_two : wideCount 3 3 2 = 7 := by decide

/-- **旧界不够**：修正版在 `w = 1` 给的 `2^1·3^2 = 18` 严格小于真实宽计数 `19`
    （与 `HakenSurvivalImpact` 的 `19 > 18` 一致）。 -/
theorem old_bound_short :
    ¬ (wideCount 3 3 1 ≤ 2 ^ 1 * 3 ^ (3 - 1)) := by decide

/-- **新 `B` 的下界**：`wideCount 3 3 1 = 19`，故任何统一 `B` 必须 `≥ 19`。 -/
theorem new_B_at_least_nineteen :
    19 ≤ wideCount 3 3 1 ∧ ¬ (wideCount 3 3 1 ≤ 18) := by
  constructor <;> decide

/-- 交叉核对：`wideCount 3 3 1` 经 `wideCount_eq_mul_tail` 化为 `3^0 · tail 3 1`，
    而 `tail 3 1 = 19`。 -/
theorem wideCount_three_three_one_via_tail : tail 3 1 = 19 := by
  have h := wideCount_eq_mul_tail 3 3 1 (by decide)
  rw [wideCount_three_three_one] at h
  simpa using h.symm

/-- 三个纤维的逐项读数（`j` = 被赋值变元数）：`1, 6, 12`，合计 `19`。
    这正是「挑 `j` 个变元赋值（`C(3,j)`）× 每个 `2` 选极性」的展开。 -/
theorem wideTerm_three_three_readings :
    wideTerm 3 3 0 = 1 ∧ wideTerm 3 3 1 = 6 ∧ wideTerm 3 3 2 = 12 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `wideCount 3 3 1` 逐纤维相加：`1 + 6 + 12 = 19`。 -/
theorem wideCount_three_three_one_split :
    wideCount 3 3 1 = wideTerm 3 3 0 + wideTerm 3 3 1 + wideTerm 3 3 2 := by
  decide

/-! ## §6 变量数单调性（`v` 越大，宽集越大） -/

/-- `wideCount` 对 `v` 单调不降（固定 `cw, W`、`W ≤ cw`）：`3^(v-cw)` 随 `v` 不减。 -/
theorem wideCount_mono_v {v v' cw W : ℕ} (hW : W ≤ cw) (hvv' : v ≤ v') :
    wideCount v cw W ≤ wideCount v' cw W := by
  rw [wideCount_eq_mul_tail v cw W hW, wideCount_eq_mul_tail v' cw W hW]
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)
  omega

/-- 复述 `hB_tail` 在 `v = cw = 3, W = 1` 的实例：`19·20 = 380 ≤ 27·19 = 513`。
    这条 `example` 证明 `hB_tail` 的前提**不空真**、结论有真实内容。 -/
example : wideCount 3 3 1 * 20 ^ 1 ≤ 3 ^ 3 * 19 ^ 1 :=
  hB_tail 3 3 1 (by decide) (by decide) (by decide) (by decide)

/-- `v = 4, cw = 3, W = 1`：`1 + 6 + 12` 个纤维，每个乘 `3^(4-3)=3`，得 `57`。 -/
theorem wideCount_four_three_one : wideCount 4 3 1 = 57 := by decide

/-! ## §7 `#eval` 读数（与 `HakenSurvivalImpact` 对齐） -/

-- v=3,cw=3：W=1 → 19，W=2 → 7（与仓库实测 `|wideSet|` 19/7 一致）
#eval (wideCount 3 3 1, wideCount 3 3 2)
-- 旧修正版界：W=1 时 2^1·3^2 = 18 < 19（不够）
#eval (2 ^ 1 * 3 ^ (3 - 1), wideCount 3 3 1)
-- 自由变元翻倍：v=4,cw=3,W=1 → 19·3 = 57
#eval (wideCount 4 3 1, wideCount 3 3 1 * 3)

end PvsNP.HakenWideTail
