/-
  PvsNP/HakenWidthWFix.lean — 请求的「宽度下界移植到 W 口径」做不了（机检反例）；
  附诚实的「noDrop 计数」版主定理。

  ## 结论（先看这里）

  1. **请求的移植是假的。** `restrictCNF_width_geW`
     （`|hs| = k → IsRefutationW σ (restrictCNF ρ (php n)) → k ≤ proofWidthW σ`）
     的反例：n = 2，把鸽子 0 和 1 **都**钉进洞 0（同洞双钉）。于是洞句
     `¬(0,0) ∨ ¬(1,0)` 的两个文字在 ρ 下都为假、整句不被杀，`restrictClause`
     把两个已赋值文字都滤掉，得到空句 —— 空句进了残余公式。W 口径把
     `[] ∈ φ` 当作合法收尾（`IsRefutationW.Or.inr`），故空证明 `[]` 是 W 反驳，
     而 `proofWidthW [] = 0 < 1 = |hs|`。见 `width_port_false`。

  2. **同一反例否证旧包装的 `hwidth`。** 旧 `php_size_lower_conditional` 要
     `hwidth : ∀ i σ, IsRefutationW σ (restrictCNF (ρ i) (php n)) → n ≤ proofWidthW σ`。
     这里 n = 2、σ = `[]` 给出 `proofWidthW [] = 0`，所以 `2 ≤ 0` 为假：
     **`hwidth` 不是 `hdrop` 的推论**，包含该 ρ 的任何族都不满足它。
     ⚠️ 更正先前诊断：任务书里「钉一只 ⇒ `|hs| = n-1 < n` 所以与 `hwidth` 冲突」
     **不成立** —— `hwidth` 讲的是**反驳宽度**，而残余里存活鸽子的鸽子句仍是宽
     `n`（钉死那只的句子被删，其余鸽子句不缩），与 `|hs|` 无关。真正的漏洞是
     W 口径新增的自由（弱步 + 空句收尾），不是 `|hs|` 的数值。

  3. **n = 2、ι = Fin 9 上两个端点族都不满足旧/新参数（机检）：**
     * 「纯钉族」`ρpure`（每个限制只钉一只鸽子）：W = n-1 = 1 时每条鸽子句在
       **全部 9 个**限制下仍宽（宽 1 或 2，均 ≥ 1），`wideSet = 9 > 2 = 2^(n-1)`；
       W = n = 2 时 `wideSet = 6 > 4 = 2^n`。故 `hB` 在两种参数下都失效。
     * 「总赋值族」`ρall`（6 个变元全赋真）：每条子句限制后宽 0，坏集为空，
       `BadBound` 成立，故 `¬BadBound` 失效。
     两端都不满足，但**严格「hdrop + hB + |ι| = 3^n 联合不可满足」本文件没证，不假称**
     （一般 `ρ` 可赋假值，鸽笼计数只在纯钉族上直接成立）。与同日 `HakenVacuity.lean` 不矛盾：
     那边用 `π = phpOneProof` 给出 (a)+(b) 可满足的见证，但 `phpOneProof` 反驳的是 `php 1`
     而非 `php 2`。对**真正的** `php 2` 反驳（标准口径，第一步左父句必是鸽子句），
     `clausesOf π` 必含一条 `pigeonClause 2 p`；纯钉族使它在 W=1 时 9 个限制全宽、
     W=2 时 6 个限制仍宽，故 `hB` 必失效（`pure_family_hB_fails_for_refutation`）。

  4. **能给的正面结果：**
     (4a) 在「全 res 步」子族上移植成立（`restrictCNF_width_geW_of_annotate`）：
         说明障碍恰来自 W 口径比标准口径多出的两种自由（弱步 / `[] ∈ φ` 收尾），
         而不是计数本身。
     (b) 真正的计数版主定理 `size_lower_of_iteration_noDrop`：**不**把
         `noDropSet` 假设为空，只假设「至多 1/4 的限制 μ 不降」，用
         `haken_bad_event_bound_three` 的原始形态得 `2^t ≤ proofSize π`。
     (c) PHP 代入（W = n-1、B = 2^(n-1)、n = 4k、k ≥ 2）：
         `php_size_lower_noDrop : 2^(n/4) ≤ proofSize π`。

  零 `sorry` / 零 `admit` / 零新 `axiom`；只写本文件；只读 import 四个既有文件。
-/
import PvsNP.HakenIterate
import PvsNP.PHPRestrictBridge
import PvsNP.WStepElim
import PvsNP.RestrictRefutation

namespace PvsNP.HakenWidthWFix

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionWidth (clauseWidth stepWidth proofWidth)
open PvsNP.ResolutionRestriction
  (restrictClause restrictCNF ClauseKilled mem_restrictClause mem_restrictCNF)
open PvsNP.RestrictRefutation
  (WStep WKind IsRefutationW ValidFromW lastOutW proofWidthW annotate)
open PvsNP.PHPRestrictBridge (PinOnlyTrueOn hs)

/-! ## §1 请求的 W 移植：机检反例（同洞双钉 ⇒ 空句进残余） -/

/-- 把鸽子 0、1 都钉进洞 0。`μ` 从 3 降到 1，但同时把洞 0 的配对句两端都赋了值：
    它没被满足（两端都假），却过滤成了空句。 -/
def ρsame : PvsNP.Partial :=
  fun v => if v = phpVar 0 0 then some true
           else if v = phpVar 1 0 then some true else none

theorem rhoSame_mu :
    PvsNP.HakenMeasure.mu 2 ρsame
      < PvsNP.HakenMeasure.mu 2 (fun _ => (none : Option Bool)) := by
  decide

/-- 可用洞只剩 `[1]`：洞 0 已被占。 -/
theorem rhoSame_hs : (hs ρsame 2).length = 1 := by decide

/-- **核心机检事实**：残余公式里出现空句。 -/
theorem empty_clause_mem_residual : [] ∈ restrictCNF ρsame (php 2) := by decide

/-- 空句在公式里 ⇒ 空证明就是 W 反驳（`Or.inr` 那一支）。 -/
theorem empty_isRefutationW :
    IsRefutationW ([] : List WStep) (restrictCNF ρsame (php 2)) :=
  ⟨trivial, Or.inr empty_clause_mem_residual⟩

theorem proofWidthW_nil : proofWidthW ([] : List WStep) = 0 := rfl

/-- **任务书 §1 的移植是假的**（反例：n = 2、k = 1、σ = `[]`）。 -/
theorem width_port_false :
    ¬ (∀ (ρ : PvsNP.Partial) (n k : ℕ) (σ : List WStep),
        (hs ρ n).length = k →
        IsRefutationW σ (restrictCNF ρ (php n)) → k ≤ proofWidthW σ) := by
  intro h
  have hbad := h ρsame 2 1 [] rhoSame_hs empty_isRefutationW
  rw [proofWidthW_nil] at hbad
  omega

/-- **旧包装的 `hwidth` 也被同一反例否证**：一个 μ 严格降的限制，
    其残余已含空句，空证明宽度 0 < n = 2。 -/
theorem old_hwidth_false :
    ∃ (ρ : PvsNP.Partial) (σ : List WStep),
      PvsNP.HakenMeasure.mu 2 ρ
          < PvsNP.HakenMeasure.mu 2 (fun _ => (none : Option Bool)) ∧
      IsRefutationW σ (restrictCNF ρ (php 2)) ∧ ¬ (2 ≤ proofWidthW σ) :=
  ⟨ρsame, [], rhoSame_mu, empty_isRefutationW,
    by rw [proofWidthW_nil]; omega⟩

/-! ## §2 n = 2、ι = Fin 9 的两个端点族（机检 hB / ¬BadBound） -/

/-- 纯钉族：第 `i` 个限制把鸽子 `i % 3` 钉进洞 `(i / 3) % 2`，其余变元不动。 -/
def ρpure : Fin 9 → PvsNP.Partial :=
  fun i => PvsNP.HakenMeasure.pin (fun _ => (none : Option Bool))
    (i.val % 3) ((i.val / 3) % 2)

/-- 总赋值族：php 2 的 6 个变元全部赋真。 -/
def ρall : Fin 9 → PvsNP.Partial :=
  fun _ v => if v = phpVar 0 0 then some true
             else if v = phpVar 0 1 then some true
             else if v = phpVar 1 0 then some true
             else if v = phpVar 1 1 then some true
             else if v = phpVar 2 0 then some true
             else if v = phpVar 2 1 then some true else none

/-- 纯钉族：W = 1（新参数 n-1）时每条鸽子句在全部 9 个限制下仍宽（宽 1 或 2）。 -/
theorem pure_wide_W1 : ∀ p < 3,
    (PvsNP.HakenMeasure.wideSet 1 ρpure (pigeonClause 2 p)).card = 9 := by
  intro p hp; interval_cases p <;> decide

/-- 纯钉族：W = 2（旧参数 n）时宽 2 当且仅当该鸽子没被钉 ⇒ 9 - 3 = 6。 -/
theorem pure_wide_W2 : ∀ p < 3,
    (PvsNP.HakenMeasure.wideSet 2 ρpure (pigeonClause 2 p)).card = 6 := by
  intro p hp; interval_cases p <;> decide

/-- 新参数（W = 1、B = 2^(2-1) = 2）下 `hB` 在纯钉族上失效。 -/
theorem pure_family_hB_fails_new :
    ¬ (∀ c ∈ ([pigeonClause 2 0, pigeonClause 2 1, pigeonClause 2 2] : List Clause),
        (PvsNP.HakenMeasure.wideSet 1 ρpure c).card ≤ 2) := by
  decide

/-- 旧参数（W = 2、B = 2^2 = 4）下 `hB` 在纯钉族上同样失效。 -/
theorem pure_family_hB_fails_old :
    ¬ (∀ c ∈ ([pigeonClause 2 0, pigeonClause 2 1, pigeonClause 2 2] : List Clause),
        (PvsNP.HakenMeasure.wideSet 2 ρpure c).card ≤ 4) := by
  decide

-- 总赋值族：每条子句限制后宽 0，坏集只剩「μ 没降」；而 μ 全降 ⇒ 坏集为空
theorem total_badSet_empty :
    (PvsNP.HakenMeasure.badSet 2 (fun _ => (none : Option Bool)) 1 phpOneProof ρall).card
      = 0 := by
  decide

/-- 于是 `BadBound`（坏集严格小于全族）成立，`¬BadBound` 失效。 -/
theorem total_BadBound :
    PvsNP.HakenIterate.BadBound 2 (fun _ => (none : Option Bool)) 1 phpOneProof ρall := by
  unfold PvsNP.HakenIterate.BadBound
  decide

/-- **任何标准 `php 2` 反驳的 `clausesOf` 都含一条鸽子句**：第一步是 res 步，
    其左父句 ∈ `php 2` 且含正文字，故只能是鸽子句。 -/
theorem refutation_has_pigeon_clause {n : ℕ} {π : ResProof}
    (h : IsRefutation π (php n)) :
    ∃ p, p < n + 1 ∧ pigeonClause n p ∈ PvsNP.HakenMeasure.clausesOf π := by
  obtain ⟨hvalid, hlast⟩ := h
  cases π with
  | nil => simp [ResProof.lastOut] at hlast
  | cons s rest =>
      simp only [ValidFrom] at hvalid
      obtain ⟨hleg, hl, -, -⟩ := hvalid
      rcases PvsNP.ResolutionWidth.mem_php_cases hl with
        ⟨p, hp, hpe⟩ | ⟨a, b, hh, hab, hb, hhn, hpe⟩
      · exact ⟨p, hp, by rw [← hpe]; simp [PvsNP.HakenMeasure.clausesOf]⟩
      · have hpos := hleg.1
        rw [hpe] at hpos
        exact absurd hpos (by simp [holeClause])

/-- **纯钉族对真正的 `php 2` 反驳必违反 `hB`**：新参数（W=1, B=2）与旧参数（W=2, B=4）都失效。 -/
theorem pure_family_hB_fails_for_refutation {π : ResProof} (h : IsRefutation π (php 2)) :
    (¬ ∀ c ∈ PvsNP.HakenMeasure.clausesOf π,
        (PvsNP.HakenMeasure.wideSet 1 ρpure c).card ≤ 2) ∧
    (¬ ∀ c ∈ PvsNP.HakenMeasure.clausesOf π,
        (PvsNP.HakenMeasure.wideSet 2 ρpure c).card ≤ 4) := by
  obtain ⟨p, hp, hpc⟩ := refutation_has_pigeon_clause h
  constructor
  · intro hB; have hc := hB _ hpc; rw [pure_wide_W1 p hp] at hc; omega
  · intro hB; have hc := hB _ hpc; rw [pure_wide_W2 p hp] at hc; omega

/-! ## §3 能救的一半：全 `res` 子族上移植成立 -/

theorem proofWidthW_annotate (π : ResProof) :
    proofWidthW (annotate π) = proofWidth π := by
  simp [proofWidthW, annotate, proofWidth, List.map_map, Function.comp_def]

/-- **全 res 子族上的移植**：标准反驳标注成 W 证明后，`|hs|` 的宽度下界原样成立。
    这说明障碍确实来自弱步 / `[] ∈ φ` 收尾这两种 W 口径新增的自由。 -/
theorem restrictCNF_width_geW_of_annotate {ρ : PvsNP.Partial} {n k : ℕ}
    (hpin : PinOnlyTrueOn ρ n) (hk : (hs ρ n).length = k)
    {π : ResProof}
    (h : IsRefutation π (restrictCNF ρ (php n))) :
    k ≤ proofWidthW (annotate π) := by
  rw [proofWidthW_annotate]
  exact PvsNP.PHPRestrictBridge.restrictCNF_width_ge hpin hk h

/-! ## §4 诚实的计数版主定理：不把 `noDrop` 假设成空 -/

/-- 若全族 μ 都严格降，则 `noDropSet` 为空（作为下面定理的特例用）。 -/
theorem noDropSet_card_zero_of_drop {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {ρ₀ : PvsNP.Partial} {ρ : ι → PvsNP.Partial}
    (hdrop : ∀ i, PvsNP.HakenMeasure.mu n (ρ i)
      < PvsNP.HakenMeasure.mu n ρ₀) :
    (PvsNP.HakenMeasure.noDropSet n ρ₀ ρ).card = 0 := by
  have hsub : PvsNP.HakenMeasure.noDropSet n ρ₀ ρ ⊆ ∅ := by
    intro i hi
    simp only [PvsNP.HakenMeasure.noDropSet, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi
    have hlt : PvsNP.HakenMeasure.mu n (ρ i) < PvsNP.HakenMeasure.mu n ρ₀ := hdrop i
    simp [PvsNP.HakenMeasure.noDropB, hlt] at hi
  have h := Finset.card_le_card hsub
  rw [Finset.card_empty] at h
  omega

/-- **noDrop 计数版主定理**（Haken 算术核心，条件式）：
    `¬BadBound` + 每条子句的宽存留集 ≤ B + `|ι| ≥ 4B2^t` + **至多 1/4 的限制 μ 不降**
    ⇒ `2^t ≤ proofSize π`。
    与旧 `size_lower_of_iteration` 的区别：这里 `hno`（`4·|noDrop| ≤ |ι|`）替代了
    「全族 μ 降」，union bound 直接用 `haken_bad_event_bound_three` 的原形态，
    不把 `noDropSet` 假设成空。 -/
theorem size_lower_of_iteration_noDrop {ι : Type} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (ρ₀ : PvsNP.Partial) (W : ℕ) (φ : CNF) (π : ResProof)
    (ρ : ι → PvsNP.Partial) {B t : ℕ}
    (href : IsRefutation π φ)
    (hB : ∀ c ∈ PvsNP.HakenMeasure.clausesOf π,
      (PvsNP.HakenMeasure.wideSet W ρ c).card ≤ B)
    (hcard : 4 * B * 2 ^ t ≤ Fintype.card ι)
    (hpos : 0 < B)
    (hno : 4 * (PvsNP.HakenMeasure.noDropSet n ρ₀ ρ).card ≤ Fintype.card ι)
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n ρ₀ W π ρ) :
    2 ^ t ≤ proofSize π := by
  -- `¬BadBound` ⇒ 坏集满员
  have hfull : Fintype.card ι ≤ (PvsNP.HakenMeasure.badSet n ρ₀ W π ρ).card :=
    Nat.le_of_not_lt hnotbad
  -- union bound：坏集 ≤ noDrop + 3|π|B
  have hcount := PvsNP.HakenMeasure.haken_bad_event_bound_three n ρ₀ W π ρ hB
  have hI : Fintype.card ι ≤
      (PvsNP.HakenMeasure.noDropSet n ρ₀ ρ).card + 3 * π.length * B :=
    le_trans hfull hcount
  -- 4|ι| ≤ 4|noDrop| + 12|π|B，与 4|noDrop| ≤ |ι| 合起来得 3|ι| ≤ 12|π|B
  have h3 : 3 * Fintype.card ι ≤ 12 * π.length * B := by
    have h4 : 4 * (PvsNP.HakenMeasure.noDropSet n ρ₀ ρ).card ≤ Fintype.card ι := hno
    have h4' : 4 * ((PvsNP.HakenMeasure.noDropSet n ρ₀ ρ).card + 3 * π.length * B)
        = 4 * (PvsNP.HakenMeasure.noDropSet n ρ₀ ρ).card + 12 * π.length * B := by
      ring
    have h5 : 4 * Fintype.card ι
        ≤ 4 * ((PvsNP.HakenMeasure.noDropSet n ρ₀ ρ).card + 3 * π.length * B) :=
      Nat.mul_le_mul_left 4 hI
    rw [h4'] at h5
    omega
  have hI4 : Fintype.card ι ≤ 4 * π.length * B := by
    have h3' : 3 * Fintype.card ι ≤ 3 * (4 * π.length * B) := by
      rw [show 3 * (4 * π.length * B) = 12 * π.length * B by ring]
      exact h3
    exact Nat.le_of_mul_le_mul_left h3' (by norm_num)
  -- 4B2^t ≤ |ι| ≤ 4|π|B ⇒ B2^t ≤ |π|B ⇒ 2^t ≤ |π|
  have hle : 4 * (B * 2 ^ t) ≤ 4 * (π.length * B) := by
    calc 4 * (B * 2 ^ t) = 4 * B * 2 ^ t := by ring
      _ ≤ Fintype.card ι := hcard
      _ ≤ 4 * π.length * B := hI4
      _ = 4 * (π.length * B) := by ring
  have hB2 : B * 2 ^ t ≤ π.length * B := Nat.le_of_mul_le_mul_left hle (by norm_num)
  have hB3 : 2 ^ t * B ≤ π.length * B := by
    have hh := hB2
    rw [Nat.mul_comm B (2 ^ t)] at hh
    exact hh
  have h2t : 2 ^ t ≤ π.length := Nat.le_of_mul_le_mul_right hB3 hpos
  have hlen : π.length ≤ proofSize π := PvsNP.HakenIterate.length_le_proofSize href
  omega

/-! ## §5 算术：`4·2^{n-1}·2^{n/4} ≤ 3^n`（n = 4k） -/

/-- `4·2^{4k-1}·2^k = 2^{5k+1}`（k ≥ 1）。 -/
theorem four_mul_two_pow_pred (k : ℕ) (hk : 1 ≤ k) :
    4 * 2 ^ (4 * k - 1) * 2 ^ k = 2 ^ (5 * k + 1) := by
  have e : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [e, ← pow_add, ← pow_add]
  congr 1
  omega

/-! ## §6 PHP 代入：W = n-1、B = 2^(n-1)、n = 4k -/

/-- **PHP 条件式指数下界（noDrop 版）**：`n = 4k`、`k ≥ 2`，若至多 1/4 的限制不降 μ、
    每条子句的宽存留集 ≤ `2^(n-1)`、且坏集满员，则 `2^(n/4) ≤ proofSize π`。
    注意这里**没有** `hdrop`：`noDrop` 以计数形式保留。 -/
theorem php_size_lower_noDrop {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k)
    {ρ₀ : PvsNP.Partial} {π : ResProof} {ρ : Fin (3 ^ n) → PvsNP.Partial}
    (href : IsRefutation π (php n))
    (hB : ∀ c ∈ PvsNP.HakenMeasure.clausesOf π,
      (PvsNP.HakenMeasure.wideSet (n - 1) ρ c).card ≤ 2 ^ (n - 1))
    (hno : 4 * (PvsNP.HakenMeasure.noDropSet n ρ₀ ρ).card
      ≤ Fintype.card (Fin (3 ^ n)))
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n ρ₀ (n - 1) π ρ) :
    2 ^ (n / 4) ≤ proofSize π := by
  have hn4 : n / 4 = k := by omega
  have hcard : 4 * 2 ^ (n - 1) * 2 ^ (n / 4) ≤ Fintype.card (Fin (3 ^ n)) := by
    rw [Fintype.card_fin, hn4, hn, four_mul_two_pow_pred k (by omega)]
    calc 2 ^ (5 * k + 1) ≤ 2 ^ (5 * k + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 4 * 2 ^ (5 * k) := by ring
      _ ≤ 3 ^ (4 * k) := PvsNP.HakenIterate.four_mul_two_pow_le_three_pow k hk
  exact size_lower_of_iteration_noDrop n ρ₀ (n - 1) (php n) π ρ
    href hB hcard (by positivity) hno hnotbad

/-! ## §7 具体数字（`#eval`，非证明） -/

-- 反例三元组：μ = 1（空限制为 3）、|hs| = 1、空证明宽度 = 0
#eval (PvsNP.HakenMeasure.mu 2 ρsame, (hs ρsame 2).length,
       proofWidthW ([] : List WStep))
-- 纯钉族：W = 1 全 9 个限制仍宽；W = 2 只有 6 个
#eval ((PvsNP.HakenMeasure.wideSet 1 ρpure (pigeonClause 2 0)).card,
       (PvsNP.HakenMeasure.wideSet 2 ρpure (pigeonClause 2 0)).card)
-- 总赋值族：坏集 0 = 空
#eval (PvsNP.HakenMeasure.badSet 2 (fun _ => (none : Option Bool)) 1 phpOneProof ρall).card
-- 算术对账：2^(5·2+1) = 2048 ≤ 6561 = 3^8；2^(5·3+1) = 65536 ≤ 531441 = 3^12
#eval (2 ^ (5 * 2 + 1), 3 ^ (4 * 2))
#eval (2 ^ (5 * 3 + 1), 3 ^ (4 * 3))

end PvsNP.HakenWidthWFix
