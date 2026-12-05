/-
  PvsNP/SwitchingGap.lean — 诊断文件：全局并集界 vs 真实坏权重（n=4, s=2, t=1, p=1/4）

  数值结论（精确，见 /tmp/pnp3/RESULT_AC.md §AL1）：

  * `bad_weight_concrete` 的并集界在本参数下给出
        `Σ_{j≤2} C(4,j)·2^j / (1 + t·p/2) = 33 / (1 + 1·(1/4)/2) = 88/3 ≈ 29.33`；
  * 真实坏权重（对全部宽 ≤ 2 的 DNF 取最大）**恰为 1**；
  * 缺口 = `88/3 ≈ 29.33` 倍 —— 这条路线的缺口大小。

  本文件把「真实坏权重 = 1」与「并集界 = 88/3」都形式化。`fullD` 是全体规范化宽 2 项
  组成的 DNF（宽 0/1 项不影响坏事件，因为阈值 t=1）。对每个限制 `ρ`，取支撑 `{0,1}`、
  极性按 `ρ` 在被赋值坐标上的取值选取，则该宽 2 项必存活 ⇒ 坏事件恒真 ⇒
  坏权重 = 全空间权重和 = 1（`weight_sum_one`）。

  零 sorry / admit / 新 axiom；不用 native_decide。
-/
import PvsNP.SwitchingConcrete

namespace PvsNP.SwitchingGap

open Finset
open scoped BigOperators
open PvsNP.SwitchingConcrete
open PvsNP.SurvivalUnionBound

set_option linter.unusedVariables false

/-! ## §1 组合数：`Σ_{j≤2} C(4,j)·2^j = 33` -/

theorem count_4_2_nat :
    (∑ j ∈ Finset.range (2 + 1), Nat.choose 4 j * 2 ^ j) = 33 := by
  norm_num [Finset.sum_range_succ, Nat.choose_succ_succ]

theorem count_4_2 :
    (∑ j ∈ Finset.range (2 + 1), ((Nat.choose 4 j : ℕ) : ℚ) * (2 : ℚ) ^ j) = 33 := by
  norm_num [Finset.sum_range_succ, Nat.choose_succ_succ]

/-! ## §2 全 DNF：全部「规范化、支撑大小 = 2」的项 -/

/-- 规范化项（`CTerm`）→ `Term`。 -/
def ctToTerm (T : CTerm 4) : Term 4 := { supp := T.1, pol := T.2 }

/-- 全部「支撑大小 = 2 且规范化」的项组成的 DNF。 -/
noncomputable def fullD : List (Term 4) :=
  ((Finset.univ : Finset (CTerm 4)).filter
    (fun T => T.1.card = 2 ∧ CNorm T)).toList.map ctToTerm

/-- `fullD` 的长度不超过 `Σ_{j≤2} C(4,j)·2^j = 33`。 -/
theorem fullD_length_le : fullD.length ≤ 33 := by
  have hsub : (Finset.univ.filter (fun T : CTerm 4 => T.1.card = 2 ∧ CNorm T))
      ⊆ (Finset.univ.filter (fun T : CTerm 4 => T.1.card ≤ 2 ∧ CNorm T)) := by
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact ⟨le_of_eq hT.1, hT.2⟩
  have hlen : fullD.length
      = (Finset.univ.filter (fun T : CTerm 4 => T.1.card = 2 ∧ CNorm T)).card := by
    unfold fullD
    rw [List.length_map, Finset.length_toList]
  rw [hlen]
  calc (Finset.univ.filter (fun T : CTerm 4 => T.1.card = 2 ∧ CNorm T)).card
      ≤ (Finset.univ.filter (fun T : CTerm 4 => T.1.card ≤ 2 ∧ CNorm T)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (2 + 1), Nat.choose 4 j * 2 ^ j := dnf_count_le 4 2
    _ = 33 := count_4_2_nat

/-! ## §3 每个限制 ρ 都有一个存活的宽 2 项 → 坏事件恒真 -/

/-- 给定 `ρ`，支撑 `{0,1}` 上取 `ρ` 的已赋值坐标值，其余为 `false` 的极性。 -/
def witPol (ρ : Fin 4 → Option Bool) : Fin 4 → Bool :=
  fun i =>
    if i = (0 : Fin 4) then (match ρ 0 with | some b => b | none => false)
    else if i = (1 : Fin 4) then (match ρ 1 with | some b => b | none => false)
    else false

/-- 见证项：支撑 `{0,1}`。 -/
def wit (ρ : Fin 4 → Option Bool) : Term 4 :=
  { supp := {0, 1}, pol := witPol ρ }

/-- 见证项对应的 `CTerm`。 -/
def witCTerm (ρ : Fin 4 → Option Bool) : CTerm 4 := ((wit ρ).supp, (wit ρ).pol)

theorem wit_card (ρ : Fin 4 → Option Bool) : (wit ρ).supp.card = 2 := by
  simp [wit]

theorem wit_width (ρ : Fin 4 → Option Bool) : 1 < (wit ρ).width := by
  simp only [Term.width]
  rw [wit_card ρ]
  norm_num

theorem wit_norm (ρ : Fin 4 → Option Bool) : CNorm (witCTerm ρ) := by
  intro i hi
  rw [show (witCTerm ρ).1 = ({0, 1} : Finset (Fin 4)) from rfl] at hi
  have h0 : i ≠ (0 : Fin 4) := by intro h; exact hi (by simp [h])
  have h1 : i ≠ (1 : Fin 4) := by intro h; exact hi (by simp [h])
  show witPol ρ i = false
  simp only [witPol]
  rw [if_neg h0, if_neg h1]

theorem wit_mem_fullD (ρ : Fin 4 → Option Bool) : wit ρ ∈ fullD := by
  unfold fullD
  rw [List.mem_map]
  refine ⟨witCTerm ρ, ?_, ?_⟩
  · rw [Finset.mem_toList, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp only [witCTerm, wit]
      exact wit_card ρ
    · exact wit_norm ρ
  · simp only [ctToTerm, witCTerm, wit]

/-- 见证项在 `ρ` 下存活。 -/
theorem wit_survives (ρ : Fin 4 → Option Bool) : survivesB ρ (wit ρ) = true := by
  rw [survivesB_iff]
  intro i hi
  simp only [wit, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · cases h : ρ 0 with
    | none => simp [wit, witPol, h]
    | some b => cases b <;> simp [wit, witPol, h]
  · cases h : ρ 1 with
    | none => simp [wit, witPol, h]
    | some b => cases b <;> simp [wit, witPol, h]

/-- 对任意限制 `ρ`，坏事件成立。 -/
theorem fullD_bad (ρ : Fin 4 → Option Bool) : badEventB fullD 1 ρ = true := by
  rw [badEventB_iff]
  exact ⟨wit ρ, wit_mem_fullD ρ, wit_width ρ, wit_survives ρ⟩

/-! ## §4 真实坏权重 = 1 -/

/-- `fullD` 的真实坏权重恰为 1（坏事件覆盖全部限制）。 -/
theorem fullD_badWeight_eq_one :
    badWeight (1 / 4) fullD 1 = 1 := by
  unfold badWeight
  have hterm : ∀ ρ : Fin 4 → Option Bool,
      (if badEventB fullD 1 ρ = true then weight (1 / 4) ρ else 0) = weight (1 / 4) ρ := by
    intro ρ
    rw [fullD_bad ρ]
    simp
  rw [Finset.sum_congr rfl (fun ρ _ => hterm ρ)]
  exact weight_sum_one (1 / 4) 4

/-! ## §5 并集界 = 88/3，与真实值 1 的缺口 = 88/3 倍 -/

/-- `bad_weight_concrete` 在本参数下给出 `≤ 88/3`。 -/
theorem fullD_unionbound_le :
    badWeight (1 / 4) fullD 1 ≤ 88 / 3 := by
  have hcount : (fullD.length : ℚ) ≤
      (∑ j ∈ Finset.range (2 + 1), ((Nat.choose 4 j : ℕ) : ℚ) * (2 : ℚ) ^ j) := by
    rw [count_4_2]
    exact_mod_cast fullD_length_le
  have h := bad_weight_concrete (p := 1 / 4) (by norm_num) (by norm_num) fullD 1 2 hcount
  rw [count_4_2] at h
  exact le_trans h (by norm_num)

/-- 诊断结论：真实坏权重 = 1，而并集界 = 88/3，缺口 29.33 倍。 -/
theorem gap_4_2 :
    badWeight (1 / 4) fullD 1 = 1 ∧ badWeight (1 / 4) fullD 1 ≤ 88 / 3 :=
  ⟨fullD_badWeight_eq_one, fullD_unionbound_le⟩

end PvsNP.SwitchingGap

