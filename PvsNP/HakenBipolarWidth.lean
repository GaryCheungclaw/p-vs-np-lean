/-
  PvsNP/HakenBipolarWidth.lean — 双极限制下的 W 宽度下界 `k ≤ proofWidthW σ`

  ## 这块的位置
  `HakenWidthInjective` 已证「单射钉 + 只赋真 ⇒ 宽度 ≥ k」。它的刀口是 `PinOnlyTrueOn`：
  只赋真时 `hs`（可用洞表）会跟着掉（赋真占洞），和 `hs ≥ n/4` 撞（`HakenOneShotJoint`
  的死路）。`HakenBipolar` 给了另一条路：允许给洞赋 `false`（「这只鸽子不在这个洞」），
  `false` 不占洞（`occupied` 只认 `some true`），但同样把鸽子子句里的文字删掉。

  本文件把那条路的**证明宽度**一侧补齐（取代 PinOnlyTrueOn 版）：
  * `NoHoleDoubleTrue ρ n`：每洞至多一只鸽子赋 `true`（`PinInjective` 的双极写法）；
  * `NoPigeonOver ρ n (n-k)`：每只鸽子至多 `n-k` 个洞被赋值（真/假都算）；
  ⇒ 任何 `restrictCNF ρ (php n)` 的 W 反驳 σ 都有 `k ≤ proofWidthW σ`。

  ## 证明骨架
  1. `holeClause_residual_hasNeg`：洞句残余**非空且全是负文字**——双假设下它不可能被滤空
     （滤空要两个文字都被赋值，都不是 `some false`，于是都是 `some true`，撞 `NoHoleDoubleTrue`）。
  2. `not_mem_empty_restrictCNF_bipolar`：故 `1 ≤ k` 时残余公式里没有空句。
  3. `restrictCNF_good_bipolar`：每条残余子句都 `Good k`——有负文字；或（只能是鸽子句残余，
     正句）宽 `= n - 已赋值洞数 ≥ n - (n-k) = k`（`HakenBipolar.NoPigeonOver_width_ge`）。
  4. 直接吃 `HakenWidthInjective.validFromW_good_aux` 的 `Good` 不变式：逐句窄（`stepWidth < k`）
     的派生里末句 `[]` 也 `Good k`，但 `[]` 无负文字、宽 0 ⇒ `k = 0`，与 `1 ≤ k` 冲突。

  ## 诚实条款
  * 需要 `k ≤ n`：`n = 0` 时 `php 0 = [[]]`，空证明 `[]` 就是反驳、宽度 0，只有 `k = 0` 成立。
    （`k = 0` 那一支在证明里直接 `omega` 收掉。）
  * 不变式**不会**在「正句宽 k 与负句归结」处掉到 `k-1`：归结步只要本步宽 `< k`，
    左父句就不可能靠「宽 ≥ k」这一支成立，只能靠「含负文字」；`Legal` 给
    `(pivot,true) ∈ left`，故左父句的负文字其变元 `≠ pivot`，存活到归结句（变元清单一并保留）。
    因此这里没有 `k-1` 的反例；`k-1` 会在「本步宽可到 `k`」的口径下出现，那不是本定理。
  * 不声称能把 `IsRefutationW` 的证明转成普通 `ResProof`（另一条已登记缺口）。
  * 零 `sorry` / `admit` / 新 `axiom`；只写本文件。
-/
import PvsNP.HakenBipolar
import PvsNP.HakenWidthInjective
import PvsNP.HakenAssembly

set_option linter.unusedSectionVars false

namespace PvsNP.HakenBipolarWidth

open PvsNP.ProofAnalysis (Clause CNF ResProof)
open PvsNP.PHP (php phpVar pigeonClause holeClause phpVar_inj)
open PvsNP.ResolutionWidth
  (clauseWidth clauseVars stepWidth mem_php_cases le_foldr_max)
open PvsNP.ResolutionRestriction
  (restrictClause restrictCNF ClauseKilled mem_restrictClause mem_restrictCNF)
open PvsNP.RestrictRefutation (WStep IsRefutationW ValidFromW lastOutW proofWidthW)
open PvsNP.HakenWidthInjective
  (Good HasNeg good_out validFromW_good_aux not_hasNeg_nil
   eq_some_true_of_ne_none_of_ne_false)
open PvsNP.HakenBipolar
  (NoPigeonOver NoPigeonOver_width_ge pigeonClause_width_eq assignedPigeon)

/-! ## §1 双极前提：每洞至多一只真 -/

/-- **每洞至多一只鸽子赋 `true`**。允许任意多只鸽子在同一洞赋 `false`
    （「这只鸽子不在这个洞」），这正是双极版比 `PinOnlyTrueOn` 宽的地方。 -/
def NoHoleDoubleTrue (ρ : PvsNP.Partial) (n : ℕ) : Prop :=
  ∀ p q h, p < n + 1 → q < n + 1 → h < n →
    ρ (phpVar p h) = some true → ρ (phpVar q h) = some true → p = q

/-! ## §2 洞句残余非空、且全是负文字 -/

/-- **洞句残余仍有负文字**（故非空）。`holeClause a b h` 只有两个负文字：
    * 某个文字未赋值 ⇒ 它原样留下；
    * 两个文字都被赋值 ⇒ 因为子句没被满足（`¬ ClauseKilled`），谁都不是 `some false`，
      于是都是 `some true`，与 `NoHoleDoubleTrue` 冲突。
    注意这里**只**用了 `a < b`、`b < n+1`、`h < n`，不需要 `a < n+1` 的单独假设。 -/
theorem holeClause_residual_hasNeg {ρ : PvsNP.Partial} {n : ℕ}
    (hnd : NoHoleDoubleTrue ρ n) {a b h : ℕ} (hab : a < b) (hb : b < n + 1)
    (hh : h < n) (hkilled : ¬ ClauseKilled ρ (holeClause a b h)) :
    HasNeg (restrictClause ρ (holeClause a b h)) := by
  by_cases ha : ρ (phpVar a h) = none
  · refine ⟨phpVar a h,
      (mem_restrictClause ρ (holeClause a b h) (phpVar a h, false)).mpr ⟨?_, ha⟩⟩
    simp [holeClause]
  · by_cases hb' : ρ (phpVar b h) = none
    · refine ⟨phpVar b h,
        (mem_restrictClause ρ (holeClause a b h) (phpVar b h, false)).mpr ⟨?_, hb'⟩⟩
      simp [holeClause]
    · have hfa : ρ (phpVar a h) ≠ some false := fun hf =>
        hkilled ⟨(phpVar a h, false), by simp [holeClause], hf⟩
      have hfb : ρ (phpVar b h) ≠ some false := fun hf =>
        hkilled ⟨(phpVar b h, false), by simp [holeClause], hf⟩
      have hta : ρ (phpVar a h) = some true :=
        eq_some_true_of_ne_none_of_ne_false ha hfa
      have htb : ρ (phpVar b h) = some true :=
        eq_some_true_of_ne_none_of_ne_false hb' hfb
      exact absurd (hnd a b h (by omega) hb hh hta htb) (by omega)

/-! ## §3 残余公式里没有空句 -/

/-- **残余公式无空句**（`1 ≤ k`）。空句只能来自：
    * 鸽子句：残余空 ⇒ 宽 0，但 `NoPigeonOver` 给宽 `≥ k ≥ 1`，矛盾；
    * 洞句：与 `holeClause_residual_hasNeg` 直接冲突。 -/
theorem not_mem_empty_restrictCNF_bipolar {ρ : PvsNP.Partial} {n k : ℕ}
    (hk : k ≤ n) (hk1 : 1 ≤ k) (hnd : NoHoleDoubleTrue ρ n)
    (hover : NoPigeonOver ρ n (n - k)) :
    [] ∉ restrictCNF ρ (php n) := by
  intro hmem
  obtain ⟨c₀, hc₀, hnk, hres⟩ := (mem_restrictCNF ρ (php n) []).mp hmem
  rcases mem_php_cases hc₀ with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · have hwge : k ≤ clauseWidth (restrictClause ρ (pigeonClause n p)) :=
      NoPigeonOver_width_ge (m := n - k) rfl hk hp hover
    rw [← hres] at hwge
    have hzero : clauseWidth ([] : Clause) = 0 := by simp [clauseWidth, clauseVars]
    omega
  · have hneg := holeClause_residual_hasNeg hnd hab hb hh hnk
    rw [← hres] at hneg
    exact not_hasNeg_nil hneg

/-! ## §4 每条残余子句都 `Good k` -/

/-- **残余公式全 `Good k`**：含负文字 ⇒ `HasNeg`；不含负文字的残余子句只可能是鸽子句
    （洞句残余必含负文字，见 §2），而鸽子句残余宽度 `= n - 已赋值洞数 ≥ k`
    （`NoPigeonOver`，真/假一律算「已赋值」——这正是双极计数）。 -/
theorem restrictCNF_good_bipolar {ρ : PvsNP.Partial} {n k : ℕ}
    (hk : k ≤ n) (hnd : NoHoleDoubleTrue ρ n)
    (hover : NoPigeonOver ρ n (n - k)) :
    ∀ c ∈ restrictCNF ρ (php n), Good k c := by
  intro c hc
  obtain ⟨c₀, hc₀, hnk, rfl⟩ := (mem_restrictCNF ρ (php n) c).mp hc
  rcases mem_php_cases hc₀ with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · exact Or.inr (NoPigeonOver_width_ge (m := n - k) rfl hk hp hover)
  · exact Or.inl (holeClause_residual_hasNeg hnd hab hb hh hnk)

/-! ## §5 主定理：`k ≤ proofWidthW σ` -/

/-- **双极版宽度下界**：`NoHoleDoubleTrue`（每洞至多一只真）+ `NoPigeonOver ρ n (n-k)`
    （每鸽至多 `n-k` 个洞被赋值，真/假都算）⇒ 残余公式 `restrictCNF ρ (php n)` 的
    任何 W 反驳宽度 `≥ k`。`k ≤ n` 是必要的（见文件头诚实条款）。 -/
theorem bipolar_width_ge_k {ρ : PvsNP.Partial} {n k : ℕ}
    (hk : k ≤ n) (hnd : NoHoleDoubleTrue ρ n)
    (hover : NoPigeonOver ρ n (n - k))
    {σ : List WStep} (hσ : IsRefutationW σ (restrictCNF ρ (php n))) :
    k ≤ proofWidthW σ := by
  by_cases hk0 : k = 0
  · omega
  have hk1 : 1 ≤ k := by omega
  by_contra hlt
  rw [not_le] at hlt
  -- 残余无空句（用于排掉 `IsRefutationW` 的第二支 `[] ∈ φ`）
  have hnoempty : [] ∉ restrictCNF ρ (php n) :=
    not_mem_empty_restrictCNF_bipolar hk hk1 hnd hover
  -- 每一步都窄（否则整条证明宽 ≥ 该步宽 ≥ k，与 hlt 冲突）
  have hw : ∀ w ∈ σ, stepWidth w.step < k := by
    intro w hwmem
    have hle : stepWidth w.step ≤ proofWidthW σ := by
      unfold proofWidthW
      exact le_foldr_max (List.mem_map.mpr ⟨w, hwmem, rfl⟩)
    omega
  -- 不变式：残余全 Good，派生里所有结论也 Good
  have hφ_good : ∀ c ∈ restrictCNF ρ (php n), Good k c :=
    restrictCNF_good_bipolar hk hnd hover
  have hallgood := validFromW_good_aux k σ (restrictCNF ρ (php n)) hφ_good hw hσ.1
  -- 末句必是空句（因为 `[]` 不在残余里）
  have hlast : lastOutW σ = some [] := by
    rcases hσ.2 with h | h
    · exact h
    · exact absurd h hnoempty
  have hmem_map : [] ∈ σ.map (fun w => w.step.out) := by
    cases hg : σ.getLast? with
    | none => simp [lastOutW, hg] at hlast
    | some w =>
        have hout : w.step.out = [] := by
          have h2 : lastOutW σ = some w.step.out := by simp [lastOutW, hg]
          rw [h2] at hlast
          exact Option.some.inj hlast
        exact List.mem_map.mpr ⟨w, List.mem_of_getLast? hg, hout⟩
  have hgood_empty : Good k [] := hallgood [] (List.mem_append_right _ hmem_map)
  rcases hgood_empty with ⟨v, hv⟩ | hlarge
  · exact not_hasNeg_nil ⟨v, hv⟩
  · have hw0 : clauseWidth ([] : Clause) = 0 := by simp [clauseWidth, clauseVars]
    omega

/-! ## §6 具体实例：`n = 8`，钉 1 只真 + 另 1 只 3 个洞赋 false

`ρ8b`：鸽子 0 → 洞 0 赋 `true`（占洞，`hs` 从 8 掉到 7）；鸽子 1 的洞 0、1、2 各赋
`false`（不占洞，`hs` 仍是 7，但鸽子 1 的子句宽从 8 掉到 5）。下界 `k = 5`。 -/

/-- 鸽子 0 钉进洞 0（真），鸽子 1 的洞 0、1、2 各赋 `false`。 -/
def ρ8b : PvsNP.Partial := fun v =>
  if v = phpVar 0 0 then some true
  else if v = phpVar 1 0 then some false
  else if v = phpVar 1 1 then some false
  else if v = phpVar 1 2 then some false
  else none

/-- `ρ8b` 只有 `(0,0)` 一处能取到 `some true`。 -/
theorem ρ8b_true_only_at_pin : ∀ x : ℕ, ρ8b x = some true → x = phpVar 0 0 := by
  intro x hx
  by_contra hne
  simp only [ρ8b] at hx
  rw [if_neg hne] at hx
  by_cases c1 : x = phpVar 1 0
  · rw [if_pos c1] at hx; simp at hx
  · rw [if_neg c1] at hx
    by_cases c2 : x = phpVar 1 1
    · rw [if_pos c2] at hx; simp at hx
    · rw [if_neg c2] at hx
      by_cases c3 : x = phpVar 1 2
      · rw [if_pos c3] at hx; simp at hx
      · rw [if_neg c3] at hx; simp at hx

/-- `ρ8b` 满足**每洞至多一只真**。 -/
theorem noHoleDoubleTrue_ρ8b : NoHoleDoubleTrue ρ8b 8 := by
  intro p q h _ _ _ hp hq
  have hp0 : p = 0 := (phpVar_inj (ρ8b_true_only_at_pin (phpVar p h) hp)).1
  have hq0 : q = 0 := (phpVar_inj (ρ8b_true_only_at_pin (phpVar q h) hq)).1
  rw [hp0, hq0]

/-- `ρ8b` 满足**每鸽至多 3 个洞被赋值**（鸽子 0 一个、鸽子 1 三个、其余零）。 -/
theorem noPigeonOver_ρ8b : NoPigeonOver ρ8b 8 (8 - 5) := by
  intro p hp
  interval_cases p <;> decide

/-- **`n = 8` 实例的宽度下界**：任何 `restrictCNF ρ8b (php 8)` 的 W 反驳宽度 ≥ 5。 -/
theorem bipolar_width8 {σ : List WStep}
    (hσ : IsRefutationW σ (restrictCNF ρ8b (php 8))) :
    5 ≤ proofWidthW σ :=
  bipolar_width_ge_k (k := 5) (by norm_num) noHoleDoubleTrue_ρ8b noPigeonOver_ρ8b hσ

/-! ## §7 具体读数（`#eval` / `decide`，非证明） -/

-- 鸽子 1 的残余子句宽 = 8 − 3 = 5（原始句长仍是 8）。
#eval (clauseWidth (restrictClause ρ8b (pigeonClause 8 1)),
       (restrictClause ρ8b (pigeonClause 8 1)).length,
       assignedPigeon ρ8b 8 1)
-- `hs` 长度仍是 7：三个 `false` 一个洞都没占（钉 1 只真已经占了洞 0）。
#eval (PvsNP.PHPRestrictBridge.hs ρ8b 8).length
-- 残余公式里的空句个数 = 0（双假设下无空句的机检读数）。
#eval ((restrictCNF ρ8b (php 8)).filter (fun c => c.isEmpty)).length
-- 原公式 / 残余公式的子句数（被杀句 = 被满足的鸽子句与洞句）。
#eval ((php 8).length, (restrictCNF ρ8b (php 8)).length)

/-- 机检：鸽子 1 的残余宽 = 5（不是 8，也不是 4）。 -/
example : clauseWidth (restrictClause ρ8b (pigeonClause 8 1)) = 5 := by decide

/-- 机检：`hs` 仍长 7（`false` 不占洞）——这正是双极版比只赋真版多出来的空间。 -/
example : (PvsNP.PHPRestrictBridge.hs ρ8b 8).length = 7 := by decide

/-- 机检：恒等式在具体行上成立（非空真）：
    `width = n - #已赋值洞`，`true`/`false` 同样删文字。 -/
example : clauseWidth (restrictClause ρ8b (pigeonClause 8 1))
    = 8 - assignedPigeon ρ8b 8 1 :=
  pigeonClause_width_eq ρ8b 8 1

/-- 机检：`Good 5` 对那条残余子句成立（宽 5 ≥ 5，不靠负文字那一支）。 -/
example : Good 5 (restrictClause ρ8b (pigeonClause 8 1)) :=
  Or.inr (by decide)

/-- 机检：`NoPigeonOver` 接口给出真实下界（5 ≤ 宽度，而宽度确实是 5——紧的）。 -/
example : 5 ≤ clauseWidth (restrictClause ρ8b (pigeonClause 8 1)) := by
  have h : NoPigeonOver ρ8b 8 (8 - 5) := noPigeonOver_ρ8b
  exact NoPigeonOver_width_ge (m := 8 - 5) rfl (by norm_num) (by norm_num) h

end PvsNP.HakenBipolarWidth
