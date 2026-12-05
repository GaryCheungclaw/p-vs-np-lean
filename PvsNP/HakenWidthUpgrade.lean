/-
  PvsNP/HakenWidthUpgrade.lean — 把组装件从「单射钉 + 只赋真」升级到**双极**口径

  ## 这块在 Haken 路线里的位置
  `HakenAssembly` 的对撞定理以 `PinOnlyTrueOn`（只赋真）为前提；它的代价是「赋真占洞」，
  `hs` 跟着掉，最终卡在 `HakenOneShotJoint` 的死路。`HakenBipolarWidth` 给出双极版本的
  宽度下界 `bipolar_width_ge_k`：允许给洞赋 `false`（不占洞），只要
  * `NoHoleDoubleTrue ρ n`：每洞至多一只鸽子赋 `true`；
  * `NoPigeonOver ρ n (n-k)`：每只鸽子至多 `n-k` 个洞被赋值（真/假都算）。
  本文件把 `HakenAssembly` 的组装层换成这两条前提。

  ## 本文件给出
  1. 限制的幂等件：`restrictClause_idem` / `restrictCNF_idem`（双撞证明要用：
     `proofWidthW_lt_of_narrow` 作用一次限制、`bipolar_width_ge_k` 又作用一次）。
  2. 主定理 `no_narrow_bipolar_refutation`：`σ : ResProof` 反驳 `restrictCNF ρ (php n)`，
     且 `σ` 每条子句**限制后**宽 `< k` ⇒ `False`。证明是两把刀对撞：
     * 上界：`HakenIterate.proofWidthW_lt_of_narrow` 给
       `proofWidthW (restrictProofW ρ (annotate σ)) < k`；
     * 下界：`HakenBipolarWidth.bipolar_width_ge_k` 给同一个证明宽 `≥ k`。
  3. 推论 `exists_wide_clause_bipolar`：`σ` 必有一条子句（限制后）宽 `≥ k`。
  4. 旧前提审计：`NoHoleDoubleTrue` 与 `PinInjective` **逐字同一定义**（`Iff.rfl` 可换）；
     `PinOnlyTrueOn` 在整条证明链上**不再出现**，它被 `NoPigeonOver` 取代——而且严格更弱
     （`ρ8b` 满足双极前提但违反 `PinOnlyTrueOn`，见 §5）。

  ## 诚实条款
  * 主定理的 `σ` 是 **`ResProof` + `IsRefutation`（老口径）**，不是 `IsRefutationW`。
    这样 `σ` 自动非空（`lastOut = some []`），于是 `hnarrow` 的一条子句就给出 `0 < k`，
    **不需要**额外的 `1 ≤ k`。若改成 `List WStep` + `IsRefutationW`，`k = 0` 时有反例：
    `ρzero` 把鸽子 0 的洞全赋 `false` ⇒ 残余空句留在公式里 ⇒ 空证明 `[]` 就是反驳，
    窄条件空真（§6 机检）。这正是 `HakenBipolarWidth` 内部要 `1 ≤ k` 的原因。
  * 不声称把 `IsRefutationW` 转成 `ResProof`；不声称无条件 `2^{Ω(n)}`。
  * 零 `sorry` / `admit` / 新 `axiom`；只写本文件，只读 import
    `HakenBipolarWidth` / `HakenAssembly` / `HakenIterate`。
-/
import PvsNP.HakenBipolarWidth
import PvsNP.HakenAssembly
import PvsNP.HakenIterate

set_option linter.unusedSectionVars false

namespace PvsNP.HakenWidthUpgrade

open PvsNP.ProofAnalysis (Clause CNF ResProof IsRefutation)
open PvsNP.PHP (php phpVar pigeonClause)
open PvsNP.ResolutionWidth (clauseWidth stepWidth)
open PvsNP.ResolutionRestriction (restrictClause restrictCNF ClauseKilled mem_restrictClause
  restrictClause_width_le killedB killedB_iff)
open PvsNP.RestrictRefutation (WStep IsRefutationW proofWidthW restrictProofW annotate
  annotate_isRefutation restriction_of_refutationW)
open PvsNP.HakenMeasure (clausesOf)
open PvsNP.HakenIterate (mem_clausesOf proofWidthW_lt_of_narrow)
open PvsNP.HakenBipolarWidth (NoHoleDoubleTrue bipolar_width_ge_k)
open PvsNP.HakenBipolar (NoPigeonOver assignedPigeon)
open PvsNP.HakenWidthInjective (PinInjective)
open PvsNP.PHPRestrictBridge (PinOnlyTrueOn)

/-! ## §1 限制的幂等：撞两次刀口的前提 -/

/-- **子句限制幂等**：`restrictClause ρ` 只看「变元是否被赋值」，过滤两次等于过滤一次。 -/
theorem restrictClause_idem (ρ : PvsNP.Partial) (c : Clause) :
    restrictClause ρ (restrictClause ρ c) = restrictClause ρ c := by
  unfold restrictClause
  rw [List.filter_filter]
  apply List.filter_congr
  intro l _
  cases ρ l.1 <;> rfl

/-- 受限子句**永远不会**被 `ρ` 满足（它的每个文字都没被赋值）。 -/
theorem not_killed_restrictClause (ρ : PvsNP.Partial) (c : Clause) :
    ¬ ClauseKilled ρ (restrictClause ρ c) := by
  rintro ⟨l, hl, hv⟩
  have hn : ρ l.1 = none := ((mem_restrictClause ρ c l).mp hl).2
  rw [hn] at hv
  exact absurd hv (by simp)

/-- `killedB` 读数的同一条：受限子句的 `killedB` 是 `false`。 -/
theorem killedB_restrictClause (ρ : PvsNP.Partial) (c : Clause) :
    killedB ρ (restrictClause ρ c) = false := by
  unfold killedB
  rw [List.any_eq_false]
  intro l hl
  have hn : ρ l.1 = none := ((mem_restrictClause ρ c l).mp hl).2
  simp [hn]

/-- **CNF 限制幂等**：`restrictCNF ρ (restrictCNF ρ φ) = restrictCNF ρ φ`。
撞刀时 `proofWidthW_lt_of_narrow` 把证明又限制了一遍，`bipolar_width_ge_k` 的公式
必须是同一个 `restrictCNF ρ (php n)`——这一条把它们接上。 -/
theorem restrictCNF_idem (ρ : PvsNP.Partial) (φ : CNF) :
    restrictCNF ρ (restrictCNF ρ φ) = restrictCNF ρ φ := by
  induction φ with
  | nil => rfl
  | cons c t ih =>
      by_cases hk : killedB ρ c = true
      · have hf : (if killedB ρ c then (none : Option Clause)
            else some (restrictClause ρ c)) = none := by simp [hk]
        simp [restrictCNF, hf]
        simpa [restrictCNF] using ih
      · have hkf : killedB ρ c = false := by
          cases h : killedB ρ c <;> simp_all
        have hf : (if killedB ρ c then (none : Option Clause)
            else some (restrictClause ρ c)) = some (restrictClause ρ c) := by simp [hkf]
        have hfr : (if killedB ρ (restrictClause ρ c) then (none : Option Clause)
            else some (restrictClause ρ (restrictClause ρ c)))
            = some (restrictClause ρ c) := by
          simp [killedB_restrictClause, restrictClause_idem]
        simp [restrictCNF, hf, hfr]
        simpa [restrictCNF] using ih

/-! ## §2 主定理：双极前提 ⇒ 没有「逐句限制后窄」的反驳 -/

/-- **双极组装定理**：`NoHoleDoubleTrue` + `NoPigeonOver ρ n (n-k)` + `k ≤ n`，
`σ` 反驳 `restrictCNF ρ (php n)`、每条子句限制后宽 `< k` ⇒ `False`。
证明：`σ` 非空 ⇒ 窄条件给 `0 < k`；`proofWidthW_lt_of_narrow` 压到 `< k`，
`bipolar_width_ge_k`（幂等件把两层限制并成一层）顶到 `≥ k`。 -/
theorem no_narrow_bipolar_refutation {ρ : PvsNP.Partial} {n k : ℕ}
    (hk : k ≤ n) (hnd : NoHoleDoubleTrue ρ n)
    (hover : NoPigeonOver ρ n (n - k))
    {σ : ResProof} (hσ : IsRefutation σ (restrictCNF ρ (php n)))
    (hnarrow : ∀ c ∈ clausesOf σ, clauseWidth (restrictClause ρ c) < k) : False := by
  -- `σ` 非空：`lastOut = some []` 排掉空列表
  have hne : σ ≠ [] := by
    intro hnil
    have hlast : ResProof.lastOut ([] : ResProof) = some [] := hnil ▸ hσ.2
    simp [ResProof.lastOut] at hlast
  obtain ⟨s, hs⟩ : ∃ s, s ∈ σ := by
    cases σ with
    | nil => exact absurd rfl hne
    | cons s t => exact ⟨s, List.mem_cons_self⟩
  -- 窄条件落在第一步的左父句上 ⇒ `0 < k`
  have hleft : s.left ∈ clausesOf σ := (mem_clausesOf hs).1
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (hnarrow s.left hleft)
  -- 上界：整条限制后的证明宽 < k
  have hlt : proofWidthW (restrictProofW ρ (annotate σ)) < k :=
    proofWidthW_lt_of_narrow hkpos hnarrow
  -- 下界：同一个证明是残余公式的反驳 ⇒ 宽 ≥ k（幂等件把两层限制并成一层）
  have hσW : IsRefutationW (restrictProofW ρ (annotate σ))
      (restrictCNF ρ (restrictCNF ρ (php n))) :=
    restriction_of_refutationW (annotate_isRefutation hσ)
  rw [restrictCNF_idem] at hσW
  have hge : k ≤ proofWidthW (restrictProofW ρ (annotate σ)) :=
    bipolar_width_ge_k hk hnd hover hσW
  omega

/-! ## §3 推论：宽子句必存在 -/

/-- **推论（限制后的口径）**：双极前提下，任何反驳必有一条子句**限制后**宽 `≥ k`。
这正是 `HakenMeasure.wideSet k` 计数的事件；若没有它，§2 立刻矛盾。 -/
theorem exists_wide_clause_bipolar_restricted {ρ : PvsNP.Partial} {n k : ℕ}
    (hk : k ≤ n) (hnd : NoHoleDoubleTrue ρ n)
    (hover : NoPigeonOver ρ n (n - k))
    {σ : ResProof} (hσ : IsRefutation σ (restrictCNF ρ (php n))) :
    ∃ c ∈ clausesOf σ, k ≤ clauseWidth (restrictClause ρ c) := by
  by_contra h
  refine no_narrow_bipolar_refutation hk hnd hover hσ ?_
  intro c hc
  by_contra hlt
  exact h ⟨c, hc, Nat.not_lt.mp hlt⟩

/-- **推论（原句宽口径）**：由于限制只删文字（`restrictClause_width_le`），
「限制后宽 `≥ k`」那条子句的原句宽也 `≥ k`。题面要的就是这个形状。 -/
theorem exists_wide_clause_bipolar {ρ : PvsNP.Partial} {n k : ℕ}
    (hk : k ≤ n) (hnd : NoHoleDoubleTrue ρ n)
    (hover : NoPigeonOver ρ n (n - k))
    {σ : ResProof} (hσ : IsRefutation σ (restrictCNF ρ (php n))) :
    ∃ c ∈ clausesOf σ, k ≤ clauseWidth c := by
  by_contra h
  refine no_narrow_bipolar_refutation hk hnd hover hσ ?_
  intro c hc
  have hclt : clauseWidth c < k := by
    by_contra hle
    exact h ⟨c, hc, Nat.le_of_not_lt hle⟩
  exact lt_of_le_of_lt (restrictClause_width_le ρ c) hclt

/-! ## §4 旧前提审计：`PinInjective` 是同一个定义，`PinOnlyTrueOn` 整条不再出现 -/

/-- `NoHoleDoubleTrue` 与 `PinInjective` **逐字同一定义**（两者都是
    「每洞至多一只鸽子赋 `true`」），可直接互换，不需要任何桥接。 -/
theorem noHoleDoubleTrue_iff_pinInjective (ρ : PvsNP.Partial) (n : ℕ) :
    NoHoleDoubleTrue ρ n ↔ PinInjective ρ n :=
  ⟨fun h => h, fun h => h⟩

/-! ## §5 `NoPigeonOver` 确实严格弱于 `PinOnlyTrueOn`（具体见证 `ρ8b`）

`ρ8b`（鸽子 0 钉洞 0、鸽子 1 的洞 0–2 各赋 `false`）满足双极前提
（`noHoleDoubleTrue_ρ8b` / `noPigeonOver_ρ8b`），但**违反**只赋真。 -/

/-- `ρ8b` 在 `(1,0)` 上就是 `some false`，故**不满足** `PinOnlyTrueOn`：
    双极前提确实严格更弱（真实读数，非空真）。 -/
example : ¬ PinOnlyTrueOn PvsNP.HakenBipolarWidth.ρ8b 8 := by
  intro h
  exact h 1 0 (by norm_num) (by norm_num) (by decide)

/-! ## §6 `k = 0` 的边界：为什么主定理用老口径 `IsRefutation` 而不是 `IsRefutationW`

`ρzero`（`n = 2`，鸽子 0 的两个洞全赋 `false`）：洞没被真占，但鸽子句残余是**空句**
⇒ `[] ∈ restrictCNF`，于是 W 口径下 `[]` 就是反驳、窄条件空真——W 版定理在 `k = 0` 是假的。
老口径 `IsRefutation` 强制 `lastOut = some []`，即 `σ ≠ []`，窄条件自己给出 `0 < k`。 -/

/-- `n = 2`，鸽子 0 的两个洞全赋 `false`。 -/
def ρzero : PvsNP.Partial := fun v =>
  if v = phpVar 0 0 then some false
  else if v = phpVar 0 1 then some false
  else none

/-- `ρzero` 从不返回 `some true`（故 `NoHoleDoubleTrue` 空真）。 -/
theorem ρzero_ne_true (x : ℕ) : ρzero x ≠ some true := by
  unfold ρzero
  split_ifs <;> simp

/-- `ρzero` 满足每洞至多一只真。 -/
theorem noHoleDoubleTrue_ρzero : NoHoleDoubleTrue ρzero 2 := by
  intro p q h _ _ _ hp _hq
  exact absurd hp (ρzero_ne_true _)

/-- 任一只鸽子被赋值的洞数 ≤ `n`（计数口径的基本算术件）。 -/
theorem assignedPigeon_le (ρ : PvsNP.Partial) (n p : ℕ) :
    PvsNP.HakenBipolar.assignedPigeon ρ n p ≤ n := by
  unfold PvsNP.HakenBipolar.assignedPigeon
  calc ((List.range n).filter _).length ≤ (List.range n).length := List.length_filter_le _ _
    _ = n := List.length_range

/-- `ρzero` 也满足每鸽至多 `2` 个洞被赋值（`k = 0` 那一档）。 -/
theorem noPigeonOver_ρzero : NoPigeonOver ρzero 2 (2 - 0) := by
  intro p _
  simpa using assignedPigeon_le ρzero 2 p

/-- 机检：残余公式里有空句，且 W 口径下空证明 `[]` 就是它的反驳、窄条件空真
    ——所以 W 版定理在 `k = 0` 不能成立（本文件主定理因此坚持 `ResProof`）。 -/
example : IsRefutationW ([] : List WStep) (restrictCNF ρzero (php 2)) :=
  ⟨trivial, Or.inr (by decide)⟩

/-! ## §7 `#eval` 读数（非证明） -/

-- 鸽子 1 的残余宽 5 = 8 − 3；下界 k = 5 在这里是紧的。
#eval (clauseWidth (restrictClause PvsNP.HakenBipolarWidth.ρ8b (pigeonClause 8 1)),
       clauseWidth (pigeonClause 8 1))


/-- 机检：`k = 5` 的那条残余子句宽度确实是 5（紧，不靠负文字那一支）。 -/
example : clauseWidth (restrictClause PvsNP.HakenBipolarWidth.ρ8b (pigeonClause 8 1)) = 5 :=
  by decide

/-- 机检：幂等式在具体行上成立（`restrictClause` 两次 = 一次）。 -/
example : restrictClause PvsNP.HakenBipolarWidth.ρ8b
      (restrictClause PvsNP.HakenBipolarWidth.ρ8b (pigeonClause 8 1))
    = restrictClause PvsNP.HakenBipolarWidth.ρ8b (pigeonClause 8 1) :=
  restrictClause_idem _ _


end PvsNP.HakenWidthUpgrade
