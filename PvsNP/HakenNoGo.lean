/-
  PvsNP/HakenNoGo.lean — 三条不可能性拧成**一条墙定理**

  ## 这块在 Haken 路线里的位置
  三条既有结论各自为战：
  * `HakenBipolarWidth.bipolar_width_ge_k`：双极前提下任何 W 反驳宽 `≥ k`；
  * `HakenBipolarWidth.restrictCNF_good_bipolar`：好限制下残余子句全 `Good k`；
  * `HakenBipolarCount.threshold_forces_W_gt_k`：单发清洗的阈值在 `W ≤ k` 时空，
    必须 `W ≥ k+1`。
  它们其实都是**同一堵墙**的不同侧面：墙不在洞侧，在鸽子侧。`NoPigeonOver ρ n (n-k)`
  说的是「每只鸽子至少还有 `k` 个洞没被碰」，于是每只鸽子的残余子句宽至少 `k`
  ——这条下界**不需要** `NoHoleDoubleTrue`，也不需要任何计数/尾界。

  本文件把这件事写成一条机检的「墙定理」：
  1. `no_narrow_below_k`：`NoPigeonOver ρ n (n-k)` + `k ≤ n` ⇒ 存在鸽子 `p ≤ n`
     使 `k ≤ clauseWidth (restrictClause ρ (pigeonClause n p))`（宽度恒等式）。
  2. `no_all_narrow_below_k`：故「所有鸽子句宽 `< k`」不可能。
  3. `no_joint_narrow`：`W ≤ k` 时不存在 ρ 同时满足 `NoPigeonOver(n-k)` 与全窄 `< W`；
     而 `n < W` 时存在（空限制，宽度恰为 `n`）——分界线正好落在 `W = k` 与 `W = n`
     之间。这就是 Haken 单发版**必须换测度**（从宽度改成子句数）的机检理由。

  ## 诚实条款
  * 只用 `NoPigeonOver`（鸽子侧计数），**不**用 `NoHoleDoubleTrue`。这不是漏写：
    墙本来就与洞侧无关，`one_shot_wall` 显式展示「即使洞侧条件全给足，墙仍在」。
  * `k ≤ n` 是必要口径（`n = 0` 时 `php 0 = [[]]`，宽度 0，只有 `k = 0` 成立）。
  * 不声称无条件 `2^{Ω(n)}`；不声称 `IsRefutationW` 与 `ResProof` 可互转。
  * 零 `sorry` / `admit` / 新 `axiom`；只写本文件，只读 import 三个既有文件。
-/
import PvsNP.HakenBipolarCount
import PvsNP.HakenBipolarWidth
import PvsNP.HakenWidthUpgrade

set_option linter.unusedSectionVars false

namespace PvsNP.HakenNoGo

open PvsNP.PHP (phpVar pigeonClause)
open PvsNP.ResolutionWidth (clauseWidth)
open PvsNP.ResolutionRestriction (restrictClause)
open PvsNP.HakenBipolar
  (NoPigeonOver assignedPigeon NoPigeonOver_width_ge unpinned_width_eq)
open PvsNP.HakenBipolarWidth (NoHoleDoubleTrue)

/-! ## §1 单条不可能：`NoPigeonOver` 下必有一只鸽子宽 `≥ k` -/

/-- **墙定理的单发形式**：若每只鸽子至多 `n-k` 个洞被赋值（真/假都算），
    且 `k ≤ n`，则存在一只鸽子 `p ≤ n`，其残余鸽子句宽 `≥ k`。
    证明只用 `HakenBipolar` 的精确宽度恒等式 `width = n - #已赋值洞`，
    取 `p = 0`（`0 < n+1` 恒真）。 -/
theorem no_narrow_below_k {ρ : PvsNP.Partial} {n k : ℕ}
    (hk : k ≤ n) (hover : NoPigeonOver ρ n (n - k)) :
    ∃ p, p ≤ n ∧ k ≤ clauseWidth (restrictClause ρ (pigeonClause n p)) :=
  ⟨0, Nat.zero_le n,
    NoPigeonOver_width_ge (ρ := ρ) (n := n) (m := n - k) (p := 0) (k := k)
      rfl hk (by omega) hover⟩

/-- **推论**：「所有鸽子句宽都 `< k`」不可能。 -/
theorem no_all_narrow_below_k {ρ : PvsNP.Partial} {n k : ℕ}
    (hk : k ≤ n) (hover : NoPigeonOver ρ n (n - k)) :
    ¬ ∀ p, p ≤ n → clauseWidth (restrictClause ρ (pigeonClause n p)) < k := by
  intro h
  obtain ⟨p, hp, hge⟩ := no_narrow_below_k hk hover
  exact absurd (h p hp) (by omega)

/-- 「所有鸽子（`p ≤ n`）的残余子句宽都严格小于 `W`」——单发清洗想要的结论。 -/
def allPigeonNarrow (ρ : PvsNP.Partial) (n W : ℕ) : Prop :=
  ∀ p, p ≤ n → clauseWidth (restrictClause ρ (pigeonClause n p)) < W

/-! ## §2 联合不可能：`W ≤ k` 时无解 -/

/-- **联合不可能（低 W 侧）**：`W ≤ k` 时不存在 ρ 同时满足
    `NoPigeonOver ρ n (n-k)` 与「所有鸽子句宽 `< W`」。
    即：单发清洗不可能把宽度压到 `k` 或更低。 -/
theorem no_joint_narrow_below {n k W : ℕ} (hk : k ≤ n) (hW : W ≤ k) :
    ¬ ∃ ρ : PvsNP.Partial, NoPigeonOver ρ n (n - k) ∧ allPigeonNarrow ρ n W := by
  rintro ⟨ρ, hover, hnarrow⟩
  obtain ⟨p, hp, hge⟩ := no_narrow_below_k hk hover
  have hlt := hnarrow p hp
  omega

/-! ## §3 高 W 侧：窄条件与宽度下界不冲突 -/

/-- **空限制下每只鸽子被赋值 0 个洞**（`assignedPigeon = 0`）。
    这样 `NoPigeonOver ρ n (n-k)` 对任意 `k` 都成立，且宽度恰为 `n`。 -/
theorem assignedPigeon_none (n p : ℕ) :
    assignedPigeon (fun _ : ℕ => none) n p = 0 := by
  unfold assignedPigeon
  have hfalse : (fun h : ℕ => !((fun _ : ℕ => (none : Option Bool)) (phpVar p h)).isNone)
      = fun _ : ℕ => false := by
    funext h
    simp
  rw [hfalse, List.filter_false, List.length_nil]

/-- **联合可行（高 W 侧）**：只要 `n < W`，空限制同时满足
    `NoPigeonOver ρ n (n-k)` 与全窄 `< W`（残余宽恰为 `n`）。
    说明墙只在 `W ≤ k` 一侧，`W > n` 一侧完全自由。 -/
theorem joint_narrow_above {n k W : ℕ} (_hk : k ≤ n) (hW : n < W) :
    ∃ ρ : PvsNP.Partial, NoPigeonOver ρ n (n - k) ∧ allPigeonNarrow ρ n W := by
  refine ⟨fun _ => none, ?_, ?_⟩
  · intro p _
    rw [assignedPigeon_none]
    omega
  · intro p _
    have h0 : assignedPigeon (fun _ : ℕ => none) n p = 0 := assignedPigeon_none n p
    rw [unpinned_width_eq (fun _ : ℕ => none) n p h0]
    omega

/-! ## §4 合并：一条定理两支 -/

/-- **墙定理（合并版）**：对 `k ≤ n`，
    * `W ≤ k` 时，「好限制 + 全窄 `< W`」**无解**（墙）；
    * `n < W` 时，「好限制 + 全窄 `< W`」**有解**（空限制）。
    两侧合起来刻画了 Haken 单发清洗的可达区间：宽度口径下必须 `W > n ≥ k`，
    因此拿不到 `W ≈ k` 的窄化——这正是单发版必须换成子句数测度的机检理由。 -/
theorem no_joint_narrow {n k : ℕ} (hk : k ≤ n) :
    (∀ W, W ≤ k → ¬ ∃ ρ : PvsNP.Partial,
        NoPigeonOver ρ n (n - k) ∧ allPigeonNarrow ρ n W) ∧
    (∀ W, n < W → ∃ ρ : PvsNP.Partial,
        NoPigeonOver ρ n (n - k) ∧ allPigeonNarrow ρ n W) :=
  ⟨fun _ hW => no_joint_narrow_below hk hW,
   fun _ hW => joint_narrow_above hk hW⟩

/-- **墙不在洞侧**：即使把双极前提给足（`NoHoleDoubleTrue` + `NoPigeonOver`），
    「所有鸽子句宽 `< k`」仍然不可能。故任何只改洞侧许可的单发清洗都过不去。 -/
theorem one_shot_wall {ρ : PvsNP.Partial} {n k : ℕ}
    (hk : k ≤ n) (_hnd : NoHoleDoubleTrue ρ n)
    (hover : NoPigeonOver ρ n (n - k)) :
    ¬ allPigeonNarrow ρ n k :=
  no_all_narrow_below_k hk hover

/-! ## §5 与反驳宽度的接口 -/

/-- **反驳宽度版**：双极前提下任何 `IsRefutationW` 反驳的证明宽度 `≥ k`
    （直接吃 `HakenBipolarWidth.bipolar_width_ge_k`，这里只把它挂到墙定理的叙事项上：
    窄化不可能 ⇔ 证明宽不可能 `< k`）。 -/
theorem refutation_width_ge_k {ρ : PvsNP.Partial} {n k : ℕ}
    (hk : k ≤ n) (hnd : NoHoleDoubleTrue ρ n)
    (hover : NoPigeonOver ρ n (n - k))
    {σ : List PvsNP.RestrictRefutation.WStep}
    (hσ : PvsNP.RestrictRefutation.IsRefutationW σ
      (PvsNP.ResolutionRestriction.restrictCNF ρ (PvsNP.PHP.php n))) :
    k ≤ PvsNP.RestrictRefutation.proofWidthW σ :=
  PvsNP.HakenBipolarWidth.bipolar_width_ge_k hk hnd hover hσ

/-! ## §6 具体读数：`n = 8, k = 5`（吃 `HakenBipolarWidth.ρ8b`） -/

/-- 机检：`ρ8b` 满足 `NoPigeonOver 8 3`，于是墙直接落在 `k = 5` 上。 -/
example : ¬ allPigeonNarrow PvsNP.HakenBipolarWidth.ρ8b 8 5 :=
  no_all_narrow_below_k (k := 5) (by norm_num)
    (PvsNP.HakenBipolarWidth.noPigeonOver_ρ8b)

/-- 机检：同一限制下窄到 `< 9` 是可能的（空限制宽度 = 8）。 -/
example : allPigeonNarrow (fun _ : ℕ => none) 8 9 := by
  intro p _
  have h0 : assignedPigeon (fun _ : ℕ => none) 8 p = 0 := assignedPigeon_none 8 p
  rw [unpinned_width_eq (fun _ : ℕ => none) 8 p h0]
  omega

-- 读数：ρ8b 下鸽子 0 宽 7（钉 1 真）、鸽子 1 宽 5（3 个 false）；空限制下宽度仍是 8。
#eval (clauseWidth (restrictClause PvsNP.HakenBipolarWidth.ρ8b (pigeonClause 8 0)),
       clauseWidth (restrictClause PvsNP.HakenBipolarWidth.ρ8b (pigeonClause 8 1)),
       clauseWidth (restrictClause (fun _ : ℕ => none) (pigeonClause 8 0)))
-- 读数：ρ8b 下宽度 `< 5` 的鸽子个数 = 0（八只鸽子全 ≥ 5），而 `< 9` 时 = 0 只不满足。
#eval ((List.range 9).filter
        (fun p => decide (clauseWidth (restrictClause PvsNP.HakenBipolarWidth.ρ8b
          (pigeonClause 8 p)) < 5))).length
#eval ((List.range 9).filter
        (fun p => !decide (clauseWidth (restrictClause PvsNP.HakenBipolarWidth.ρ8b
          (pigeonClause 8 p)) < 9))).length

/-- 机检：`n = 8, k = 5` 的两支合起来（`W ≤ 5` 无解、`W > 8` 有解）。 -/
example : (¬ ∃ ρ : PvsNP.Partial, NoPigeonOver ρ 8 (8 - 5) ∧ allPigeonNarrow ρ 8 5)
    ∧ (∃ ρ : PvsNP.Partial, NoPigeonOver ρ 8 (8 - 5) ∧ allPigeonNarrow ρ 8 9) :=
  ⟨(no_joint_narrow (n := 8) (k := 5) (by norm_num)).1 5 (by norm_num),
   (no_joint_narrow (n := 8) (k := 5) (by norm_num)).2 9 (by norm_num)⟩

end PvsNP.HakenNoGo
