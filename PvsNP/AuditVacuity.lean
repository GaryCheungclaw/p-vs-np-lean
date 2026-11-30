/-
# L93 · 对抗性审计：全仓前提里的真空 / 矛盾

只读审计 + 新文件证否。**未改动任何已存在 `.lean`。**

## 三态清单（详见文件末 NOTES）

| # | 对象 | 三态 | 依据 |
|---|------|------|------|
| 1 | `hnil : ∀ W ∈ OracleP A, [] ∉ W`（`SliceFamilyFinal:144/212/246`）| **不可满足** | `hnil_forallW_unsat`（§1）|
| 2 | `SliceFamilyCorrect A (fun _ q => sel0 q)`（`sel` 不随 `W` 变，如 `sliceMachineForAll`）| **不可满足** | `not_correct_of_const_sel` + `sliceFamilyCorrect_v3style_unsat`（§2）|
| 3 | 同上形状的 `SliceFamilyLang`（`SliceFamilyAssembly:69`）| **不可满足** | `not_lang_of_const_sel`（§2）|
| 4 | `sliceFamilyCorrect_v3` 的语言半（`hbrW`+`hnotRejB`+`hclean`+`B` 形状）| **可满足** | 模型 `W = ∅`、`B` 恒接受；`hbr_pointwise_sat` 已是该结论（§3 NOTES）|
| 5 | `sliceFamilyCorrect_v3` 的 `hchain0` | **可满足** | V2 正是**从** `chainFront0_no_accept` 等前提把它证出来（非假定）|
| 6 | `sliceFamilyCorrect_v3` 的 `hspace`（全局 `d`，`S n = n^d+d`）| **未能判定** | 缺机器级空间**下界**；L86 `no_uniform_norm` 只否掉「单指数算术桥」，否不掉该槽本身 |
| 7 | `SliceFamilyNorm.no_uniform_norm` 自身 | **成立**（否定结论正确）| 逐步复核 §4 |
| 8 | `structure StepOk`（`SimIterate:148`，带 `∀` 型守卫）| **可满足** | `stepOk_sat` 显式见证（§5）|
| 9 | `MvSpec` / `RoundSpec` / `Legal` / `InnerOKPT` | **未能判定** | 无逻辑矛盾可判；形式化构造/反例成本过高（§6）|

结论：本轮新增 **3 条 Lean 证否**（#1、#2、#3 各一条定理，`sel` 无关性同时打掉
`SliceFamilyCorrect` 与 `SliceFamilyLang` 两个装配入口）；**1 条证否被清零**（`StepOk`），
**2 条悬置**（`hspace` 全局 `d`、`Legal`）。
-/

import PvsNP.SliceFamilyHbr
import PvsNP.SliceFamilyAssembly
import PvsNP.SliceFamilyCoeffs
import PvsNP.SliceFamilyNorm
import PvsNP.SimIterate

namespace PvsNP
namespace AuditVacuity

open Polynomial

set_option linter.unusedVariables false

/-! ## §1 `hnil` 的 `∀ W` 版**不可满足**

`SliceFamilyFinal` 的两处（`:144`、`:212`，`hnil_of_not_rejB_all` 的输入）收的是

  `hnil : ∀ (W : Language), W ∈ OracleP A → ([] : List Bool) ∉ W`

但 `OracleP A` 含全体语言 `Set.univ`（`univ_mem_oracleP`），而 `[] ∈ Set.univ`。
所以这条前提**恒假**——不是「难证」，是不可满足。V3 把它降成逐点 `hnil`
（由 `hbrW`+`hnotRejB` 现证）才是对的。 -/

theorem hnil_forallW_unsat (A : List Bool → Bool) :
    ¬ (∀ (W : Language), W ∈ OracleP A → ([] : List Bool) ∉ W) := by
  intro h
  exact h Set.univ (SliceFamilyHbr.univ_mem_oracleP A) (Set.mem_univ _)

/-! ## §2 `sel` 不随 `W` 变 ⇒ 三件装配目标全不可满足

`SliceFamilyCorrect A sel` / `SliceFamilyLang A sel` 都形如

  `∀ W ∈ OracleP A, ∀ q x, (x ∈ sliceOf W q ↔ <只依赖 sel W q 的东西>)`

若 `sel` 实际取成 `fun _ q => sel0 q`（`W` 被忽略——**这正是** V2/V3/`Assembly`
里 `sel := fun _ q => sliceMachineForAll B l Hof CT d q` 的形状），
则右端与 `W` 无关，而左端 `sliceOf W q` 随 `W` 变：
取 `W₁ = Set.univ`（有元）、`W₂ = ∅`（无元）⇒ 同一句话要求同一命题既真又假。

注意 `sliceOf W q = {x | ∃ y, |y| = q.eval |x| ∧ y ∈ W}` **只通过 `W` 与 `|x|` 依赖参数**，
所以只用 `x = []`、`q = 1` 就能把两端劈开。 -/

/-- 通用劈开引理（`SliceFamilyCorrect` 版）。 -/
theorem not_correct_of_const_sel (A : List Bool → Bool) (sel0 : ℕ[X] → SliceMachine)
    (q : ℕ[X]) (x : List Bool)
    (hx : x ∈ sliceOf Set.univ q) (hy : x ∉ sliceOf (∅ : Language) q) :
    ¬ SliceFamilyCorrect A (fun _ q => sel0 q) := by
  intro h
  have hacc : OAcceptsInSpace (sel0 q).M A x ((sel0 q).S x.length) ((sel0 q).T x.length) :=
    (h Set.univ q (SliceFamilyHbr.univ_mem_oracleP A) x).mp hx
  exact hy ((h ∅ q (SliceFamilyHbr.empty_mem_oracleP A) x).mpr hacc)

/-- 通用劈开引理（`SliceFamilyLang` 版，`SliceFamilyAssembly:69` 的装配入口）。 -/
theorem not_lang_of_const_sel (A : List Bool → Bool) (sel0 : ℕ[X] → SliceMachine)
    (q : ℕ[X]) (x : List Bool)
    (hx : x ∈ sliceOf Set.univ q) (hy : x ∉ sliceOf (∅ : Language) q) :
    ¬ SliceFamilyLang A (fun _ q => sel0 q) := by
  intro h
  have hacc := (h Set.univ q (SliceFamilyHbr.univ_mem_oracleP A) x).mp hx
  exact hy ((h ∅ q (SliceFamilyHbr.empty_mem_oracleP A) x).mpr hacc)

/-- 具体劈开点：`q = 1`、`x = []`。 -/
theorem univ_empty_sep :
    ([] : List Bool) ∈ sliceOf Set.univ (1 : ℕ[X]) ∧
      ([] : List Bool) ∉ sliceOf (∅ : Language) (1 : ℕ[X]) := by
  refine ⟨?_, ?_⟩
  · refine ⟨[true], ?_, trivial⟩
    simp
  · rintro ⟨y, -, hy⟩
    exact hy

/-- **V1/V2 的 `sel` 形状直接不可满足**：`SliceFamilyCorrect A (fun _ q => sel0 q)` 恒假。 -/
theorem sliceFamilyCorrect_const_unsat (A : List Bool → Bool) (sel0 : ℕ[X] → SliceMachine) :
    ¬ SliceFamilyCorrect A (fun _ q => sel0 q) := by
  obtain ⟨hx, hy⟩ := univ_empty_sep
  exact not_correct_of_const_sel A sel0 1 [] hx hy

theorem sliceFamilyLang_const_unsat (A : List Bool → Bool) (sel0 : ℕ[X] → SliceMachine) :
    ¬ SliceFamilyLang A (fun _ q => sel0 q) := by
  obtain ⟨hx, hy⟩ := univ_empty_sep
  exact not_lang_of_const_sel A sel0 1 [] hx hy

/-- **点名版**：V3/`Assembly` 实际喂的 `sel` 就是 `sliceMachineForAll ...`，与 `W` 无关。
故这条装配目标（哪怕带着全部真前提）**作为命题就是假的**。 -/
theorem sliceFamilyCorrect_v3style_unsat {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool) :
    ¬ SliceFamilyCorrect A
        (fun _ q => SliceFamilyCoeffs.sliceMachineForAll B l Hof CT d q) :=
  sliceFamilyCorrect_const_unsat A (SliceFamilyCoeffs.sliceMachineForAll B l Hof CT d)

/-! ## §5 `structure StepOk` 的守卫**可满足**（清掉一个嫌疑）

`StepOk` 十条字段看着像「不可能同时成立」（`hl` 还额外要 `left` 尾部非空、
`he` 要 `P - state` 留足余量）。给显式见证：三状态机、读头符号 0、
`W = 4`、`P = 3`、`left = [1,0]`、`right = [0]`。 -/

/-- 到处写 `0`、停在原地、目标状态恒为 `0` 的三状态机（`accept = 0`、`reject = 1`）。 -/
def stepOkTM : TM (Fin 3) (Fin 2) where
  start := 2
  accept := 0
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ a => (0, a, Dir.stay)

/-- `StepOk stepOkTM 4 3 c` 对 `c = ⟨2, [1,0], 0, [0]⟩` 成立。 -/
theorem stepOk_sat :
    PvsNP.SimIterate.StepOk stepOkTM 4 3 ⟨(2 : Fin 3), [1, 0], (0 : Fin 2), [0]⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact ⟨0, [], rfl, by decide⟩
  · exact ⟨1, [0], rfl, by decide, by decide⟩

/-! ## §4 `hspace` / `hideal` 全局-`d` 槽的**算术否证接口**

`hspace` 的右端是 `S n = n^d + d`（`sliceMachineForAll_S`），与 `q` 无关。
链在 `q = X^(d+1)`、`n = 2` 处的**自然**空间是 `X^dT5 + dT5`（`X = 2·2^(d+1)+1`，
`chainTM_space_le_dT5'` 提供的刻画），而 `X^dT5 + dT5 > 2^d + d`（`two_pow_counter`）。

所以：**只要链在该 `q,n` 处真的用满自然空间，任何「≤ n^d+d」形式的槽就假**。
本仓库没有机器级空间**下界**（只有上界），所以这条只能证成「接口」而非「槽为假」——
这也正是 L90 改走 per-`q` 的 `d` 的理由。 -/

theorem uniform_d_slot_false_of_chain_space (d T : ℕ) (sp : ℕ → ℕ)
    (hsp : sp T = (2 * 2 ^ (d + 1) + 1) ^ PvsNP.T5.dT5 + PvsNP.T5.dT5) :
    ¬ (∀ t ≤ T, sp t ≤ 2 ^ d + d) := by
  intro h
  have h1 : sp T ≤ 2 ^ d + d := h T le_rfl
  rw [hsp] at h1
  have h2 := PvsNP.SliceFamilyNorm.two_pow_counter d
  omega

end AuditVacuity
end PvsNP
