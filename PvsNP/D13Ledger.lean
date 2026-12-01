/-
S2-D13 · 止血落地：把「26 条头条降级」变成机检清单，并机检「(S) 口径不能搬运原头条」

## 口径注记（读之前先看这 12 行，别把本文件读大了）

* 本库**没有 PRF 的形式化**。Razborov–Rudich 完整屏障（自然性质 ⇒ 无 PRF）
  **未形式化**，本文件也不做。
* `SecureDagUnsat.lean` 机检了：旧前提 `SecureAgainstSmallDag C c n₀`
  （「任何 DAG 规模 ≤ 2^(c·m) 的测试都分辨不出 `C m` 外的**那个具体 h**」）
  在 `c ≥ 1` 且某层有见证时**不可满足**——单点测试 `projSet a` 对一切 `h`
  优势恒 `1/2`。于是 `SECOND_STEP_STATUS.md` 附录 B 列的 26 条头条**真空真**。
* `NaturalRepair.lean` 给了替代口径 (S) `IndistSmallDag`（把「点 vs 均匀」
  换成「`C m` 上的条件均匀 vs 全局均匀」），它有模型，且只到
  「该层接受率 ≥ 1 − ε ⇒ 几乎全函数」。
* **本文件机检两件事**：① 26 条头条名字的登记表（机检过的降级清单，不只写在 md 里）；
  ② `no_carryover`：(S) **不蕴含**旧前提——换口径 ≠ 复原。反例取空层 `C ≡ ∅`。
* **不能说**「本库机检了自然证明屏障」。能说的只有：屏障的形式陈述已机检，
  但其前提在本库定义下不可满足，且替代口径 (S) 推不出它。

零 sorry / 零 admit / 零新公理；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.NaturalRepair

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.Natural

/-! ## §1 降级清单：附录 B 的 26 条头条（名字登记 + 计数机检）

下表逐字抄自 `SECOND_STEP_STATUS.md` 附录 B.2。B.2 中两处标注「×2 文件」
（`no_natural_property_dag_closed_ge1`、`no_natural_property_dag_closed`），
故 24 个不同名字计 **26** 条出现——与 B.2 的「26 条」一致。
`secondaryStepAppendixBHeadlineCount` 就是 md 里写的那个数；下面的定理用 `rfl`
把它和表的长度绑死。md 本身不可机读，所以这份表是**唯一**的机检副本。 -/

/-- 附录 B.2 声称的头条条数（26）。 -/
def secondaryStepAppendixBHeadlineCount : ℕ := 26

/-- 附录 B.2 的 26 条头条名字（含两处「×2 文件」的重复出现）。 -/
def d13Headlines : List String :=
  [ "natural_barrier_secure_dag"
  , "natural_barrier_secure_dag_layer"
  , "natural_barrier_dag_closed_ge1"
  , "no_natural_property_dag_closed_ge1"          -- ×2 文件（第 1 次）
  , "no_natural_proof_dag"
  , "no_natural_property_dag"
  , "natural_barrier_dag_of_natural"
  , "natural_barrier_dag_closed"
  , "natural_barrier_dag_closed_at"
  , "natural_barrier_dag_minimal"
  , "natural_barrier_dag_closed_via_minimal"
  , "natural_barrier_dag_closed_no_constructive"
  , "closed_from_no_constructive"
  , "natural_barrier_both"
  , "natural_barrier_inf"
  , "natural_barrier_large_weakuseful"
  , "natural_barrier_single"
  , "natural_barrier_both_of_single"
  , "natural_barrier_secure_dag_layer_weak"
  , "no_natural_property_dag_closed_final"
  , "no_natural_property_dag_closed"              -- ×2 文件（第 1 次）
  , "no_natural_property_dag_closed_weak"
  , "no_natural_property_dag_closed_via_weak"
  , "natural_barrier_excludes_poly_test"          -- ∀ 抬升版
  , "no_natural_property_dag_closed_ge1"          -- ×2 文件（第 2 次）
  , "no_natural_property_dag_closed" ]            -- ×2 文件（第 2 次）

/-- **登记表条数 = 附录 B 声称的 26**（`rfl` 级）。 -/
theorem d13Headlines_length :
    d13Headlines.length = secondaryStepAppendixBHeadlineCount := rfl

/-- 不同名字共 24 个（26 条出现 − 2 个「×2 文件」的重复）。 -/
theorem d13Headlines_eraseDups_length : d13Headlines.eraseDups.length = 24 := by
  decide

/-- **降级清单机检通过**：表非空、条数逐字对上附录 B 的 26。
（真正的「名字都在库里存在」由 Lean 编译期负责不了——字符串不进环境；
此表的作用是让 md 的口径有一份可 diff 的机检副本。） -/
theorem d13Headlines_registered :
    d13Headlines.length = 26 ∧ d13Headlines.eraseDups.length = 24 :=
  ⟨d13Headlines_length, d13Headlines_eraseDups_length⟩

/-! ## §2 核心交付：原头条**不可**从 (S) 口径搬运

具体反例取**空层** `C ≡ ∅`：

* (S) 对空层真空成立（`indistSmallDag_empty`，`NaturalRepair.lean` §5）。
* 旧前提 `SecureAgainstSmallDag ∅ 1 0` 不成立：它要求对**任意** `h ∉ ∅`
  （即任意 `h`）和任意小测试 `advPoint ≤ (1/2)·2^(-cm)`；单点测试
  `projSet a` 的优势恒 `1/2`，`m = 1, c = 1` 时界是 `1/4`，直接矛盾。

所以 `IndistSmallDag ⇒ SecureAgainstSmallDag` 在全称意义下**假**：
(S) 是可满足的，但它推不出那条空前提。这就是「换口径 ≠ 复原」的机检版。 -/

/-- 空层是反例：`SecureAgainstSmallDag ∅ 1 0` 不成立。 -/
theorem empty_not_secureAgainstSmallDag :
    ¬ SecureAgainstSmallDag (fun _ => (∅ : Set (BoolFn _))) 1 0 := by
  intro hsec
  have hsmall : TestSmallDag (projSet (fun _ : Fin 1 => false)) (2 ^ (1 * 1)) :=
    testSmallDag_projSet (m := 1) (a := (fun _ : Fin 1 => false))
      (s := 2 ^ (1 * 1)) Nat.one_le_two_pow
  have hb := hsec 1 (by norm_num) (projSet (fun _ : Fin 1 => false)) hsmall
    (fun _ => true) (by simp)
  rw [advPoint_projSet] at hb
  have hq : (1 / 2 : ℚ) * (1 / 2 ^ (1 * 1)) = 1 / 4 := by norm_num
  rw [hq] at hb
  norm_num at hb

/-- 同一层上 (S) 成立、旧前提不成立（存在性版）。 -/
theorem exists_indist_not_secure :
    ∃ (C : Property) (c n₀ : ℕ), IndistSmallDag C c n₀ ∧ ¬ SecureAgainstSmallDag C c n₀ :=
  ⟨fun _ => (∅ : Set (BoolFn _)), 1, 0, indistSmallDag_empty 1 0,
    empty_not_secureAgainstSmallDag⟩

/-- **(S) 不能搬运原头条**：不存在「(S) ⇒ 旧前提」的全称蕴含。
（对比：若这条能被证，附录 B 的 26 条就能在 (S) 下复活；本定理说明不能。） -/
theorem no_carryover :
    ¬ (∀ (C : Property) (c n₀ : ℕ),
        IndistSmallDag C c n₀ → SecureAgainstSmallDag C c n₀) := by
  intro h
  exact empty_not_secureAgainstSmallDag (h _ 1 0 (indistSmallDag_empty 1 0))

/-! ## 公理审计 -/

#print axioms PvsNP.Natural.d13Headlines_length
#print axioms PvsNP.Natural.d13Headlines_eraseDups_length
#print axioms PvsNP.Natural.d13Headlines_registered
#print axioms PvsNP.Natural.empty_not_secureAgainstSmallDag
#print axioms PvsNP.Natural.exists_indist_not_secure
#print axioms PvsNP.Natural.no_carryover

end PvsNP.Natural
