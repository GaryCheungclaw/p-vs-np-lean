/-
  PvsNP/RelBarrierSystem.lean  （不可证性路线 · 包 C：相对化屏障的「系统视角」）

## 这张卡干什么

把「为什么弱系统证不了 P ≠ NP」落成一个**具体的、可机检的障碍**，而不是哲学话。
障碍的形状只有一句：

> 两个 oracle 世界 `P^A₁` 与 `P^A₂` **确实不同**（机器可检，复用 BGS 对角化）；
> 而任何**相对化不变**的命题族在这两个世界上**取同一真值**。
> 所以「只看 oracle 行为的论证」根本区分不了这两个世界。

## 三条内容

* §1 `RelInvariant S` —— 「相对化不变」的最粗版本：`S` 对所有 oracle 取同一真值。
  并证 `Relativizing S → RelInvariant S`（处处为真当然处处同值），把本卡接回
  `AlgStatement.lean` 已有的 `Relativizing` 定义。

* §2 `oracleP_worlds_differ` —— **存在两个显式 oracle 使 `P^A ≠ P^B`**。
  直接搬 BGS 的硬内容 `testLang_not_mem_OracleP_stage`
  （`testLang stageOracle ∉ P^{stageOracle}`）：令 `B := langOracle (testLang stageOracle)`
  （把该语言的成员表直接当 oracle），则同一语言显然在 `P^B` 里
  （`queryLang_mem_OracleP`，一次查询），于是 `P^{stageOracle} ≠ P^B`。零新假设。

* §3 主定理 `relativization_barrier_machineVersion`：
  `∃ A₁ A₂, OracleP A₁ ≠ OracleP A₂ ∧ ∀ S, RelInvariant S → (S A₁ ↔ S A₂)`。
  以及更尖的形状 `no_rel_invariant_tracks_oracleP`：不变的 `S` **不可能**
  与「`P^A` 等于 `P^{A₁}`」这个随 oracle 变化的命题族逐点等价。

## 诚实条款（必须读）

本卡**不证明**任何系统不能证 `P ≠ NP`。它只说明：**只依赖 oracle 行为的论证**
（即产出相对化不变命题的论证）在两个 P^A 不同的世界面前是瞎的。真正的「某系统
证不了」需要 A 包（把系统形式化、给出该系统内的不可证性）；本卡给的是**障碍的机器版本**，
不是不可证性定理。§2 的分离对 `B` 用的是非计算的 oracle 构造（`langOracle` 取
`Classical.choice` 造出的 `stageOracle`），故 `#eval` 只能演示可计算玩具 oracle 对
的差异（见 §4），这是刻意的诚实边界。

零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.BGSStage
import PvsNP.AlgStatement

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

open Classical

/-! ## §1 相对化不变 -/

/-- **相对化不变（最粗版本）**：命题族 `S` 在任意两个 oracle 上取同一真值。

    读法：「`S` 的证明只把 oracle 当黑盒」——黑盒被换掉，真值不该变。
    这是 `Relativizing`（处处为真）的弱化版：只要求同值，不要求为真。 -/
def RelInvariant (S : OracleStatement) : Prop := ∀ A B : Oracle, S A ↔ S B

/-- 相对化不变的直接用法：同值可以左右搬。 -/
theorem relInvariant_apply {S : OracleStatement} (h : RelInvariant S) (A B : Oracle) :
    S A ↔ S B := h A B

/-- 处处为真的命题族当然相对化不变：把本卡接回 `AlgStatement.Relativizing`。 -/
theorem relativizing_imp_relInvariant {S : OracleStatement} (h : Relativizing S) :
    RelInvariant S :=
  fun _ _ => ⟨fun _ => h _, fun _ => h _⟩

/-- 不变 ⇔ 任取一个基准 oracle，处处与它同值。 -/
theorem relInvariant_iff_forall_iff_base (S : OracleStatement) (A₀ : Oracle) :
    RelInvariant S ↔ ∀ A : Oracle, (S A ↔ S A₀) := by
  constructor
  · intro h A; exact h A A₀
  · intro h A B; exact (h A).trans (h B).symm

/-! ## §2 两个 oracle 世界确实不同（复用 BGS 对角化） -/

/-- 把语言的成员表直接做成 oracle：`A_L x = true ↔ x ∈ L`。 -/
noncomputable def langOracle (L : Language) : Oracle :=
  fun x => if x ∈ L then true else false

/-- `langOracle` 的判定引理。 -/
theorem langOracle_eq_true_iff (L : Language) (x : List Bool) :
    langOracle L x = true ↔ x ∈ L := by
  unfold langOracle
  by_cases h : x ∈ L <;> simp [h]

/-- 用 `langOracle L` 当 oracle 时，`L` 恰好就是一次查询能判的语言。 -/
theorem queryLang_langOracle (L : Language) : queryLang (langOracle L) = L := by
  ext x
  simp [queryLang, langOracle_eq_true_iff]

/-- 该语言在 `P^{langOracle L}` 里（一次查询，`queryOTM`）。 -/
theorem mem_OracleP_langOracle (L : Language) :
    L ∈ OracleP (langOracle L) := by
  have h := queryLang_mem_OracleP (langOracle L)
  rwa [queryLang_langOracle] at h

/-- **两个 oracle 的 P^A 不同**：`stageOracle` 上 `testLang` 不在 `P^A`（BGS），
    但把 `testLang stageOracle` 的成员表直接当 oracle，它一次查询就进去了。 -/
theorem oracleP_worlds_differ :
    OracleP stageOracle ≠ OracleP (langOracle (testLang stageOracle)) := by
  intro heq
  have hmem : testLang stageOracle ∈ OracleP (langOracle (testLang stageOracle)) :=
    mem_OracleP_langOracle (testLang stageOracle)
  rw [← heq] at hmem
  exact testLang_not_mem_OracleP_stage hmem

/-- 打包成存在形式：**存在两个显式 oracle，其 `P^·` 不同**。 -/
theorem exists_oracleP_ne :
    ∃ A B : Oracle, OracleP A ≠ OracleP B :=
  ⟨stageOracle, langOracle (testLang stageOracle), oracleP_worlds_differ⟩

/-! ## §3 主定理：不变命题区分不了两个世界 -/

/-- **主定理（尖形式）**：若两个 oracle 的 `P^·` 不同，则任何相对化不变的命题族
    `S` 都**不可能**与「`P^A = P^{A₁}`」这个随 oracle 变化的命题族逐点等价。

    也就是说：`P^·` **真的在变**，而 `S` 不变 —— 不变的论证没法跟踪这种变化。 -/
theorem no_rel_invariant_tracks_oracleP {A₁ A₂ : Oracle} (hne : OracleP A₁ ≠ OracleP A₂)
    (S : OracleStatement) (hS : RelInvariant S) :
    ¬ ∀ A : Oracle, (S A ↔ OracleP A = OracleP A₁) := by
  intro h
  have h1 : S A₁ := (h A₁).mpr rfl
  have h2 : S A₂ := (hS A₁ A₂).mp h1
  exact hne ((h A₂).mp h2).symm

/-- 「跟踪 `P^{A₁}`」这个命题族本身**不是**相对化不变的（因为 `P^·` 真的在变）。 -/
theorem tracking_not_relInvariant {A₁ A₂ : Oracle} (hne : OracleP A₁ ≠ OracleP A₂) :
    ¬ RelInvariant (fun A => OracleP A = OracleP A₁) := by
  intro h
  have h2 : OracleP A₂ = OracleP A₁ := (h A₁ A₂).mp rfl
  exact hne h2.symm

/-- **头条（屏障的机器版本）**：存在两个 oracle 世界，`P^·` 不同，
    但所有相对化不变的命题族在它们上面取同一真值。

    把 §2 的「真的不同」和 §1 的「不变 ⇒ 同值」拼成一句。 -/
theorem relativization_barrier_machineVersion :
    ∃ A₁ A₂ : Oracle,
      OracleP A₁ ≠ OracleP A₂ ∧
        ∀ S : OracleStatement, RelInvariant S → (S A₁ ↔ S A₂) :=
  ⟨stageOracle, langOracle (testLang stageOracle), oracleP_worlds_differ,
    fun S hS => hS _ _⟩

/-- 相对化（`Relativizing`，处处为真）也吃同一条屏障：它同样跟踪不了 `P^·`。 -/
theorem no_relativizing_tracks_oracleP {A₁ A₂ : Oracle} (hne : OracleP A₁ ≠ OracleP A₂)
    (S : OracleStatement) (h : Relativizing S) :
    ¬ ∀ A : Oracle, (S A ↔ OracleP A = OracleP A₁) :=
  no_rel_invariant_tracks_oracleP hne S (relativizing_imp_relInvariant h)

/-! ## §4 `#eval`：可计算玩具 oracle 对（诚实边界见文件头）

`stageOracle` 是 `Classical.choose` 造的、不可计算，故上面的定理对不能直接 `#eval`。
下面给一对**可计算**的 oracle，逐位演示「两个 oracle 在具体输入上判得不同」，
以及「它们的 `queryLang` 在 `[]` 上成员判定不同」——这正是 §2 论证的有限截面。 -/

/-- 玩具 oracle A：只在空串答 `true`。 -/
def toyA : Oracle := fun s => s.length = 0

/-- 玩具 oracle B：只在长度 1 上答 `true`。 -/
def toyB : Oracle := fun s => s.length = 1

/-- `queryLang` 成员判定的可计算版：它就是一次 oracle 查询。 -/
def memQuery (A : Oracle) (x : List Bool) : Bool := A x

/-- `memQuery` 判的就是 `queryLang` 的成员（定义级相等）。 -/
theorem memQuery_eq_true_iff (A : Oracle) (x : List Bool) :
    memQuery A x = true ↔ x ∈ queryLang A := Iff.rfl

-- 原始查询值：空串上 A 真 B 假；`[true]` 上 A 假 B 真。期望 `(true, false, false, true)`。
#eval (toyA [], toyB [], toyA [true], toyB [true])

-- `queryLang` 成员判定：`[]` 在 A 的语言里（true），不在 B 的语言里（false）；
-- `[true]` 反过来。期望 `(true, false, true, false)`。
#eval (memQuery toyA [], memQuery toyB [], memQuery toyB [true], memQuery toyA [true])

-- 长度 2 的串上两者都答假：`(false, false)`。
#eval (toyA [true, false], toyB [true, false])

/-! ## §5 公理审计 -/

#print axioms memQuery_eq_true_iff
#print axioms oracleP_worlds_differ
#print axioms relativization_barrier_machineVersion
#print axioms no_rel_invariant_tracks_oracleP
#print axioms tracking_not_relInvariant

end PvsNP
