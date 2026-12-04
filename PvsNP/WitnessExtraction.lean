/-
  PvsNP/WitnessExtraction.lean

  ## 赋值提取（A(π) 的骨架，有限版本）

  地基：`PvsNP/ProofAnalysis.lean`（同一套 `Lit` / `Clause` / `CNF` /
  `ResStep` / `ResProof` / `Legal` / `IsRefutation` 语法）。

  本文件做「有限版本」的提取算法：
    §1  部分赋值 `Assignment := ℕ → Option Bool`、`totalize`、`assign`
    §2  三值求值：`litStatus` / `clauseStatus` / `unitLit` / `findUnit` / `hasConflict`
    §3  单元传播 `unitPropagate`（fuel = 子句数 + 1，每次严格填一个新变量）
    §4  提取器 `extractPartial` / `extract`（反驳 ⇒ none）
    §5  可证的主定理（有限版）：
        `extract_none_of_refutation` / `extract_correct`
    §6  缺口（具名 Prop）：一般 A(π) 需要 `Ref(φ)` 的编码与 Atserias–Müller 引理，
        此处明确登记为 `UnitPropagateSound` / `UnitPropagateCompleteForUnit` /
        `GeneralExtraction`，**未证**，不当定理引用。
    §7  `#eval` 实测：`(x₀)∧(¬x₀)` → none；`(x₀∨x₁)∧(x₀)` → 一步出赋值。

  零 sorry / 零 admit / 零新增 axiom。
-/
import PvsNP.ProofAnalysis

namespace PvsNP.WitnessExtraction

open PvsNP.ProofAnalysis

/-! ## §1 部分赋值 -/

/-- 部分赋值：`none` = 未赋值。 -/
abbrev Assignment := ℕ → Option Bool

/-- 把部分赋值补成全赋值（未赋值默认 `false`）。 -/
def totalize (σ : Assignment) : ℕ → Bool := fun v => (σ v).getD false

/-- 给字面量 `l` 赋值（`l.1 ↦ some l.2`），其余不动。 -/
def assign (σ : Assignment) (l : Lit) : Assignment :=
  fun v => if v = l.1 then some l.2 else σ v

/-- `b` 扩展 `a`：`a` 已确定的值 `b` 都保留。 -/
def Extends (b a : Assignment) : Prop := ∀ v x, a v = some x → b v = some x

theorem totalize_of_some {σ : Assignment} {v : ℕ} {b : Bool} (h : σ v = some b) :
    totalize σ v = b := by
  simp [totalize, h]

theorem assign_same (σ : Assignment) (l : Lit) : assign σ l l.1 = some l.2 := by
  simp [assign]

theorem assign_extends {σ : Assignment} {l : Lit} (h0 : σ l.1 = none) :
    Extends (assign σ l) σ := by
  intro v x h
  by_cases hv : v = l.1
  · subst hv; rw [h0] at h; cases h
  · simp [assign, hv, h]

theorem Extends.trans {c b a : Assignment} (h1 : Extends c b) (h2 : Extends b a) :
    Extends c a := fun v x hx => h1 v x (h2 v x hx)

/-! ## §2 三值求值 -/

/-- 字面量在部分赋值下的状态：`some true` 真、`some false` 假、`none` 未定。 -/
def litStatus (σ : Assignment) (l : Lit) : Option Bool :=
  (σ l.1).map (fun b => b == l.2)

/-- 子句三值状态：`some true` 已满足、`some false` 全假（冲突）、`none` 未定。 -/
def clauseStatus (σ : Assignment) : Clause → Option Bool
  | [] => some false
  | l :: rest =>
      match litStatus σ l with
      | some true => some true
      | some false => clauseStatus σ rest
      | none =>
          match clauseStatus σ rest with
          | some true => some true
          | _ => none

/-- 子句是否是单元子句；是则返回该字面量。 -/
def unitLit (σ : Assignment) : Clause → Option Lit
  | [] => none
  | l :: rest =>
      match litStatus σ l with
      | some true => none
      | some false => unitLit σ rest
      | none => if clauseStatus σ rest == some false then some l else none

/-- 找第一个单元子句的字面量。 -/
def findUnit : CNF → Assignment → Option Lit
  | [], _ => none
  | c :: rest, σ =>
      match unitLit σ c with
      | some l => some l
      | none => findUnit rest σ

/-- 是否存在全假子句（冲突）。 -/
def hasConflict : CNF → Assignment → Bool
  | [], _ => false
  | c :: rest, σ => (clauseStatus σ c == some false) || hasConflict rest σ

/-! ## §3 单元传播 -/

/-- 单元传播（fuel 版）：每步要么返回，要么给一个**此前未赋值**的变量赋值，
故 fuel = 子句数 + 1 足够。`none` = 冲突。 -/
def unitPropagateAux (φ : CNF) : ℕ → Assignment → Option Assignment
  | 0, σ => if hasConflict φ σ then none else some σ
  | n + 1, σ =>
      if hasConflict φ σ then none
      else
        match findUnit φ σ with
        | none => some σ
        | some l => unitPropagateAux φ n (assign σ l)

/-- 单元传播。 -/
def unitPropagate (φ : CNF) (σ : Assignment) : Option Assignment :=
  unitPropagateAux φ (φ.length + 1) σ

/-! ## §4 提取器 -/

/-- 提取器核心：反驳 ⇒ `none`（φ 无解）；否则跑单元传播，
返回一个"没有全假子句"的部分赋值。 -/
def extractPartial (φ : CNF) (π : ResProof) : Option Assignment :=
  if isRefutationB π φ then none else unitPropagate φ (fun _ => none)

/-- 对外提取器：把部分赋值补全。 -/
def extract (φ : CNF) (π : ResProof) : Option (ℕ → Bool) :=
  (extractPartial φ π).map totalize

/-- A(π) 的骨架：从反驳的**最后一步**读出被同时要求真/假的 pivot。 -/
def conflictedPivot (π : ResProof) : Option ℕ :=
  match π.getLast? with
  | some s => if s.out.isEmpty && s.legalB then some s.pivot else none
  | none => none

/-! ## §5 可证的主定理（有限版） -/

/-- **主定理（有限版）**：`π` 是 `φ` 的合法反驳 ⇒ 提取器返回 `none`。
即"反驳存在 ⇒ 提取不出满足赋值"。 -/
theorem extract_none_of_refutation {φ : CNF} {π : ResProof}
    (h : IsRefutation π φ) : extractPartial φ π = none := by
  have hb : isRefutationB π φ = true := isRefutationB_iff π φ |>.mpr h
  simp [extractPartial, hb]

/-- **正确性**：反驳 ⇒ `φ` 不可满足，故不存在满足赋值可被提取。 -/
theorem extract_correct {φ : CNF} {π : ResProof} (h : IsRefutation π φ) :
    extractPartial φ π = none ∧ Unsatisfiable φ :=
  ⟨extract_none_of_refutation h, refutation_implies_unsat h⟩

/-- 反驳末步的父句矛盾：任何赋值都不能同时满足它们（pivot 两侧互斥）。
这是"必然冲突"的语义内容，也是 `A(π)` 提取的矛盾来源。 -/
theorem last_parents_unsat {s : ResStep} (hleg : s.Legal) (hout : s.out = []) :
    ¬ ∃ σ : ℕ → Bool, ClauseSat s.left σ ∧ ClauseSat s.right σ := by
  rintro ⟨σ, h1, h2⟩
  have hsat := clauseSat_of_legal hleg h1 h2
  rw [hout] at hsat
  exact not_clauseSat_nil σ hsat

/-! ## §6 缺口（具名 Prop，未证，不当定理引用） -/

/-- **缺口 1（传播可靠性）**：若 `unitPropagate φ a = some b`，则 `b` 扩展 `a`，
且 `b` 下所有被完全赋值的子句都满足（等价地：没有全假子句）。
数学上为真（单元赋值是"被迫"的），本轮**未证**。 -/
def UnitPropagateSound : Prop :=
  ∀ (φ : CNF) (a b : Assignment), unitPropagate φ a = some b →
    Extends b a ∧ ∀ c ∈ φ, ¬ ∀ l ∈ c, b l.1 = some (!l.2)

/-- **缺口 2（单元唯一情形的完备性）**：`φ` 只含单元子句与空子句时，
传播要么给出满足所有子句的赋值，要么报冲突（`none`）。
需要"每次严格减少未赋值变量数"的计数论证，本轮**未证**。 -/
def UnitPropagateCompleteForUnit : Prop :=
  ∀ φ : CNF, (∀ c ∈ φ, c = [] ∨ ∃ l, c = [l]) →
    (∃ b : Assignment, unitPropagate φ (fun _ => none) = some b ∧
        ∀ c ∈ φ, ∃ l ∈ c, b l.1 = some l.2) ∨
      unitPropagate φ (fun _ => none) = none

/-- **缺口 3（一般 A(π)，论文主定理）**：存在只依赖 `π` 的公式 `A π`，
使 `A π` 的模型都是 `φ` 的模型（`|A π| = poly(|π|)`，构造性）。
即 arXiv:2506.16956 的 Atserias–Müller 提取器。需要 `Ref(φ)` 的编码，**未证**。 -/
def GeneralExtraction : Prop :=
  ∃ A : ResProof → CNF, ∀ (φ : CNF) (π : ResProof), IsRefutation π φ →
    ∀ σ : ℕ → Bool, CNFSat (A π) σ → CNFSat φ σ

/-! ## §7 实测 -/

/-- 不可满足：`(x₀) ∧ (¬x₀)`，1 步反驳。 -/
def unsatUnits : CNF := [[(0, true)], [(0, false)]]

/-- 可满足：`(x₀ ∨ x₁) ∧ (x₀)`。 -/
def satMix : CNF := [[(0, true), (1, true)], [(0, true)]]

/-- `unsatUnits` 的 1 步反驳（复用 §7 的 `stepUnit`）。 -/
def refUnsat : ResProof := [stepUnit]

-- 1) 反驳检测：提取器对不可满足公式返回 none → true
#eval (extractPartial unsatUnits refUnsat).isNone
-- 2) 单元传播直接跑不可满足公式 → 冲突 → true
#eval (unitPropagate unsatUnits (fun _ => none)).isNone
-- 3) 可满足公式 + 空证明：无反驳，一步给出赋值（x₀ = true, x₁ = false）
#eval (extract satMix []).map (fun f => (f 0, f 1))
-- 4) 该赋值确实满足两个子句
#eval (extract satMix []).map (fun f =>
  (f 0, f 1, clauseStatus (fun v => some (f v)) [(0, true), (1, true)],
   clauseStatus (fun v => some (f v)) [(0, true)]))
-- 5) 反驳末步的 pivot 骨架
#eval conflictedPivot refUnsat

end PvsNP.WitnessExtraction
