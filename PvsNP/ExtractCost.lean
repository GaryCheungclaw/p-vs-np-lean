/-
  PvsNP/ExtractCost.lean

  ## 提取算法的代价界：A(π) 的 "poly(|π|+|φ|) 时间" 那一半

  地基（均已证，不重证）：`PvsNP/ProofAnalysis.lean`（语法、`isRefutationB`、
  `proofSize`）、`PvsNP/WitnessExtraction.lean`（`unitPropagate` fuel = `|φ|+1`、
  `extract`）、`PvsNP/PHP.lean`（`php`、`phpVar`）。

  §1 `findUnitCount` / `hasConflictCount`：逐子句访问计数（第二分量 = 原函数）
  §2 `propagateWorkAux`：与原 `unitPropagateAux` 逐步同构，第一分量是真实访问数
  §3 `propagateCost φ = 2|φ|²+3|φ|+2`；`propagateWork ≤ propagateCost`；
      `extract_cost_bounded`（陈述里不出现 |π|）
  口径：`|φ| = φ.length`（子句数）；`|π| = proofMeasure π = proofSize π + π.length`。
  具体式子，不写 O。零 sorry / 零 admit / 零新增 axiom。
-/
import PvsNP.WitnessExtraction
import PvsNP.PHP

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace PvsNP.ExtractCost

open PvsNP.ProofAnalysis
open PvsNP.WitnessExtraction

/-! ## §1 计数原语 -/

/-- `findUnit` 的计数版：第一分量 = 访问子句数，第二分量 = 原结果。 -/
def findUnitCount : CNF → Assignment → ℕ × Option Lit
  | [], _ => (0, none)
  | c :: rest, σ =>
      match unitLit σ c with
      | some l => (1, some l)
      | none => let r := findUnitCount rest σ; (r.1 + 1, r.2)

theorem findUnitCount_snd : ∀ (φ : CNF) (σ : Assignment),
    (findUnitCount φ σ).2 = findUnit φ σ
  | [], _ => rfl
  | c :: rest, σ => by
      cases h : unitLit σ c with
      | some l => simp [findUnitCount, findUnit, h]
      | none => simp [findUnitCount, findUnit, h, findUnitCount_snd rest σ]

theorem findUnitCount_fst_le : ∀ (φ : CNF) (σ : Assignment),
    (findUnitCount φ σ).1 ≤ φ.length
  | [], _ => by simp [findUnitCount]
  | c :: rest, σ => by
      cases h : unitLit σ c with
      | some l => simp [findUnitCount, h]
      | none =>
          have ih := findUnitCount_fst_le rest σ
          simp only [findUnitCount, h, List.length_cons]
          omega

/-- `hasConflict` 的计数版：`||` 不短路，故总是看完所有子句。 -/
def hasConflictCount : CNF → Assignment → ℕ × Bool
  | [], _ => (0, false)
  | c :: rest, σ =>
      let r := hasConflictCount rest σ
      (r.1 + 1, (clauseStatus σ c == some false) || r.2)

theorem hasConflictCount_snd : ∀ (φ : CNF) (σ : Assignment),
    (hasConflictCount φ σ).2 = hasConflict φ σ
  | [], _ => rfl
  | c :: rest, σ => by
      simp [hasConflictCount, hasConflict, hasConflictCount_snd rest σ]

theorem hasConflictCount_fst : ∀ (φ : CNF) (σ : Assignment),
    (hasConflictCount φ σ).1 = φ.length
  | [], _ => rfl
  | c :: rest, σ => by simp [hasConflictCount, hasConflictCount_fst rest σ]

/-! ## §2 传播工作量（与原 `unitPropagateAux` 逐步同构） -/

/-- 每轮 `hasConflict` 看 `|φ|` 句；找到单元时 `findUnit` 再看 ≤ `|φ|` 句。 -/
def propagateWorkAux (φ : CNF) : ℕ → Assignment → ℕ × Option Assignment
  | 0, σ => (φ.length, if hasConflict φ σ then none else some σ)
  | n + 1, σ =>
      if hasConflict φ σ then (φ.length, none)
      else
        match findUnit φ σ with
        | none => (φ.length + (findUnitCount φ σ).1, some σ)
        | some l =>
            let r := propagateWorkAux φ n (assign σ l)
            (φ.length + (findUnitCount φ σ).1 + r.1, r.2)

theorem propagateWorkAux_snd : ∀ (φ : CNF) (n : ℕ) (σ : Assignment),
    (propagateWorkAux φ n σ).2 = unitPropagateAux φ n σ
  | _, 0, σ => by simp [propagateWorkAux, unitPropagateAux]
  | φ, n + 1, σ => by
      simp only [propagateWorkAux, unitPropagateAux]
      split
      · rfl
      · cases h : findUnit φ σ with
        | none => simp [h]
        | some l => simp [propagateWorkAux_snd φ n (assign σ l)]

/-- 工作量界（fuel 版）：`2·n·|φ| + |φ|`。 -/
theorem propagateWorkAux_le : ∀ (φ : CNF) (n : ℕ) (σ : Assignment),
    (propagateWorkAux φ n σ).1 ≤ 2 * n * φ.length + φ.length
  | φ, 0, σ => by simp [propagateWorkAux]
  | φ, n + 1, σ => by
      have ih := propagateWorkAux_le φ n
      have hfu := findUnitCount_fst_le φ σ
      simp only [propagateWorkAux]
      split
      · nlinarith [Nat.zero_le φ.length, Nat.zero_le n]
      · cases h : findUnit φ σ with
        | none =>
            simp only [h]
            nlinarith [hfu, Nat.zero_le φ.length, Nat.zero_le n]
        | some l =>
            simp only [h]
            have hrec := ih (assign σ l)
            nlinarith [hfu, hrec, Nat.zero_le φ.length, Nat.zero_le n]

/-! ## §3 提取代价 -/

/-- `extract` 传播那一步的代价上界：`2|φ|²+3|φ|+2`（= `2(|φ|+1)|φ| + |φ|` 放宽）。 -/
def propagateCost (φ : CNF) : ℕ := 2 * φ.length * φ.length + 3 * φ.length + 2

/-- 具体多项式陈述：`propagateCost φ ≤ 2(|φ|+1)²`。 -/
theorem propagateCost_poly (φ : CNF) :
    propagateCost φ ≤ 2 * (φ.length + 1) * (φ.length + 1) := by
  unfold propagateCost
  nlinarith [Nat.zero_le φ.length]

def propagateWork (φ : CNF) (σ : Assignment) : ℕ :=
  (propagateWorkAux φ (φ.length + 1) σ).1

theorem propagateWork_le (φ : CNF) (σ : Assignment) :
    propagateWork φ σ ≤ propagateCost φ := by
  have h := propagateWorkAux_le φ (φ.length + 1) σ
  unfold propagateWork propagateCost
  nlinarith [Nat.zero_le φ.length]

/-- `extract` 的传播部分（判反驳那一步不算，单独记在 `refuteCheckCost`）。 -/
def extractWork (φ : CNF) (π : ResProof) : ℕ :=
  if isRefutationB π φ then 0 else propagateWork φ (fun _ => none)

/-- **主定理：提取（传播部分）的代价 ≤ `propagateCost φ`，
陈述中不出现 `|π|`。** 反驳 ⇒ 直接 none，代价 0；非反驳 ⇒ 跑一轮传播。 -/
theorem extract_cost_bounded (φ : CNF) (π : ResProof) :
    extractWork φ π ≤ propagateCost φ := by
  unfold extractWork
  split
  · exact Nat.zero_le _
  · exact propagateWork_le φ _

/-! ## §4 反驳判定 `isRefutationB` 的代价 -/

/-- 一步自身要扫的符号数（左/右父句 + 结论句）。 -/
def stepScanCost (s : ResStep) : ℕ :=
  s.left.length + s.right.length + s.out.length

/-- 证明编码长度：符号数 + 步数（即 |π| 的取法）。 -/
def proofMeasure (π : ResProof) : ℕ := proofSize π + π.length

/-- 诚实模型：第 i 步拿两个父句在 `avail` 里查（长度 ≤ `|φ|+|π|`），
两次线性查找 ≤ `2(|φ|+|π|+1)`，加上该步自己的符号扫描。 -/
def refuteCheckCost (π : ResProof) (φ : CNF) : ℕ :=
  (π.map (fun s => stepScanCost s + 2 * (φ.length + π.length + 1))).sum

theorem sum_map_add_const (l : List ResStep) (f : ResStep → ℕ) (K : ℕ) :
    (l.map (fun s => f s + K)).sum = (l.map f).sum + l.length * K := by
  induction l with
  | nil => simp
  | cons s t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      ring

theorem sum_append_parts (l : List ResStep) :
    (l.map (fun s => s.left.length + s.right.length + s.out.length)).sum =
      (l.map (fun s => s.left.length)).sum + (l.map (fun s => s.right.length)).sum
        + (l.map (fun s => s.out.length)).sum := by
  induction l with
  | nil => simp
  | cons s t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

theorem sum_stepScan (π : ResProof) :
    (π.map stepScanCost).sum = (π.map (fun s => s.left.length)).sum
      + (π.map (fun s => s.right.length)).sum
        + (π.map (fun s => s.out.length)).sum := by
  induction π with
  | nil => simp [stepScanCost]
  | cons s t ih =>
      simp only [stepScanCost, List.map_cons, List.sum_cons, ih]
      ring

/-- 逐字展开：`proofSize π + |π|·2(|φ|+|π|+1)`。 -/
theorem refuteCheckCost_eq (π : ResProof) (φ : CNF) :
    refuteCheckCost π φ = proofSize π + π.length * (2 * (φ.length + π.length + 1)) := by
  unfold refuteCheckCost
  rw [sum_map_add_const (f := stepScanCost), sum_stepScan]
  unfold proofSize
  rw [sum_append_parts]

/-- **`refute_check_cost`**：判定代价 ≤ `|π| · 2(|φ|+|π|+1)`。 -/
theorem refute_check_cost (π : ResProof) (φ : CNF) :
    refuteCheckCost π φ ≤ proofMeasure π * (2 * (φ.length + π.length + 1)) := by
  rw [refuteCheckCost_eq]
  unfold proofMeasure
  nlinarith [Nat.le_add_right (proofSize π) π.length,
    Nat.le_add_left π.length (proofSize π), Nat.zero_le π.length, Nat.zero_le (φ.length)]

/-- 哈希模型：父句查找常数时间，剩 `proofSize π + |π|·(|φ|+1)`。 -/
def refuteCheckCostHashed (π : ResProof) (φ : CNF) : ℕ :=
  proofSize π + π.length * (φ.length + 1)

/-- **`refute_check_cost_hashed`**：`≤ |π|·(|φ|+2)` = `|π|·(|φ|+1) + |π|`。
与任务书 `|π|·(|φ|+1)` 差一个 `|π|` 的符号扫描项，如实保留。 -/
theorem refute_check_cost_hashed (π : ResProof) (φ : CNF) :
    refuteCheckCostHashed π φ ≤ proofMeasure π * (φ.length + 2) := by
  unfold refuteCheckCostHashed proofMeasure
  nlinarith [Nat.le_add_right (proofSize π) π.length,
    Nat.le_add_left π.length (proofSize π), Nat.zero_le π.length, Nat.zero_le (φ.length)]

/-! ## §5 合成：整个提取流程 -/

def analysisCost (π : ResProof) (φ : CNF) : ℕ :=
  refuteCheckCost π φ + extractWork φ π

/-- **`analysis_cost`**：`≤ |π|·2(|φ|+|π|+1) + (2|φ|²+3|φ|+2)`。 -/
theorem analysis_cost (π : ResProof) (φ : CNF) :
    analysisCost π φ ≤
      proofMeasure π * (2 * (φ.length + π.length + 1)) + propagateCost φ := by
  unfold analysisCost
  have h1 := refute_check_cost π φ
  have h2 := extract_cost_bounded φ π
  omega

/-- 传播项写成 `2(|φ|+1)²`（任务书要求的形状）。 -/
theorem analysis_cost_poly (π : ResProof) (φ : CNF) :
    analysisCost π φ ≤
      proofMeasure π * (2 * (φ.length + π.length + 1))
        + 2 * (φ.length + 1) * (φ.length + 1) := by
  have h := analysis_cost π φ
  have hp := propagateCost_poly φ
  omega

/-- **单一式子的 poly(|π|+|φ|)**：`≤ 8·(|π|+|φ|+1)²`。 -/
theorem analysis_cost_square (π : ResProof) (φ : CNF) :
    analysisCost π φ ≤ 8 * (proofMeasure π + φ.length + 1) *
      (proofMeasure π + φ.length + 1) := by
  have h := analysis_cost_poly π φ
  have hh : (analysisCost π φ : ℤ) ≤
      (proofMeasure π : ℤ) * (2 * ((φ.length : ℤ) + π.length + 1)) +
        2 * ((φ.length : ℤ) + 1) * ((φ.length : ℤ) + 1) := by exact_mod_cast h
  have hl : (π.length : ℤ) ≤ (proofMeasure π : ℤ) := by
    exact_mod_cast Nat.le_add_left π.length (proofSize π)
  have hm : (0 : ℤ) ≤ (proofMeasure π : ℤ) := by exact_mod_cast Nat.zero_le _
  have hn : (0 : ℤ) ≤ (φ.length : ℤ) := by exact_mod_cast Nat.zero_le _
  have hgoal : (analysisCost π φ : ℤ) ≤
      8 * ((proofMeasure π : ℤ) + φ.length + 1) *
        ((proofMeasure π : ℤ) + φ.length + 1) := by nlinarith
  exact_mod_cast hgoal

/-! ## §6 实例：`php 2`（9 子句）的 11 步反驳 -/

open PvsNP.PHP (php phpVar)

/-- 构造辅助，省掉重复字段名。 -/
def rstep (p : ℕ) (l r o : Clause) : ResStep :=
  { pivot := p, left := l, right := r, out := o }

/-- `php 2` 的 11 步反驳（DP 消元顺序 0,1,2,4,3,7）：
`(¬c∨b) (b∨¬e) (¬e∨d) (b∨d) (¬e∨¬d) (¬e∨¬f) (d∨¬f) (¬e) (¬f) (f) ()`。 -/
def php2Proof : ResProof :=
  [ rstep (phpVar 0 0) [(phpVar 0 0, true), (phpVar 0 1, true)]
      [(phpVar 0 0, false), (phpVar 1 0, false)] [(phpVar 1 0, false), (phpVar 0 1, true)],
    rstep (phpVar 0 0) [(phpVar 0 0, true), (phpVar 0 1, true)]
      [(phpVar 0 0, false), (phpVar 2 0, false)] [(phpVar 0 1, true), (phpVar 2 0, false)],
    rstep (phpVar 1 0) [(phpVar 1 0, true), (phpVar 1 1, true)]
      [(phpVar 1 0, false), (phpVar 2 0, false)] [(phpVar 2 0, false), (phpVar 1 1, true)],
    rstep (phpVar 1 0) [(phpVar 1 0, true), (phpVar 1 1, true)]
      [(phpVar 1 0, false), (phpVar 0 1, true)] [(phpVar 0 1, true), (phpVar 1 1, true)],
    rstep (phpVar 0 1) [(phpVar 0 1, true), (phpVar 2 0, false)]
      [(phpVar 0 1, false), (phpVar 1 1, false)] [(phpVar 2 0, false), (phpVar 1 1, false)],
    rstep (phpVar 0 1) [(phpVar 0 1, true), (phpVar 2 0, false)]
      [(phpVar 0 1, false), (phpVar 2 1, false)] [(phpVar 2 0, false), (phpVar 2 1, false)],
    rstep (phpVar 0 1) [(phpVar 0 1, true), (phpVar 1 1, true)]
      [(phpVar 0 1, false), (phpVar 2 1, false)] [(phpVar 1 1, true), (phpVar 2 1, false)],
    rstep (phpVar 1 1) [(phpVar 2 0, false), (phpVar 1 1, true)]
      [(phpVar 2 0, false), (phpVar 1 1, false)] [(phpVar 2 0, false)],
    rstep (phpVar 1 1) [(phpVar 1 1, true), (phpVar 2 1, false)]
      [(phpVar 1 1, false), (phpVar 2 1, false)] [(phpVar 2 1, false)],
    rstep (phpVar 2 0) [(phpVar 2 0, true), (phpVar 2 1, true)]
      [(phpVar 2 0, false)] [(phpVar 2 1, true)],
    rstep (phpVar 2 1) [(phpVar 2 1, true)] [(phpVar 2 1, false)] [] ]

theorem php2_refutation : IsRefutation php2Proof (php 2) :=
  isRefutationB_iff _ _ |>.mp (by decide)

/-! ## §7 `#eval`：代价数值 -/

-- 11 步判定 + 规模 (11, 58, 69)；公式 9 子句 / 18 字面量
#eval isRefutationB php2Proof (php 2)
#eval (php2Proof.length, proofSize php2Proof, proofMeasure php2Proof)
#eval ((php 2).length, ((php 2).map List.length).sum)
-- 传播上界 191；实际 18（第一轮 9+9，无单元即停）
#eval propagateCost (php 2)
#eval (propagateWorkAux (php 2) 10 (fun _ => none)).1
-- 非反驳 18；反驳 0（判定已返回 none）
#eval (extractWork (php 2) [], extractWork (php 2) php2Proof)
-- 判定：诚实模型 520，哈希模型 168
#eval refuteCheckCost php2Proof (php 2)
#eval refuteCheckCostHashed php2Proof (php 2)
-- 合成：反驳路径 520；非反驳路径 18
#eval (analysisCost php2Proof (php 2), analysisCost [] (php 2))
-- 小实例 `(x₀)∧(¬x₀)`：|φ|=2，上界 16，实际传播 3+2 = 5
#eval propagateCost ([[(0, true)], [(0, false)]] : CNF)
#eval (extractWork ([[(0, true)], [(0, false)]] : CNF) [],
  analysisCost [] ([[(0, true)], [(0, false)]] : CNF))

end PvsNP.ExtractCost
