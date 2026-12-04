/-
  PvsNP/CoverageWitness.lean — 覆盖类 `Covered` 的机检见证（p9 §7 的反例与成员搬进仓库）

  本文件把三样原先只存在于 `/tmp` 审计稿里的东西搬进仓库，全部机检：

  1. `dnfEnc4`：n=4 的 `Covered` **非空成员**（深度 3、`widthOK (normA ·)` 真、算 PARITY₄）。
     `#eval` 得 `(true, 3, 96)`；主定理 `depth3_all_gates_uncond` 在它上面真的发射（`2 ≤ 96`）。
  2. `canonDnf4` / `canonDnf4_and_true`：n=4 的**规范 PARITY DNF**（8 项 × 4 文字，size 32，
     深度 2）与把它与恒真门 `∧[]` 合取得到的深度 3 版本（size 32）。二者都算 PARITY，
     但 `¬ widthOK (normA ·)`（`#eval` 分别得 `(false,2,32)`、`(false,3,32)`）：
     它们**不在** `Covered` 里，正是 p9 §7 的第二个反例。
  3. `parity3Gen_covered`：把 `Parity3Construct.parity3Gen n`（块编码的 PARITY₃ DNF，
     clause 宽 1..2）编码成电路 `dnfToC ·` 后，**一般 n 属于 `Covered`**（机检）。

  诚实条款：
  * `Covered` 的前提是 `widthOK (normA c)` —— 只约束「归一化后孩子全是文字的门 ≤2 孩子」，
    上层门扇入不限。故 `parity3Gen` 属于 `Covered`，但**不属于** `NatWidth2Bridge.CoveredNat`
    （`NatWidth2 ∧ Alt`）：当 `blk n ≥ 3`（即 n ≥ 6）时根 ∨ 的门扇入 = 奇重子集数 > 2
    （`#eval` 见证 n=6 时为 4），与 `NatWidth2` 冲突。两类不可互相替代。
  * `parity3Gen` 经 `dnfToC` 编码后门型严格交替（∨∘∧∘∨），`parity3Gen_width` 给 clause 宽 ≤2，
    因此前提成立；这不是凑出来的，`parity3Gen_width`/`parity3Gen_computes` 是仓库已有定理。

  零 sorry / admit / 新 axiom；不用 `native_decide`。只 import 仓库内模块 + mathlib 战术。
-/
import PvsNP.NatWidth2Bridge
open PvsNP.Target PvsNP.Depth3Normalize
set_option linter.unusedVariables false
namespace PvsNP.CoverageWitness
open PvsNP.Depth3Capstone
open PvsNP.ShortClause
open PvsNP.NatWidthBridge (widthOKb widthOKb_eq)
variable {n : ℕ}

/-- `depth3_all_gates_uncond` 真正覆盖的类：深度 ≤3、`widthOK (normA ·)`、算 PARITY。 -/
def Covered (n : ℕ) (c : Circuit n) : Prop :=
  depthC c ≤ 3 ∧ widthOK (normA c) ∧ ∀ x : Fin n → Bool, evalC c x = PvsNP.ParityDnf.parity x

/-! ## §1 n=4 的规范 PARITY DNF：算 PARITY 但 `hw` 假（p9 §7 反例一） -/

def lit4 (i : Fin 4) (b : Bool) : Circuit 4 := .lit i b
def allLits (b0 b1 b2 b3 : Bool) : Circuit 4 :=
  .and [lit4 0 b0, lit4 1 b1, lit4 2 b2, lit4 3 b3]
/-- 8 个 4-文字合取项之析取 = PARITY₄（规范 DNF，项宽 4 > 2）。 -/
def canonDnf4 : Circuit 4 :=
  .or [ allLits true true true false, allLits true true false true,
        allLits true false true true, allLits false true true true,
        allLits true false false false, allLits false true false false,
        allLits false false true false, allLits false false false true ]

lemma canonDnf4_depth : depthC canonDnf4 = 2 := by decide
lemma canonDnf4_size : sizeC canonDnf4 = 32 := by decide
lemma canonDnf4_parity :
    ∀ x : Fin 4 → Bool, evalC canonDnf4 x = PvsNP.ParityDnf.parity x := by decide
/-- 前提失败：`normA` 保留 4 宽的字面门。 -/
lemma canonDnf4_hw : ¬ widthOK (normA canonDnf4) := by rw [← widthOKb_eq]; decide

/-- 与恒真门 `∧[]` 合取：语义不变，深度真到 3。 -/
def canonDnf4_and_true : Circuit 4 := .and [canonDnf4, .and []]
lemma canonDnf4_and_true_depth : depthC canonDnf4_and_true = 3 := by decide
lemma canonDnf4_and_true_size : sizeC canonDnf4_and_true = 32 := by decide
lemma canonDnf4_and_true_parity :
    ∀ x : Fin 4 → Bool, evalC canonDnf4_and_true x = PvsNP.ParityDnf.parity x := by decide
lemma canonDnf4_and_true_hw : ¬ widthOK (normA canonDnf4_and_true) := by
  rw [← widthOKb_eq]; decide

/-! ## §2 n=4 的 `Covered` 成员：宽 2 clause 编码 4-文字项 -/

/-- 二元 ∨：用两条宽 2 clause 拼合取项。 -/
def cl (i j : Fin 4) (bi bj : Bool) : Circuit 4 := .or [.lit i bi, .lit j bj]
/-- `x0=b0 ∧ x1=b1 ∧ x2=b2 ∧ x3=b3`，用 6 条宽 2 clause 表达；
    `∧` 的孩子全是 `∨`，故 `hw` 只管最底层宽度。 -/
def term4 (b0 b1 b2 b3 : Bool) : Circuit 4 :=
  .and [ cl 0 1 b0 b1, cl 0 1 b0 (!b1), cl 0 1 (!b0) b1,
         cl 2 3 b2 b3, cl 2 3 b2 (!b3), cl 2 3 (!b2) b3 ]
def terms8 : List (Circuit 4) :=
  [ term4 true true true false, term4 true true false true,
    term4 true false true true, term4 false true true true,
    term4 true false false false, term4 false true false false,
    term4 false false true false, term4 false false false true ]
/-- 深度 3 的 PARITY₄：∨ ∘ ∧ ∘ ∨，最底层 ∨ 全是 ≤2 文字。 -/
def dnfEnc4 : Circuit 4 := .or terms8

lemma dnfEnc4_depth : depthC dnfEnc4 = 3 := by decide
lemma dnfEnc4_size : sizeC dnfEnc4 = 96 := by decide
lemma dnfEnc4_hw : widthOK (normA dnfEnc4) := by rw [← widthOKb_eq]; decide
lemma dnfEnc4_parity :
    ∀ x : Fin 4 → Bool, evalC dnfEnc4 x = PvsNP.ParityDnf.parity x := by decide

/-- 覆盖类非空。 -/
theorem coverage_nonempty : Covered 4 dnfEnc4 :=
  ⟨by rw [dnfEnc4_depth], dnfEnc4_hw, dnfEnc4_parity⟩

/-- 主定理在这条成员上真的发射（n=4 时为 `2 ≤ 96`）。 -/
theorem theorem_fires : 2 ^ (4 - 1 - 4 / 2) ≤ sizeC dnfEnc4 :=
  depth3_all_gates_uncond (by norm_num) dnfEnc4 (by rw [dnfEnc4_depth])
    dnfEnc4_hw dnfEnc4_parity

/-! ## §3 `DNF3 → Circuit` 编码与一般 n 的 `Covered` 成员 -/

def litC (l : Lit n) : Circuit n := .lit l.1 l.2
def clauseToC (cl : Clause n) : Circuit n := .or (cl.map litC)
def termToC (T : Term3 n) : Circuit n := .and (T.map clauseToC)
def dnfToC (D : DNF3 n) : Circuit n := .or (D.map termToC)

lemma evalC_clauseToC (cl : Clause n) (x : Fin n → Bool) :
    evalC (clauseToC cl) x = clauseEval x cl := by
  unfold clauseToC clauseEval
  rw [PvsNP.Target.evalC, PvsNP.Depth3Capstone.evalAny_eq, List.any_map]
  rfl

lemma evalC_termToC (T : Term3 n) (x : Fin n → Bool) :
    evalC (termToC T) x = term3Eval x T := by
  unfold termToC term3Eval
  rw [PvsNP.Target.evalC, PvsNP.Depth3Capstone.evalAll_eq]
  induction T with
  | nil => rfl
  | cons a t ih => simp [evalC_clauseToC, ih]

lemma evalC_dnfToC (D : DNF3 n) (x : Fin n → Bool) :
    evalC (dnfToC D) x = dnf3Eval x D := by
  unfold dnfToC dnf3Eval
  rw [PvsNP.Target.evalC, PvsNP.Depth3Capstone.evalAny_eq]
  induction D with
  | nil => rfl
  | cons a t ih => simp [evalC_termToC, ih]

/-- 字面量列表的深度为 0。 -/
lemma depthL_map_lit (cl : Clause n) :
    depthL (cl.map litC) = 0 := by
  induction cl with
  | nil => rfl
  | cons a t ih => simp [PvsNP.Target.depthL, litC, PvsNP.Target.depthC, ih]

lemma depthL_le_of_forall {cs : List (Circuit n)} {k : ℕ}
    (h : ∀ c ∈ cs, depthC c ≤ k) : depthL cs ≤ k := by
  induction cs with
  | nil => simp [PvsNP.Target.depthL]
  | cons a t ih =>
      have ha : depthC a ≤ k := h a (by simp)
      have ht : depthL t ≤ k := ih (fun c hc => h c (by simp [hc]))
      simp only [PvsNP.Target.depthL]
      omega

lemma depthC_clauseToC_le (cl : Clause n) : depthC (clauseToC cl) ≤ 1 := by
  rw [clauseToC, PvsNP.Target.depthC, depthL_map_lit]

lemma depthC_termToC_le (T : Term3 n) : depthC (termToC T) ≤ 2 := by
  rw [termToC, PvsNP.Target.depthC]
  have := depthL_le_of_forall (cs := T.map clauseToC) (k := 1) (fun c hc => by
    obtain ⟨cl, _, rfl⟩ := List.mem_map.mp hc
    exact depthC_clauseToC_le cl)
  omega

lemma depthC_dnfToC_le (D : DNF3 n) : depthC (dnfToC D) ≤ 3 := by
  rw [dnfToC, PvsNP.Target.depthC]
  have := depthL_le_of_forall (cs := D.map termToC) (k := 2) (fun c hc => by
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hc
    exact depthC_termToC_le T)
  omega

/-! `normA` 在这类「∨∘∧∘∨」形状上是恒等（没有同型父子可摊平）。 -/

lemma normLO_map_lit (cl : Clause n) :
    normLO (cl.map litC) = cl.map litC := by
  induction cl with
  | nil => rfl
  | cons a t ih =>
      rw [List.map_cons, normLO_cons]
      have hf : flatOrKids (litC a) = [litC a] := by simp [flatOrKids, litC, normA]
      rw [hf, ih]; rfl

lemma normA_clauseToC (cl : Clause n) : normA (clauseToC cl) = clauseToC cl := by
  simp [clauseToC, normA, normLO_map_lit]

lemma normLA_map_or (T : Term3 n) : normLA (T.map clauseToC) = T.map clauseToC := by
  induction T with
  | nil => rfl
  | cons a t ih =>
      rw [List.map_cons, normLA_cons]
      have hf : flatAndKids (clauseToC a) = [clauseToC a] := by
        simp [flatAndKids, clauseToC, normA, normLO_map_lit]
      rw [hf, ih]; rfl

lemma normA_termToC (T : Term3 n) : normA (termToC T) = termToC T := by
  simp [termToC, normA, normLA_map_or]

lemma normLO_map_termToC (D : DNF3 n) : normLO (D.map termToC) = D.map termToC := by
  induction D with
  | nil => rfl
  | cons a t ih =>
      rw [List.map_cons, normLO_cons]
      have hf : flatOrKids (termToC a) = [termToC a] := by
        simp [flatOrKids, termToC, normA, normLA_map_or]
      rw [hf, ih]; rfl

lemma normA_dnfToC (D : DNF3 n) : normA (dnfToC D) = dnfToC D := by
  simp [dnfToC, normA, normLO_map_termToC]

/-- 宽 ≤2 的 clause 编码后满足 `widthOK`（只有全文字门被约束）。 -/
lemma widthOK_clauseToC (cl : Clause n) (h : cl.length ≤ 2) :
    widthOK (clauseToC cl) := by
  unfold clauseToC widthOK
  constructor
  · intro _; simpa using h
  · intro c hc
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hc
    simp [litC, widthOK]

lemma widthOK_termToC (T : Term3 n) (h : ∀ cl ∈ T, cl.length ≤ 2) :
    widthOK (termToC T) := by
  unfold termToC widthOK
  constructor
  · intro hall
    cases T with
    | nil => simp
    | cons a t => simp [clauseToC, isLitC] at hall
  · intro c hc
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hc
    exact widthOK_clauseToC cl (h cl hcl)

lemma widthOK_dnfToC (D : DNF3 n) (h : ∀ T ∈ D, ∀ cl ∈ T, cl.length ≤ 2) :
    widthOK (dnfToC D) := by
  unfold dnfToC widthOK
  constructor
  · intro hall
    cases D with
    | nil => simp
    | cons a t => simp [termToC, isLitC] at hall
  · intro c hc
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hc
    exact widthOK_termToC T (h T hT)

/-- 一般桥：宽 ≤2 的 DNF₃ 且逐点算 PARITY ⇒ 其电路编码属于 `Covered`。 -/
theorem dnfToC_covered (D : DNF3 n)
    (hw : ∀ T ∈ D, ∀ cl ∈ T, cl.length ≤ 2)
    (hpar : ∀ x : Fin n → Bool, dnf3Eval x D = PvsNP.ParityDnf.parity x) :
    Covered n (dnfToC D) :=
  ⟨depthC_dnfToC_le D, by rw [normA_dnfToC]; exact widthOK_dnfToC D hw,
   fun x => by rw [evalC_dnfToC]; exact hpar x⟩

/-- **`parity3Gen n` 属于 `Covered`**（一般 n，机检）。 -/
theorem parity3Gen_covered (n : ℕ) :
    Covered n (dnfToC (PvsNP.Parity3Construct.parity3Gen n)) :=
  dnfToC_covered _
    (PvsNP.Parity3Construct.parity3Gen_width n)
    (fun x => PvsNP.Parity3Construct.parity3Gen_computes n x)

/-! ## §4 数值见证 -/

-- n=4 规范 DNF：hw 假、深度 2、size 32（p9 §7 反例一）
#eval (widthOKb (normA canonDnf4), depthC canonDnf4, sizeC canonDnf4)
-- 与恒真门合取版：hw 仍假、深度 3、size 32
#eval (widthOKb (normA canonDnf4_and_true), depthC canonDnf4_and_true,
  sizeC canonDnf4_and_true)
-- n=4 的 Covered 成员：hw 真、深度 3、size 96
#eval (widthOKb (normA dnfEnc4), depthC dnfEnc4, sizeC dnfEnc4)
-- n=4 绑定下界与成员规模：2^1 = 2 ≤ 96
#eval (2 ^ (4 - 1 - 4 / 2), sizeC dnfEnc4)
-- parity3Gen 的项数（= 根 ∨ 扇入）：blk 2 时 2 项（n=4）；blk 3 时 4 项（n=6）⇒ 后者不在 NatWidth2
#eval ((PvsNP.Parity3Construct.parity3Gen 4).length,
  (PvsNP.Parity3Construct.parity3Gen 6).length)

#print axioms PvsNP.CoverageWitness.coverage_nonempty
#print axioms PvsNP.CoverageWitness.theorem_fires
#print axioms PvsNP.CoverageWitness.parity3Gen_covered
end PvsNP.CoverageWitness
