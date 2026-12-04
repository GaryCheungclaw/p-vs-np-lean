/-
  PvsNP/RestrictionBase.lean — AC⁰ 第一块砖：限制（restriction）的**集合表示**与改写语义

  为什么另起文件：`PvsNP/Restriction.lean` 用**全函数** `Partial := ℕ → Option Bool`
  做三值求值；本文件用**集合表示** `Restriction n := Finset (ℕ × Bool)`，
  把限制看成**改写**（真把 DNF 改成新 DNF：删被杀项、删已满足文字），再证求值不变。
  两者互补：集合表示好谈「相容性 / 支撑 / 计数」，全函数好谈「复合」。

  做了什么：
  1. `Restriction n`、`Compatible ρ σ`（赋值 σ 与 ρ 相符）；
  2. `applyTermR`：项被改写 —— 文字冲突 ⇒ 整项被杀（`none`）；文字被满足 ⇒ 删掉；否则保留；
  3. `applyDNF`：DNF 被改写 —— 被杀项删掉；某项变空（恒真）⇒ 整体恒真
     （用 `Option DNF` 的 `none` 表示「恒真」，`some d` 表示改写结果）；
  4. **核心 `applyDNF_correct`**：相容赋值下改写前后求值相等；
  5. **`term_survives_count`**：宽度 `k`、变量互异的项，在「每坐标以概率 p 保留、
     保留时随机赋值」下被杀的概率 `= 1 - (1 - p/2)^k`（带重数有理数精确计数：
     不赋值记 `1-p` 份，赋 0/1 各 `p/2` 份）。

  ⚠️ 勘误：题面写的 `1 - ((1-p)/2)^w` 在 `p = 0` 时给出 `1 - 2^{-w} ≠ 0`，
  但 p = 0（什么都不保留）时杀死概率必为 0。正确式子 `1 - (1 - p/2)^w`：
  每个文字不被证伪的概率是 `1 - p/2`，逐坐标独立相乘。本文件证的是正确式子。

  零 `sorry` / `admit` / 新 `axiom`；不用 `native_decide`。
-/

import PvsNP.Dnf
import PvsNP.Restriction

namespace PvsNP.RestrictionBase

set_option linter.unusedVariables false

/-! ## §1 限制与相容性 -/

/-- 限制：坐标-值对的有限集合。（`n` 是坐标上界，用于 `Compatible`。） -/
abbrev Restriction (n : ℕ) := Finset (ℕ × Bool)

/-- 赋值 `σ : ℕ → Bool` 与限制 `ρ` **相符**：`ρ` 里每条 `(i, b)` 都要求
    `i < n` 且 `σ i = b`。若 `ρ` 自相矛盾（同一坐标两个值），则没有赋值相符 —— 这是对的。 -/
def Compatible {n : ℕ} (ρ : Restriction n) (σ : ℕ → Bool) : Prop :=
  ∀ (i : ℕ) (b : Bool), (i, b) ∈ ρ → i < n ∧ σ i = b

/-- 把 `Fin n` 上的赋值扩成 `ℕ` 上的全赋值（越界一律 `false`）。
    这样 `Fin n → Bool` 口径也能直接接到 `dnfEval`（它吃 `ℕ → Bool`）。 -/
def extend {n : ℕ} (v : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then v ⟨i, h⟩ else false

lemma compatible_extend {n : ℕ} {ρ : Restriction n} {v : Fin n → Bool}
    (h : ∀ (i : ℕ) (b : Bool), (i, b) ∈ ρ → ∃ hlt : i < n, v ⟨i, hlt⟩ = b) :
    Compatible ρ (extend v) := by
  intro i b hb
  obtain ⟨hlt, hv⟩ := h i b hb
  refine ⟨hlt, ?_⟩
  simpa [extend, hlt] using hv

/-! ## §2 文字的「要求值」 -/

/-- 文字要让自身为真，要求它的变量取的值。 -/
def need : Dnf.Lit → Bool
  | .pos _ => true
  | .neg _ => false

/-- 文字为真 ⟺ 赋值在它的变量上取「要求值」。 -/
lemma litEval_eq_true_iff {σ : ℕ → Bool} (l : Dnf.Lit) :
    Dnf.litEval σ l = true ↔ σ l.var = need l := by cases l <;> simp [Dnf.litEval, Dnf.Lit.var, need]

/-- 文字为假 ⟺ 赋值在它的变量上取「要求值的否定」。 -/
lemma litEval_eq_false_iff {σ : ℕ → Bool} (l : Dnf.Lit) :
    Dnf.litEval σ l = false ↔ σ l.var = !(need l) := by cases l <;> simp [Dnf.litEval, Dnf.Lit.var, need]

/-- 限制「杀死」某个文字：它给该文字的变量赋了让它为假的值。（返回 `Bool` 便于计算。） -/
def killsLit {n : ℕ} (ρ : Restriction n) (l : Dnf.Lit) : Bool :=
  decide ((l.var, !(need l)) ∈ ρ)

/-- 限制「满足」某个文字：它给该文字的变量赋了让它为真的值。 -/
def satLit {n : ℕ} (ρ : Restriction n) (l : Dnf.Lit) : Bool :=
  decide ((l.var, need l) ∈ ρ)

lemma killsLit_iff {n : ℕ} (ρ : Restriction n) (l : Dnf.Lit) :
    killsLit ρ l = true ↔ (l.var, !(need l)) ∈ ρ := by simp [killsLit]

lemma satLit_iff {n : ℕ} (ρ : Restriction n) (l : Dnf.Lit) :
    satLit ρ l = true ↔ (l.var, need l) ∈ ρ := by simp [satLit]

/-! ## §3 项的改写 -/

/-- 项被限制改写：`none` = 被杀（有文字冲突）；`some t'` = 幸存，`t'` 是删掉已满足文字后的残余项（可能为空 = 恒真项）。 -/
def applyTermR {n : ℕ} (ρ : Restriction n) : Dnf.Term → Option Dnf.Term
  | [] => some []
  | l :: t =>
      match applyTermR ρ t with
      | none => none
      | some t' =>
          if killsLit ρ l then none
          else if satLit ρ l then some t'
          else some (l :: t')

/-- 项级「改写后求值」：被杀 ⇒ `false`；幸存 ⇒ 新项求值。 -/
def evalTermOpt (σ : ℕ → Bool) : Option Dnf.Term → Bool
  | none => false
  | some t' => Dnf.termEval σ t'

/-- **项级正确性**：相容赋值下改写一项不改变它的求值。 -/
theorem termEval_applyTermR {n : ℕ} {ρ : Restriction n} {σ : ℕ → Bool}
    (hc : Compatible ρ σ) (t : Dnf.Term) :
    Dnf.termEval σ t = evalTermOpt σ (applyTermR ρ t) := by
  induction t with
  | nil => rfl
  | cons l t ih =>
      have hstep : applyTermR ρ (l :: t)
          = (match applyTermR ρ t with
             | none => none
             | some t' =>
                 if killsLit ρ l then none
                 else if satLit ρ l then some t'
                 else some (l :: t')) := rfl
      rw [hstep]
      cases ht : applyTermR ρ t with
      | none =>
          have : Dnf.termEval σ (l :: t)
              = (Dnf.litEval σ l && Dnf.termEval σ t) := by
            simp [Dnf.termEval, List.all_cons]
          rw [this, ih, ht]
          simp [evalTermOpt]
      | some t' =>
          have hunfold : Dnf.termEval σ (l :: t)
              = (Dnf.litEval σ l && Dnf.termEval σ t) := by
            simp [Dnf.termEval, List.all_cons]
          rw [hunfold, ih, ht]
          dsimp only
          by_cases hk : killsLit ρ l = true
          · -- 文字被证伪：整项为假
            have hmem : (l.var, !(need l)) ∈ ρ := (killsLit_iff ρ l).mp hk
            have hfalse : Dnf.litEval σ l = false := by
              rw [litEval_eq_false_iff]
              exact (hc l.var (!(need l)) hmem).2
            simp [evalTermOpt, hk, hfalse]
          · by_cases hs : satLit ρ l = true
            · -- 文字被满足：从项里删掉
              have hmem : (l.var, need l) ∈ ρ := (satLit_iff ρ l).mp hs
              have htrue : Dnf.litEval σ l = true := by
                rw [litEval_eq_true_iff]
                exact (hc l.var (need l) hmem).2
              simp [evalTermOpt, hk, hs, htrue]
            · -- 文字未被触及：保留
              simp [evalTermOpt, hk, hs, Dnf.termEval, List.all_cons]

/-! ## §4 DNF 的改写与核心正确性定理 -/

/-- DNF 被限制改写：`none` = 整体恒真（有项被满足成空项）；
    `some d'` = 改写结果（被杀项已删）。 -/
def applyDNF {n : ℕ} (ρ : Restriction n) : Dnf.DNF → Option Dnf.DNF
  | [] => some []
  | t :: ts =>
      match applyTermR ρ t with
      | none => applyDNF ρ ts
      | some t' =>
          if t'.isEmpty then none
          else
            match applyDNF ρ ts with
            | none => none
            | some ts' => some (t' :: ts')

/-- DNF 级「改写后求值」：`none`（恒真）⇒ `true`。 -/
def evalDnfOpt (σ : ℕ → Bool) : Option Dnf.DNF → Bool
  | none => true
  | some d => Dnf.dnfEval σ d

/-- **核心定理**：`ρ` 与 `σ` 相符 ⇒ 改写后的 DNF 与原来求值相同。 -/
theorem applyDNF_correct {n : ℕ} (ρ : Restriction n) (d : Dnf.DNF) (σ : ℕ → Bool)
    (hc : Compatible ρ σ) :
    evalDnfOpt σ (applyDNF ρ d) = Dnf.dnfEval σ d := by
  induction d with
  | nil => rfl
  | cons t ts ih =>
      have hstep : applyDNF ρ (t :: ts)
          = (match applyTermR ρ t with
             | none => applyDNF ρ ts
             | some t' =>
                 if t'.isEmpty then none
                 else
                   match applyDNF ρ ts with
                   | none => none
                   | some ts' => some (t' :: ts')) := rfl
      have hterm := termEval_applyTermR hc t
      have hd : Dnf.dnfEval σ (t :: ts)
          = (Dnf.termEval σ t || Dnf.dnfEval σ ts) := by
        simp [Dnf.dnfEval, List.any_cons]
      rw [hstep, hd, hterm]
      cases ht : applyTermR ρ t with
      | none =>
          -- 该项被杀：直接从 DNF 里消失，求值贡献 false
          dsimp only [evalTermOpt]
          rw [ih]
          simp
      | some t' =>
          dsimp only [evalTermOpt]
          rcases t' with _ | ⟨l, ls⟩
          · -- 项被满足成空项：整体恒真
            simp only [List.isEmpty_nil]
            rfl
          · -- 项非空：继续看尾巴
            have he : (l :: ls).isEmpty = false := rfl
            simp only [he]
            cases hs : applyDNF ρ ts with
            | none =>
                simp only [evalDnfOpt]
                have htrue : Dnf.dnfEval σ ts = true := by
                  rw [← ih, hs]; rfl
                rw [htrue]; simp
            | some ts' =>
                simp only [evalDnfOpt]
                have h1 : Dnf.dnfEval σ ts' = Dnf.dnfEval σ ts := by
                  rw [← ih, hs]; rfl
                exact congrArg (fun z => Dnf.termEval σ (l :: ls) || z) h1

/-- 具体验算：`D = x₀ ∨ (¬x₀ ∧ x₁)`，限制 `ρ = {(0, true)}` 应满足成恒真。 -/
def exD : Dnf.DNF := [[Dnf.Lit.pos 0], [Dnf.Lit.neg 0, Dnf.Lit.pos 1]]

def exR : Restriction 2 := {(0, true)}

#eval (applyDNF exR exD).isNone
#eval Dnf.dnfEval (fun i => if i = 0 then true else false) exD
/-! ## §5 计数：随机限制杀死一个项的概率（一般 p，精确有理数）

  分布：每个坐标独立地
    * 以概率 `1 - p` 不赋值（`none`），
    * 以概率 `p/2` 赋 `false`，
    * 以概率 `p/2` 赋 `true`。
  「杀死项 T」= 某个文字被赋了让它为假的值。
  则 `P(杀死) = 1 - (1 - p/2)^k`（`k` = 互异变量数）。
-/
/-- 单个坐标的权重：`none` 记 `1-p` 份，`some _` 各记 `p/2` 份。 -/
def wtp (p : ℚ) (o : Option Bool) : ℚ :=
  match o with
  | none => 1 - p
  | some _ => p / 2

lemma sum_wtp (p : ℚ) : (∑ o : Option Bool, wtp p o) = 1 := by
  rw [show (Finset.univ : Finset (Option Bool)) = {none, some false, some true} from by
    decide]
  simp [wtp]

lemma sum_wtp_ite_some (p : ℚ) (c : Bool) :
    (∑ o : Option Bool, (if o = some c then (0 : ℚ) else wtp p o)) = 1 - p / 2 := by
  rw [show (Finset.univ : Finset (Option Bool)) = {none, some false, some true} from by
    decide]
  cases c <;> simp [wtp] <;> ring

/-- 「逐坐标避开禁止值」的乘积 = 「全避开则取乘积、否则 0」。 -/
lemma prod_ite_badp (p : ℚ) {k : ℕ} (f b : Fin k → Option Bool) :
    (∏ i, (if f i = b i then (0 : ℚ) else wtp p (f i)))
      = if (∀ i, f i ≠ b i) then ∏ i, wtp p (f i) else 0 := by
  by_cases h : ∀ i, f i ≠ b i
  · simp [h]
  · simp only [h, ite_false]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- 全体限制的总权重 = 1。 -/
lemma total_weight_p (p : ℚ) (k : ℕ) :
    (∑ ρ : Fin k → Option Bool, ∏ i, wtp p (ρ i)) = 1 := by
  rw [sum_prod_fin (fun _ => wtp p)]
  have : (∏ i : Fin k, (∑ o : Option Bool, wtp p o)) = ∏ _i : Fin k, (1 : ℚ) :=
    Finset.prod_congr rfl (fun i _ => by rw [sum_wtp])
  rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow]

/-- 「没有文字被证伪」的概率 = `(1 - p/2)^k`。 -/
lemma prob_survive_p (p : ℚ) {k : ℕ} (pol : Fin k → Bool) :
    (∑ ρ : Fin k → Option Bool,
        (if (∀ i, ρ i ≠ some (!(pol i))) then ∏ i, wtp p (ρ i) else 0))
      = (1 - p / 2) ^ k := by
  have hkey : (∑ ρ : Fin k → Option Bool,
        ∏ i, (if ρ i = some (!(pol i)) then (0 : ℚ) else wtp p (ρ i)))
      = (1 - p / 2) ^ k := by
    rw [sum_prod_fin (fun i o => if o = some (!(pol i)) then (0 : ℚ) else wtp p o)]
    simp_rw [sum_wtp_ite_some]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbridge : (∑ ρ : Fin k → Option Bool,
        ∏ i, (if ρ i = some (!(pol i)) then (0 : ℚ) else wtp p (ρ i)))
      = ∑ ρ : Fin k → Option Bool,
        (if (∀ i, ρ i ≠ some (!(pol i))) then ∏ i, wtp p (ρ i) else 0) :=
    Finset.sum_congr rfl (fun ρ _ => prod_ite_badp p ρ (fun i => some (!(pol i))))
  rw [← hbridge]; exact hkey

/-- **主定理 `term_survives_count`**：宽度 `k`、变量互异的项，在
    「每坐标以概率 p 保留、保留时随机赋值」的随机限制下，
    被杀死（至少一个文字冲突）的概率 `= 1 - (1 - p/2)^k`。
    （证明在有理数上做精确计数；不需要 `0 ≤ p ≤ 1`，该恒等式对一切 `p : ℚ` 成立。） -/
theorem term_survives_count (p : ℚ) {k : ℕ} (pol : Fin k → Bool) :
    (∑ ρ : Fin k → Option Bool,
        (if ¬ (∀ i, ρ i ≠ some (!(pol i))) then ∏ i, wtp p (ρ i) else 0))
      = 1 - (1 - p / 2) ^ k := by
  have hA := prob_survive_p p pol
  have htot := total_weight_p p k
  set S : ℚ := ∑ ρ : Fin k → Option Bool,
      (if ¬ (∀ i, ρ i ≠ some (!(pol i))) then ∏ i, wtp p (ρ i) else 0) with hS
  have hsplit : (1 : ℚ) = (1 - p / 2) ^ k + S := by
    conv_lhs => rw [← htot]
    rw [← hA, hS, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ρ _ => by
      by_cases h : ∀ i, ρ i ≠ some (!(pol i))
      · simp [h]
      · simp [h])
  linarith

/-! ## §6 具体数值 -/
-- p = 1/2：1 - (3/4)^k
#eval (1 : ℚ) - (1 - (1:ℚ)/2/2)^1
#eval (1 : ℚ) - (1 - (1:ℚ)/2/2)^2
#eval (1 : ℚ) - (1 - (1:ℚ)/2/2)^3
#eval (1 : ℚ) - (1 - (1:ℚ)/2/2)^4
-- p = 1（全赋值）：1 - 2^{-k}
#eval (1 : ℚ) - (1 - (1:ℚ)/2)^1
#eval (1 : ℚ) - (1 - (1:ℚ)/2)^2
#eval (1 : ℚ) - (1 - (1:ℚ)/2)^3
#eval (1 : ℚ) - (1 - (1:ℚ)/2)^4

end PvsNP.RestrictionBase
