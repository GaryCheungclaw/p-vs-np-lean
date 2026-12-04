/-
  PvsNP/CanonicalTree.lean — §FFFF1 后半：规范决策树（canonTree）与主定理

  在 `CanonicalTreeBase` 的改写 `restrictDNF` 之上，用**燃料**（fuel）迭代定义规范决策树
  `canonTreeAux`（不用 `partial`），并证明：
  * `canonTree_correct`：对一切赋值，树的求值 = 原 DNF 在 `lift v` 下的求值；
  * `canonTree_depth_le`：`dtDepth ≤ 宽度 × 项数`（平凡界，经字面量总数）。

  ⚠️ 诚实条款：**概率部分（为什么大概率变浅）不在这张卡里**。零 sorry / 零新公理。

  实现说明：结点下标由参数 `f : Lit → Fin (n+1)` 给出（对 d 里的文字要求 `f l = l.var`），
  定义里不含证明项，避免与证明项的可定义相等性纠缠。
-/

import PvsNP.CanonicalTreeBase
import Mathlib.Tactic

namespace PvsNP.CanonicalTree

open PvsNP.Dnf
open PvsNP.DecisionTree
open PvsNP.RestrictionBase

variable {n : ℕ}

/-! ## §5 规范决策树（燃料版） -/

/-- 空项存在 ⇒ DNF 恒真。 -/
lemma dnfEval_of_any_isEmpty (σ : ℕ → Bool) {d : DNF}
    (h : d.any (fun T => T.isEmpty) = true) : Dnf.dnfEval σ d = true := by
  obtain ⟨T, hT, hTe⟩ := List.any_eq_true.mp h
  have hT' : T = [] := by simpa using hTe
  subst hT'
  exact List.any_eq_true.mpr ⟨[], hT, rfl⟩

/-- 规模为 0 且没有空项 ⇒ 空 DNF。 -/
lemma size_eq_zero_nil {d : DNF} (h : Dnf.size d = 0) (hne : ∀ T ∈ d, T ≠ []) : d = [] := by
  cases d with
  | nil => rfl
  | cons T ts =>
      exfalso
      have h1 : T.length + Dnf.size ts = 0 := by
        simpa [Dnf.size, List.sum_cons] using h
      have hT : T.length = 0 := by omega
      have hT' : T = [] := by cases T with | nil => rfl | cons a as => simp at hT
      exact hne T List.mem_cons_self hT'

/-- 限制后的文字都来自原 DNF（只删不增）。 -/
lemma mem_restrictDNF {i : ℕ} {b : Bool} :
    ∀ {d : DNF} {T : Term} {l : Dnf.Lit}, T ∈ restrictDNF i b d → l ∈ T → ∃ T₀ ∈ d, l ∈ T₀
  | [], T, l, hT, _ => by simp [restrictDNF] at hT
  | t :: ts, T, l, hT, hl => by
      rw [show restrictDNF i b (t :: ts) = keepTerm i b t ++ restrictDNF i b ts from rfl] at hT
      rcases List.mem_append.mp hT with hT | hT
      · unfold keepTerm at hT
        cases hr : restrictTerm i b t with
        | none => simp [hr] at hT
        | some r =>
            simp only [hr, List.mem_singleton] at hT
            rw [hT] at hl
            have hrd : r = dropVar i t := restrictTerm_some hr
            rw [hrd, dropVar] at hl
            exact ⟨t, List.mem_cons_self, (List.mem_filter.mp hl).1⟩
      · obtain ⟨T₀, hT₀, hl₀⟩ := mem_restrictDNF hT hl
        exact ⟨T₀, List.mem_cons_of_mem _ hT₀, hl₀⟩

/-- 规范决策树（燃料版）。`f` 给出结点下标；对 `d` 里出现的文字要求 `f l = l.var`。 -/
def canonTreeAux (f : Dnf.Lit → Fin (n + 1)) : ℕ → DNF → DT (n + 1)
  | 0, d => if d.any (fun T => T.isEmpty) = true then .leaf true else .leaf false
  | fuel + 1, d =>
      if hd : d = [] then .leaf false
      else if d.any (fun T => T.isEmpty) = true then .leaf true
      else
        match chosen d with
        | [] => .leaf true
        | l :: _ => .node (f l)
            (canonTreeAux f fuel (restrictDNF l.var false d))
            (canonTreeAux f fuel (restrictDNF l.var true d))

/-- `lift` 在 `Fin (n+1)` 坐标上就是原赋值。 -/
lemma lift_apply' (v : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    PvsNP.SwitchingStatement.lift v (i : ℕ) = v i := by
  simp [PvsNP.SwitchingStatement.lift, i.isLt]

/-! ## §6 主定理：算得对 -/

theorem canonTreeAux_correct (f : Dnf.Lit → Fin (n + 1)) (fuel : ℕ) :
    ∀ (d : DNF), Dnf.size d ≤ fuel →
      (∀ T ∈ d, ∀ l ∈ T, (f l : ℕ) = l.var) →
      ∀ v : Fin (n + 1) → Bool,
        dtEval v (canonTreeAux f fuel d) = Dnf.dnfEval (PvsNP.SwitchingStatement.lift v) d := by
  induction fuel with
  | zero =>
      intro d hsz hb v
      have hsz0 : Dnf.size d = 0 := Nat.le_zero.mp hsz
      by_cases he : d.any (fun T => T.isEmpty) = true
      · rw [show canonTreeAux f 0 d = DT.leaf true from by simp [canonTreeAux, he]]
        exact (dnfEval_of_any_isEmpty _ he).symm
      · have hd : d = [] := size_eq_zero_nil hsz0 (by
          intro T hT hTnil
          exact he (List.any_eq_true.mpr ⟨T, hT, by simpa [hTnil]⟩))
        subst hd
        rw [show canonTreeAux f 0 [] = DT.leaf false from by simp [canonTreeAux]]
        rfl
  | succ k ih =>
      intro d hsz hb v
      by_cases hd : d = []
      · subst hd
        rw [show canonTreeAux f (k + 1) [] = DT.leaf false from by simp [canonTreeAux]]
        rfl
      · by_cases he : d.any (fun T => T.isEmpty) = true
        · rw [show canonTreeAux f (k + 1) d = DT.leaf true from by simp [canonTreeAux, hd, he]]
          exact (dnfEval_of_any_isEmpty _ he).symm
        · obtain ⟨l, ls, hch⟩ : ∃ l ls, chosen d = l :: ls := by
            cases hcd : chosen d with
            | cons l ls => exact ⟨l, ls, rfl⟩
            | nil =>
                have hempty : d.any (fun T => T.isEmpty) = true :=
                  List.any_eq_true.mpr ⟨[], by simpa [hcd] using chosen_mem d hd, rfl⟩
                exact absurd hempty he
          have hlmem : l ∈ chosen d := by rw [hch]; simp
          have hmem : chosen d ∈ d := chosen_mem d hd
          have hlt : Dnf.size (restrictDNF l.var true d) ≤ k := by
            have := restrictDNF_size_lt l.var true d ⟨chosen d, hmem, l, hlmem, rfl⟩
            omega
          have hlf : Dnf.size (restrictDNF l.var false d) ≤ k := by
            have := restrictDNF_size_lt l.var false d ⟨chosen d, hmem, l, hlmem, rfl⟩
            omega
          have hbf : ∀ T ∈ restrictDNF l.var false d, ∀ l' ∈ T, (f l' : ℕ) = l'.var := by
            intro T hT l' hl'
            obtain ⟨T₀, hT₀, hl₀⟩ := mem_restrictDNF hT hl'
            exact hb T₀ hT₀ l' hl₀
          have hbt : ∀ T ∈ restrictDNF l.var true d, ∀ l' ∈ T, (f l' : ℕ) = l'.var := by
            intro T hT l' hl'
            obtain ⟨T₀, hT₀, hl₀⟩ := mem_restrictDNF hT hl'
            exact hb T₀ hT₀ l' hl₀
          have hnode : canonTreeAux f (k + 1) d
              = DT.node (f l)
                  (canonTreeAux f k (restrictDNF l.var false d))
                  (canonTreeAux f k (restrictDNF l.var true d)) := by
            simp [canonTreeAux, hd, he, hch]
          rw [hnode, DecisionTree.dtEval]
          have hcond : PvsNP.SwitchingStatement.lift v (l.var) = v (f l) := by
            rw [← hb (chosen d) hmem l hlmem]
            exact lift_apply' v (f l)
          rw [← hcond]
          by_cases hv : PvsNP.SwitchingStatement.lift v (l.var) = true
          · rw [if_pos hv]
            rw [ih (restrictDNF l.var true d) hlt hbt v]
            exact restrictDNF_correct _ l.var true hv d
          · rw [if_neg hv]
            rw [ih (restrictDNF l.var false d) hlf hbf v]
            exact restrictDNF_correct _ l.var false (by simpa using hv) d

/-! ## §7 深度的平凡界：≤ 字面量总数 -/

theorem canonTreeAux_depth (f : Dnf.Lit → Fin (n + 1)) (fuel : ℕ) :
    ∀ d : DNF, dtDepth (canonTreeAux f fuel d) ≤ Dnf.size d := by
  induction fuel with
  | zero =>
      intro d
      by_cases he : d.any (fun T => T.isEmpty) = true
      · rw [show canonTreeAux f 0 d = DT.leaf true from by simp [canonTreeAux, he]]
        simp [dtDepth]
      · rw [show canonTreeAux f 0 d = DT.leaf false from by simp [canonTreeAux, he]]
        simp [dtDepth]
  | succ k ih =>
      intro d
      by_cases hd : d = []
      · subst hd
        rw [show canonTreeAux f (k + 1) [] = DT.leaf false from by simp [canonTreeAux]]
        simp [dtDepth]
      · by_cases he : d.any (fun T => T.isEmpty) = true
        · rw [show canonTreeAux f (k + 1) d = DT.leaf true from by simp [canonTreeAux, hd, he]]
          simp [dtDepth]
        · obtain ⟨l, ls, hch⟩ : ∃ l ls, chosen d = l :: ls := by
            cases hcd : chosen d with
            | cons l ls => exact ⟨l, ls, rfl⟩
            | nil =>
                have hempty : d.any (fun T => T.isEmpty) = true :=
                  List.any_eq_true.mpr ⟨[], by simpa [hcd] using chosen_mem d hd, rfl⟩
                exact absurd hempty he
          have hlmem : l ∈ chosen d := by rw [hch]; simp
          have hmem : chosen d ∈ d := chosen_mem d hd
          have hpos : 0 < Dnf.size d := by
            have hle := length_le_size hmem
            rw [hch] at hle
            simp at hle
            omega
          have hF : Dnf.size (restrictDNF l.var false d) < Dnf.size d :=
            restrictDNF_size_lt l.var false d ⟨chosen d, hmem, l, hlmem, rfl⟩
          have hT : Dnf.size (restrictDNF l.var true d) < Dnf.size d :=
            restrictDNF_size_lt l.var true d ⟨chosen d, hmem, l, hlmem, rfl⟩
          have e1 := ih (restrictDNF l.var false d)
          have e2 := ih (restrictDNF l.var true d)
          rw [show canonTreeAux f (k + 1) d
                = DT.node (f l) (canonTreeAux f k (restrictDNF l.var false d))
                    (canonTreeAux f k (restrictDNF l.var true d)) from by
              simp [canonTreeAux, hd, he, hch]]
          have hm : max (dtDepth (canonTreeAux f k (restrictDNF l.var false d)))
              (dtDepth (canonTreeAux f k (restrictDNF l.var true d))) ≤ Dnf.size d - 1 :=
            max_le (by omega) (by omega)
          show 1 + max (dtDepth (canonTreeAux f k (restrictDNF l.var false d)))
              (dtDepth (canonTreeAux f k (restrictDNF l.var true d))) ≤ Dnf.size d
          omega

/-- 宽度 `w`、`d` 有 `m` 项 ⇒ 字面量总数 ≤ `w * m`。 -/
theorem size_le_width_mul (d : DNF) (w : ℕ) (hw : ∀ T ∈ d, T.length ≤ w) :
    Dnf.size d ≤ d.length * w := by
  induction d with
  | nil => simp [Dnf.size]
  | cons t ts ih0 =>
      have ht : t.length ≤ w := hw t (List.mem_cons_self)
      have hts : ∀ T ∈ ts, T.length ≤ w :=
        fun T hT => hw T (List.mem_cons_of_mem _ hT)
      have ih := ih0 hts
      rw [size_cons, List.length_cons]
      have h2 : w + ts.length * w = (ts.length + 1) * w := by ring
      omega

/-! ## §8 交付形态：无假设的 `canonTree` 与主定理 -/

/-- 任意文字映射进 `Fin (m+1)`：界内的用自己，界外的落到 0（界外文字不会被用到）。 -/
def defaultFin (m : ℕ) (l : Dnf.Lit) : Fin (m + 1) :=
  if h : l.var < m + 1 then ⟨l.var, h⟩ else ⟨0, Nat.succ_pos m⟩

lemma defaultFin_val (m : ℕ) {l : Dnf.Lit} (h : l.var < m + 1) :
    (defaultFin m l : ℕ) = l.var := by
  simp [defaultFin, h]

/-- **规范决策树**：无任何假设的纯函数。 -/
def canonTree (m : ℕ) (d : DNF) : DT (m + 1) :=
  canonTreeAux (defaultFin m) (Dnf.size d + 1) d

/-- **主定理 `canonTree_correct`**：对一切赋值，规范树的求值 = 原 DNF 的求值。 -/
theorem canonTree_correct (m : ℕ) (d : DNF) (hb : ∀ T ∈ d, ∀ l ∈ T, l.var < m + 1)
    (v : Fin (m + 1) → Bool) :
    dtEval v (canonTree m d) = Dnf.dnfEval (PvsNP.SwitchingStatement.lift v) d :=
  canonTreeAux_correct (defaultFin m) _ d (Nat.le_succ _)
    (fun T hT l hl => defaultFin_val m (hb T hT l hl)) v

/-- **深度界**：宽度 ≤ w、项数 = d.length ⇒ `dtDepth ≤ w × 项数`（平凡界）。 -/
theorem canonTree_depth_le (m : ℕ) (d : DNF) (w : ℕ) (hw : ∀ T ∈ d, T.length ≤ w) :
    dtDepth (canonTree m d) ≤ w * d.length := by
  have h1 : dtDepth (canonTree m d) ≤ Dnf.size d :=
    canonTreeAux_depth (defaultFin m) (Dnf.size d + 1) d
  have h2 : Dnf.size d ≤ d.length * w := size_le_width_mul d w hw
  calc dtDepth (canonTree m d) ≤ Dnf.size d := h1
    _ ≤ d.length * w := h2
    _ = w * d.length := Nat.mul_comm _ _

/-! ## §9 小例子（`#eval`，不是 `native_decide`） -/

/-- `n = 1` 的 DNF：`x₀`（单项）。规范树应当是沿 `x₀` 分支的树。 -/
def exDNF : DNF := [[Dnf.Lit.pos 0]]

#eval chosen exDNF
#eval dtEval (fun i : Fin 2 => decide (i = 0))
  (canonTreeAux (n := 1) (fun _ : Dnf.Lit => (0 : Fin 2)) 3 exDNF)
#eval dtEval (fun i : Fin 2 => decide (i = 0)) (canonTree 1 exDNF)
#eval Dnf.dnfEval (fun i => decide (i = 0)) exDNF

/-- 更刁的例子：`(x0 ∧ x1) ∨ ¬x0`。四个赋值下树与 DNF 必须逐个相等。 -/
def exDNF2 : DNF := [[Dnf.Lit.pos 0, Dnf.Lit.pos 1], [Dnf.Lit.neg 0]]

#eval [true, false].map (fun a => [true, false].map (fun b =>
  (dtEval (fun i : Fin 2 => if i = 0 then a else b) (canonTree 1 exDNF2),
   Dnf.dnfEval (fun i => if i = 0 then a else b) exDNF2)))
#eval dtDepth (canonTree 1 exDNF2)

/-! ## §10 公理自检 -/

#print axioms restrictDNF_correct
#print axioms canonTreeAux_correct
#print axioms canonTreeAux_depth
#print axioms canonTree_correct
#print axioms canonTree_depth_le

end PvsNP.CanonicalTree
