/-
  PvsNP/TreeToDnfCnf.lean — §CCCC1：决策树 ⇒ 小宽度 DNF 与 CNF

  ## 这条卡在做什么

  一条标准的、完全归纳的引理：

  > 若函数 `f` 能被深度 ≤ `t` 的决策树表示，则 `f` 既是宽度 ≤ `t` 的 DNF，
  > 也是宽度 ≤ `t` 的 CNF。

  这里「宽度」= 每个合取项 / 子句里的字面量个数 ≤ `t`（`SwitchingStatement.WidthAtMost`）。

  构造是教科书的「每条根到叶路径 = 一个项」：
  * DNF：只收**走到 true 叶**的路径。路径上第 `i` 步走 `false` 分支 ⇒ 写字面量 `¬xᵢ`，
    走 `true` 分支 ⇒ 写 `xᵢ`。该项在「沿这条路径走」的输入上恰为 true，
    所以「某个 true 叶的路径被走中」⇔ 树输出 true。
  * CNF：对偶。只收**走到 false 叶**的路径，且每个文字取反
    （走 `false` 分支写字面量 `xᵢ`，走 `true` 分支写 `¬xᵢ`）。
    于是该子句恰在「不沿这条路径走」时为 true；
    全部子句为 true ⇔ 没有走到 false 叶 ⇔ 树输出 true。

  两个构造都保留「项长 ≤ 树深」：每下降一层加一个字面量。

  ## 与已有文件的关系

  * `DecisionTree.lean` 已有 `DT n` / `dtEval` / `dtDepth`（本题直接复用，不重定义）；
  * `DecisionTree.dtToDNF` 给的是 **ParityDnf 那套** `DNF n`（`Fin n × Bool` 文字）；
  * 本文件接到 **`Dnf.lean` 那套** `Dnf.DNF`（`Lit` 文字、`ℕ` 下标）上，
    因为 `SwitchingStatement.WidthAtMost` / `IsBad` 用的正是这一套。
  * `Fin n → Bool` 与 `ℕ → Bool` 之间的桥用 `SwitchingStatement.lift`。

  ## 不是新公理

  全部是结构归纳，零 sorry / 零 admit / 无 `native_decide`。
-/

import PvsNP.SwitchingStatement

namespace PvsNP.TreeToDnfCnf

open PvsNP.Dnf
open PvsNP.DecisionTree
open PvsNP.SwitchingStatement

variable {n : ℕ}

/-! ## §1 桥接：`Fin n → Bool` 嵌进 `ℕ → Bool` -/

/-- `lift` 在前 `n` 个坐标上就是原函数。 -/
lemma lift_apply (x : Fin n → Bool) (i : Fin n) : lift x i = x i := by
  simp [lift, i.isLt]

lemma litEval_lift_pos (x : Fin n → Bool) (i : Fin n) :
    litEval (lift x) (Lit.pos i) = x i := by
  simp [litEval, lift_apply]

lemma litEval_lift_neg (x : Fin n → Bool) (i : Fin n) :
    litEval (lift x) (Lit.neg i) = !(x i) := by
  simp [litEval, lift_apply]

/-! ## §2 DNF 一侧：每条走到 true 叶的路径 = 一个合取项 -/

/-- 树 → DNF。叶 `true` 给空项 `[]`（恒真，对应「根就是 true 叶」）；
    叶 `false` 给空 DNF。结点给两侧每一项**前置**一个字面量：
    走假分支 ⇒ `¬xᵢ`，走真分支 ⇒ `xᵢ`。 -/
def toDNF : DT n → DNF
  | .leaf true => [[]]
  | .leaf false => []
  | .node i lo hi =>
      (toDNF lo).map (fun T => Lit.neg i :: T) ++
      (toDNF hi).map (fun T => Lit.pos i :: T)

/-- 在每项前插入一个文字后，「任一为真」= 该文字 && 原来的「任一为真」。 -/
lemma any_map_cons (l : DNF) (x : ℕ → Bool) (l' : Lit) :
    (l.map (fun T => l' :: T)).any (termEval x) = (litEval x l' && l.any (termEval x)) := by
  induction l with
  | nil => simp
  | cons T rest ih =>
      simp only [List.map_cons, List.any_cons, termEval, List.all_cons, ih]
      cases litEval x l' <;> simp

/-- **语义**：`toDNF` 逐点等于原决策树。 -/
theorem toDNF_eval : ∀ (T : DT n) (x : Fin n → Bool),
    dnfEval (lift x) (toDNF T) = dtEval x T
  | .leaf true, x => by simp [toDNF, dnfEval, termEval, dtEval]
  | .leaf false, x => by simp [toDNF, dnfEval, dtEval]
  | .node i lo hi, x => by
      have h1 := any_map_cons (toDNF lo) (lift x) (Lit.neg i)
      have h2 := any_map_cons (toDNF hi) (lift x) (Lit.pos i)
      have e1 : (toDNF lo).any (termEval (lift x)) = dtEval x lo := toDNF_eval lo x
      have e2 : (toDNF hi).any (termEval (lift x)) = dtEval x hi := toDNF_eval hi x
      have hl := litEval_lift_neg x i
      have hh := litEval_lift_pos x i
      simp only [toDNF, dnfEval, List.any_append, h1, h2, e1, e2, hl, hh, dtEval]
      cases x i <;> simp

/-- **路径长度**：`toDNF` 里每一项的长度 ≤ 树深（每层至多加一个字面量）。 -/
lemma path_term : ∀ (T : DT n), ∀ T' ∈ toDNF T, T'.length ≤ dtDepth T
  | .leaf true, T', h => by
      simp only [toDNF, List.mem_singleton] at h
      rw [h]; simp [dtDepth]
  | .leaf false, T', h => by simp [toDNF] at h
  | .node i lo hi, T', h => by
      have hlo := path_term lo
      have hhi := path_term hi
      simp only [toDNF, List.mem_append, List.mem_map] at h
      rcases h with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
      · have := hlo S hS
        simp only [List.length_cons, dtDepth]; omega
      · have := hhi S hS
        simp only [List.length_cons, dtDepth]; omega

theorem toDNF_width (T : DT n) : WidthAtMost (dtDepth T) (toDNF T) :=
  fun T' h => path_term T T' h

/-- **主定理 `tree_to_dnf`**：深度 ≤ `t` 的树 ⇒ 宽度 ≤ `t` 的 DNF，逐点同值。
    根是叶的情形：true 叶 ⇒ `[[]]`（空项，恒真），false 叶 ⇒ `[]`（空 DNF，恒假）。 -/
theorem tree_to_dnf (T : DT n) (t : ℕ) (h : dtDepth T ≤ t) :
    ∃ D : DNF, WidthAtMost t D ∧ ∀ v : Fin n → Bool, dnfEval (lift v) D = dtEval v T := by
  refine ⟨toDNF T, ?_, fun v => toDNF_eval T v⟩
  intro T' hT'
  exact le_trans (path_term T T' hT') h

/-! ## §3 CNF 一侧（对偶）：每条走到 false 叶的路径 = 一个子句 -/

/-- CNF = 子句的列表；每个子句是文字的**析取**（与 `Term` 同构，语义不同）。 -/
abbrev CNF := List Term

/-- 子句求值：任一文字为真即真（空子句 = 恒假）。 -/
def clauseEval (x : ℕ → Bool) (c : Term) : Bool := c.any (litEval x)

/-- CNF 求值：全部子句为真才为真。 -/
def cnfEval (x : ℕ → Bool) (c : CNF) : Bool := c.all (clauseEval x)

/-- CNF 的宽度：每个子句的字面量个数 ≤ `s`。 -/
def WidthAtMostCNF (s : ℕ) (c : CNF) : Prop := ∀ C ∈ c, C.length ≤ s

/-- 树 → CNF。叶 `true` 给空 CNF（恒真，无约束）；叶 `false` 给空子句 `[[]]`（恒假）。
    结点给两侧每子句前置一个字面量，方向与 DNF **相反**：
    走假分支（`xᵢ = false`）⇒ 子句加 `xᵢ`（它在假分支上为假，故该子句逼你离开此路径）；
    走真分支 ⇒ 子句加 `¬xᵢ`。 -/
def toCNF : DT n → CNF
  | .leaf true => []
  | .leaf false => [[]]
  | .node i lo hi =>
      (toCNF lo).map (fun C => Lit.pos i :: C) ++
      (toCNF hi).map (fun C => Lit.neg i :: C)

/-- 每个子句前置一个文字后，「全部为真」= 该文字 || 原来的「全部为真」。 -/
lemma all_map_cons (l : CNF) (x : ℕ → Bool) (l' : Lit) :
    (l.map (fun C => l' :: C)).all (clauseEval x) = (litEval x l' || l.all (clauseEval x)) := by
  induction l with
  | nil => simp
  | cons C rest ih =>
      simp only [List.map_cons, List.all_cons, clauseEval, List.any_cons, ih]
      cases litEval x l' <;> simp

/-- **语义**：`toCNF` 逐点等于原决策树（对偶验证）。 -/
theorem toCNF_eval : ∀ (T : DT n) (x : Fin n → Bool),
    cnfEval (lift x) (toCNF T) = dtEval x T
  | .leaf true, x => by simp [toCNF, cnfEval, dtEval]
  | .leaf false, x => by simp [toCNF, cnfEval, clauseEval, dtEval]
  | .node i lo hi, x => by
      have h1 := all_map_cons (toCNF lo) (lift x) (Lit.pos i)
      have h2 := all_map_cons (toCNF hi) (lift x) (Lit.neg i)
      have e1 : (toCNF lo).all (clauseEval (lift x)) = dtEval x lo := toCNF_eval lo x
      have e2 : (toCNF hi).all (clauseEval (lift x)) = dtEval x hi := toCNF_eval hi x
      have hl := litEval_lift_pos x i
      have hh := litEval_lift_neg x i
      simp only [toCNF, cnfEval, List.all_append, h1, h2, e1, e2, hl, hh, dtEval]
      cases x i <;> simp

/-- **路径长度（CNF 版）**：每个子句的长度 ≤ 树深。 -/
lemma path_clause : ∀ (T : DT n), ∀ C ∈ toCNF T, C.length ≤ dtDepth T
  | .leaf true, C, h => by simp [toCNF] at h
  | .leaf false, C, h => by
      simp only [toCNF, List.mem_singleton] at h
      rw [h]; simp [dtDepth]
  | .node i lo hi, C, h => by
      have hlo := path_clause lo
      have hhi := path_clause hi
      simp only [toCNF, List.mem_append, List.mem_map] at h
      rcases h with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
      · have := hlo S hS
        simp only [List.length_cons, dtDepth]; omega
      · have := hhi S hS
        simp only [List.length_cons, dtDepth]; omega

theorem toCNF_width (T : DT n) : WidthAtMostCNF (dtDepth T) (toCNF T) :=
  fun C h => path_clause T C h

/-- **对偶定理 `tree_to_cnf`**：深度 ≤ `t` 的树 ⇒ 宽度 ≤ `t` 的 CNF，逐点同值。 -/
theorem tree_to_cnf (T : DT n) (t : ℕ) (h : dtDepth T ≤ t) :
    ∃ C : CNF, WidthAtMostCNF t C ∧ ∀ v : Fin n → Bool, cnfEval (lift v) C = dtEval v T := by
  refine ⟨toCNF T, ?_, fun v => toCNF_eval T v⟩
  intro C' hC'
  exact le_trans (path_clause T C' hC') h

/-! ## §4 与「函数表示」及 `HasDepthTree` 的接口 -/

/-- 函数级形态：若 `f` 有深度 ≤ `t` 的树，则 `f` 有宽度 ≤ `t` 的 DNF。 -/
theorem tree_to_dnf_function {f : (Fin n → Bool) → Bool} {t : ℕ}
    (h : ∃ T : DT n, dtDepth T ≤ t ∧ ∀ v, dtEval v T = f v) :
    ∃ D : DNF, WidthAtMost t D ∧ ∀ v, dnfEval (lift v) D = f v := by
  obtain ⟨T, hd, he⟩ := h
  obtain ⟨D, hw, hv⟩ := tree_to_dnf T t hd
  exact ⟨D, hw, fun v => by rw [hv v, he v]⟩

/-- 函数级形态（CNF 版）。 -/
theorem tree_to_cnf_function {f : (Fin n → Bool) → Bool} {t : ℕ}
    (h : ∃ T : DT n, dtDepth T ≤ t ∧ ∀ v, dtEval v T = f v) :
    ∃ C : CNF, WidthAtMostCNF t C ∧ ∀ v, cnfEval (lift v) C = f v := by
  obtain ⟨T, hd, he⟩ := h
  obtain ⟨C, hw, hv⟩ := tree_to_cnf T t hd
  exact ⟨C, hw, fun v => by rw [hv v, he v]⟩

/-- 接 `SwitchingStatement.HasDepthTree`：空部分赋值 `σ ≡ none` 下相容性为空真，
    故 `HasDepthTree (fun _ => none) t f` 就是「存在逐点等于 `f` 的深度 ≤ `t` 的树」。 -/
theorem hasDepthTree_to_dnf {f : (Fin n → Bool) → Bool} {t : ℕ}
    (h : HasDepthTree (fun _ => none) t f) :
    ∃ D : DNF, WidthAtMost t D ∧ ∀ v : Fin n → Bool, dnfEval (lift v) D = f v := by
  obtain ⟨T, hd, he⟩ := h
  exact tree_to_dnf_function ⟨T, hd, fun v => he v (fun i b hb => by simp at hb)⟩

/-- 同上，CNF 版。 -/
theorem hasDepthTree_to_cnf {f : (Fin n → Bool) → Bool} {t : ℕ}
    (h : HasDepthTree (fun _ => none) t f) :
    ∃ C : CNF, WidthAtMostCNF t C ∧ ∀ v : Fin n → Bool, cnfEval (lift v) C = f v := by
  obtain ⟨T, hd, he⟩ := h
  exact tree_to_cnf_function ⟨T, hd, fun v => he v (fun i b hb => by simp at hb)⟩

/-! ## §5 小例子机检（`#eval`，不是 `native_decide`） -/

/-- `n = 1`：查询 `x₀`，假分支 false、真分支 true，即恒等函数。 -/
def idTree1 : DT 1 := .node 0 (.leaf false) (.leaf true)

#eval dnfEval (lift (fun _ : Fin 1 => true)) (toDNF idTree1)   -- true
#eval dnfEval (lift (fun _ : Fin 1 => false)) (toDNF idTree1)  -- false
#eval cnfEval (lift (fun _ : Fin 1 => true)) (toCNF idTree1)   -- true
#eval cnfEval (lift (fun _ : Fin 1 => false)) (toCNF idTree1)  -- false
#eval toDNF idTree1    -- [[pos 0]]   （恒等函数 = 单项 x₀）
#eval toCNF idTree1    -- [[pos 0]]   （同一函数，对偶构造给同一子句）
#eval dtDepth idTree1  -- 1


/-! ## §6 公理自检（应为 "does not depend on any axioms"） -/

#print axioms tree_to_dnf
#print axioms tree_to_cnf
#print axioms hasDepthTree_to_dnf

end PvsNP.TreeToDnfCnf