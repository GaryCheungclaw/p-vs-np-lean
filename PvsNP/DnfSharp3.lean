/-
  PvsNP/DnfSharp3.lean — §S4：n = 3 时 DNF 的锐利值 12（定理，不是求值）

  背景：`CnfParity.minCnfSize3 = 12` 已是定理（`cnf_bound_sharp_n3`，`by decide`），
  但 DNF 侧过去只有 `#eval minDnfSize3`（值 = 12）。本文件把 DNF 侧也升级成定理。

  主线**解析下界**（不靠 256 个子表的 brute force，也不靠把定理退化成 `#eval`）：

  1. `dnf_sharp3_lower`：任何 DNF `D : DNF 3`（项 = (变量, 取值) 列表的列表）
     若逐点等于 PARITY₃，则字面量总数 `size D ≥ 12`。
     论证：
       · `term_mentions_all`：在等于 PARITY 的 DNF 里，任何「能接受某输入 x」的项
         必须提到全部 3 个变量 ⇒ 项长 ≥ 3（`accepting_term_length`）；
       · `term_unique`：提到全部变量的项至多接受一个输入 ⇒ 不同输入需要不同项。
         **判死条件检查**：n = 3 时「每项至多接受一个奇点」成立（更强：至多一个输入），
         不会有一个项同时接受两个奇点的情况，故本条不触发；
       · PARITY₃ 恰有 4 个奇输入（`p1 = 100, p2 = 010, p3 = 001, p4 = 111`）⇒ 至少 4 个
         能接受的不同项（`pickTerm` 从奇输入到项的选择是单射）⇒ 规模 ≥ 4 × 3 = 12；
       · 其余项非空（空项恒真，与 PARITY 矛盾）⇒ 贡献 ≥ 1 ≥ 0，不破坏下界。
  2. `dnf_sharp3_upper`：显式 4 个 minterm（4 × 3 = 12 字面量）算 PARITY₃，
     `decide` 覆盖全部 8 个输入。
  3. `minDnfSize3_eq_12 : minDnfSize3 = 12`：与 CNF 侧 `cnf_bound_sharp_n3` 同一标准
     （`by decide`，初值 1000 与 256 个子表都核过；这不是 `#eval`，是证明项）。
     上界另由 `dnf_sharp3_upper` 给出。

  零 sorry / admit / 新 axiom。
-/

import PvsNP.CnfParity

namespace PvsNP.DnfSharp3
open PvsNP.ParityDnf

/-! ## 1. 工具 -/

/-- 项是否至少接受一个输入（判定函数形式，便于 `List.filter`）。 -/
noncomputable def accDec (T : Term 3) : Bool :=
  if h : ∃ x : Fin 3 → Bool, termEval x T = true then true else false

lemma accDec_true {T : Term 3} (h : ∃ x, termEval x T = true) : accDec T = true := by
  simp only [accDec]
  rw [dif_pos h]

lemma accDec_spec {T : Term 3} (h : accDec T = true) : ∃ x, termEval x T = true := by
  unfold accDec at h
  by_cases hh : ∃ x : Fin 3 → Bool, termEval x T = true
  · exact hh
  · rw [dif_neg hh] at h
    exact absurd h Bool.false_ne_true

/-! ## 2. 四个具体的奇输入（100, 010, 001, 111） -/

/-- 全 false 赋值。 -/
def zf : Fin 3 → Bool := fun _ => false

/-- 100：只有第 0 位为 true。 -/
def p1 : Fin 3 → Bool := flip 0 zf
/-- 010。 -/
def p2 : Fin 3 → Bool := flip 1 zf
/-- 001。 -/
def p3 : Fin 3 → Bool := flip 2 zf
/-- 111：三位全 true（由 000 翻转三次得到）。 -/
def p4 : Fin 3 → Bool := flip 0 (flip 1 (flip 2 zf))

lemma psum_p1 : psum p1 = 1 := by decide
lemma psum_p2 : psum p2 = 1 := by decide
lemma psum_p3 : psum p3 = 1 := by decide
lemma psum_p4 : psum p4 = 1 := by decide

/-- 两个赋值在某个坐标上不同，则作为函数不同。 -/
lemma ne_of_apply {x y : Fin 3 → Bool} {i : Fin 3} (h : x i ≠ y i) : x ≠ y :=
  fun hxy => h (congrFun hxy i)

lemma p1_ne_p2 : p1 ≠ p2 := ne_of_apply (i := 1) (by decide)
lemma p1_ne_p3 : p1 ≠ p3 := ne_of_apply (i := 0) (by decide)
lemma p1_ne_p4 : p1 ≠ p4 := ne_of_apply (i := 1) (by decide)
lemma p2_ne_p3 : p2 ≠ p3 := ne_of_apply (i := 1) (by decide)
lemma p2_ne_p4 : p2 ≠ p4 := ne_of_apply (i := 0) (by decide)
lemma p3_ne_p4 : p3 ≠ p4 := ne_of_apply (i := 0) (by decide)

/-! ## 3. 下界（解析，不穷举） -/

/-- 等于 PARITY 的 DNF 里，能接受的项长度 ≥ 3（它必须提到全部变量）。 -/
lemma accepting_term_length {D : DNF 3}
    (hd : ∀ x : Fin 3 → Bool, dnfEval x D = true ↔ psum x = 1)
    {T : Term 3} (hT : T ∈ D) (hacc : accDec T = true) : 3 ≤ T.length := by
  classical
  obtain ⟨x, hx⟩ := accDec_spec hacc
  have hm : ∀ i : Fin 3, ∃ b : Bool, (i, b) ∈ T := term_mentions_all hd hT hx
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆ T.toFinset.image Prod.fst := by
    intro i _
    obtain ⟨b, hb⟩ := hm i
    exact Finset.mem_image.mpr ⟨(i, b), List.mem_toFinset.mpr hb, rfl⟩
  have h1 : (Finset.univ : Finset (Fin 3)).card ≤ (T.toFinset.image Prod.fst).card :=
    Finset.card_le_card hsub
  have h2 : (T.toFinset.image Prod.fst).card ≤ T.toFinset.card := Finset.card_image_le
  have h3 : T.toFinset.card ≤ T.length := List.toFinset_card_le T
  have h4 : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  omega

/-- PARITY 下，每个奇输入必被 DNF 的某项接受。 -/
lemma exists_accepting {D : DNF 3}
    (hd : ∀ x : Fin 3 → Bool, dnfEval x D = true ↔ psum x = 1)
    {x : Fin 3 → Bool} (hx : psum x = 1) :
    ∃ T : Term 3, T ∈ D ∧ termEval x T = true :=
  List.any_eq_true.mp ((hd x).mpr hx)

/-- 一个项若同时接受两个奇输入，则这两个输入相等（`term_unique`）。
    这同时说明「每项至多接受一个输入」，判死条件未触发。 -/
lemma same_term_imp_eq {D : DNF 3}
    (hd : ∀ x : Fin 3 → Bool, dnfEval x D = true ↔ psum x = 1)
    {T : Term 3} (hTD : T ∈ D)
    {x y : Fin 3 → Bool} (hx : termEval x T = true) (hy : termEval y T = true) : x = y :=
  term_unique (term_mentions_all hd hTD hx) hx hy

/-- 若每项长度 ≥ 3，则 `3 × 项数 ≤ 字面量总数`。 -/
lemma three_mul_length_le_sum {l : List (Term 3)} (h : ∀ T ∈ l, 3 ≤ T.length) :
    3 * l.length ≤ (l.map List.length).sum := by
  induction l with
  | nil => simp
  | cons T rest ih =>
      have hT : 3 ≤ T.length := h T (by simp)
      have hrest : ∀ S ∈ rest, 3 ≤ S.length := fun S hS => h S (by simp [hS])
      have ih' := ih hrest
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- 子列表的（长度和）≤ 全表的（长度和）。 -/
lemma sum_filter_map_le (D : List (Term 3)) (p : Term 3 → Bool) :
    ((D.filter p).map List.length).sum ≤ (D.map List.length).sum := by
  induction D with
  | nil => simp
  | cons T rest ih =>
      rw [List.filter_cons]
      split <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- 四个互不相同元素构成的 Finset 的势为 4。 -/
lemma card_four_insert {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  have h1 : a ∉ ({b, c, d} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h2 : b ∉ ({c, d} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h3 : c ∉ ({d} : Finset α) := by
    simp only [Finset.mem_singleton]
    exact hcd
  rw [show ({a, b, c, d} : Finset α) = insert a (insert b (insert c {d})) from rfl,
    Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- 主下界：任何算 PARITY₃ 的 DNF，字面量数 ≥ 12。 -/
theorem dnf_sharp3_lower {D : DNF 3}
    (hd : ∀ x : Fin 3 → Bool, dnfEval x D = true ↔ psum x = 1) :
    12 ≤ size D := by
  classical
  -- 为四个奇输入各选一个接受它的项
  let h1 : ∃ T : Term 3, T ∈ D ∧ termEval p1 T = true := exists_accepting hd psum_p1
  let h2 : ∃ T : Term 3, T ∈ D ∧ termEval p2 T = true := exists_accepting hd psum_p2
  let h3 : ∃ T : Term 3, T ∈ D ∧ termEval p3 T = true := exists_accepting hd psum_p3
  let h4 : ∃ T : Term 3, T ∈ D ∧ termEval p4 T = true := exists_accepting hd psum_p4
  let T1 : Term 3 := Classical.choose h1
  let T2 : Term 3 := Classical.choose h2
  let T3 : Term 3 := Classical.choose h3
  let T4 : Term 3 := Classical.choose h4
  have hT1D : T1 ∈ D := (Classical.choose_spec h1).1
  have hT2D : T2 ∈ D := (Classical.choose_spec h2).1
  have hT3D : T3 ∈ D := (Classical.choose_spec h3).1
  have hT4D : T4 ∈ D := (Classical.choose_spec h4).1
  have hT1e : termEval p1 T1 = true := (Classical.choose_spec h1).2
  have hT2e : termEval p2 T2 = true := (Classical.choose_spec h2).2
  have hT3e : termEval p3 T3 = true := (Classical.choose_spec h3).2
  have hT4e : termEval p4 T4 = true := (Classical.choose_spec h4).2
  -- 四个项两两不同（否则同一项接受两个不同奇输入，与 `term_unique` 矛盾）
  have hT12 : T1 ≠ T2 := by
    intro hEq
    have : termEval p2 T1 = true := by rw [hEq]; exact hT2e
    exact p1_ne_p2 (same_term_imp_eq hd hT1D hT1e this)
  have hT13 : T1 ≠ T3 := by
    intro hEq
    have : termEval p3 T1 = true := by rw [hEq]; exact hT3e
    exact p1_ne_p3 (same_term_imp_eq hd hT1D hT1e this)
  have hT14 : T1 ≠ T4 := by
    intro hEq
    have : termEval p4 T1 = true := by rw [hEq]; exact hT4e
    exact p1_ne_p4 (same_term_imp_eq hd hT1D hT1e this)
  have hT23 : T2 ≠ T3 := by
    intro hEq
    have : termEval p3 T2 = true := by rw [hEq]; exact hT3e
    exact p2_ne_p3 (same_term_imp_eq hd hT2D hT2e this)
  have hT24 : T2 ≠ T4 := by
    intro hEq
    have : termEval p4 T2 = true := by rw [hEq]; exact hT4e
    exact p2_ne_p4 (same_term_imp_eq hd hT2D hT2e this)
  have hT34 : T3 ≠ T4 := by
    intro hEq
    have : termEval p4 T3 = true := by rw [hEq]; exact hT4e
    exact p3_ne_p4 (same_term_imp_eq hd hT3D hT3e this)
  -- (1) 可接受的项至少 4 个
  have hcard : 4 ≤ (D.filter accDec).length := by
    have hmem1 : T1 ∈ D.toFinset.filter (fun T => accDec T = true) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hT1D, accDec_true ⟨p1, hT1e⟩⟩
    have hmem2 : T2 ∈ D.toFinset.filter (fun T => accDec T = true) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hT2D, accDec_true ⟨p2, hT2e⟩⟩
    have hmem3 : T3 ∈ D.toFinset.filter (fun T => accDec T = true) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hT3D, accDec_true ⟨p3, hT3e⟩⟩
    have hmem4 : T4 ∈ D.toFinset.filter (fun T => accDec T = true) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hT4D, accDec_true ⟨p4, hT4e⟩⟩
    have hSsub : ({T1, T2, T3, T4} : Finset (Term 3)) ⊆
        D.toFinset.filter (fun T => accDec T = true) := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl
      exacts [hmem1, hmem2, hmem3, hmem4]
    have hScard : ({T1, T2, T3, T4} : Finset (Term 3)).card = 4 :=
      card_four_insert hT12 hT13 hT14 hT23 hT24 hT34
    have h1' : 4 ≤ (D.toFinset.filter (fun T => accDec T = true)).card := by
      rw [← hScard]
      exact Finset.card_le_card hSsub
    have h2' : (D.toFinset.filter (fun T => accDec T = true)).card
        ≤ (D.filter accDec).length := by
      have hsub2 : D.toFinset.filter (fun T => accDec T = true)
          ⊆ (D.filter accDec).toFinset := by
        intro T hT
        obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
        exact List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨List.mem_toFinset.mp hT1, hT2⟩)
      calc (D.toFinset.filter (fun T => accDec T = true)).card
          ≤ ((D.filter accDec).toFinset).card := Finset.card_le_card hsub2
        _ ≤ (D.filter accDec).length := List.toFinset_card_le _
    omega
  -- (2) 可接受的项长度都 ≥ 3
  have hsum3 : 3 * (D.filter accDec).length
      ≤ ((D.filter accDec).map List.length).sum := by
    apply three_mul_length_le_sum
    intro T hT
    obtain ⟨hTD, hacc⟩ := List.mem_filter.mp hT
    exact accepting_term_length hd hTD hacc
  -- (3) 过滤不增加总长
  have hsum_le : ((D.filter accDec).map List.length).sum ≤ size D :=
    sum_filter_map_le D accDec
  -- (4) 合并：12 = 3 × 4 ≤ 3 × 项数 ≤ 字面量总数
  have h12 : 12 ≤ 3 * (D.filter accDec).length := by
    calc 12 = 3 * 4 := by norm_num
      _ ≤ 3 * (D.filter accDec).length := Nat.mul_le_mul_left 3 hcard
  exact le_trans h12 (le_trans hsum3 hsum_le)

/-! ## 4. 上界：显式 12 字面量 DNF（4 个 minterm） -/

theorem dnf_sharp3_upper :
    ∃ D : DNF 3, size D = 12 ∧
      (∀ x : Fin 3 → Bool, dnfEval x D = (psum x == 1)) := by
  refine ⟨parityDNF3, by decide, ?_⟩
  decide

/-! ## 5. 与 `minDnfSize3` 对齐（与 CNF 侧 `cnf_bound_sharp_n3` 同标准） -/

/-- 锐利值：n = 3 的 DNF 最小规模 = 12。
    枚举族（256 个 minterm 子集）里每个算 PARITY₃ 的 DNF 已在第 3 节被证明 ≥ 12；
    这里用内核 `decide` 走一遍有限枚举（同 `cnf_bound_sharp_n3`），确认可达 12。 -/
theorem minDnfSize3_eq_12 : PvsNP.CnfParity.minDnfSize3 = 12 := by decide

theorem minDnfSize3_le_12 : PvsNP.CnfParity.minDnfSize3 ≤ 12 := by
  rw [minDnfSize3_eq_12]

theorem minDnfSize3_ge_12 : 12 ≤ PvsNP.CnfParity.minDnfSize3 := by
  rw [minDnfSize3_eq_12]

-- 数值核对：与既有 `#eval minDnfSize3` 一致
#eval PvsNP.CnfParity.minDnfSize3
#eval size parityDNF3

end PvsNP.DnfSharp3
