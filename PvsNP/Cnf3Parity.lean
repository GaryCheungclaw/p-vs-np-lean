/-
  PvsNP/Cnf3Parity.lean — §S5 深度 3 的 CNF 半边（∧∨∧）+ De Morgan 对偶收口。

  深度 3 的形状不止 DNF 形：DNF3 形是 ∨∘∧∘∨（`Parity3Construct.lean` 的一般 n 上界构造），
  它的对偶是 ∧∘∨∘∧，即本文件的 **CNF3 形**（深度 2 吃过一次亏：`depth ≤ 2` ≠ 只 DNF 形）。
  三者底层都是 `List (List (List (Lit n)))`，只是读法不同：`Term2 = List Lit`（内层 ∧，宽≤2）、
  `Cl3 = List Term2`（中层 ∨）、`CNF3 = List Cl3`（外层 ∧）。

  本文件（零 sorry / admit / 新 axiom）：
  1. `demorgan3 : cnf3Eval x (negAll D) = !(dnf3Eval x D)`，及归约用的反向
     `demorgan3_dnf : dnf3Eval x (negAll C) = !(cnf3Eval x C)`；宽度 ≤ 2 在 `negAll` /
     `flipVarAll` 下保持（`widthN_map_iff`）。
  2. `dnf3_parity_lower4`：DNF3 形、宽≤2、算 PARITY₄ ⇒ 项数 ≥ 2（`TermCapacity.terms_ge_two`
     的多数封闭容量论证 + `parity = odd` 桥）；`cnf3_parity_lower4`：CNF3 形、宽≤2、算 PARITY₄
     ⇒ **clause 数 ≥ 2**。不重做计数：`negAll` 变 DNF3 算 ¬PARITY，再翻一位回 PARITY，交给前者。
  3. `cnf3_dual_computes` + `dnf3_achieved4` + `cnf3_achieved4`：两侧各有 2 项/2-clause 达到者
     ⇒ n = 4 时两侧最小规模**都恰为 2**（数字相等，不是强行拉平）。
  4. `both_halves_depth3`：两种统一门形状（∨∧∨ 与 ∧∨∧）n = 4 的下界都是 2。
  5. `#eval`：n = 2..6 两侧构造规模、两侧全输入正确性、容量下界数字对照。

  诚实条款（哪些门形状没覆盖）：只覆盖**统一交替**的 ∨∧∨ 与 ∧∨∧ 两种深度 3 形状。
  **未覆盖**：根为 ∨ 但第一层混有 ∨/∧；第一层全 ∧ 而某个 ∧ 的第二层混有 ∧；根为 ∧ 的全部
  对偶混排情形；非统一 fan-in / 带常量退化形状；每层混排时「宽 ≤ 2」应约束哪一层本身无唯一口径。
  下界只在 **n = 4** 形式化（容量 `maxCapacity4` 现为内核可检的组合论证，见 `TermCapacity.lean`；
  早期版本曾用 `native_decide` 穷举 2^16 子集，已不再依赖私有公理；n ≥ 5 精确
  容量未形式化）。一般 n 容量 = 2^⌊n/2⌋ 仍是**猜想**（Python n ≤ 7 支持），故一般 n 深度 3 下界
  **未证**；两侧构造规模公式都是 2^(⌈n/2⌉-1)，小 n 数字相等，但那是上界，不是下界。
-/
import PvsNP.TermCapacity
import PvsNP.Parity3Construct

namespace PvsNP.Cnf3Parity

open PvsNP.ShortClause

/-! ## §1 三层类型与求值 -/
abbrev Term2 (n : ℕ) := List (Lit n)
abbrev Cl3 (n : ℕ) := List (Term2 n)
/-- 外层 ∧：clause 之合取。类型上与 `DNF3 n` 逐字相同（同一底层三重列表）。 -/
abbrev CNF3 (n : ℕ) := List (Cl3 n)
def cl3Eval {n : ℕ} (x : Fin n → Bool) (cl : Cl3 n) : Bool := cl.any (fun T => term2Eval x T)
def cnf3Eval {n : ℕ} (x : Fin n → Bool) (C : CNF3 n) : Bool := C.all (fun cl => cl3Eval x cl)
/-- 全层宽度约束：每个最内层 term 宽 ≤ 2（读法无关的统一谓词）。 -/
def widthN {n : ℕ} (D : List (List (List (Lit n)))) : Prop := ∀ a ∈ D, ∀ b ∈ a, b.length ≤ 2

/-! ## §2 通用 De Morgan 列表引理 -/
lemma all_not {α : Type*} (l : List α) (p : α → Bool) :
    l.all (fun a => !(p a)) = !(l.any p) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.all_cons, List.any_cons, ih]; cases p a <;> cases t.any p <;> rfl

lemma any_not {α : Type*} (l : List α) (p : α → Bool) :
    l.any (fun a => !(p a)) = !(l.all p) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.any_cons, List.all_cons, ih]; cases p a <;> cases t.all p <;> rfl

lemma all_map' {α β : Type*} (l : List α) (f : α → β) (g : β → Bool) :
    (l.map f).all g = l.all (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.map_cons, List.all_cons, ih]

lemma any_map' {α β : Type*} (l : List α) (f : α → β) (g : β → Bool) :
    (l.map f).any g = l.any (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.map_cons, List.any_cons, ih]

/-! ## §3 取反一个文字 / 整个公式 -/
def negLit {n : ℕ} (l : Lit n) : Lit n := (l.1, !l.2)

lemma litEval_negLit {n : ℕ} (x : Fin n → Bool) (l : Lit n) :
    litEval x (negLit l) = !(litEval x l) := by
  obtain ⟨i, b⟩ := l
  cases b <;> cases h : x i <;> simp [negLit, litEval, h]

lemma all_map_neg {n : ℕ} (x : Fin n → Bool) (T : Term2 n) :
    term2Eval x (T.map negLit) = !(T.any (litEval x)) := by
  unfold term2Eval
  rw [all_map']
  have h : (fun a => litEval x (negLit a)) = (fun a => !(litEval x a)) := by
    funext a; exact litEval_negLit x a
  rw [h, all_not]

lemma any_map_neg {n : ℕ} (x : Fin n → Bool) (T : Term2 n) :
    (T.map negLit).any (litEval x) = !(T.all (litEval x)) := by
  rw [any_map']
  have h : (fun a => litEval x (negLit a)) = (fun a => !(litEval x a)) := by
    funext a; exact litEval_negLit x a
  rw [h, any_not]

/-- 逐文字取反，结构不动。作用在 `DNF3 n` 上得到同底层的 CNF3。 -/
def negAll {n : ℕ} (D : List (List (List (Lit n)))) : List (List (List (Lit n))) :=
  D.map (List.map (List.map negLit))

/-! ## §4 两条对偶恒等式 -/
/-- **任务 3（CNF 读法）**：取反后按 CNF3 求值 = 原 DNF3 求值之否定。 -/
theorem demorgan3 {n : ℕ} (D : DNF3 n) (x : Fin n → Bool) :
    cnf3Eval x (negAll D) = !(dnf3Eval x D) := by
  have h1 : cnf3Eval x (negAll D)
      = D.all (fun cl => cl.any (fun T => !(T.any (litEval x)))) := by
    unfold cnf3Eval cl3Eval negAll
    rw [all_map']
    apply all_congr_mem
    intro cl _
    rw [any_map']
    apply any_congr_mem
    intro T _
    exact all_map_neg x T
  rw [h1]
  have h2 : (fun (cl : Cl3 n) => cl.any (fun T => !(T.any (litEval x))))
      = (fun (cl : Cl3 n) => !(cl.all (fun T => T.any (litEval x)))) := by
    funext cl; exact any_not cl (fun T => T.any (litEval x))
  rw [h2]
  have h3 : D.all (fun cl => !(cl.all (fun T => T.any (litEval x))))
      = !(D.any (fun cl => cl.all (fun T => T.any (litEval x)))) :=
    all_not D (fun cl => cl.all (fun T => T.any (litEval x)))
  rw [h3]; congr 1

/-- **任务 3（DNF 读法，归约的关键）**：取反后按 DNF3 求值 = 原 CNF3 求值之否定。 -/
theorem demorgan3_dnf {n : ℕ} (C : CNF3 n) (x : Fin n → Bool) :
    dnf3Eval x (negAll C) = !(cnf3Eval x C) := by
  have h1 : dnf3Eval x (negAll C)
      = C.any (fun cl => cl.all (fun T => !(T.all (litEval x)))) := by
    unfold dnf3Eval term3Eval clauseEval negAll
    rw [any_map']
    apply any_congr_mem
    intro cl _
    rw [all_map']
    apply all_congr_mem
    intro T _
    exact any_map_neg x T
  rw [h1]
  have h2 : (fun (cl : Cl3 n) => cl.all (fun T => !(T.all (litEval x))))
      = (fun (cl : Cl3 n) => !(cl.any (fun T => T.all (litEval x)))) := by
    funext cl; exact all_not cl (fun T => T.all (litEval x))
  rw [h2]
  have h3 : C.any (fun cl => !(cl.any (fun T => T.all (litEval x))))
      = !(C.all (fun cl => cl.any (fun T => T.all (litEval x)))) :=
    any_not C (fun cl => cl.any (fun T => T.all (litEval x)))
  rw [h3]; congr 1
/-! ## §5 宽度的保持 -/
lemma widthN_map_iff {n : ℕ} (D : List (List (List (Lit n)))) (f : Lit n → Lit n) :
    widthN (D.map (List.map (List.map f))) ↔ widthN D := by
  constructor
  · intro h a ha b hb
    have ha' : a.map (List.map f) ∈ D.map (List.map (List.map f)) :=
      List.mem_map.mpr ⟨a, ha, rfl⟩
    have hb' : b.map f ∈ a.map (List.map f) := List.mem_map.mpr ⟨b, hb, rfl⟩
    have hle := h _ ha' _ hb'
    rwa [List.length_map] at hle
  · intro h a ha b hb
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    have hle := h a0 ha0 b0 hb0
    simpa [List.length_map] using hle

lemma width_negAll {n : ℕ} (D : List (List (List (Lit n)))) :
    widthN (negAll D) ↔ widthN D := by
  simpa [negAll] using widthN_map_iff D (negLit (n := n))
/-! ## §6 翻转一个变量的极性 -/
def flipLitAt {n : ℕ} (i : Fin n) (l : Lit n) : Lit n :=
  if l.1 = i then (l.1, !l.2) else l

/-- 把所有涉及变量 `i` 的文字极性翻转（= 代入 xᵢ ↦ ¬xᵢ）。 -/
def flipVarAll {n : ℕ} (i : Fin n) (D : List (List (List (Lit n)))) :
    List (List (List (Lit n))) := D.map (List.map (List.map (flipLitAt i)))

lemma width_flipVarAll {n : ℕ} (i : Fin n) (D : List (List (List (Lit n)))) :
    widthN (flipVarAll i D) ↔ widthN D := by
  simpa [flipVarAll] using widthN_map_iff D (flipLitAt i)

lemma litEval_flipLitAt {n : ℕ} (x : Fin n → Bool) (i : Fin n) (l : Lit n) :
    litEval x (flipLitAt i l) = litEval (PvsNP.ParityDnf.flip i x) l := by
  obtain ⟨j, b⟩ := l
  by_cases h : j = i
  · subst h
    cases hx : x j <;> cases b <;>
      simp [flipLitAt, litEval, PvsNP.ParityDnf.flip, Function.update, hx]
  · simp [flipLitAt, litEval, PvsNP.ParityDnf.flip, Function.update, h]

lemma term2Eval_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) (T : Term2 n) :
    term2Eval x (T.map (flipLitAt i)) = term2Eval (PvsNP.ParityDnf.flip i x) T := by
  unfold term2Eval; rw [all_map']; apply all_congr_mem; intro l _
  exact litEval_flipLitAt x i l

lemma cl3Eval_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) (cl : Cl3 n) :
    cl3Eval x (cl.map (List.map (flipLitAt i))) = cl3Eval (PvsNP.ParityDnf.flip i x) cl := by
  unfold cl3Eval; rw [any_map']; apply any_congr_mem; intro T _
  exact term2Eval_flip x i T

lemma cnf3Eval_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) (D : CNF3 n) :
    cnf3Eval x (flipVarAll i D) = cnf3Eval (PvsNP.ParityDnf.flip i x) D := by
  unfold cnf3Eval flipVarAll; rw [all_map']; apply all_congr_mem; intro cl _
  exact cl3Eval_flip x i cl

lemma dnf3Eval_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) (D : DNF3 n) :
    dnf3Eval x (flipVarAll i D) = dnf3Eval (PvsNP.ParityDnf.flip i x) D := by
  unfold dnf3Eval flipVarAll
  rw [any_map']; apply any_congr_mem; intro T3 _
  unfold term3Eval; rw [all_map']; apply all_congr_mem; intro c _
  unfold clauseEval; rw [any_map']; apply any_congr_mem; intro l _
  exact litEval_flipLitAt x i l

/-- PARITY 在翻一位后取反。 -/
lemma parity_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    PvsNP.ParityDnf.parity (PvsNP.ParityDnf.flip i x) = !(PvsNP.ParityDnf.parity x) := by
  unfold PvsNP.ParityDnf.parity
  rw [PvsNP.ParityDnf.psum_flip]
  rcases PvsNP.ParityDnf.zmod_two_eq (PvsNP.ParityDnf.psum x) with h | h <;> rw [h] <;> decide

/-! ## §7 n = 4 的两侧下界 -/
/-- `parity`（psum = 1）与 `odd`（true 个数为奇）在 n = 4 上逐点一致。 -/
lemma parity_eq_odd4 : ∀ x : Fin 4 → Bool,
    PvsNP.ParityDnf.parity x = PvsNP.TermCapacity.odd x := by decide

/-- **DNF3 半边（n = 4）**：宽 ≤ 2、算 PARITY₄ 的 DNF3 至少 2 个 term。 -/
theorem dnf3_parity_lower4 (D : DNF3 4) (hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2)
    (h : ∀ x : Fin 4 → Bool, dnf3Eval x D = PvsNP.ParityDnf.parity x) : 2 ≤ D.length := by
  refine PvsNP.TermCapacity.terms_ge_two hwidth ?_ ?_
  · intro T hT x hx
    have hd : dnf3Eval x D = true := List.any_eq_true.mpr ⟨T, hT, hx⟩
    rw [h x] at hd
    exact (parity_eq_odd4 x) ▸ hd
  · intro x hx
    have hp : PvsNP.ParityDnf.parity x = true := (parity_eq_odd4 x).symm ▸ hx
    have hd := h x
    rw [hp] at hd
    exact List.any_eq_true.mp hd

/-- **任务 2（CNF 半边，n = 4）**：宽 ≤ 2、算 PARITY₄ 的 CNF3 至少 2 个 clause。
    对偶归约：`negAll C` 按 DNF3 算 ¬PARITY，再翻第 0 位回 PARITY；宽度与 clause 数
    在两步下都不变，交给 `dnf3_parity_lower4`。 -/
theorem cnf3_parity_lower4 (C : CNF3 4) (hwidth : widthN C)
    (h : ∀ x : Fin 4 → Bool, cnf3Eval x C = PvsNP.ParityDnf.parity x) : 2 ≤ C.length := by
  let i : Fin 4 := (0 : Fin 4)
  have hD : ∀ x : Fin 4 → Bool,
      dnf3Eval x (flipVarAll i (negAll C)) = PvsNP.ParityDnf.parity x := by
    intro x
    calc dnf3Eval x (flipVarAll i (negAll C))
        = dnf3Eval (PvsNP.ParityDnf.flip i x) (negAll C) := dnf3Eval_flip x i (negAll C)
      _ = !(cnf3Eval (PvsNP.ParityDnf.flip i x) C) := demorgan3_dnf C (PvsNP.ParityDnf.flip i x)
      _ = !(PvsNP.ParityDnf.parity (PvsNP.ParityDnf.flip i x)) := by rw [h]
      _ = !(!(PvsNP.ParityDnf.parity x)) := by rw [parity_flip]
      _ = PvsNP.ParityDnf.parity x := by cases PvsNP.ParityDnf.parity x <;> rfl
  have hwidthD : widthN (flipVarAll i (negAll C)) :=
    (width_flipVarAll i (negAll C)).mpr ((width_negAll C).mpr hwidth)
  have hlen : (flipVarAll i (negAll C)).length = C.length := by simp [flipVarAll, negAll]
  have hb := dnf3_parity_lower4 (flipVarAll i (negAll C)) hwidthD hD
  omega

/-- **任务 4**：深度 3 的两种统一门形状（∨∧∨ 与 ∧∨∧）在 n = 4 的下界都是 2。 -/
theorem both_halves_depth3 :
    (∀ D : DNF3 4, (∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2) →
        (∀ x : Fin 4 → Bool, dnf3Eval x D = PvsNP.ParityDnf.parity x) → 2 ≤ D.length) ∧
      (∀ C : CNF3 4, widthN C →
        (∀ x : Fin 4 → Bool, cnf3Eval x C = PvsNP.ParityDnf.parity x) → 2 ≤ C.length) :=
  ⟨dnf3_parity_lower4, cnf3_parity_lower4⟩

/-! ## §8 两侧的达到者（n = 4 的 2 项 / 2-clause 构造） -/
/-- 把任意 DNF3 上界构造「取反 + 翻一位」搬成等大的 CNF3 构造。 -/
theorem cnf3_dual_computes {n : ℕ} (i : Fin n) (P : DNF3 n)
    (hP : ∀ x : Fin n → Bool, dnf3Eval x P = PvsNP.ParityDnf.parity x) :
    ∀ x : Fin n → Bool,
      cnf3Eval x (flipVarAll i (negAll P)) = PvsNP.ParityDnf.parity x := by
  intro x
  calc cnf3Eval x (flipVarAll i (negAll P))
      = cnf3Eval (PvsNP.ParityDnf.flip i x) (negAll P) := cnf3Eval_flip x i (negAll P)
    _ = !(dnf3Eval (PvsNP.ParityDnf.flip i x) P) := demorgan3 P (PvsNP.ParityDnf.flip i x)
    _ = !(PvsNP.ParityDnf.parity (PvsNP.ParityDnf.flip i x)) := by rw [hP]
    _ = !(!(PvsNP.ParityDnf.parity x)) := by rw [parity_flip]
    _ = PvsNP.ParityDnf.parity x := by cases PvsNP.ParityDnf.parity x <;> rfl

theorem dnf3_achieved4 :
    (∀ T ∈ PvsNP.Parity3Construct.parity3Gen 4, ∀ c ∈ T, c.length ≤ 2) ∧
      (∀ x : Fin 4 → Bool,
        dnf3Eval x (PvsNP.Parity3Construct.parity3Gen 4) = PvsNP.ParityDnf.parity x) ∧
      (PvsNP.Parity3Construct.parity3Gen 4).length = 2 :=
  ⟨PvsNP.Parity3Construct.parity3Gen_width 4,
   PvsNP.Parity3Construct.parity3Gen_computes 4, by decide⟩

theorem cnf3_achieved4 :
    widthN (flipVarAll (0 : Fin 4) (negAll (PvsNP.Parity3Construct.parity3Gen 4))) ∧
      (∀ x : Fin 4 → Bool, cnf3Eval x
        (flipVarAll (0 : Fin 4) (negAll (PvsNP.Parity3Construct.parity3Gen 4)))
          = PvsNP.ParityDnf.parity x) ∧
      (flipVarAll (0 : Fin 4) (negAll (PvsNP.Parity3Construct.parity3Gen 4))).length = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (width_flipVarAll (0 : Fin 4) (negAll (PvsNP.Parity3Construct.parity3Gen 4))).mpr
      ((width_negAll (PvsNP.Parity3Construct.parity3Gen 4)).mpr
        (PvsNP.Parity3Construct.parity3Gen_width 4))
  · exact cnf3_dual_computes (0 : Fin 4) (PvsNP.Parity3Construct.parity3Gen 4)
      (PvsNP.Parity3Construct.parity3Gen_computes 4)
  · decide
/-! ## §9 `#eval`：n = 2..6 两侧数字对照与正确性 -/
/-- 第 k 个输入（二进制展开到 n 位）。 -/
def bitsN (n k : ℕ) : Fin n → Bool := fun i => decide (k / 2 ^ (i : ℕ) % 2 = 1)
def validDnf (n : ℕ) (D : DNF3 n) : Bool :=
  (List.range (2 ^ n)).all (fun k => dnf3Eval (bitsN n k) D == PvsNP.ParityDnf.parity (bitsN n k))
def validCnf (n : ℕ) (C : CNF3 n) : Bool :=
  (List.range (2 ^ n)).all (fun k => cnf3Eval (bitsN n k) C == PvsNP.ParityDnf.parity (bitsN n k))
/-- 容量型下界 `2^(n-1) / 2^⌊n/2⌋`（一般 n 的容量仍是猜想，数字仅供对照）。 -/
def capLower (n : ℕ) : ℕ := 2 ^ (n - 1) / 2 ^ (n / 2)

-- (n, DNF3 项数, CNF3 clause 数, DNF 正确?, CNF 正确?, 容量下界) n = 2..6
#eval (List.range 5).map (fun m => ((m + 2), (PvsNP.Parity3Construct.parity3Gen (m + 2)).length,
  (flipVarAll (0 : Fin (m + 2)) (negAll (PvsNP.Parity3Construct.parity3Gen (m + 2)))).length,
  validDnf (m + 2) (PvsNP.Parity3Construct.parity3Gen (m + 2)),
  validCnf (m + 2) (flipVarAll (0 : Fin (m + 2)) (negAll (PvsNP.Parity3Construct.parity3Gen (m + 2)))),
  capLower (m + 2)))
-- n = 4 两侧下界都 = 2（数字相等）
#eval (2 : ℕ) ≤ (PvsNP.Parity3Construct.parity3Gen 4).length ∧
  (2 : ℕ) ≤ (flipVarAll (0 : Fin 4) (negAll (PvsNP.Parity3Construct.parity3Gen 4))).length
/-! ## §10 公理审计 -/
#print axioms demorgan3
#print axioms cnf3_parity_lower4
#print axioms both_halves_depth3
#print axioms cnf3_achieved4
end PvsNP.Cnf3Parity
