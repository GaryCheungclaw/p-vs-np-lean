/-
  PvsNP/Depth3N4.lean — §R12：深度 3（ΣΠΣ）在 n = 4 上的穷举下界（零 sorry/admit/新 axiom）

  把 R8（`Depth3.lean` 深度 3 语法）、R10（`ShortClause.lean` 短 clause）、AC2
  （`ParityDnf.lean` PARITY 的 DNF 下界）三块拼起来，在 n = 4 上做一个**真下界**：

  1. `parity4_no_small_depth3`：穷举**全部** cla数 ≤ 2、每 clause 宽 ≤ 2 的 DNF3（深度 3），
     及其超集族「clause 允许重复文字、允许空 clause」，**没有一个**能算 PARITY₄。
  2. `parity4_depth3_size_bound`：任何算 PARITY₄ 的 DNF3，若每 clause 宽 ≤ 2，
     则 clause 数 ≥ 3（具体数字）。
  3. 标准构造 `parityDNF3_4`（8 项 × 4 个宽 1 clause = 32 clause）确实算 PARITY₄，
     说明「≥ 3」这个族里不是空的（但 3 不是紧的，见诚实条款）。

  诚实条款（写死在文件里）：
  * n = 4 穷举 **≠** 一般 n；本文件只证明「小规模上没有反例」，**不构成深度 3 下界**；
    一般 n 需要开关引理（Håstad switching lemma）或多项式方法。
  * 判死条件已触发一维收缩：clause 数上界 m 从任务书建议的 3 降到 **2**
    （m = 3 时 73³ ≈ 3.9×10⁵ 个候选，超出 `decide` 的 2^16 预算）。
    宽度保持 2（任务书允许「必要时降到宽度 2」）。
  * 「最小规模见证」= 32 clause 是我们**找到的**见证，**不是**已证的最小值。
-/
import Mathlib.Tactic
import Mathlib.Data.List.Basic

set_option maxRecDepth 1000000

namespace PvsNP.Depth3N4

/-! ## §1 语法与语义（自带定义，不依赖 Depth3/ParityDnf 的命名） -/

/-- 4 变元文字：变量与所需取值。 -/
abbrev Lit4 := Fin 4 × Bool
/-- 子句 = 文字的 OR。 -/
abbrev Clause4 := List Lit4
/-- 项 = 子句的 AND（深度 3 的中间层）。 -/
abbrev Term4 := List Clause4
/-- 深度 3 公式 = 项的 OR（OR∘AND∘OR = ΣΠΣ）。 -/
abbrev DNF3_4 := List Term4

def litEval (x : Fin 4 → Bool) (l : Lit4) : Bool := x l.1 == l.2
def clauseEval (x : Fin 4 → Bool) (c : Clause4) : Bool := c.any (litEval x)
def termEval (x : Fin 4 → Bool) (T : Term4) : Bool := T.all (clauseEval x)
def dnfEval (x : Fin 4 → Bool) (d : DNF3_4) : Bool := d.any (termEval x)

/-- 全公式的 clause 总数（不是文字总数）。 -/
def clauseCount (d : DNF3_4) : ℕ := (d.map List.length).sum

/-- 4 元 PARITY：true 的个数为奇数（异或折叠）。 -/
def parity4 (x : Fin 4 → Bool) : Bool :=
  (List.finRange 4).foldl (fun acc i => if x i then !acc else acc) false

/-- 第 k 个 4 位输入（k = 0..15，第 i 位 = 二进制第 i 位）。 -/
def bits4 (k : ℕ) : Fin 4 → Bool := fun i => decide (k / 2 ^ (i : ℕ) % 2 = 1)

/-- 在全部 16 个输入上核对：公式是否逐点等于 PARITY₄。 -/
def computesParity4 (d : DNF3_4) : Bool :=
  (List.range 16).all (fun k => dnfEval (bits4 k) d == parity4 (bits4 k))

lemma parity4_bits4_zero : parity4 (bits4 0) = false := by decide
lemma parity4_bits4_one : parity4 (bits4 1) = true := by decide

/-- 参照实现：奇数个 true。 -/
def refParity4 (x : Fin 4 → Bool) : Bool :=
  (((List.finRange 4).filter fun i => x i).length % 2) == 1

/- 护栏：`parity4` 确实等于「奇数个 true」，且 16 个输入互异、恰 8 个奇输入。 -/
#eval (List.range 16).all (fun k => parity4 (bits4 k) == refParity4 (bits4 k))  -- true
#eval ((List.range 16).filter fun k => parity4 (bits4 k)).length -- 8
#eval ((List.range 16).map bits4).eraseDups.length -- 16

/-! ## §2 候选族：所有 clause 数 ≤ 2、宽 ≤ 2 的 DNF3（及其超集） -/

/-- 8 个文字的字母表：x₀,¬x₀,…,x₃,¬x₃。 -/
def allLits4 : List Lit4 := (List.finRange 4).flatMap fun i => [(i, false), (i, true)]

/-- 所有长度 ≤ 2 的 clause（允许重复文字、允许空 clause）：
    这是「宽 ≤ 2」公式族的**超集**，故否证结论对这些公式也成立。 -/
def clauses2 : List Clause4 :=
  [] :: (allLits4.map (fun l => [l]) ++
    allLits4.flatMap fun l1 => allLits4.map fun l2 => [l1, l2])

/-- 形状一：单个项、该项只有一个 clause。 -/
def cand1 : List DNF3_4 := clauses2.map fun c => [[c]]
/-- 形状二：单个项、该项两个 clause（AND）。 -/
def cand2 : List DNF3_4 := clauses2.flatMap fun c1 => clauses2.map fun c2 => [[c1, c2]]
/-- 形状三：两个项、每项一个 clause（OR of AND-separated clauses）。 -/
def cand3 : List DNF3_4 := clauses2.flatMap fun c1 => clauses2.map fun c2 => [[c1], [c2]]

/-- 完整候选池：空公式 ++ 三种形状。 -/
def cands : List DNF3_4 := [[]] ++ (cand1 ++ (cand2 ++ cand3))

/-- 每个具体文字都在字母表里（Fin 4 × Bool 只有 8 个元素）。 -/
lemma mem_allLits4 (l : Lit4) : l ∈ allLits4 := by
  obtain ⟨i, b⟩ := l
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  cases b <;> simp

lemma mem_clauses2_nil : ([] : Clause4) ∈ clauses2 :=
  List.mem_cons_self ..

lemma mem_clauses2_single (l : Lit4) : [l] ∈ clauses2 :=
  List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map.mpr ⟨l, mem_allLits4 l, rfl⟩))

lemma mem_clauses2_pair (l1 l2 : Lit4) : [l1, l2] ∈ clauses2 :=
  List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨l1, mem_allLits4 l1,
      List.mem_map.mpr ⟨l2, mem_allLits4 l2, rfl⟩⟩))

/-- 任何长度 ≤ 2 的 clause 都在 `clauses2` 里。 -/
lemma mem_clauses2 (c : Clause4) (h : c.length ≤ 2) : c ∈ clauses2 := by
  match c, h with
  | [], _ => exact mem_clauses2_nil
  | [l], _ => exact mem_clauses2_single l
  | [l1, l2], _ => exact mem_clauses2_pair l1 l2
  | _ :: _ :: _ :: _, h => simp at h

/-! ## §3 穷举：候选数、通过数 -/

#eval allLits4.length          -- 8
#eval clauses2.length          -- 73
#eval cands.length             -- 10732
#eval (cand1.filter computesParity4).length
#eval (cand2.filter computesParity4).length
#eval (cand3.filter computesParity4).length
#eval (cands.filter computesParity4).length

/-! ## §4 穷举主定理：结论 -/

/-- **没有**任何候选（clause 数 ≤ 2、宽 ≤ 2）能算 4 元 PARITY。 -/
theorem parity4_no_small_depth3 :
    (cands.filter computesParity4).length = 0 := by decide

theorem cand1_fails : (cand1.filter computesParity4).length = 0 := by decide
theorem cand2_fails : (cand2.filter computesParity4).length = 0 := by decide
theorem cand3_fails : (cand3.filter computesParity4).length = 0 := by decide

/-! ## §5 从穷举推到规模下界 -/

/-- 若公式逐点等于 PARITY，则 `computesParity4` 必为 true。 -/
lemma computesParity4_of_fun {d : DNF3_4}
    (h : ∀ x : Fin 4 → Bool, dnfEval x d = parity4 x) : computesParity4 d = true := by
  unfold computesParity4
  rw [List.all_eq_true]
  intro k _
  rw [h]
  cases parity4 (bits4 k) <;> rfl

/-- 筛掉全部候选后列表为空 ⇒ 列表里每个元素都检验失败。 -/
lemma false_of_filter_length_zero {l : List DNF3_4} {d : DNF3_4}
    (h : (l.filter computesParity4).length = 0) (hd : d ∈ l) :
    computesParity4 d = false := by
  cases hp : computesParity4 d with
  | false => rfl
  | true =>
    exfalso
    have hm : d ∈ l.filter computesParity4 := List.mem_filter.mpr ⟨hd, hp⟩
    rw [List.length_eq_zero_iff.mp h] at hm
    simp at hm

lemma fails_single (c : Clause4) (hc : c.length ≤ 2)
    (h : ∀ x : Fin 4 → Bool, dnfEval x [[c]] = parity4 x) : False := by
  have hcomp := computesParity4_of_fun h
  have hf := false_of_filter_length_zero cand1_fails
    (List.mem_map.mpr ⟨c, mem_clauses2 c hc, rfl⟩ : ([[c]] : DNF3_4) ∈ cand1)
  rw [hcomp] at hf
  exact Bool.noConfusion hf

lemma fails_pair (c1 c2 : Clause4) (h1 : c1.length ≤ 2) (h2 : c2.length ≤ 2)
    (h : ∀ x : Fin 4 → Bool, dnfEval x [[c1, c2]] = parity4 x) : False := by
  have hcomp := computesParity4_of_fun h
  have hf := false_of_filter_length_zero cand2_fails
    (List.mem_flatMap.mpr ⟨c1, mem_clauses2 c1 h1,
      List.mem_map.mpr ⟨c2, mem_clauses2 c2 h2, rfl⟩⟩ :
        ([[c1, c2]] : DNF3_4) ∈ cand2)
  rw [hcomp] at hf
  exact Bool.noConfusion hf

lemma fails_two (c1 c2 : Clause4) (h1 : c1.length ≤ 2) (h2 : c2.length ≤ 2)
    (h : ∀ x : Fin 4 → Bool, dnfEval x [[c1], [c2]] = parity4 x) : False := by
  have hcomp := computesParity4_of_fun h
  have hf := false_of_filter_length_zero cand3_fails
    (List.mem_flatMap.mpr ⟨c1, mem_clauses2 c1 h1,
      List.mem_map.mpr ⟨c2, mem_clauses2 c2 h2, rfl⟩⟩ :
        ([[c1], [c2]] : DNF3_4) ∈ cand3)
  rw [hcomp] at hf
  exact Bool.noConfusion hf

lemma clauseCount_cons (T : Term4) (d : DNF3_4) :
    clauseCount (T :: d) = T.length + clauseCount d := by
  simp [clauseCount]

/-- 每项非空 ⇒ 项数 ≤ clause 数。 -/
lemma length_le_clauseCount : ∀ (d : DNF3_4), (∀ T ∈ d, T ≠ []) →
    d.length ≤ clauseCount d
  | [], _ => by simp [clauseCount]
  | T :: rest, hne => by
    have hT : T ≠ [] := hne T (List.mem_cons_self ..)
    have hrest : ∀ T' ∈ rest, T' ≠ [] :=
      fun T' h' => hne T' (List.mem_cons_of_mem _ h')
    have ih := length_le_clauseCount rest hrest
    have hpos : 1 ≤ T.length := List.length_pos_iff.mpr hT
    rw [clauseCount_cons, List.length_cons]
    omega

/-- 公式含空项 ⇒ 恒为 true。 -/
lemma dnfEval_true_of_nil_mem : ∀ (d : DNF3_4), ([] : Term4) ∈ d →
    ∀ x : Fin 4 → Bool, dnfEval x d = true
  | [], h => by simp at h
  | T :: rest, h => by
    intro x
    rcases List.mem_cons.mp h with hT | h'
    · subst hT
      simp [dnfEval, termEval]
    · have hrec : (rest.any (termEval x)) = true := dnfEval_true_of_nil_mem rest h' x
      simp [dnfEval, hrec]

/-- 结构分析：clause 数 ≤ 2、宽 ≤ 2、每项非空 ⇒ 只能是三种形状之一。 -/
lemma small_case : ∀ (d : DNF3_4), (∀ T ∈ d, T ≠ []) →
    (∀ T ∈ d, ∀ c ∈ T, c.length ≤ 2) → clauseCount d ≤ 2 →
    (∀ x : Fin 4 → Bool, dnfEval x d = parity4 x) → False
  | [], _, _, hc, hf => by
    have h1 := hf (bits4 1)
    rw [parity4_bits4_one] at h1
    simp [dnfEval] at h1
  | [T], hne, hw, hc, hf => by
    have hTne : T ≠ [] := hne T (by simp)
    have hlenT : T.length ≤ 2 := by simpa [clauseCount] using hc
    match T, hTne, hlenT with
    | [], h, _ => exact absurd rfl h
    | [c], _, _ =>
      exact fails_single c (hw [c] (by simp) c (by simp)) (by simpa using hf)
    | [c1, c2], _, _ =>
      exact fails_pair c1 c2 (hw [c1, c2] (by simp) c1 (by simp))
        (hw [c1, c2] (by simp) c2 (by simp)) (by simpa using hf)
    | _ :: _ :: _ :: _, _, hl => simp at hl
  | [T1, T2], hne, hw, hc, hf => by
    have h1ne : T1 ≠ [] := hne T1 (by simp)
    have h2ne : T2 ≠ [] := hne T2 (by simp)
    have hsum : T1.length + T2.length ≤ 2 := by simpa [clauseCount] using hc
    have h1pos : 1 ≤ T1.length := List.length_pos_iff.mpr h1ne
    have h2pos : 1 ≤ T2.length := List.length_pos_iff.mpr h2ne
    obtain ⟨c1, rfl⟩ := List.length_eq_one_iff.mp (by omega : T1.length = 1)
    obtain ⟨c2, rfl⟩ := List.length_eq_one_iff.mp (by omega : T2.length = 1)
    exact fails_two c1 c2 (hw [c1] (by simp) c1 (by simp))
      (hw [c2] (by simp) c2 (by simp)) (by simpa using hf)
  | T1 :: T2 :: T3 :: rest, hne, _, hc, _ => by
    have h := length_le_clauseCount (T1 :: T2 :: T3 :: rest) hne
    simp only [List.length_cons] at h
    omega

/-- **主定理**：任何算 PARITY₄ 的深度 3 公式（每 clause 宽 ≤ 2）都有 clause 数 ≥ 3。 -/
theorem parity4_depth3_size_bound (d : DNF3_4)
    (hwidth : ∀ T ∈ d, ∀ c ∈ T, c.length ≤ 2)
    (hpar : ∀ x : Fin 4 → Bool, dnfEval x d = parity4 x) :
    3 ≤ clauseCount d := by
  by_contra h
  have hle : clauseCount d ≤ 2 := by omega
  by_cases hempty : ∃ T ∈ d, T = []
  · obtain ⟨T0, hT0, hT0nil⟩ := hempty
    have htrue : dnfEval (bits4 0) d = true :=
      dnfEval_true_of_nil_mem d (hT0nil ▸ hT0) (bits4 0)
    have h1 := hpar (bits4 0)
    rw [htrue, parity4_bits4_zero] at h1
    exact Bool.noConfusion h1
  · push Not at hempty
    exact small_case d hempty hwidth hle hpar

/-! ## §6 标准构造：32 clause 的真见证（非最优，仅证非空） -/

/-- 第 k 个输入对应的 minterm：4 个宽度 1 的 clause（每变元一个）。 -/
def minterm4 (k : ℕ) : Term4 := (List.finRange 4).map fun i => [(i, bits4 k i)]

/-- 标准 PARITY₄ 的 DNF3：每个奇输入的 minterm 作为一个项。 -/
def parityDNF3_4 : DNF3_4 :=
  ((List.range 16).filter fun k => parity4 (bits4 k)).map minterm4

-- 8 个项 × 4 个宽 1 clause = 32
#eval parityDNF3_4.length
#eval clauseCount parityDNF3_4
#eval computesParity4 parityDNF3_4

/-- 下界 3 这个族里并非空族：32 clause 的标准构造真的算 PARITY₄。 -/
theorem parity4_depth3_witness :
    ∃ d : DNF3_4, computesParity4 d = true ∧ clauseCount d = 32 :=
  ⟨parityDNF3_4, by decide, by decide⟩

/-! ## §7 经验性补强：m = 3 的 `#eval` 普查（**非内核定理**） -/

/-- 以下只跑 `#eval`（编译器求值），**不**构成 `decide` 证明；
    列出是为诚实交代：m = 3（宽度 2）在实测中同样 0 见证，说明「≥ 3」不紧，
    真下界至少 4。内核只证到 m ≤ 2（`decide` 预算 2^16 限制）。 -/
def m3_3 : List DNF3_4 :=
  clauses2.flatMap fun c1 => clauses2.flatMap fun c2 => clauses2.map fun c3 => [[c1, c2, c3]]
def m3_21 : List DNF3_4 :=
  clauses2.flatMap fun c1 => clauses2.flatMap fun c2 => clauses2.map fun c3 => [[c1, c2], [c3]]
def m3_12 : List DNF3_4 :=
  clauses2.flatMap fun c1 => clauses2.flatMap fun c2 => clauses2.map fun c3 => [[c1], [c2, c3]]
def m3_111 : List DNF3_4 :=
  clauses2.flatMap fun c1 => clauses2.flatMap fun c2 => clauses2.map fun c3 => [[c1], [c2], [c3]]
#eval m3_3.length                          -- 389017
#eval (m3_3.filter computesParity4).length    -- 0
#eval (m3_21.filter computesParity4).length   -- 0
#eval (m3_12.filter computesParity4).length   -- 0
#eval (m3_111.filter computesParity4).length  -- 0

#print axioms parity4_no_small_depth3
#print axioms parity4_depth3_size_bound
#print axioms parity4_depth3_witness

end PvsNP.Depth3N4
