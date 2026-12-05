/-
  PvsNP/NormalForm4.lean — §S3：深度 4、宽度 2 的规范形（NormalForm4）

  ## 三种读法（报告 `paper/DEPTH3_ASSESSMENT.md` §1 机械 2 的表述「深度 4 宽度 2 的项是
  ## 2-CNF 解集之并」有歧义，先写清，再选最弱的一种）

  记 L = 字面量。深度 3、宽度 2 的项（`ShortClause.Term3`）= 若干 clause 的合取，
  每个 clause 是 ≤2 个字面量的析取；所以一个深度 3 的项就是**一个 2-CNF 的解集**，
  整个深度 3 公式是「若干 2-CNF 解集之并」。报告的这句话描述的其实是**深度 3 的项**。

  深度 4 至少三种读法：

  * **R1（别名：`DNF4`，本文件采用）**：∨∘∧∘∨∘∧，即
      公式 = 若干 term 的析取；
      term = 若干 clause 的合取；
      clause = ≤2 个 **atom** 的析取；
      atom = ≤2 个**字面量**的合取。
    这是「每一层的 OR 宽度都 ≤ 2」的最保守/最弱读法（另外 AND 层也限制到 ≤2 个文字）。
    它在语法上真包含深度 3、宽度 2（把每个字面量变成单字 atom 即得，见
    `ofDNF3` 与 `dnf4Eval_ofDNF3`）。

  * **R2（扇入 ≤2）**：每个门至多 2 个孩子。这样整棵树的叶子 ≤ 2^4 = 16 个，n ≥ 17
    时连「提到全部变量」都做不到，与报告想讨论的对象（n 任意）不符；只在小 n 有意义。

  * **R3（语义读法）**：接受集是「若干 2-CNF 解集之并」（即报告原句）。
    这个类**就是**深度 3、宽度 2（语义上闭包相同，没有新的表达能力），
    所以它不能作为「下一级」。

  选择：**R1**。理由有两条：(a) 它是三种里最弱（限制最多）的一种，得到的负结果最稳；
  (b) 它真包含深度 3、宽度 2（`ofDNF3`），所以「深度 4 能不能比深度 3 更省」这个问题
  在这个类里才有意义。

  ## 本文件证的东西（都是「平凡但必须」）
  1. `toCircuit`：任何 DNF4 都展开成深度 ≤ 4 的 `Circuit`（`depthC_toCircuit`），
     且求值不变（`evalC_toCircuit`）。
  2. `ofDNF3`：深度 3、宽度 2 的公式是 DNF4 的特例（`dnf4Eval_ofDNF3`）——
     这条是「深度 4 至少不弱于深度 3」的机检版。
  3. `expandCount_le`：一个 term 若每个 clause 至多 2 个 atom，则展开成 DNF 的项数
     ≤ 2^(clause 个数)——即「可展开成 DNF」的规模簿记（配合 1 的语义）。
  4. 小例子（`decide` 机检）：`parity4DNF4` 是 DNF4 且逐点算出 PARITY₄（16 个输入），
     以及一个具体 term 的展开计数与求值。

  零 sorry / admit / 新 axiom；不用 `native_decide`。
-/
import PvsNP.ShortClause
import PvsNP.ParityDnf
import PvsNP.Target

namespace PvsNP.NormalForm4
open PvsNP.ShortClause
open PvsNP.Target

/-! ## §1 语法：atom / clause / term / DNF4 -/
/-- atom = 至多 2 个字面量的合取（深度 4 的最底层 ∧）。 -/
abbrev Atom (n : ℕ) := List (Lit n)
/-- clause = 至多 2 个 atom 的析取（宽度 ≤ 2）。 -/
abbrev Clause4 (n : ℕ) := List (Atom n)
/-- term = 若干 clause 的合取。 -/
abbrev Term4 (n : ℕ) := List (Clause4 n)
/-- DNF4 = 若干 term 的析取。 -/
abbrev DNF4 (n : ℕ) := List (Term4 n)

/-! ## §2 语义 -/
/-- atom 求值：所有字面量都真。 -/
def atomEval {n : ℕ} (x : Fin n → Bool) (A : Atom n) : Bool := A.all (litEval x)
/-- clause 求值：至少一个 atom 真。 -/
def clause4Eval {n : ℕ} (x : Fin n → Bool) (C : Clause4 n) : Bool := C.any (atomEval x)
/-- term 求值：所有 clause 都真。 -/
def term4Eval {n : ℕ} (x : Fin n → Bool) (T : Term4 n) : Bool := T.all (clause4Eval x)
/-- DNF4 求值：至少一个 term 真。 -/
def dnf4Eval {n : ℕ} (x : Fin n → Bool) (d : DNF4 n) : Bool := d.any (term4Eval x)

/-! ## §3 展开成 `Circuit`（深度 ≤ 4，求值不变） -/
/-- atom → 电路（∧ 根）。 -/
def atomCirc {n : ℕ} (A : Atom n) : Circuit n := .and (A.map mkLit)
/-- clause → 电路（∨ 根）。 -/
def clauseCirc {n : ℕ} (C : Clause4 n) : Circuit n := .or (C.map atomCirc)
/-- term → 电路（∧ 根）。 -/
def termCirc {n : ℕ} (T : Term4 n) : Circuit n := .and (T.map clauseCirc)
/-- DNF4 → 电路（∨ 根）。 -/
def toCircuit {n : ℕ} (d : DNF4 n) : Circuit n := .or (d.map termCirc)

/-- 若列表里每个元素的深度 ≤ k，则整个列表的深度 ≤ k。 -/
lemma depthL_le_of_all_le {n : ℕ} : ∀ (cs : List (Circuit n)) (k : ℕ),
    (∀ c ∈ cs, depthC c ≤ k) → depthL cs ≤ k
  | [], _, _ => by simp [depthL]
  | a :: as, k, h => by
      rw [depthL]
      exact max_le (h a (by simp))
        (depthL_le_of_all_le as k (fun d hd => h d (by simp [hd])))

/-- 一个 atom 展开成深度恰 1 的电路。 -/
lemma depthC_atomCirc {n : ℕ} (A : Atom n) : depthC (atomCirc A) = 1 :=
  PvsNP.Target.depthC_and_lit_map A

/-- 一个 clause 展开成深度 ≤ 2 的电路。 -/
lemma depthC_clauseCirc {n : ℕ} (C : Clause4 n) : depthC (clauseCirc C) ≤ 2 := by
  have h : depthL (C.map atomCirc) ≤ 1 :=
    depthL_le_of_all_le _ 1 (fun c hc => by
      obtain ⟨A, _, rfl⟩ := List.mem_map.mp hc
      exact le_of_eq (depthC_atomCirc A))
  show 1 + depthL (C.map atomCirc) ≤ 2
  omega

/-- 一个 term 展开成深度 ≤ 3 的电路。 -/
lemma depthC_termCirc {n : ℕ} (T : Term4 n) : depthC (termCirc T) ≤ 3 := by
  have h : depthL (T.map clauseCirc) ≤ 2 :=
    depthL_le_of_all_le _ 2 (fun c hc => by
      obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
      exact depthC_clauseCirc C)
  show 1 + depthL (T.map clauseCirc) ≤ 3
  omega

/-- **主引理（平凡但必须）**：任何 DNF4 都展开成深度 ≤ 4 的电路。 -/
theorem depthC_toCircuit {n : ℕ} (d : DNF4 n) : depthC (toCircuit d) ≤ 4 := by
  have h : depthL (d.map termCirc) ≤ 3 :=
    depthL_le_of_all_le _ 3 (fun c hc => by
      obtain ⟨T, _, rfl⟩ := List.mem_map.mp hc
      exact depthC_termCirc T)
  show 1 + depthL (d.map termCirc) ≤ 4
  omega

/-! ## §4 求值保持不变 -/
lemma evalAll_map_mkLit {n : ℕ} (x : Fin n → Bool) (A : Atom n) :
    evalAll (A.map mkLit) x = atomEval x A := by
  induction A with
  | nil => simp [evalAll, atomEval]
  | cons l ls ih =>
      obtain ⟨i, b⟩ := l
      simp [evalAll, atomEval, litEval, mkLit, evalC, ih]

lemma evalAny_map_atomCirc {n : ℕ} (x : Fin n → Bool) (C : Clause4 n) :
    evalAny (C.map atomCirc) x = clause4Eval x C := by
  induction C with
  | nil => simp [evalAny, clause4Eval]
  | cons A As ih =>
      have hA : evalC (atomCirc A) x = atomEval x A := evalAll_map_mkLit x A
      simp [evalAny, clause4Eval, hA, ih]

lemma evalAll_map_clauseCirc {n : ℕ} (x : Fin n → Bool) (T : Term4 n) :
    evalAll (T.map clauseCirc) x = term4Eval x T := by
  induction T with
  | nil => simp [evalAll, term4Eval]
  | cons C Cs ih =>
      have hC : evalC (clauseCirc C) x = clause4Eval x C := evalAny_map_atomCirc x C
      simp [evalAll, term4Eval, hC, ih]

lemma evalAny_map_termCirc {n : ℕ} (x : Fin n → Bool) (d : DNF4 n) :
    evalAny (d.map termCirc) x = dnf4Eval x d := by
  induction d with
  | nil => simp [evalAny, dnf4Eval]
  | cons T Ts ih =>
      have hT : evalC (termCirc T) x = term4Eval x T := evalAll_map_clauseCirc x T
      simp [evalAny, dnf4Eval, hT, ih]

/-- **主引理（平凡但必须）**：展开成电路后逐点求值不变。 -/
theorem evalC_toCircuit {n : ℕ} (d : DNF4 n) (x : Fin n → Bool) :
    evalC (toCircuit d) x = dnf4Eval x d :=
  evalAny_map_termCirc x d

/-! ## §5 深度 3 是深度 4 的特例 -/
/-- 把 DNF3（clause = 字面量列表）看成 DNF4：每个字面量变成单字 atom。 -/
def ofDNF3 {n : ℕ} (d : DNF3 n) : DNF4 n :=
  d.map (fun T => T.map (fun c => c.map (fun l => [l])))

lemma atomEval_singleton {n : ℕ} (x : Fin n → Bool) (l : Lit n) :
    atomEval x [l] = litEval x l := by
  simp [atomEval]

lemma clause4Eval_map_singleton {n : ℕ} (x : Fin n → Bool) (c : List (Lit n)) :
    clause4Eval x (c.map (fun l => [l])) = c.any (litEval x) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      show (atomEval x [l] || clause4Eval x (ls.map (fun l => [l])))
          = (litEval x l || ls.any (litEval x))
      rw [atomEval_singleton x l, ih]

lemma term4Eval_emb {n : ℕ} (x : Fin n → Bool) (T : Term3 n) :
    term4Eval x (T.map (fun c => c.map (fun l => [l]))) = PvsNP.ShortClause.term3Eval x T := by
  induction T with
  | nil => rfl
  | cons c cs ih =>
      show (clause4Eval x (c.map (fun l => [l]))
              && term4Eval x (cs.map (fun c => c.map (fun l => [l]))))
          = (PvsNP.ShortClause.clauseEval x c && PvsNP.ShortClause.term3Eval x cs)
      rw [clause4Eval_map_singleton x c, ih]
      simp [PvsNP.ShortClause.clauseEval]

/-- **深度 3 ⊆ 深度 4（逐点）**：嵌入后求值完全相同。 -/
theorem dnf4Eval_ofDNF3 {n : ℕ} (d : DNF3 n) (x : Fin n → Bool) :
    dnf4Eval x (ofDNF3 d) = PvsNP.ShortClause.dnf3Eval x d := by
  induction d with
  | nil => rfl
  | cons T Ts ih =>
      have ih' : dnf4Eval x (Ts.map (fun T => T.map (fun c => c.map (fun l => [l]))))
          = PvsNP.ShortClause.dnf3Eval x Ts := ih
      show (term4Eval x (T.map (fun c => c.map (fun l => [l])))
              || dnf4Eval x (Ts.map (fun T => T.map (fun c => c.map (fun l => [l])))))
          = (PvsNP.ShortClause.term3Eval x T || PvsNP.ShortClause.dnf3Eval x Ts)
      rw [term4Eval_emb x T, ih']

/-! ## §6 展开成 DNF 的项数簿记 -/
/-- 一个 term 展开成 DNF 的项数 = 各 clause 的 atom 个数之积。 -/
def expandCount {n : ℕ} (T : Term4 n) : ℕ := (T.map List.length).prod

lemma prod_le_pow_two : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 2) → l.prod ≤ 2 ^ l.length
  | [], _ => by simp
  | a :: as, h => by
      have ha : a ≤ 2 := h a (by simp)
      have has : ∀ x ∈ as, x ≤ 2 := fun x hx => h x (by simp [hx])
      have ih := prod_le_pow_two as has
      rw [List.prod_cons, List.length_cons, pow_succ]
      calc a * as.prod ≤ 2 * 2 ^ as.length := Nat.mul_le_mul ha ih
        _ = 2 ^ as.length * 2 := Nat.mul_comm _ _

/-- **展开规模界（平凡但必须）**：每 clause ≤2 个 atom 的 term 展开成 ≤ 2^(clause 数) 个 DNF 项。 -/
theorem expandCount_le {n : ℕ} (T : Term4 n) (h : ∀ C ∈ T, C.length ≤ 2) :
    expandCount T ≤ 2 ^ T.length := by
  have hle := prod_le_pow_two (T.map List.length) (by
    intro x hx
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
    exact h C hC)
  simpa [expandCount, List.length_map] using hle

/-! ## §7 机检小例子 -/

/-- 一个具体 term：`(x0=0 ∧ x1=1) ∨ (x2=0 ∧ x3=0)` 与 `x3=1` 的合取。 -/
def exTerm4 : Term4 4 :=
  [ [ [((0 : Fin 4), false), ((1 : Fin 4), true)],
      [((2 : Fin 4), false), ((3 : Fin 4), false)] ],
    [ [((3 : Fin 4), true)] ] ]

/-- 该 term 每个 clause 至多 2 个 atom。 -/
theorem exTerm4_width : ∀ C ∈ exTerm4, C.length ≤ 2 := by decide

/-- 展开项数 = 2·1 = 2（且 ≤ 2^2）。 -/
theorem exTerm4_expand : expandCount exTerm4 = 2 := rfl

theorem exTerm4_expand_le : expandCount exTerm4 ≤ 2 ^ exTerm4.length :=
  expandCount_le exTerm4 exTerm4_width

/-- 该 term 的求值可机检：只剩 `x0=0 ∧ x1=1 ∧ x3=1`（x2 自由）。 -/
theorem exTerm4_eval : ∀ x : Fin 4 → Bool,
    term4Eval x exTerm4 = ((x 0 == false) && (x 1 == true) && (x 3 == true)) := by
  decide

/-- **两 term 算 PARITY₄**：`(x0≠x1 ∧ x2=x3) ∨ (x0=x1 ∧ x2≠x3)`，写成 DNF4。 -/
def parity4DNF4 : DNF4 4 :=
  [ -- term 1: (x0 ≠ x1) ∧ (x2 = x3)
    [ [ [((0 : Fin 4), false), ((1 : Fin 4), true)],
        [((0 : Fin 4), true), ((1 : Fin 4), false)] ],
      [ [((2 : Fin 4), false), ((3 : Fin 4), false)],
        [((2 : Fin 4), true), ((3 : Fin 4), true)] ] ],
    -- term 2: (x0 = x1) ∧ (x2 ≠ x3)
    [ [ [((0 : Fin 4), false), ((1 : Fin 4), false)],
        [((0 : Fin 4), true), ((1 : Fin 4), true)] ],
      [ [((2 : Fin 4), false), ((3 : Fin 4), true)],
        [((2 : Fin 4), true), ((3 : Fin 4), false)] ] ] ]

/-- 宽度条件：每个 clause 至多 2 个 atom。 -/
theorem parity4DNF4_width : ∀ T ∈ parity4DNF4, ∀ C ∈ T, C.length ≤ 2 := by decide

/-- **逐点等于 PARITY₄**（16 个输入，`decide` 机检）。 -/
theorem parity4DNF4_computes : ∀ x : Fin 4 → Bool,
    dnf4Eval x parity4DNF4 = PvsNP.ParityDnf.parity x := by
  decide

/-- 它展开成深度 ≤ 4 的电路。 -/
theorem parity4DNF4_depth : depthC (toCircuit parity4DNF4) ≤ 4 :=
  depthC_toCircuit _

/-- 展开后的电路仍然逐点算 PARITY₄。 -/
theorem parity4DNF4_eval : ∀ x : Fin 4 → Bool,
    evalC (toCircuit parity4DNF4) x = PvsNP.ParityDnf.parity x := by
  intro x
  rw [evalC_toCircuit]
  exact parity4DNF4_computes x

/-! ## §8 诚实条款

  (1) 本文件**不**证明任何下界，也**不**断言深度 4 与深度 3 的项数下界相同。
      它只把「规范形 R1」定义清楚、把展开与包含关系机检、给两个具体例子。
      「小 n 枚举里有没有比深度 3 更省」的侦察结论在 `paper/DEPTH4_RECON.md`，
      **不进 Lean**（枚举不是定理）。
  (2) `expandCount_le` 只给展开项数的上界，不给「这个展开是否最优」。
  (3) R1 的 atom 限制在 ≤2 个字面量是**选择**，不是定理：若允许 atom 任意长，
      类会变大（见 `paper/DEPTH4_RECON.md` §1 的讨论）。
-/

#print axioms depthC_toCircuit
#print axioms evalC_toCircuit
#print axioms dnf4Eval_ofDNF3
#print axioms parity4DNF4_computes

end PvsNP.NormalForm4
