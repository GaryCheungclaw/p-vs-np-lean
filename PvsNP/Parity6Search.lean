/-
  PvsNP/Parity6Search.lean — §S1 项数搜索（n = 6 的机检见证）

  ## 背景
  `CoverTradeoff.parity4two` 给出 n = 4 用 **2 个 term** 算 PARITY₄（宽 2 深度 3）。
  Python 搜索给出最小项数序列 n=2→1, 3→2, 4→2, 5→4。本文件补 n = 6 的机检见证：

  **n = 6 只需 4 个 term**，全部用同一配对 (0,1),(2,3),(4,5)，每个 pair 施加
  「相等」或「不等」约束，取「不等 pair 个数为奇数」的 4 种符号模式。每个 term 的真值集
  = 8 个奇校验点，4 个 term 恰好覆盖全部 32 个奇校验点。

  一般公式（Python 验证）：偶 n=2m → 2^(m-1) 个 term；奇 n=2m+1 → 2^m 个 term。
  即项数 = 2^(⌈n/2⌉-1)：1,2,2,4,4,8,...（n=2..7）。这是**上界构造**，非最优性证明。

  本文件零 sorry / admit：4 个 term 的定义 + 宽度 ≤2 + `decide` 验 64 个输入。
-/
import PvsNP.ShortClause
import PvsNP.ParityDnf
import PvsNP.Depth3Conditional

open PvsNP.ShortClause PvsNP.ParityDnf

namespace PvsNP.Parity6Search

/-! ## §1 四个 term（每个 6 个宽 2 clause，配对 (0,1),(2,3),(4,5)） -/

/-- term A：pair0 相等、pair1 相等、pair2 不等（符号 F,F,T）。真值集 8 个奇点。 -/
def termA : Term3 6 :=
  [ [((0 : Fin 6), true),  ((1 : Fin 6), false)],
    [((0 : Fin 6), false), ((1 : Fin 6), true) ],
    [((2 : Fin 6), true),  ((3 : Fin 6), false)],
    [((2 : Fin 6), false), ((3 : Fin 6), true) ],
    [((4 : Fin 6), false), ((5 : Fin 6), false)],
    [((4 : Fin 6), true),  ((5 : Fin 6), true) ] ]

/-- term B：pair0 相等、pair1 不等、pair2 相等（符号 F,T,F）。 -/
def termB : Term3 6 :=
  [ [((0 : Fin 6), true),  ((1 : Fin 6), false)],
    [((0 : Fin 6), false), ((1 : Fin 6), true) ],
    [((2 : Fin 6), false), ((3 : Fin 6), false)],
    [((2 : Fin 6), true),  ((3 : Fin 6), true) ],
    [((4 : Fin 6), true),  ((5 : Fin 6), false)],
    [((4 : Fin 6), false), ((5 : Fin 6), true) ] ]

/-- term C：pair0 不等、pair1 相等、pair2 相等（符号 T,F,F）。 -/
def termC : Term3 6 :=
  [ [((0 : Fin 6), false), ((1 : Fin 6), false)],
    [((0 : Fin 6), true),  ((1 : Fin 6), true) ],
    [((2 : Fin 6), true),  ((3 : Fin 6), false)],
    [((2 : Fin 6), false), ((3 : Fin 6), true) ],
    [((4 : Fin 6), true),  ((5 : Fin 6), false)],
    [((4 : Fin 6), false), ((5 : Fin 6), true) ] ]

/-- term D：三个 pair 全不等（符号 T,T,T）。 -/
def termD : Term3 6 :=
  [ [((0 : Fin 6), false), ((1 : Fin 6), false)],
    [((0 : Fin 6), true),  ((1 : Fin 6), true) ],
    [((2 : Fin 6), false), ((3 : Fin 6), false)],
    [((2 : Fin 6), true),  ((3 : Fin 6), true) ],
    [((4 : Fin 6), false), ((5 : Fin 6), false)],
    [((4 : Fin 6), true),  ((5 : Fin 6), true) ] ]

/-- 4 项之析取：宽 2 的 `DNF3 6`。 -/
def parity6four : DNF3 6 := [termA, termB, termC, termD]

/-! ## §2 宽度 ≤ 2 -/

/-- 每项每 clause 宽度 ≤ 2（共 24 个 clause，均宽 2）。 -/
theorem parity6four_width : ∀ T ∈ parity6four, ∀ c ∈ T, c.length ≤ 2 := by
  intro T hT c hc
  simp only [parity6four, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · simp only [termA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [termB, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [termC, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [termD, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## §3 逐点等于 PARITY₆（`decide` 覆盖 64 个输入） -/

/-- **逐点等于 PARITY₆**。 -/
theorem parity6four_computes : ∀ x : Fin 6 → Bool, dnf3Eval x parity6four = parity x := by
  decide

/-! ## §4 项数 = 4 -/

/-- 项数恰为 4。 -/
theorem parity6four_terms : PvsNP.Depth3Cond.clauseCount3 parity6four = 4 := rfl

/-- **主定理**：存在宽 2 的 `DNF3 6` 计算 PARITY₆，且项数 = 4。 -/
theorem parity6_four_terms :
    ∃ d : DNF3 6, (∀ T ∈ d, ∀ c ∈ T, c.length ≤ 2) ∧
      (∀ x : Fin 6 → Bool, dnf3Eval x d = parity x) ∧
      PvsNP.Depth3Cond.clauseCount3 d = 4 :=
  ⟨parity6four, parity6four_width, parity6four_computes, parity6four_terms⟩

/-! ## §5 诚实条款

  (1) 这是 **上界构造**：证明 n = 6 用 4 个 term 足够，**不证明** 3 个不够。
      （Python 随机化/局部搜索在 n=6 上反复得到单 term 最大覆盖 8 个奇点，
      故 4 是 32/8 的下界，但本文件不形式化该下界。）
  (2) 一般构造（Python 验证）：偶 n=2m 用 2^(m-1) 个 term，奇 n=2m+1 用 2^m 个 term。
      即项数 = 2^(⌈n/2⌉-1)，序列 1,2,2,4,4,8（n=2..7）。这是 **√2^n 级指数**，不是多项式。
  (3) 本文件只机检 n=6；n=7 的 8 项构造由 Python 对全部 128 输入验证，未形式化。
-/

#print axioms parity6four_computes
#print axioms parity6_four_terms

end PvsNP.Parity6Search
