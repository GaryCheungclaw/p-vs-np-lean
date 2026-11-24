import PvsNP.SpaceEnum

/-!
# 方案一：查询串自带机器表（table oracle）

思路：把「机器表」直接写进查询串，oracle 不需要猜是哪台机器。
为了让不带 oracle 的机器**算得出来**要跑哪台机器，编号用可计算的
`spaceDeciderOf : ℕ → SpaceDecider`（`SpaceEnum.lean`，`Surjective` + 往返）。

查询串格式（自定界）：

    tableQuery i S x = unaryBits i ++ unaryBits S ++ x        （unaryBits n = true^n ++ [false]）

读法：先读编号 `i`（到第一个 `false`），再读空间预算 `S`（同样一元），剩下的是输入 `x`。
因为 `S` 是一元的，`S ≤ |查询串|`，所以「照预算跑一遍」只花 `poly(查询长度)` 空间 ——
这正是方案二/三想绕开的那个「`d_i` 无界」问题在这里根本不存在：预算来自查询，不来自编号。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 一元编码：`n` 个 `true` 后跟一个 `false`。 -/
def unaryBits (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- 读一元数：读到第一个 `false` 为止；没有 `false` 就失败。 -/
def parseUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map (fun p => (p.1 + 1, p.2))

/-- 查表：编号 → 预算 → 输入。 -/
def tableQuery (i S : ℕ) (x : List Bool) : List Bool := unaryBits i ++ unaryBits S ++ x

/-- 解查询串。 -/
def parseQuery (w : List Bool) : Option (ℕ × ℕ × List Bool) :=
  (parseUnary w).bind (fun p => (parseUnary p.2).map (fun q => (p.1, q.1, q.2)))

/-- **读回一元数**（`unary` 后接任意尾巴）。 -/
theorem parseUnary_unary (n : ℕ) (rest : List Bool) :
    parseUnary (unaryBits n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unaryBits, parseUnary]
  | succ n ih =>
    rw [show unaryBits (n + 1) ++ rest = true :: (unaryBits n ++ rest) from by
      simp [unaryBits, List.replicate_succ]]
    simp [parseUnary, ih]

/-- **读回完整查询串**。 -/
theorem parseQuery_tableQuery (i S : ℕ) (x : List Bool) :
    parseQuery (tableQuery i S x) = some (i, S, x) := by
  unfold parseQuery tableQuery
  rw [List.append_assoc, parseUnary_unary]
  simp [parseUnary_unary]

/-- **table oracle**：按查询里给的编号和预算跑那台机器。 -/
def tableOracle (w : List Bool) : Bool :=
  match parseQuery w with
  | some (i, S, x) => acceptsInSpace (spaceDeciderOf i).M x S
  | none => false

/-- oracle 在合法查询上的取值。 -/
theorem tableOracle_tableQuery (i S : ℕ) (x : List Bool) :
    tableOracle (tableQuery i S x) = acceptsInSpace (spaceDeciderOf i).M x S := by
  simp [tableOracle, parseQuery_tableQuery]

/-- 查询串长度：`|i| + |S| + |x| + 2`（两个分隔用的 `false`）。 -/
theorem tableQuery_length (i S : ℕ) (x : List Bool) :
    (tableQuery i S x).length = i + S + 2 + x.length := by
  simp [tableQuery, unaryBits, List.length_append, List.length_replicate]
  omega

/-- **预算是查得到上界的**：一元预算不超过查询串长度。 -/
theorem tableQuery_budget_le (i S : ℕ) (x : List Bool) :
    S ≤ (tableQuery i S x).length := by
  rw [tableQuery_length]; omega

/-- 编号也可以通过一元长度从查询串里量出来。 -/
theorem tableQuery_index_le (i S : ℕ) (x : List Bool) :
    i ≤ (tableQuery i S x).length := by
  rw [tableQuery_length]; omega

end PvsNP

#print axioms PvsNP.parseQuery_tableQuery
#print axioms PvsNP.tableOracle_tableQuery
#print axioms PvsNP.tableQuery_length
