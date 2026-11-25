import PvsNP.TableOracle

/-!
# 方案一（改版）：查询串格式 v2 —— 长度前缀 + x 在前

**为什么改**：v1 的格式是 `1^S 0 tagEncode i x`（pad 在前、x 在最后）。可 pad 是
**用带子上的一元块造出来的**，而 x 也在同一条带子上；`padChainTM` 向左走时只认空白
当边界，会把左边的 x 吃掉并卡死（实测：间隔 0/1/2 个空白都不行）。

v2 把 x 挪到前面，用**一元长度前缀**自定界：

    q2 x S i = 1^{|x|} 0  ++  x  ++  1^S 0  ++  1^i 0

读法：先读一元 `|x|`，接着**取这么多位**就是 x（不需要分隔符），再读一元预算 `S`，
再读一元编号 `i`。这样机器可以：先发 `1^{|x|} 0`（长度前缀），再**照抄 x**
（x 这时还完好），然后**才**随便毁带子造 pad —— 顺序和带子上东西的存活期完全对得上。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- v2 查询串：长度前缀 + x + 一元预算 + 一元编号。 -/
def q2 (x : List Bool) (S i : ℕ) : List Bool :=
  unaryBits x.length ++ x ++ unaryBits S ++ unaryBits i

/-- 解 v2 查询串：`(长度, x, 预算, 编号)`。 -/
def parseQ2 (w : List Bool) : Option (ℕ × List Bool × ℕ × ℕ) :=
  (parseUnary w).bind fun p =>
    (parseUnary (p.2.drop p.1)).bind fun q =>
      (parseUnary q.2).map fun r => (p.1, p.2.take p.1, q.1, r.1)

/-- **读回 v2 查询串**。 -/
theorem parseQ2_q2 (x : List Bool) (S i : ℕ) :
    parseQ2 (q2 x S i) = some (x.length, x, S, i) := by
  unfold parseQ2 q2
  have hlast : parseUnary (unaryBits i) = some (i, []) := by
    simpa using parseUnary_unary i []
  simp only [List.append_assoc, parseUnary_unary, hlast, List.take_left, List.drop_left,
    Option.bind_some, Option.map_some]

/-- v2 查询串长度。 -/
theorem q2_length (x : List Bool) (S i : ℕ) :
    (q2 x S i).length = (x.length + 1) + x.length + (S + 1) + (i + 1) := by
  simp [q2, unaryBits, List.length_append, List.length_replicate]
  omega

/-- 预算 `S` 不超过查询串长度（读得回来）。 -/
theorem q2_budget_le (x : List Bool) (S i : ℕ) :
    S ≤ (q2 x S i).length := by
  rw [q2_length]; omega

/-- 编号 `i` 也不超过查询串长度。 -/
theorem q2_index_le (x : List Bool) (S i : ℕ) :
    i ≤ (q2 x S i).length := by
  rw [q2_length]; omega

/-- **v2 table oracle**：解出 (x, S, i) 后按预算 `S` 跑第 `i` 号机器。 -/
def tableOracle2 (w : List Bool) : Bool :=
  match parseQ2 w with
  | some (_, x, S, i) => acceptsInSpace (spaceDeciderOf i).M x S
  | none => false

/-- oracle 在合法 v2 查询上的取值。 -/
theorem tableOracle2_q2 (x : List Bool) (S i : ℕ) :
    tableOracle2 (q2 x S i) = acceptsInSpace (spaceDeciderOf i).M x S := by
  simp [tableOracle2, parseQ2_q2]

/-- 解出来的四元组唯一。 -/
theorem parseQ2_unique {w : List Bool} {a b : ℕ × List Bool × ℕ × ℕ}
    (ha : parseQ2 w = some a) (hb : parseQ2 w = some b) : a = b := by
  rw [ha] at hb
  exact Option.some.inj hb

end PvsNP
