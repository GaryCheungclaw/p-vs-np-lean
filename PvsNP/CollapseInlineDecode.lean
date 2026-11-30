import PvsNP.CodeOracleRoute

/-!
# L266 · `InlineSimSpec` 三段路线的**第一段：解码段**

`codeQuery s z S = unary |z| ++ z ++ unary S ++ codeTail s`（`NOTES_L262_INLINESIMIMPL.md` §三段路线）。

本文件只干解码段：给任意位串 `w`，**可计算**地把三个可变字段切出来 `⟨z, S, 尾⟩`，
并证明这切法**恰好**刻画 `codeQuery` 的像（不靠 `Classical.choice`、不靠「猜编号」）。

## 交付

| 定理 | 内容 |
|---|---|
| `parseUnary_split` | 读一段一元成功 ⇒ `u = unary n ++ r`（解析器无损） |
| `parseUnary_consume` | 消费闭式：`u.length = r.length + n + 1`（每个符号只读一次）|
| **`decodeQuery`** | `List Bool → Option (List Bool × ℕ × List Bool)`，单趟、可计算 |
| **`decodeQuery_codeQuery`** | 在像上：`decodeQuery (codeQuery s z S) = some (z, S, codeTail s)` |
| **`decodeQuery_split`** | 任意成功解码 ⇒ `w = unary z.length ++ z ++ unary S ++ t`（**长度字段必规范**）|
| **`decodeQuery_codeQuery_iff`** | `w = codeQuery s z S ↔ decodeQuery w = some (z, S, codeTail s)`（**精确刻画像**）|
| **`decodeQuery_inj`** | 解码**单射**：两个串解出同三元组 ⇒ 串相同 |
| `decodeQuery_budget_le` | 不变式：`S + 1 ≤ |w|`（预算线性可控）|
| `decodeQuery_input_le` | 不变式：`2 * (z.length + 1) ≤ |w|` |
| `decodeQuery_degree_le` | 不变式：`s.d + 1 ≤ |w|`（机器自身的次数界可从串里读到）|
| `codeTail_ne_nil` | 尾非空（像里没有短串）|

## 一个真发现（任务第 3 条）

「`decodeQuery w = some (z,S,t)` 就足以断言 `w = codeQuery s z S`」——**这是真的，不需要额外长度检查**。
看似会出问题的「长度字段带 padding」（`unary (|z|+1) ++ z ++ …`）其实**不可能**：
解码用的是 `take n`，若 `n > |z|` 则 `z.length = min n |r| ≠ |z|` 矛盾 ⇒ **`n` 必等于 `z.length`**
（`decodeQuery_split` 末尾的 `hn`）。所以解码器是**无损 + 规范**的：像由 `尾 = codeTail s` 一句话判定。

## 红线

零 `sorry` / 零 `admit`；公理只 `propext / Classical.choice / Quot.sound`；不改任何已存在 `.lean`。
-/

namespace PvsNP
open CodeBits

/-! ## 1. 一元段解析器：无损 + 消费闭式 -/

/-- **解析器无损**：`parseUnary` 说读到 `(n, r)`，那原串就是 `unary n ++ r`。 -/
theorem parseUnary_split : ∀ (u : List Bool) (n : ℕ) (r : List Bool),
    CodeBits.parseUnary u = some (n, r) → u = CodeBits.unary n ++ r
  | [], n, r, h => by simp [CodeBits.parseUnary] at h
  | false :: rest, n, r, h => by
    simp only [CodeBits.parseUnary, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [CodeBits.unary]
  | true :: rest, n, r, h => by
    simp only [CodeBits.parseUnary] at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨m, r'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [parseUnary_split rest m r' h1]
    simp [CodeBits.unary, List.replicate_succ]

/-- **消费闭式**：解析一段一元恰好吃掉 `n + 1` 个符号，剩下的原样交回。 -/
theorem parseUnary_consume {u : List Bool} {n : ℕ} {r : List Bool}
    (h : CodeBits.parseUnary u = some (n, r)) : u.length = r.length + n + 1 := by
  rw [parseUnary_split u n r h, List.length_append, CodeBits.unary_length]
  omega

/-! ## 2. 解码器（单趟、可计算） -/

/-- **解码**：读一元长度前缀 `|z|`，取 `|z|` 位当 `z`，再读一元预算 `S`，剩下的是机器代码尾。 -/
def decodeQuery (w : List Bool) : Option (List Bool × ℕ × List Bool) :=
  (CodeBits.parseUnary w).bind (fun p =>
    (CodeBits.parseUnary (p.2.drop p.1)).map (fun q => (p.2.take p.1, q.1, q.2)))

/-- **在像上解码正确**（左逆）。 -/
theorem decodeQuery_codeQuery (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    decodeQuery (codeQuery s z S) = some (z, S, codeTail s) := by
  unfold decodeQuery
  simp only [codeQuery, List.append_assoc]
  rw [CodeBits.parseUnary_unary, Option.bind_some]
  show (CodeBits.parseUnary ((z ++ (CodeBits.unary S ++ codeTail s)).drop z.length)).map
      (fun q => ((z ++ (CodeBits.unary S ++ codeTail s)).take z.length, q.1, q.2))
      = some (z, S, codeTail s)
  rw [List.drop_left, List.take_left, CodeBits.parseUnary_unary]
  rfl

/-- **结构分解**：任何成功解码都把 `w` 切成三段可变字段，且**长度字段必规范**（`n = |z|`）。 -/
theorem decodeQuery_split {w : List Bool} {z : List Bool} {S : ℕ} {t : List Bool}
    (h : decodeQuery w = some (z, S, t)) :
    w = CodeBits.unary z.length ++ z ++ CodeBits.unary S ++ t := by
  unfold decodeQuery at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨⟨n, r⟩, hp, h2⟩ := h
  rw [Option.map_eq_some_iff] at h2
  obtain ⟨⟨S', t'⟩, h3, h4⟩ := h2
  simp only [Prod.mk.injEq] at h4
  obtain ⟨hz, hS, ht⟩ := h4
  -- `r.drop n` 解析回 `(S, t)` ⇒ `r.drop n = unary S ++ t`
  have hdrop : r.drop n = CodeBits.unary S ++ t := by
    have := parseUnary_split (r.drop n) S' t' h3
    rwa [hS, ht] at this
  -- 整条 `r = z ++ unary S ++ t`
  have hr : r = z ++ CodeBits.unary S ++ t := by
    rw [← List.take_append_drop n r, hz, hdrop]
    simp only [List.append_assoc]
  -- **关键：`n = z.length`**（不然 `take n` 的长度对不上）
  have hn : n = z.length := by
    have hzlen : z.length = (List.take n r).length := by rw [← hz]
    have hgt : z.length < r.length := by
      rw [hr, List.length_append, List.length_append, CodeBits.unary_length]; omega
    rcases Nat.lt_or_ge n r.length with hlt | hge
    · have htake : (List.take n r).length = n := List.length_take_of_le hlt.le
      omega
    · rw [List.take_of_length_le hge] at hzlen
      omega
  rw [parseUnary_split w n r hp, hn, hr]
  simp only [List.append_assoc]

/-- **精确刻画像**：`w` 是某个 `codeQuery` ⟺ 解码出的三元组与某台机器的 `(z,S,codeTail)` 一致。

— 只需判「尾 = `codeTail s`」，**不需要**任何长度/规范检查（见 `decodeQuery_split`）。 -/
theorem decodeQuery_codeQuery_iff (s : SpaceDecider) (z : List Bool) (S : ℕ) (w : List Bool) :
    w = codeQuery s z S ↔ decodeQuery w = some (z, S, codeTail s) := by
  constructor
  · intro h; rw [h]; exact decodeQuery_codeQuery s z S
  · intro h
    rw [decodeQuery_split h, codeQuery, List.append_assoc]

/-- **解码单射**：两个串解出同一个三元组 ⇒ 串相同（`decodeQuery_split` 逐字还原）。 -/
theorem decodeQuery_inj {w w' : List Bool} {p : List Bool × ℕ × List Bool}
    (h : decodeQuery w = some p) (h' : decodeQuery w' = some p) : w = w' := by
  obtain ⟨z, S, t⟩ := p
  rw [decodeQuery_split h, decodeQuery_split h']

/-! ## 3. 解码后的基本不变式（第二段模拟要用的那几条） -/

/-- **预算线性可控**：`S + 1 ≤ |w|` —— 被模拟机的空间预算不超过 `w` 的长度。 -/
theorem decodeQuery_budget_le (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    S + 1 ≤ (codeQuery s z S).length := by
  rw [codeQuery_length]; omega

/-- **输入线性可控**：`2 * (|z| + 1) ≤ |w|`（长度前缀 + `z` 本身）。 -/
theorem decodeQuery_input_le (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    2 * (z.length + 1) ≤ (codeQuery s z S).length := by
  rw [codeQuery_length]; omega

/-- **次数界可从串里读到**：`s.d + 1 ≤ |w|`（`unary s.d` 在常数尾里）。 -/
theorem decodeQuery_degree_le (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    s.d + 1 ≤ (codeQuery s z S).length := by
  have htail : s.d + 1 ≤ (codeTail s).length := by
    simp only [codeTail, List.length_append, CodeBits.unary_length]; omega
  rw [codeQuery_length]; omega

/-- **常数尾非空**：像里没有「尾为空」的串（`unary s.k` 已经非空）。 -/
theorem codeTail_ne_nil (s : SpaceDecider) : codeTail s ≠ [] := by
  intro h
  have h0 : (codeTail s).length = 0 := by rw [h]; rfl
  have hpos : 0 < (codeTail s).length := by
    simp only [codeTail, List.length_append, CodeBits.unary_length]; omega
  omega

/-- **尾与 `z, S` 无关**：解码出的第三段只由机器决定（模拟段的「代码只读一次」依据）。 -/
theorem decodeQuery_tail_indep (s : SpaceDecider) (z z' : List Bool) (S S' : ℕ) :
    (decodeQuery (codeQuery s z S)).map (fun p => p.2.2)
      = (decodeQuery (codeQuery s z' S')).map (fun p => p.2.2) := by
  simp [decodeQuery_codeQuery]

/-- **同一个 `w` 解码唯一**（`Option` 决定的平凡同一性，供装配段直接用）。 -/
theorem decodeQuery_det {w : List Bool} {p p' : List Bool × ℕ × List Bool}
    (h : decodeQuery w = some p) (h' : decodeQuery w = some p') : p = p' := by
  rw [h] at h'; exact Option.some.inj h'

end PvsNP

#print axioms PvsNP.parseUnary_split
#print axioms PvsNP.parseUnary_consume
#print axioms PvsNP.decodeQuery_codeQuery
#print axioms PvsNP.decodeQuery_split
#print axioms PvsNP.decodeQuery_codeQuery_iff
#print axioms PvsNP.decodeQuery_inj
#print axioms PvsNP.decodeQuery_budget_le
#print axioms PvsNP.decodeQuery_input_le
#print axioms PvsNP.decodeQuery_degree_le
#print axioms PvsNP.codeTail_ne_nil
#print axioms PvsNP.decodeQuery_tail_indep
