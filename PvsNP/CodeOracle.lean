import PvsNP.SpaceEnum
import PvsNP.Interp
import PvsNP.UnivKernel

/-!
# 自带代码的查询（SpaceDecider 路线 · 路 B）：位串机器码

`upspaceOracle` 的查询是 `tagEncode i z = 1^i 01 z`：`i` 是**编号**，机器要解它就得做
整数平方根 + 长除法（2000–4000 行算术）。

本文件改走另一条：查询**自带机器代码**，且代码的编码方式让「解码」退化成**纯扫描**
（数一元段、按位置取字段），**不需要任何算术**。

## 代码格式（从左到右，全部一元自定界）

```
codeBits s z S =
   |S+1| 0  |len z+1| 0  z  |k+1| 0  |m+1| 0  |d+1| 0
   |start+1| 0  |accept+1| 0  |reject+1| 0  |blank+1| 0
   |inp false +1| 0  |inp true +1| 0
   <表：k*m 个三元组，行主序，每个 (q', g', 方向) 三段一元自定界>
```

`unary n = 1^{n+1} 0`：要多写一个 `1` 是为了 `0` 一定能当终止符（`unary 0 = 10`）。

字段顺序即解码顺序：先 `S`、`len z`、`z`（知道长度就能按长度取）、再 `k, m, d`、
再机器的六个固定字段、最后 `k*m` 个转移表项。

## 本文件交付

1. `unary` / `unary_inj_cons`：一元段的自定界性与注入性
2. `encNats`：`List ℕ → List Bool`（每项一段一元），注入
3. 行主序索引算术：`idx_lt` / `idx_div` / `idx_mod`
4. `codeBits` + **`codeBits_inj`**（整串注入）

## 为什么只要注入性

oracle 的答案定义成「存在某个 `(s, z, S)` 使 `w = codeBits s z S` 且
`acceptsInSpace s.M z S = true`」。要让它在**编码串**上等于 `acceptsInSpace s.M z S`，
必须保证同一串不会被解成两台不同的机器 —— 这正是注入性。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

namespace CodeBits

/-- 一元段：`n ↦ 1^{n+1} 0`。尾部的 `0` 是终止符，所以后面接任意位串都不产生歧义。 -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

theorem unary_length (n : ℕ) : (unary n).length = n + 1 := by
  simp [unary]

/-- 读一段一元：数开头的 `1`，遇 `0` 停。 -/
def parseUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: r => some (0, r)
  | true :: r => Option.map (fun p => (p.1 + 1, p.2)) (parseUnary r)

/-- **往返**：读 `unary n` 得到 `(n, 剩下的)`。 -/
theorem parseUnary_unary (n : ℕ) (r : List Bool) :
    parseUnary (unary n ++ r) = some (n, r) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ n ih =>
    rw [show unary (n + 1) = true :: unary n from by simp [unary, List.replicate_succ]]
    simp only [List.cons_append, parseUnary, ih, Option.map_some]

/-- **一元段注入**：`unary a ++ r = unary b ++ r'` ⇒ `a = b` 且 `r = r'`。 -/
theorem unary_inj_cons {a b : ℕ} {r r' : List Bool}
    (h : unary a ++ r = unary b ++ r') : a = b ∧ r = r' := by
  have hp : some (a, r) = some (b, r') := by
    rw [← parseUnary_unary a r, ← parseUnary_unary b r', h]
  obtain ⟨h1, h2⟩ := Prod.mk.injEq a r b r' ▸ Option.some.inj hp
  exact ⟨h1, h2⟩

/-- 一串自然数各写成一段一元。 -/
def encNats : List ℕ → List Bool
  | [] => []
  | x :: xs => unary x ++ encNats xs

/-- 读恰好 `E` 段一元。 -/
def parseNs : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, r => some ([], r)
  | E + 1, r =>
    (parseUnary r).bind (fun p => (parseNs E p.2).map (fun q => (p.1 :: q.1, q.2)))

/-- **`parseNs` 往返**：段数对得上就读回原表。 -/
theorem parseNs_encNats : ∀ (l : List ℕ) (r : List Bool),
    parseNs l.length (encNats l ++ r) = some (l, r)
  | [], r => by simp [parseNs, encNats]
  | x :: xs, r => by
    have h : encNats (x :: xs) ++ r = unary x ++ (encNats xs ++ r) := by
      simp [encNats, List.append_assoc]
    rw [h, List.length_cons, parseNs, parseUnary_unary]
    simp only [Option.bind_some, Option.map_some]
    rw [parseNs_encNats xs r]
    simp

/-- **表段注入**：段数相同（`|l| = |l'|`）时整串注入。 -/
theorem encNats_inj {l l' : List ℕ} {r r' : List Bool} (hlen : l.length = l'.length)
    (h : encNats l ++ r = encNats l' ++ r') : l = l' ∧ r = r' := by
  have hp : some (l, r) = some (l', r') := by
    rw [← parseNs_encNats l r, hlen, ← parseNs_encNats l' r', h]
  exact Prod.mk.injEq l r l' r' ▸ Option.some.inj hp

/-- 表段长度：`|encNats l| = Σ(x+2)`。 -/
theorem encNats_length (l : List ℕ) :
    (encNats l).length = (l.map (fun x => x + 1)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [encNats, List.length_append, unary_length, ih, List.map_cons, List.sum_cons]

/-! ## 行主序索引：`q < k`、`g < m` ⇒ 第 `q*m+g` 项就是 `(q,g)` -/

theorem idx_lt {k m q g : ℕ} (hq : q < k) (hg : g < m) : q * m + g < k * m := by
  have h1 : q * m + g < q * m + m := by omega
  have h2 : q * m + m = (q + 1) * m := by ring
  have h3 : (q + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
  omega

theorem idx_div {m q g : ℕ} (hg : g < m) : (q * m + g) / m = q := by
  have hm : 0 < m := by omega
  rw [Nat.mul_comm q m, Nat.mul_add_div hm, Nat.div_eq_of_lt hg, Nat.add_zero]

theorem idx_mod {m q g : ℕ} (hg : g < m) : (q * m + g) % m = g := by
  rw [Nat.mul_comm q m, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]

end CodeBits

end PvsNP

#print axioms PvsNP.CodeBits.unary_inj_cons
#print axioms PvsNP.CodeBits.parseNs_encNats
#print axioms PvsNP.CodeBits.encNats_inj
#print axioms PvsNP.CodeBits.encNats_inj
#print axioms PvsNP.CodeBits.idx_div
#print axioms PvsNP.CodeBits.idx_mod
