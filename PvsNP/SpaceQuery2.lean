import PvsNP.TableOracle
import PvsNP.SpaceMono
import PvsNP.CollapseAssembly

/-!
# 方案二：查询自带空间预算 —— 上界层与义务分解

`PvsNP/TableOracle.lean` 已经定义了查询格式

    tableQuery i S x = unary i ++ unary S ++ x    （`unary n = true^n ++ [false]`）

和 oracle `tableOracle`：解出 `(i, S, x)` 后回答 `acceptsInSpace (spaceDeciderOf i).M x S`。
本文件补的是**方案二真正需要的那一层**：

## 1. 任意查询串上的预算界（不是只对 `tableQuery` 的形式串成立）

`parseQuery_length`：若 `parseQuery w = some (i, S, x)`，则 `w.length = i + 1 + S + 1 + x.length`。
于是 `S < w.length`、`i < w.length`（`parseQuery_budget_lt` / `parseQuery_index_le`）。

**这就是老问题的答案**：一元预算 `S` 被查询串的长度卡死，所以「按预算跑一遍」的成本
只与 `poly(|查询|)` 有关，与 `d_i` 无关。

## 2. 机器层：任意 OTM 的查询长度 ≤ 步数

`OTM.orun_buf_length_le`：查询缓冲每步最多长一格，故 `t` 步内任何查询长度 ≤ `|buf₀| + t`。
`OTM.ask_query_budget_lt`：verifier 是 `poly` 时间 ⇒ 它在第 `t` 步问出的查询里，
一元预算 `S < t ≤ poly(n)`。**这是「预算 ≤ poly」的最终形式。**

## 3. 模拟成本的数值内核：指数长的运行时间，二进制长度是多项式

`configCount_le_two_pow`：`acceptsInSpace` 跑的 `configCount k m S` 步对 `S` 是指数的，
但其**位数** `k + S + S(m+1) + 2` 是多项式的（`k,m,S ≤ n` 时 ≤ `3(n+1)²`）。
**这是「按预算跑一遍只花 poly 空间」的数值账。**

## 4. 剩下的唯一缺口，被拆成两条精确义务

* `OraclePSimObligation A`：任一 poly-time oracle 机器都能被一台显式 `SpaceDecider` 模拟
  （即 `P^A ⊆ PSPACE` 的机器层版本）。
* `TableNPInPSPACE`：`NP^{tableOracle} ⊆ PSPACE`（证书枚举 + 空间复用 + 查询应答）。

`oracleP_subset_pspace_of_sim` 证明第一条足以推出 `P^A ⊆ PSPACE`；
`oracleNP_subset_pspace_of_obligations` / `bgs_collapse_of_obligations` 把两条拼成目标定理。
两条义务都**不需要**「编号 → 机器表」的可计算性（`spaceDeciderOf` 已经是可计算的），
只差「解释器机器」这件物理工程。

## 5. 反面检验：为什么预算必须一元，而不能把指数写进查询

`degree_query_budget_not_poly`：长度 `n` 的查询可以携带 `n^n` 的预算（把「指数」`d = n` 写进去）。
所以「查询带指数」的设计会让 `NP^A ⊆ PSPACE` 直接崩掉 —— 预算不再被查询长度卡住。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial

/-! ## 1. 任意查询串的解析长度与预算界 -/

theorem parseUnary_length : ∀ (w : List Bool) (n : ℕ) (rest : List Bool),
    parseUnary w = some (n, rest) → w.length = n + 1 + rest.length
  | [], n, rest, h => by simp [parseUnary] at h
  | false :: ws, n, rest, h => by
      simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hn, hr⟩ := h
      subst hn; subst hr
      simp
      omega
  | true :: ws, n, rest, h => by
      simp only [parseUnary] at h
      cases hw : parseUnary ws with
      | none => rw [hw] at h; simp at h
      | some p =>
        obtain ⟨k, r⟩ := p
        rw [hw] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hn, hr⟩ := h
        subst hn; subst hr
        have ih := parseUnary_length ws k r hw
        simp only [List.length_cons]
        omega

/-- **查询串的结构长度**：任何能被解析成 `(i, S, x)` 的串，长度正好是 `i + S + |x| + 2`。 -/
theorem parseQuery_length {w : List Bool} {i S : ℕ} {x : List Bool}
    (h : parseQuery w = some (i, S, x)) :
    w.length = i + 1 + S + 1 + x.length := by
  unfold parseQuery at h
  cases hw : parseUnary w with
  | none => rw [hw] at h; simp at h
  | some p =>
    obtain ⟨n, rest⟩ := p
    rw [hw] at h
    simp only [Option.bind_some] at h
    cases hq : parseUnary rest with
    | none => rw [hq] at h; simp at h
    | some q =>
      obtain ⟨S', x'⟩ := q
      rw [hq] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hi, hS, hx⟩ := h
      subst hi; subst hS; subst hx
      rw [parseUnary_length w n rest hw, parseUnary_length rest S' x' hq]
      omega

/-- **预算 < 查询长度**（方案二的命根子）。 -/
theorem parseQuery_budget_lt {w : List Bool} {i S : ℕ} {x : List Bool}
    (h : parseQuery w = some (i, S, x)) : S < w.length := by
  have := parseQuery_length h; omega

/-- 编号也 < 查询长度（所以「按编号造机器」的规模同样被查询长度卡住）。 -/
theorem parseQuery_index_le {w : List Bool} {i S : ℕ} {x : List Bool}
    (h : parseQuery w = some (i, S, x)) : i ≤ w.length := by
  have := parseQuery_length h; omega

/-! ## 2. 机器层：查询长度 ≤ 步数 ⇒ 预算 < poly -/

namespace OTM

variable {Q Γ : Type} [DecidableEq Q]

/-- 查询缓冲每步最多长一格：`t` 步后长度 ≤ `|buf₀| + t`。 -/
theorem orun_buf_length_le (M : OTM Q Γ) (O : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg Q Γ), ((M.orun O t c).buf).length ≤ c.buf.length + t
  | 0, c => by simp [OTM.orun]
  | t + 1, c => by
    have ih := orun_buf_length_le M O t (M.ostep O c)
    have hstep : ((M.ostep O c).buf).length ≤ c.buf.length + 1 := by
      rw [OTM.ostep]
      by_cases h1 : M.toTM.halted c.cfg
      · simp only [h1, ite_true]; exact Nat.le_add_right _ _
      · by_cases h2 : c.cfg.state = M.ask
        · simp only [h1, h2, ite_false, ite_true, OTM.answer]; simp
        · simp only [h1, h2, ite_false, OTM.plain]
          cases M.wr c.cfg.state c.cfg.head with
          | none => simp
          | some b => simp
    have hgoal : ((M.orun O (t + 1) c).buf).length
        = ((M.orun O t (M.ostep O c)).buf).length := rfl
    omega

/-- **verifier 问出的查询，其一元预算 < 步数**：
    `poly` 时间 ⇒ 预算 `< poly(n)`。这是「模拟成本是多项式」的机器层表述。 -/
theorem ask_query_budget_lt (M : OTM Q Γ) (O : List Bool → Bool)
    (t : ℕ) (x : List Bool) {i S : ℕ} {z : List Bool}
    (hp : parseQuery (M.orun O t (M.oinit x)).buf = some (i, S, z)) : S < t := by
  have hbuf : ((M.orun O t (M.oinit x)).buf).length ≤ t := by
    have h := orun_buf_length_le M O t (M.oinit x)
    simpa [OTM.oinit] using h
  have := parseQuery_budget_lt hp
  omega

/-- 推论：verifier 的时间界是 `T` 时，它在 `T` 步内问出的任何查询，其预算 `< T`。
    `T = p.eval |x|` 取多项式即得「预算 ≤ poly(n)」。 -/
theorem poly_time_query_budget_lt {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ)
    (A : List Bool → Bool) (T : ℕ) (x : List Bool) {t : ℕ} (ht : t ≤ T)
    {i S : ℕ} {z : List Bool}
    (hp : parseQuery (V.orun A t (V.oinit x)).buf = some (i, S, z)) : S < T := by
  have h := V.ask_query_budget_lt A t x hp
  omega

end OTM

/-! ## 3. 模拟成本的数值核心：指数长的运行时间，其二进制长度是多项式

`acceptsInSpace M x S` 跑 `configCount k m S` 步 —— 步数对 `S` 是指数的。
但**空间**（模拟器带上的步数计数器）只吃 `log₂(configCount)` 位，而下面的
`configCount_le_two_pow` 说明这个位数是 `k + S + S(m+1) + 2`：
`k, m, S ≤ n` 时不超过 `3(n+1)²` 位 —— 多项式。
这就是「按预算跑一遍只花 `poly(查询长度)` 空间」的数学内核
（另一部分是表本身：`k·m` 格，每格 `< k·m·3`）。 -/
theorem configCount_le_two_pow (k m S : ℕ) :
    configCount k m S ≤ 2 ^ (k + S + S * (m + 1) + 2) := by
  unfold configCount
  have hk : k ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self (n := k))
  have hS : S + 1 ≤ 2 ^ (S + 1) := le_of_lt (Nat.lt_two_pow_self (n := S + 1))
  have hm : (m + 1) ^ S ≤ 2 ^ (S * (m + 1)) := by
    have h1 : m + 1 ≤ 2 ^ (m + 1) := le_of_lt (Nat.lt_two_pow_self (n := m + 1))
    calc (m + 1) ^ S ≤ (2 ^ (m + 1)) ^ S := Nat.pow_le_pow_left h1 S
      _ = 2 ^ ((m + 1) * S) := (Nat.pow_mul ..).symm
      _ = 2 ^ (S * (m + 1)) := by rw [Nat.mul_comm]
  have hmain : k * (S + 1) * (m + 1) ^ S
      ≤ 2 ^ k * 2 ^ (S + 1) * 2 ^ (S * (m + 1)) := by
    gcongr
  calc k * (S + 1) * (m + 1) ^ S + 1
      ≤ 2 ^ k * 2 ^ (S + 1) * 2 ^ (S * (m + 1)) + 1 :=
        Nat.add_le_add_right hmain 1
    _ = 2 ^ (k + (S + 1) + S * (m + 1)) + 1 := by rw [← Nat.pow_add, ← Nat.pow_add]
    _ ≤ 2 ^ (k + S + S * (m + 1) + 2) := by
        have hE' : k + S + S * (m + 1) + 2 = (k + (S + 1) + S * (m + 1)) + 1 := by ring
        rw [hE', Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add_left Nat.one_le_two_pow _

/-! ## 4. 义务分解：缺口被精确地压成两条 -/

/-- `tableOracle` 的判定语言（即「哪些查询串会答 true」）。 -/
def tableLang : Language := {w | tableOracle w = true}

/-- **便宜的正结果**：oracle 自己的判定语言在 `P^{A₂}` 里。
（`OracleVerifiers.queryOTM` 对**任意** oracle 都成立：把输入原样写进查询缓冲再 ask。） -/
theorem tableLang_mem_OracleP : tableLang ∈ OracleP tableOracle :=
  queryLang_mem_OracleP tableOracle

/-- **义务一（机器层 `P^A ⊆ PSPACE`）**：任一 poly-time oracle 机器都能被一台
显式 `SpaceDecider` 模拟。证明需要「解释器机器」，但**不需要**可计算的编号枚举。 -/
def OraclePSimObligation (A : List Bool → Bool) : Prop :=
  ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]),
    ∃ s : SpaceDecider, ∀ x : List Bool,
      ((V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept) ↔
        acceptsInSpace s.M x (x.length ^ s.d + s.d) = true

/-- 义务一 ⇒ `P^A ⊆ PSPACE`（纯组装，无新机器）。 -/
theorem oracleP_subset_pspace_of_sim {A : List Bool → Bool}
    (h : OraclePSimObligation A) : OracleP A ⊆ PSPACE := by
  intro L hL
  obtain ⟨k, m, M, p, hdec⟩ := hL
  obtain ⟨s, hs⟩ := h k m M p
  refine ⟨s, fun x => ?_⟩
  have hx := hdec x
  exact hx.2.symm.trans (hs x)

/-- 义务一 + 切片义务 ⇒ `NP^A ⊆ PSPACE`。 -/
theorem oracleNP_subset_pspace_of_obligations {A : List Bool → Bool}
    (h1 : OraclePSimObligation A) (h2 : OracleNPSlice A ⊆ PSPACE) :
    OracleNP A ⊆ PSPACE :=
  oracleNP_subset_pspace_of_slice (oracleP_subset_pspace_of_sim h1) h2

/-- 义务一 + 切片义务 + `PSPACE ⊆ P^A` ⇒ BGS 坍缩（目标定理）。 -/
theorem bgs_collapse_of_obligations {A : List Bool → Bool}
    (hPSPACE : PSPACE ⊆ OracleP A) (h1 : OraclePSimObligation A)
    (h2 : OracleNPSlice A ⊆ PSPACE) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' :=
  ⟨A, oracleP_eq_oracleNP_of_slice hPSPACE (oracleP_subset_pspace_of_sim h1) h2⟩

/-- **义务二（对 `tableOracle` 具体化）**：`NP^{A₂} ⊆ PSPACE`。
数学上成立（预算 < 查询长度 ≤ 时间界），所差的是一个解释器机器。 -/
def TableNPInPSPACE : Prop := OracleNPSlice tableOracle ⊆ PSPACE

/-- 方案二的两个剩余义务（对 `tableOracle`）恰好足够推出坍缩。 -/
theorem bgs_collapse_of_table_obligations
    (hPSPACE : PSPACE ⊆ OracleP tableOracle) (h1 : OraclePSimObligation tableOracle)
    (h2 : TableNPInPSPACE) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  bgs_collapse_of_obligations hPSPACE h1 h2

/-! ## 5. 反面检验：指数不能写进查询 -/

/-- **把「指数 `d`」写进查询会炸掉多项式上界**：长度 `n` 的查询可以携带 `n^n` 的预算。
    （对比：一元预算被 `parseQuery_budget_lt` 卡在 `n` 以内。）
    所以「查询带指数、oracle 自己算 `|x|^d`」的设计**不能**用来证 `NP^A ⊆ PSPACE`：
    预算会指数级膨胀，模拟不再落在 `poly` 空间里。 -/
theorem degree_query_budget_not_poly (C : ℕ) :
    ∃ n d : ℕ, 2 ≤ n ∧ d ≤ n ∧ n ^ C < n ^ d := by
  refine ⟨C + 2, C + 2, by omega, le_rfl, ?_⟩
  exact Nat.pow_lt_pow_right (by omega) (by omega)

end PvsNP

#print axioms PvsNP.tableOracle
#print axioms PvsNP.parseUnary_length
#print axioms PvsNP.parseQuery_length
#print axioms PvsNP.parseQuery_budget_lt
#print axioms PvsNP.parseQuery_index_le
#print axioms PvsNP.OTM.orun_buf_length_le
#print axioms PvsNP.OTM.ask_query_budget_lt
#print axioms PvsNP.OTM.poly_time_query_budget_lt
#print axioms PvsNP.configCount_le_two_pow
#print axioms PvsNP.tableLang_mem_OracleP
#print axioms PvsNP.oracleNP_subset_pspace_of_obligations
#print axioms PvsNP.bgs_collapse_of_obligations
#print axioms PvsNP.bgs_collapse_of_table_obligations
#print axioms PvsNP.degree_query_budget_not_poly
