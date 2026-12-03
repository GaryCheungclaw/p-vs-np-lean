/-
# TestLangInNP — BGS 的「容易一半」从 `def ... : Prop` 变成机器构造

`RouteBGS.lean` 把 BGS 拆成两条义务，其中「容易一半」是

  `TestLangInNP : ∀ A, testLang A ∈ OracleNP A`（`testLang A = {x | ∃ y ∈ A, |y| = |x|}`）。

本文件把它**销账**：给出具体验证机 + 多项式（这里实际上是线性）时钟。

## 机器长什么样

仓库的 `NP^A` 取 verifier 切片形式（`Relativization.lean`）：

  `L ∈ OracleNPSlice A ↦ ∃ W ∈ OracleP A, ∃ q, ∀ x, x ∈ L ↔ ∃ y, |y| = q.eval |x| ∧ y ∈ W`

取 `W = queryLang A = {y | A y = true}`（有具体机器 `queryOTM`，4 状态 / 3 符号，
时钟 `|y| + 2`），取证书长度 `q = X`（即 `|y| = |x|`），证书本身取 `y = x`。
于是 `x ∈ testLang A ↔ ∃ y, |y| = |x| ∧ A y`，逐字相等。

对应的具体机器就是 `queryOTM`：把 `y` 抄进查询带、问一次 oracle、按答案转到
`accept`/`reject`；`OracleVerifiers.queryOTM_decides` 已机检它在 `|y| + 2` 步内停机
并判定 `y ∈ queryLang A`。本文件把这三样（机器、时钟、证书长度）写成一条显式见证。

## 本文件证了什么（零 sorry / 零 admit / 零新 axiom）

1. `mem_testLang_iff`：`x ∈ testLang A ↔ ∃ y, |y| = |x| ∧ y ∈ queryLang A`（集合论刻画）。
2. `certCheck_linear_clock`：验证机 `queryOTM` 在 `|y| + 2` 步内停机且判 `A y`（具体步数）。
3. `testLang_mem_OracleNPSlice_explicit`：显式见证 `⟨queryOTM, X + C 2⟩` 证明切片成员。
4. `testLangInNP : TestLangInNP`：容易一半，证完。
5. `bgs_of_diagonalization_only`：义务销账后，BGS 只剩对角化那一半（可直接接
   `bgs_of_testLang_obligations`）。
6. `testLang_ne_queryLang`：`testLang A` 一般**不等于** `queryLang A`（给出具体 oracle
   反例 `A = {[true]}`：`[false] ∈ testLang A` 但 `[false] ∉ queryLang A`）——
   说明这一步不是把 `L` 硬塞成 `W`，切片里真的有「换一个同长证书」的内容。

## 缺口（精确到一句话）

无。`TestLangInNP` 在本文件中被完全证明；BGS 剩下的**唯一**缺口是对角化
（`RouteBGS.BGSDiagonalization`），与本文件无关。
-/

import PvsNP.RouteBGS
import PvsNP.OracleVerifiers

namespace PvsNP

open Polynomial

/-! ## §1 集合论刻画：证书就是与 `x` 同长的串 -/

/-- `testLang A` 的切片形状：某条与 `x` 同长的证书落在 `queryLang A` 里。 -/
theorem mem_testLang_iff (A : Oracle) (x : List Bool) :
    x ∈ testLang A ↔ ∃ y : List Bool, y.length = x.length ∧ y ∈ queryLang A := by
  simp [testLang, queryLang]

/-! ## §2 具体验证机与它的线性时钟 -/

/-- 时钟多项式 `X + C 2` 在 `n` 上取值 `n + 2`（把 `n + 2` 这步显式化）。 -/
@[simp] theorem eval_X_add_two (n : ℕ) : (X + C 2 : ℕ[X]).eval n = n + 2 := by
  simp

/-- 验证机 `queryOTM` 在输入证书 `y` 上恰好在 `|y| + 2` 步内停机，
且接受当且仅当 `A y = true`。这是「证书检查器」的具体机器陈述。 -/
theorem certCheck_linear_clock (A : Oracle) (y : List Bool) :
    queryOTM.toTM.halted (queryOTM.orun A (y.length + 2) (queryOTM.oinit y)).cfg ∧
      ((queryOTM.orun A (y.length + 2) (queryOTM.oinit y)).cfg.state = queryOTM.accept ↔
        A y = true) := by
  have h := queryOTM_decides A y
  simpa [queryLang] using h

/-! ## §3 切片成员：显式见证（机器 + 时钟 + 证书长度） -/

/-- **显式见证**：`testLang A ∈ OracleNPSlice A` 由
`W = queryLang A`（机器 `queryOTM`，时钟 `X + C 2`）与证书长度 `q = X` 见证。 -/
theorem testLang_mem_OracleNPSlice_explicit (A : Oracle) :
    testLang A ∈ OracleNPSlice A := by
  refine ⟨queryLang A, ⟨4, 3, queryOTM, X + C 2, ?_⟩, X, ?_⟩
  · intro x
    simpa [eval_X_add_two] using queryOTM_decides A x
  · intro x
    simp [testLang, queryLang, eval_X]

/-! ## §4 主定理：容易一半，证完 -/

/-- **BGS 的容易一半**：对每个 oracle，`testLang A ∈ NP^A`。 -/
theorem testLangInNP : TestLangInNP :=
  fun A => Or.inr (testLang_mem_OracleNPSlice_explicit A)

/-! ## §5 义务销账：BGS 只剩对角化 -/

/-- 有了 `testLangInNP`，BGS 的两条义务只剩一条：
「某个 `A` 上 `testLang A ∉ P^A`」⇒ 分离（经 `bgs_of_testLang_obligations`）。 -/
theorem bgs_of_diagonalization_only
    (hsep : ∃ A : Oracle, testLang A ∉ OracleP A) :
    ∃ A : Oracle, OracleP A ≠ OracleNP A :=
  bgs_of_testLang_obligations testLangInNP hsep

/-- 同一件事的「切片版」：只剩 `¬ OracleNPSlice A ⊆ OracleP A` 一个缺口。 -/
theorem bgs_of_slice_gap_only (h : ∃ A : Oracle, ¬ OracleNPSlice A ⊆ OracleP A) :
    ∃ A : Oracle, OracleP A ≠ OracleNP A :=
  bgs_separation h

/-! ## §6 非平凡性：`testLang A ≠ queryLang A`（具体反例） -/

/-- 取 `A = {[true]}`：`[false]` 与 `[true]` 同长，故 `[false] ∈ testLang A`；
但 `[false] ∉ A = queryLang A`。所以切片里确实在用「换一条同长证书」，
不是把 `L` 硬塞成验证语言本身。 -/
theorem testLang_ne_queryLang :
    ∃ A : Oracle, testLang A ≠ queryLang A := by
  refine ⟨fun s : List Bool => decide (s = [true]), ?_⟩
  intro h
  have h1 : ([false] : List Bool) ∈ testLang (fun s : List Bool => decide (s = [true])) :=
    ⟨[true], rfl, by simp⟩
  rw [h] at h1
  simp [queryLang] at h1

end PvsNP
