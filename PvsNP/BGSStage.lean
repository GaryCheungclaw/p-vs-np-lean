/-
# BGSStage — 把 `RouteBGS` 的两条「义务」真正证掉

## 这个文件做了什么

`PvsNP/RouteBGS.lean` 把 BGS 拆成两条显式命名的 `def ... : Prop`（不是 axiom，也不是 sorry）：

* `TestLangInNP`       —— 容易一半：`testLang A ∈ NP^A` 对每个 `A`；
* `BGSDiagonalization` —— 难一半：`∃ A, OracleNPSlice A ⊄ OracleP A`。

本文件**不新增任何假设**，把这两条 Prop 都变成定理，于是 `RouteBGS` 里所有条件式结论
（`bgs_separation`、`bgs_of_testLang_obligations`）在无假设下点火。

## 缺口在哪、由谁补的（逐项对应）

`RouteBGS` 文档列的 stage construction 三块硬骨头 (a)(b)(c)，在本仓库里全部已机检：

| 缺口 | 现成定理（本文件 import 的模块） |
|---|---|
| (a) 所有 oracle 机的**可数满射**枚举 | `Enumeration.enumDecider` / `enumDecider_surjective`（`OracleDecider` 可数 + `exists_surjective_nat`）；`OracleP.exists_enum` 把它接回 `OracleP` 的定义 |
| (b) 「新长度存在」：每台机无穷多长度上查询数 `< 2^n` | `PolyBound.poly_lt_two_pow_infinitely_often`（`2^n` 压过多项式）+ `OTM.unfold_depth` ⇒ `Enumeration.enumTree_depth_lt_two_pow` |
| (c) 各阶段对 `A` 的有限修改**相容** | `QueryDiag.diagState_frozen` / `diagOracle_eq`（冻结：只动从未被问过的串）；对角化本体 `QueryDiag.exists_oracle_diag` |
| OTM ↔ 查询树的语义桥 | `Relativization.OTM.unfold_eval`（`t` 步后状态 = 树在 `A` 上的求值）、`unfold_maxLen` |
| `testLang A ∈ NP^A` | `OracleVerifiers.queryOTM_decides` + `queryLang_mem_OracleP`（`{y | A y}` 由具体 `queryOTM` 在 `|y|+2` 步判定），取 `q = X` |

所以 (a)(b)(c) 没有一条还是缺口。

## 关于「有限版对角化」

不需要。`QueryDiag.exists_oracle_diag` 证的是更强的**可数版**：对任意可数机器族
`M : ℕ → ℕ → QTree`，只要每台机无穷多次查询数 `< 2^n`，就存在 `B` 使**每台**机器都判错。
「任意固定有限机器集合」是它的特例（`i ≥ r` 处填零树）。

## 一个记账上的坑（为什么下面几条引理是「重写」而不是「引用」）

`Verifier.lean` 里已经有一条同名的 `PvsNP.bgs_separation`（无条件版），
与 `RouteBGS.lean` 里那条（接收 `BGSDiagonalization` 假设）**同名同命名空间**。
Lean 不允许一个文件同时 import 两个定义了同名常量的模块
（实测：`import ... failed, environment already contains 'PvsNP.bgs_separation'`）。
本文件必须拿到 `RouteBGS.BGSDiagonalization` 这个定义，所以只能 import `RouteBGS`，
然后把 `Verifier.lean` 里那 40 行链条**逐字重写**一遍（下注 `_stage` 后缀）。
语义上与 `Verifier.lean` 完全一致，原版仍在 `Verifier.lean`（`barrier_relativization` 用的就是它）。

## 公理

只 `propext / Classical.choice / Quot.sound`（见文件末尾 `#print axioms`）。
-/

import PvsNP.RouteBGS
import PvsNP.Enumeration
import PvsNP.OracleVerifiers

namespace PvsNP

open Polynomial

/-! ## §0 `Verifier.lean` 链条的重写（见文件头「记账上的坑」） -/

/-- 一元输入 `1ⁿ`。 -/
def unary (n : ℕ) : List Bool := List.replicate n true

@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

/-- `testLang B ∈ OracleNPSlice B`：验证者取 `queryLang B`（`∈ P^B`），证书长度取 `q = X`。 -/
theorem testLang_mem_slice (B : List Bool → Bool) : testLang B ∈ OracleNPSlice B := by
  refine ⟨queryLang B, queryLang_mem_OracleP B, X, ?_⟩
  intro x
  simp [testLang, queryLang, eval_X]

/-- `testLang B ∈ NP^B`。 -/
theorem testLang_mem_np (B : List Bool → Bool) : testLang B ∈ OracleNP B :=
  Or.inr (testLang_mem_slice B)

/-- 判定 `testLang B` 的机器，其查询树在 `1ⁿ` 上的求值判对 ⇔ 存在长度 `n` 的证书。 -/
theorem unfold_decides_testLang_stage {k m : ℕ} {M : OTM (Fin k) (Fin m)}
    {B : List Bool → Bool} {p : ℕ[X]}
    (hdec : ODecidesInTime M B (testLang B) (fun n => p.eval n)) (n : ℕ) :
    (M.unfold (p.eval n) (M.oinit (unary n))).eval B = true ↔
      ∃ y : List Bool, y.length = n ∧ B y = true := by
  have h := hdec (unary n)
  simp only [unary_length] at h
  have heval := OTM.unfold_eval M B (p.eval n) (M.oinit (unary n))
  constructor
  · intro heq
    rw [heval, decide_eq_true_eq] at heq
    exact by simpa [testLang, unary_length] using (h.2.1 heq)
  · intro hy
    have hin : unary n ∈ testLang B := by simpa [testLang, unary_length] using hy
    rw [heval, decide_eq_true_eq]
    exact h.2.2 hin

/-- 对角化给出的 oracle（`QueryDiag.exists_oracle_diag` 的见证）。 -/
noncomputable def stageOracle : List Bool → Bool :=
  Classical.choose (exists_oracle_diag enumTree enumTree_depth_lt_two_pow)

/-- 每台枚举机器在某个长度 `n` 上都判**反**（`true ↔ ¬ 在测试语言里`）。 -/
theorem stageOracle_spec :
    ∀ i, ∃ n, ((enumTree i n).eval stageOracle = true ↔
      ¬ ∃ y : List Bool, y.length = n ∧ stageOracle y = true) :=
  Classical.choose_spec (exists_oracle_diag enumTree enumTree_depth_lt_two_pow)

/-- **对角线**：`testLang stageOracle ∉ P^{stageOracle}`。

若它在 `P^A` 里，就有枚举机器 `i` 多项式时间判定它；但 `stageOracle_spec i` 给出某个 `n`
使该机的树在 `1ⁿ` 上恰好判反，与 `unfold_decides_testLang_stage` 矛盾。 -/
theorem testLang_not_mem_OracleP_stage : testLang stageOracle ∉ OracleP stageOracle := by
  intro hmem
  obtain ⟨i, hdec⟩ := OracleP.exists_enum hmem
  obtain ⟨n, hn⟩ := stageOracle_spec i
  change ((enumDecider i).M.unfold ((enumDecider i).p.eval n)
      ((enumDecider i).M.oinit (unary n))).eval stageOracle = true ↔
      ¬ ∃ y : List Bool, y.length = n ∧ stageOracle y = true at hn
  have hiff := unfold_decides_testLang_stage hdec n
  by_cases h : ∃ y : List Bool, y.length = n ∧ stageOracle y = true
  · exact (hn.1 (hiff.2 h)) h
  · exact (fun ht => h (hiff.1 ht)) (hn.2 h)

/-! ## §1 容易一半：`TestLangInNP` 是真定理 -/

/-- `RouteBGS.TestLangInNP` 成立（原 `Verifier.testLang_mem_OracleNP`）。 -/
theorem testLangInNP_holds : TestLangInNP :=
  fun A => testLang_mem_np A

/-! ## §2 难一半：`BGSDiagonalization` 是真定理 -/

/-- `stageOracle` 上确实分离（原 `Verifier.bgs_separation` 的证明体）。 -/
theorem stageOracle_sep : OracleP stageOracle ≠ OracleNP stageOracle := by
  intro hEq
  have hin : testLang stageOracle ∈ OracleNP stageOracle := testLang_mem_np _
  rw [← hEq] at hin
  exact testLang_not_mem_OracleP_stage hin

/-- 无条件分离（原 `Verifier.bgs_separation`）。 -/
theorem bgs_separation_stage : ∃ A : Oracle, OracleP A ≠ OracleNP A :=
  ⟨stageOracle, stageOracle_sep⟩

/-- **`RouteBGS.BGSDiagonalization` 成立**：用 `oracleP_ne_oracleNP_iff` 把
`P^B ≠ NP^B` 改写成 `¬ (切片 ⊆ P^B)`。零假设。 -/
theorem bgsDiagonalization_holds : BGSDiagonalization := by
  obtain ⟨B, hB⟩ := bgs_separation_stage
  exact ⟨B, (oracleP_ne_oracleNP_iff B).mp hB⟩

/-! ## §3 两条义务清空后，`RouteBGS` 的条件式在无假设下点火 -/

/-- `RouteBGS.bgs_separation` 直接吃下 `bgsDiagonalization_holds`。 -/
theorem bgs_separation_unconditional : ∃ A : Oracle, OracleP A ≠ OracleNP A :=
  bgs_separation bgsDiagonalization_holds

/-- `RouteBGS` 设计的「两条义务 ⇒ BGS」接口，无假设调用。 -/
theorem bgs_separation_via_interface : ∃ A : Oracle, OracleP A ≠ OracleNP A :=
  bgs_of_testLang_obligations testLangInNP_holds ⟨stageOracle, testLang_not_mem_OracleP_stage⟩

/-- 切片形式的分离见证（`BGSDiagonalization` 的具体实例）。 -/
theorem slice_not_subset_stageOracle : ¬ OracleNPSlice stageOracle ⊆ OracleP stageOracle :=
  (oracleP_ne_oracleNP_iff stageOracle).mp stageOracle_sep

/-! ## §4 公理审计 -/

#print axioms testLangInNP_holds
#print axioms bgsDiagonalization_holds
#print axioms bgs_separation_unconditional
#print axioms slice_not_subset_stageOracle

end PvsNP
