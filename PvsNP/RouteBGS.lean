/-
# RouteBGS — Baker–Gill–Solovay 分离，写成机器可检验的条件式

## 这个文件做什么 / 不做什么

**做**：把经典 BGS 定理（存在 oracle `A` 使 `P^A ≠ NP^A`）拆成
(1) 纯集合论部分 —— 全部无条件机检；
(2) 两条显式命名的义务（`TestLangInNP`、`BGSDiagonalization`）—— 未证，**不是** axiom，只是 `def ... : Prop`；
并且证明「这两条义务 ⇒ BGS 分离」。

**不做**：不声称证明了 BGS。BGS 的实质是**对角化构造**（stage construction），
本文件把它收进 `BGSDiagonalization` 这一个 Prop 里，逐字可见，无法伪装成已证。

## 抽象层与标准定义的对应

* `Oracle := List Bool → Bool`：oracle 就是把查询串映到答案的函数。
  这就是 `OracleP`/`OracleNP` 里那个 `A : List Bool → Bool` 参数，此处只是给它一个名字，
  便于写 `∃ A : Oracle, ...`。
* `OracleP A`（`PvsNP/Relativization.lean`）：存在多项式时钟的单带 oracle 图灵机
  `M : OTM (Fin k) (Fin m)` 在时间 `p.eval |x|` 内判定 `L`。这就是标准的 `P^A`。
* `OracleNP A := OracleP A ∪ OracleNPSlice A`：`OracleNPSlice A` 是「多项式长证书 +
  证书由某台 `W ∈ OracleP A` 的机器验证」——标准的 `NP^A`（verifier 形式）。
  这里用的是仓库的定义（见 `Relativization.lean` 的模块注释），不是教科书里
  只对 test language 写的那个 fragment。

## 与仓库「BGS 塌缩」工作的接口

仓库已经无条件机检的塌缩定理（`pspace_subset_OracleP_unconditional_final`，
以及 `FinalBGS.collapse_of_premises` 那一条链）证明的是：**在特定的 oracle**
（`codeOracle2`，`d = 1` 的切片供给）上 `OracleP A = OracleNP A`。
本文件的 `slice_subset_of_collapse` 说明：任何这样的塌缩点都自动满足
`OracleNPSlice A ⊆ OracleP A`，因而不可能是 BGS 分离点。
换句话说，两条线**不冲突且互补**：

* 塌缩线给出「分离不可能发生的 oracle 类」；
* BGS 线要求「存在一个不在该类里的 oracle」。

这正是为什么 BGS 的 `A` 必须**构造**出来（且一般不可计算），不能从现有
塌缩定理里反向读出来。

## 剩余缺口（精确到一句话）

* `TestLangInNP`：`L_A = {x | ∃ y ∈ A, |y| = |x|}` 总在 `NP^A` 里。
  教科书证明是「把证书抄到查询带、问 A、按答案接受」。缺的是一台具体 OTM
  及其时钟的多项式界 —— 工程量大但技术上直接（仓库里已有大量同类机器）。
* `BGSDiagonalization`：存在 `A` 使 `OracleNPSlice A ⊄ OracleP A`。
  缺的是 stage construction：可计算地枚举所有 oracle 机 + 多项式时钟，
  逐台在第 i 阶段取一个「比此前所有查询都长」的新长度 `n_i`，在长度 `n_i` 上
  决定 `A` 的取值以杀死第 i 台机器对 `L_A` 的判定。难点在三处：
  (a) 枚举与预算必须**可计算**地给出（不能用 choice 白拿）；
  (b) 「新长度存在」要对每个多项式时钟证明（增长论证，pigeonhole）；
  (c) 各阶段对 `A` 的有限修改必须**相容**（只改从未被查询过的串）。
  这三步没有一步是现成 Mathlib 能直接给的，故本文件不假装完成。
-/

import PvsNP.Relativization

namespace PvsNP

open Polynomial

/-- oracle 的抽象类型：查询串 → 答案。等同 `OracleP`/`OracleNP` 的 `A` 参数。 -/
abbrev Oracle : Type := List Bool → Bool

/-! ## §1 无条件部分：`P^A ⊆ NP^A` 与「塌缩 ⇔ 切片无增益」 -/

/-- `P^A ⊆ NP^A`，对每个 oracle 无条件成立（`OracleNP` 的定义即并集）。 -/
theorem oracleP_subset_oracleNP (A : Oracle) : OracleP A ⊆ OracleNP A := by
  intro L hL
  exact Set.mem_union_left (OracleNPSlice A) hL

/-- NP 的 verifier 切片本身也在 `NP^A` 里。 -/
theorem oracleNPSlice_subset_oracleNP (A : Oracle) : OracleNPSlice A ⊆ OracleNP A := by
  intro L hL
  exact Set.mem_union_right (OracleP A) hL

/-- **集合论核心**：`P^A = NP^A` 当且仅当「多项式长证书的验证切片」没有
给出 `P^A` 之外的新语言。

这条把 BGS 的否定（不分离）精确翻译成一条关于 `OracleNPSlice` 的包含关系，
也是与仓库塌缩定理对接的桥。 -/
theorem oracleP_eq_oracleNP_iff (A : Oracle) :
    OracleP A = OracleNP A ↔ OracleNPSlice A ⊆ OracleP A := by
  constructor
  · intro h L hL
    have hNP : L ∈ OracleNP A := Set.mem_union_right (OracleP A) hL
    rw [← h] at hNP
    exact hNP
  · intro h
    refine Set.eq_of_subset_of_subset (oracleP_subset_oracleNP A) ?_
    intro L hL
    rcases Set.mem_or_mem_of_mem_union hL with h1 | h2
    · exact h1
    · exact h h2

/-- 分离 ⇔ 切片不包含于 `P^A`（上一条的逆否形式）。 -/
theorem oracleP_ne_oracleNP_iff (A : Oracle) :
    OracleP A ≠ OracleNP A ↔ ¬ OracleNPSlice A ⊆ OracleP A := by
  rw [Ne, oracleP_eq_oracleNP_iff]

/-! ## §2 BGS 的实质内容：两条显式义务 -/

/-- **BGS 的「容易一半」**（教科书事实，本文件未证）：
对每个 oracle `A`，test language `L_A = {x | ∃ y ∈ A, |y| = |x|}` 属于 `NP^A`。

证明思路（标准）：验证机把证书 `y` 抄到查询带，检查 `|y| = |x|`，
向 oracle 查询 `A y`，按答案接受/拒绝；全程线性时间。
未做的原因：需要一台具体 OTM 及其多项式时钟的完整构造与正确性证明。 -/
def TestLangInNP : Prop := ∀ A : Oracle, testLang A ∈ OracleNP A

/-- **BGS 的「难一半」——对角化**（本文件未证，逐字可见）：
存在一个 oracle，使多项式长证书的验证切片给出 `P^A` 之外的语言。

这正是 stage construction 的结论；写成 `Prop` 是为了让「还差什么」
可以被机器检查地展示，而不是藏进 `sorry`。 -/
def BGSDiagonalization : Prop :=
  ∃ A : Oracle, ¬ OracleNPSlice A ⊆ OracleP A

/-- 从对角化假设得到 BGS 分离。证明只用到 §1 的集合论等价。 -/
theorem bgs_separation (h : BGSDiagonalization) :
    ∃ A : Oracle, OracleP A ≠ OracleNP A := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, (oracleP_ne_oracleNP_iff A).mpr hA⟩

/-- 教科书形式（对 test language 说话）⇒ 对角化假设。
这一步是**真证明**：若 `testLang A ∈ NP^A` 但 `∉ P^A`，则它必须落在
verifier 切片里，故切片不包含于 `P^A`。 -/
theorem bgsDiagonalization_of_testLang
    (h : ∃ A : Oracle, testLang A ∈ OracleNP A ∧ testLang A ∉ OracleP A) :
    BGSDiagonalization := by
  obtain ⟨A, hNP, hP⟩ := h
  refine ⟨A, ?_⟩
  intro hsub
  apply hP
  rcases Set.mem_or_mem_of_mem_union hNP with h1 | h2
  · exact h1
  · exact hsub h2

/-- 教科书形式的 BGS 陈述直接给出分离（经上一条 + `bgs_separation`）。 -/
theorem bgs_separation_of_testLang
    (h : ∃ A : Oracle, testLang A ∈ OracleNP A ∧ testLang A ∉ OracleP A) :
    ∃ A : Oracle, OracleP A ≠ OracleNP A :=
  bgs_separation (bgsDiagonalization_of_testLang h)

/-- **BGS 的两条义务合起来就是 BGS**：
`TestLangInNP`（容易一半，机器构造）+「某个 `A` 上 `L_A ∉ P^A`」（难一半，对角化）
⇒ `∃ A, P^A ≠ NP^A`。 -/
theorem bgs_of_testLang_obligations
    (hnp : TestLangInNP)
    (hsep : ∃ A : Oracle, testLang A ∉ OracleP A) :
    ∃ A : Oracle, OracleP A ≠ OracleNP A := by
  obtain ⟨A, hA⟩ := hsep
  exact bgs_separation_of_testLang ⟨A, hnp A, hA⟩

/-! ## §3 与仓库塌缩线的接口 -/

/-- 塌缩点没有分离：`P^A = NP^A` ⇒ `¬ (P^A ≠ NP^A)`。平白的，但它是
把 `FinalBGS` / `CollapseExactD0Final` 的结论接到本文件的入口。 -/
theorem no_separation_of_collapse (A : Oracle) (h : OracleP A = OracleNP A) :
    ¬ (OracleP A ≠ OracleNP A) :=
  fun hne => hne h

/-- 塌缩点自动满足「切片无增益」。把它作用到 `pspace_subset_OracleP_unconditional_final`
（在 `codeOracle2` 上 `PSPACE ⊆ P^A` 推出 `P^A = NP^A` 的链）即可得到：
该 oracle 上 BGS 分离必然失败。 -/
theorem slice_subset_of_collapse (A : Oracle) (h : OracleP A = OracleNP A) :
    OracleNPSlice A ⊆ OracleP A :=
  (oracleP_eq_oracleNP_iff A).mp h

/-- 逆否：分离点一定不满足任何能推出 `P^A = NP^A` 的塌缩前提。
所以 BGS 的 oracle 不可能落在仓库已机检的塌缩假设覆盖范围内。 -/
theorem not_collapse_of_separation (A : Oracle) (h : OracleP A ≠ OracleNP A) :
    ¬ OracleNPSlice A ⊆ OracleP A :=
  (oracleP_ne_oracleNP_iff A).mp h

end PvsNP
