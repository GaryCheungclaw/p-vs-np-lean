import PvsNP.CodeOracleRoute

/-!
# L5：切片语义桥（`SliceSemBridge`）

本文件**只做语义**，不造任何机器。目标是给 L2b 的 `ansOTM_accept_iff`
（以及任何要吃「`ansOTM` 接受 ⟺ `x ∈ oracleSliceLang A j q`」的地方）
一份**无条件**的语义引理，并把「切片语言落在 `n^d+d` 空间机器那一族」
这件事的条件写清楚（缺什么就明写缺什么，不假装证到了）。

## 交付清单

1. `queryEval_slice_unfold` —— `QueryKind.eval A (.slice j q) x` 的显式展开：
   「存在长度恰为 `q.eval |x|` 的证书 `y`，内层 OTM（`enumDecider j`）在 `A` 下接受 `y`」。
2. `oracleSliceLang_codeOracle2_iff` —— **无条件真定理**（本文件的硬出口）：
   `x ∈ oracleSliceLang codeOracle2 j q` 的逐字 `∃ y` 展开。
   另有 `oracleSliceLang_codeOracle2_iff_decide`：把外层 `decide` 保留、内层写成
   `codeOracle2` 的 `decide` 命题（`codeOracle2_iff` 的形状），方便下游 `simp`。
3. `slice_lang_pspace_bound` —— 切片语言 `∈ PSPACE` 的**语义条件**
   （`PSPACE` 的定义逐字翻面，不涉及具体机器），以及
   `pspace_bound_of_cert_decidable`：「证书存在谓词被空间 `n^d+d` 机器判定」⇒ 切片 `∈ PSPACE`。
4. `weak_lang_eq` —— 若 `codeOracle2` 与 `upspaceOracle` 在 `relativeLang j` 上一致，
   则**所有** `q` 的切片语言一致（对 `q` 无条件）。

## 边界（明写，不许赖）

- 第 2 条**无条件**成立：纯 `QueryKind.eval` 的定义展开。
- 第 3、4 条都写成**显式前提**：`PSPACE` 那一族的成员资格等价于「存在一台
  `SpaceDecider` 判定它」，而**给出那台机器**需要 Savitch（`NPSPACE ⊆ PSPACE`）
  或等价的空间枚举论证 —— 本仓库**没有** Savitch，`Collapse.lean:109` 的 `sorry`
  就是这块。本文件不碰它。
-/

namespace PvsNP

open Polynomial

/-! ## 0. 任意 oracle 下的相对语言

`Collapse.relativeLang` 是 `upspaceOracle` 专用的；这里给机器无关版，
后面第 3、4 条都用它当「`q` 的求值唯一依赖的东西」。 -/

/-- 任意 oracle `A` 下第 `j` 个相对语言：`enumDecider j` 在 `A` 下接受 `y`。 -/
def oracleRelativeLang (A : List Bool → Bool) (j : ℕ) : Language :=
  {y | QueryKind.eval A (.relative j) y = true}

/-- `oracleRelativeLang` 的展开：内层 OTM 在 `A` 下走进接受态。 -/
theorem mem_oracleRelativeLang_iff (A : List Bool → Bool) (j : ℕ) (y : List Bool) :
    y ∈ oracleRelativeLang A j ↔
      ((enumDecider j).M.orun A ((enumDecider j).p.eval y.length)
        ((enumDecider j).M.oinit y)).cfg.state = (enumDecider j).M.accept := by
  simp only [oracleRelativeLang, Set.mem_ofPred_eq, QueryKind.eval, decide_eq_true_eq]

/-- 核对：`A = upspaceOracle` 时就是 `Collapse.relativeLang`（逐字，`rfl`）。 -/
theorem oracleRelativeLang_upspace (j : ℕ) :
    oracleRelativeLang upspaceOracle j = relativeLang j := rfl

/-! ## 1. 切片查询的显式展开 -/

/-- **第 1 条**：`.slice j q` 的求值形状 —— 纯定义展开。

`QueryKind.eval A (.slice j q) x = true` 当且仅当存在长度恰为 `q.eval |x|` 的
证书 `y`，`enumDecider j` 在 `A` 下接受 `y`。没有用到 `A` 的任何性质。 -/
theorem queryEval_slice_unfold (A : List Bool → Bool) (j : ℕ) (q : ℕ[X])
    (x : List Bool) :
    QueryKind.eval A (.slice j q) x = true ↔
      ∃ y : List Bool, y.length = q.eval x.length ∧
        ((enumDecider j).M.orun A ((enumDecider j).p.eval y.length)
          ((enumDecider j).M.oinit y)).cfg.state = (enumDecider j).M.accept := by
  classical
  simp only [QueryKind.eval, decide_eq_true_eq]

/-- **切片语言 ⟺ `∃ 证书`**（任意 oracle，任意 `q`）。

这条把「集合成员」换成「存在长度 `q.eval |x|` 的证书落在 `oracleRelativeLang A j`」，
是第 2、3、4 条共用的中间形态。 -/
theorem mem_oracleSliceLang_iff_exists_relative (A : List Bool → Bool) (j : ℕ)
    (q : ℕ[X]) (x : List Bool) :
    x ∈ oracleSliceLang A j q ↔
      ∃ y : List Bool, y.length = q.eval x.length ∧ y ∈ oracleRelativeLang A j := by
  rw [oracleSliceLang, Set.mem_ofPred_eq, queryEval_slice_unfold]
  constructor
  · rintro ⟨y, hy, hacc⟩
    exact ⟨y, hy, (mem_oracleRelativeLang_iff A j y).2 hacc⟩
  · rintro ⟨y, hy, hrel⟩
    exact ⟨y, hy, (mem_oracleRelativeLang_iff A j y).1 hrel⟩

/-- 一致性核对：上一条在 `A = upspaceOracle` 上与
`Collapse.mem_sliceLang_iff_exists_relative` 同义（左边逐字相同）。 -/
theorem mem_sliceLang_iff_exists_relative' (j : ℕ) (q : ℕ[X]) (x : List Bool) :
    x ∈ oracleSliceLang upspaceOracle j q ↔
      ∃ y : List Bool, y.length = q.eval x.length ∧ y ∈ oracleRelativeLang upspaceOracle j :=
  mem_oracleSliceLang_iff_exists_relative upspaceOracle j q x

/-! ## 2. `codeOracle2` 上的逐字展开（无条件） -/

/-- **第 2 条（硬出口，无条件真定理）**：
`x ∈ oracleSliceLang codeOracle2 j q` 的逐字 `∃ y` 展开。

这就是 `AnsMachine.ansOTM_accept_iff` 要吃的语义引理 —— 那边把「`ansOTM` 在
`|x|^e+e` 步后的状态」当作 `hCore` 前提的左边，右边正是本定理的 RHS。 -/
theorem oracleSliceLang_codeOracle2_iff (j : ℕ) (q : ℕ[X]) (x : List Bool) :
    x ∈ oracleSliceLang codeOracle2 j q ↔
      ∃ y : List Bool, y.length = q.eval x.length ∧
        ((enumDecider j).M.orun codeOracle2 ((enumDecider j).p.eval y.length)
          ((enumDecider j).M.oinit y)).cfg.state = (enumDecider j).M.accept :=
  queryEval_slice_unfold codeOracle2 j q x

/-- **第 2 条（`decide` 形）**：外层 `decide` 保留，内层接受条件写成
`codeOracle2` 的 `decide` 命题（即 `codeOracle2_iff` 的右端形状）。

用途：下游若要在 `simp` 集里同时展开 `codeOracle2` 与切片查询，这条给出
「`decide P = true`」而不是先被 `decide_eq_true_eq` 消掉，便于定向改写。 -/
theorem oracleSliceLang_codeOracle2_iff_decide (j : ℕ) (q : ℕ[X]) (x : List Bool) :
    x ∈ oracleSliceLang codeOracle2 j q ↔
      @decide (∃ y : List Bool, y.length = q.eval x.length ∧
        ((enumDecider j).M.orun codeOracle2 ((enumDecider j).p.eval y.length)
          ((enumDecider j).M.oinit y)).cfg.state = (enumDecider j).M.accept)
        (Classical.propDecidable _) = true := by
  classical
  rw [oracleSliceLang_codeOracle2_iff, decide_eq_true_eq]

/-- **第 2 条的 `codeOracle2_iff` 化身**：把「oracle 答 `true`」换成
「查询串被某台 `SpaceDecider` 在自己的一元预算内接受」。

注意：这条**只**对**编码串** `codeQuery s z S` 有用（点值等式
`codeOracle2_codeQuery`）；`orun` 在运行中问的串不一定是编码串，所以不能
把整棵查询树逐点换掉 —— 这正是「内联应答」比「点值等式」贵的地方。 -/
theorem codeOracle2_query_decide (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    codeOracle2 (codeQuery s z S) = true ↔ acceptsInSpace s.M z S = true :=
  codeOracle2_codeQuery s z S

/-! ## 3. `PSPACE` 归属：语义条件，缺什么明写什么 -/

/-- **第 3 条**：切片语言落在「可被空间 `n^d+d` 机器判定」那一族里的
**充要语义条件**。左边就是 `PSPACE` 的定义逐字翻面，**不需要**具体机器。 -/
theorem slice_lang_pspace_bound (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) :
    oracleSliceLang A j q ∈ PSPACE ↔
      ∃ s : SpaceDecider, ∀ x : List Bool,
        acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
          x ∈ oracleSliceLang A j q := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, fun x => (hs x).symm⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, fun x => (hs x).symm⟩

/-- **第 3 条（可用形式）**：一旦 `SliceGapFor A` 在 `(j,q)` 上给出那台机器，
切片就 `∈ PSPACE`。这是「义务 ⇒ 结论」的那一半，**不**声称义务本身可证。 -/
theorem slice_lang_pspace_of_decider (A : List Bool → Bool) (h : SliceGapFor A)
    (j : ℕ) (q : ℕ[X]) :
    oracleSliceLang A j q ∈ PSPACE :=
  (slice_lang_pspace_bound A j q).2 (h j q)

/-- **证书谓词的空间可判定性**：切片语言的成员资格被归结为「存在长度
`q.eval |x|` 的证书落在 `oracleRelativeLang A j`」，本定义要求**这个谓词**
被一台空间 `n^d+d` 机器判定。 -/
def CertPredSpaceDecidable (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) : Prop :=
  ∃ s : SpaceDecider, ∀ x : List Bool,
    acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
      ∃ y : List Bool, y.length = q.eval x.length ∧ y ∈ oracleRelativeLang A j

/-- **第 3 条（语义条件版）**：只要「证书存在谓词」空间可判定，切片 `∈ PSPACE`。

这就是第 3 条能诚实给到的最强形式：**不用造机器**，条件是纯语义的
（证书谓词落在那一族）。缺口在于**谁是那个 `s`** —— 见
`NOTES_L5_SLICESEM.md`：`q.eval |x|` 可达 `|x|^k`，证书有 `2^{|x|^k}` 个，
要一台**确定性**空间 `n^d+d` 机器扫过去需要 Savitch（NPSPACE = PSPACE），
本仓库没有。 -/
theorem pspace_bound_of_cert_decidable (A : List Bool → Bool) (j : ℕ) (q : ℕ[X])
    (h : CertPredSpaceDecidable A j q) :
    oracleSliceLang A j q ∈ PSPACE := by
  obtain ⟨s, hs⟩ := h
  refine (slice_lang_pspace_bound A j q).2 ⟨s, fun x => ?_⟩
  rw [hs x, mem_oracleSliceLang_iff_exists_relative]

/-! ## 4. 弱语言等式：`codeOracle2` 与 `upspaceOracle` 在 `relativeLang j` 上一致 ⇒ 所有切片一致 -/

/-- **第 4 条（无条件于 `q`）**：若两个 oracle 在 `relativeLang j` 上给出**同样**的
成员关系，则对**任意**多项式 `q`，两边的切片语言相等。

注意「一致」只要求 `↔`（Booleans 的真假都只是「`decide` 出来的命题」，
两边 `decide` 的是同一个命题时 `QueryKind.eval` 的 `.slice` 分支就换个外衣）。
这解释了为什么「内联一个 `relativeLang` 应答机」就够：`.slice` 分支从不
直接吃 `A`，只通过 `enumDecider j` 的 `orun` 吃 —— 而那条正好就是
`relativeLang j` 的判据。 -/
theorem weak_lang_eq (j : ℕ)
    (h : ∀ y : List Bool, y ∈ oracleRelativeLang codeOracle2 j ↔
      y ∈ oracleRelativeLang upspaceOracle j)
    (q : ℕ[X]) :
    oracleSliceLang codeOracle2 j q = oracleSliceLang upspaceOracle j q := by
  ext x
  rw [mem_oracleSliceLang_iff_exists_relative, mem_oracleSliceLang_iff_exists_relative]
  constructor
  · rintro ⟨y, hy, hrel⟩
    exact ⟨y, hy, (h y).1 hrel⟩
  · rintro ⟨y, hy, hrel⟩
    exact ⟨y, hy, (h y).2 hrel⟩

/-- **第 4 条的机器无关骨架**：切片语言**只**经 `oracleRelativeLang` 依赖 `A`。

即：任何两个 oracle，只要在 `relativeLang j` 上一致，所有 `q` 的切片就一致 ——
`weak_lang_eq` 是它在 `(codeOracle2, upspaceOracle)` 上的实例。 -/
theorem slice_lang_eq_of_relative_eq (A B : List Bool → Bool) (j : ℕ)
    (h : ∀ y : List Bool, y ∈ oracleRelativeLang A j ↔ y ∈ oracleRelativeLang B j)
    (q : ℕ[X]) :
    oracleSliceLang A j q = oracleSliceLang B j q := by
  ext x
  rw [mem_oracleSliceLang_iff_exists_relative, mem_oracleSliceLang_iff_exists_relative]
  constructor
  · rintro ⟨y, hy, hrel⟩
    exact ⟨y, hy, (h y).1 hrel⟩
  · rintro ⟨y, hy, hrel⟩
    exact ⟨y, hy, (h y).2 hrel⟩

/-- **第 4 条的退化形态**：若两个 oracle **处处相同**，所有切片相同。
（`funext` 层的一致性；与 `weak_lang_eq` 互补：那边只要 `relativeLang j` 上一致。） -/
theorem slice_lang_eq_of_oracle_eq {A B : List Bool → Bool} (h : A = B)
    (j : ℕ) (q : ℕ[X]) :
    oracleSliceLang A j q = oracleSliceLang B j q := by
  subst h
  rfl

/-! ## 5. 落到 `codeOracle2` 的两条「缺口」陈述（显式，不假装）

下面两条把「第 3 条要的那台机器」在 `codeOracle2` 上的现状钉死：
`SliceGapFor codeOracle2` 就是 `CodeOracleObligations` 的第二条，**没有**被本文件证掉。 -/

/-- `codeOracle2` 上第 3 条的**义务形态**：存在一台 `SpaceDecider` 判定每个切片。
这就是 `SliceGapFor codeOracle2`，即 `CodeOracleObligations` 的第二条。 -/
theorem codeOracle2_slice_gap_iff (j : ℕ) (q : ℕ[X]) :
    (∃ s : SpaceDecider, ∀ x : List Bool,
        acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
          x ∈ oracleSliceLang codeOracle2 j q)
      ↔ oracleSliceLang codeOracle2 j q ∈ PSPACE :=
  (slice_lang_pspace_bound codeOracle2 j q).symm

end PvsNP
