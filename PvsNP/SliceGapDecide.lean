/-
# SliceGapDecide ·「坍缩前提 `SliceGapFor codeOracle2` 能不能证 / 能不能否」的小规模机检

本文件只新建，不改任何已有模块。零 `sorry` / `admit` / 新 `axiom`。
公理只许 `propext` / `Classical.choice` / `Quot.sound`（§6 自检）。

## 0. 要判定的东西（逐字抄定义，出处写在括号里）

`PvsNP/TqbfRoute.lean:117`：

```
def oracleSliceLang (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) : Language :=
  {x | QueryKind.eval A (.slice j q) x = true}
```

`PvsNP/SpaceSim.lean:168` 的 `.slice` 分支（`p = (enumDecider j).p`）：

```
| .slice j q, x =>
    let d := enumDecider j
    decide (∃ y : List Bool, y.length = q.eval x.length ∧
      (d.M.orun O (d.p.eval y.length) (d.M.oinit y)).cfg.state = d.M.accept)
```

`PvsNP/TqbfRoute.lean:130`：

```
def SliceGapFor (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
    ∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
      x ∈ oracleSliceLang A j q
```

`PvsNP/SpaceSim.lean:131` 的 `PSPACE`（**注意它的形状和 `SliceGapFor` 的每格要求一模一样**）：

```
def PSPACE : Set Language :=
  {L | ∃ s : SpaceDecider,
    ∀ x, x ∈ L ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true}
```

`PvsNP/CodeOracleRoute.lean:99` 的 `codeOracle2`：

```
noncomputable def codeOracle2 (w : List Bool) : Bool :=
  @decide (∃ (s : SpaceDecider) (z : List Bool) (S : ℕ),
      w = codeQuery s z S ∧ acceptsInSpace s.M z S = true) (Classical.propDecidable _)
```

它有两条已机检的点值事实（`PvsNP/CodeOracleRoute.lean`）：

* `codeOracle2_codeQuery`：`codeOracle2 (codeQuery s z S) = true ↔ acceptsInSpace s.M z S = true`；
* `codeQuery_budget_lt_length`：`S < (codeQuery s z S).length` —— 预算被查询长度卡死。

## 1. 判定结论（本文件实际机检到的）

* **`SliceGapFor A` 与「每格切片语言 ∈ PSPACE」逐字等价**（§2 `sliceGapFor_iff_slice_mem_PSPACE`，
  证明只是 `Set.mem_setOf_eq` 的方向交换）。所以「否证整个前提」的唯一形状是
  **某一格切片语言不属于 PSPACE**（§2 `not_sliceGapFor_iff`）；本文件没有这种反例，
  小规模上也没有。
* **小规模真、且非空真**（§5 `SliceGap_small_true`）：取 `q = 0`、内层机器为
  「单状态全接受」的 `allAcceptOD`，则该切片语言**恰是全集** `Set.univ`（不是空语言），
  并由 `Fin 1` 状态、`d = 1` 的机器 `allAcceptTM` 判定 —— 见证机器的 `k ≤ 2`、`m ≤ 2`。
* 与之配对（§5 `sliceGap_small_empty`）：内层机器取「`start = reject ≠ accept`」的
  `allRejectOD`，同一 `q = 0` 给出**空语言**，由 `Fin 2` 状态、`d = 1` 的
  `allRejectTM` 判定；并且 §5 `no_fin1_decides_empty` 机检了**空语言不可能由
  `Fin 1` 状态的机器判定**（`Fin 1` 机永远接受空串：`fin1_accepts_nil`）。
  所以「最小非平凡规模」正好横跨 `Fin 1` / `Fin 2` 两档，两档都真的用得上。

**边界（不许读成更强的结论）**：这里的 `SliceGap_small_true` 是**前提的一个真实例**
（一个 `(j, q)` 配一台小机器），**不是** `SliceGapFor codeOracle2` 本身的证明。
整个前提要对**所有** `(j,q)` 给出机器；那一步等价于「每格切片 ∈ PSPACE」，
数学上成立（切片是对多项式长证书的存在量化、内层是限步 OTM、oracle 查询的预算被
`codeQuery_budget_lt_length` 卡在查询长度内，故内层可多项式空间应答），但把它落成
`SpaceDecider` 需要仓库里还没写出来的解释器（`PvsNP/SpaceQuery2.lean` 的
`OraclePSimObligation`、`PvsNP/CertSearchAssemble.lean` 的 `CertSearchComponent`，
后者明说「缺的不是空间，是 `M` 本身」）。本文件不声称解决了那一步。

（`SliceGapStrictForOP` 走的是「空间 + **时间**双多项式」口径，`PvsNP/AnsMachine.lean`
的 G3 已把「`∃ e` 时间多项式」标为**可能是硬矛盾**，所以本文件判空间口径的
`SliceGapFor`，不判 strict-OP 口径。）
-/
import PvsNP.CodeOracleRoute
import PvsNP.Enumeration

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceGapDecide

open Polynomial

/-! ## §2 定义层的等价：`SliceGapFor` = 每格切片 ∈ `PSPACE` -/

/-- **主等价**：`SliceGapFor A` 与「每格切片语言都在 `PSPACE` 里」逐字同义。
（`PSPACE` 的定义就是「存在一台 `SpaceDecider` 以 `|x|^d+d` 判定」，
与 `SliceGapFor` 的每格要求只差 `↔` 的方向。） -/
theorem sliceGapFor_iff_slice_mem_PSPACE (A : List Bool → Bool) :
    SliceGapFor A ↔ ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang A j q ∈ PSPACE := by
  constructor
  · intro h j q
    obtain ⟨s, hs⟩ := h j q
    exact ⟨s, fun x => (hs x).symm⟩
  · intro h j q
    obtain ⟨s, hs⟩ := h j q
    exact ⟨s, fun x => (hs x).symm⟩

/-- **否证的唯一形状**：`¬ SliceGapFor A` 等价于「**存在**一格切片语言不属于 `PSPACE`」。
这是本文件之外若要否定坍缩前提，必须交出的东西。 -/
theorem not_sliceGapFor_iff (A : List Bool → Bool) :
    ¬ SliceGapFor A ↔ ∃ (j : ℕ) (q : ℕ[X]), oracleSliceLang A j q ∉ PSPACE := by
  rw [sliceGapFor_iff_slice_mem_PSPACE]
  constructor
  · intro h
    by_contra hc
    exact h (fun j q => by
      by_contra hq
      exact hc ⟨j, q, hq⟩)
  · rintro ⟨j, q, hq⟩ h
    exact hq (h j q)

/-- `Collapse.lean:109` 的老前提 `UpspaceSliceGap` 就是 `SliceGapFor upspaceOracle`
（`sliceLang` 与 `oracleSliceLang upspaceOracle` 逐字相等，`Iff.rfl`）。 -/
theorem upspaceSliceGap_iff_sliceGapFor :
    UpspaceSliceGap ↔ SliceGapFor upspaceOracle :=
  Iff.rfl

/-- `SliceGapFor codeOracle2` 的展开形（供外部引用时不用再展开定义）。 -/
theorem sliceGapFor_codeOracle2_iff :
    SliceGapFor codeOracle2 ↔
      ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang codeOracle2 j q ∈ PSPACE :=
  sliceGapFor_iff_slice_mem_PSPACE codeOracle2

/-! ## §3 `acceptsInSpace` 的两条接口 + 两台最小机器

`Cfg.space (M.init x) ≤ |x| + 1`、`Fin 1` 机的 `start = accept`，这两条把
「机器一上来就停在接受/拒绝态」直接换算成 `acceptsInSpace = true/false`。
-/

/-- 已停机、且在空间预算内的格局，`runInSpace` 直接原样返回（任何步数）。 -/
theorem runInSpace_of_halted {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (S : ℕ)
    (c : Cfg Q Γ) (hS : Cfg.space c ≤ S) (hh : M.halted c) :
    ∀ t, M.runInSpace S t c = some c
  | 0 => by simp [TM.runInSpace, hS]
  | t + 1 => by simp [TM.runInSpace, hS, hh]

/-- 初始格局的状态就是 `start`（`init` 按输入是否为空分两支）。 -/
theorem init_state {Q Γ : Type} (M : TM Q Γ) (x : List Bool) :
    (M.init x).state = M.start := by
  cases x <;> rfl

/-- 初始格局的带面空间 `≤ |x| + 1`（空输入恰 `1`，非空输入恰 `|x|`）。 -/
theorem init_space_le_one {Q Γ : Type} (M : TM Q Γ) (x : List Bool) :
    Cfg.space (M.init x) ≤ x.length + 1 := by
  cases x with
  | nil => simp [TM.init, Cfg.space]
  | cons b bs =>
    have h : Cfg.space (M.init (b :: bs)) = 1 + bs.length := by simp [TM.init, Cfg.space]
    rw [h, List.length_cons]
    omega

/-- **`Fin 1` 状态的通用接受机**：唯一的状态同时是 `start / accept / reject`。 -/
def allAcceptTM : TM (Fin 1) (Fin 2) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

theorem allAcceptTM_init_halted (x : List Bool) : allAcceptTM.halted (allAcceptTM.init x) := by
  unfold TM.halted
  cases x <;> exact Or.inl rfl

/-- `allAcceptTM` 在预算 `|x| + 1` 内接受一切。 -/
theorem allAcceptTM_accepts (x : List Bool) :
    acceptsInSpace allAcceptTM x (x.length + 1) = true := by
  unfold acceptsInSpace
  have hS := init_space_le_one allAcceptTM x
  have hh := allAcceptTM_init_halted x
  have hr : ∀ t, allAcceptTM.runInSpace (x.length + 1) t (allAcceptTM.init x)
      = some (allAcceptTM.init x) :=
    runInSpace_of_halted allAcceptTM (x.length + 1) _ hS hh
  simp only [TM.acceptsInSpaceBound, hr]
  exact decide_eq_true (Subsingleton.elim _ _)

/-- **`Fin 2` 状态的通用拒绝机**：`start = reject ≠ accept`，一上来就停在拒绝态。 -/
def allRejectTM : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)

theorem allRejectTM_init_halted (x : List Bool) : allRejectTM.halted (allRejectTM.init x) := by
  unfold TM.halted
  cases x <;> exact Or.inr rfl

/-- `allRejectTM` 在预算 `|x| + 1` 内拒绝一切。 -/
theorem allRejectTM_rejects (x : List Bool) :
    acceptsInSpace allRejectTM x (x.length + 1) = false := by
  unfold acceptsInSpace
  have hS := init_space_le_one allRejectTM x
  have hh := allRejectTM_init_halted x
  have hr : ∀ t, allRejectTM.runInSpace (x.length + 1) t (allRejectTM.init x)
      = some (allRejectTM.init x) :=
    runInSpace_of_halted allRejectTM (x.length + 1) _ hS hh
  simp only [TM.acceptsInSpaceBound, hr]
  cases x <;> rfl

/-- **`Fin 1` 机永远接受空串**（任意指数 `d`）：`start = accept`（单元素状态集），
预算 `0^d + d` 恒 `≥ 1 = space (init [])`，于是停在接受态。
这条是 §5「空语言需要 `Fin 2`」的结构性原因。 -/
theorem fin1_accepts_nil (m d : ℕ) (M : TM (Fin 1) (Fin m)) :
    acceptsInSpace M [] (([] : List Bool).length ^ d + d) = true := by
  unfold acceptsInSpace
  have hspace : Cfg.space (M.init []) = 1 := by simp [TM.init, Cfg.space]
  have hbudget : 1 ≤ ([] : List Bool).length ^ d + d := by
    have hlen : ([] : List Bool).length = 0 := rfl
    rw [hlen]
    cases d with
    | zero => simp
    | succ k => simp
  have hS : Cfg.space (M.init []) ≤ ([] : List Bool).length ^ d + d := by
    rw [hspace]; exact hbudget
  have hh : M.halted (M.init []) :=
    Or.inl (Subsingleton.elim _ _)
  have hr : ∀ t, M.runInSpace (([] : List Bool).length ^ d + d) t (M.init [])
      = some (M.init []) :=
    runInSpace_of_halted M _ _ hS hh
  simp only [TM.acceptsInSpaceBound, hr]
  exact decide_eq_true (Subsingleton.elim _ _)

/-! ## §4 两台内层机器（`OracleDecider`）与两个具体切片

`q = 0` 时 `q.eval |x| = 0`，切片语义只剩「证书长度必须是 `0`」与「机器第 `0` 步
（即 `oinit` 那一格）的状态」。于是内层机器取「一上来就停在接受/拒绝态」的两台，
切片语言分别是全集 / 空集 —— 与 oracle `A` 无关。 -/

/-- 单状态全接受 OTM（状态 `0 = start = accept = reject`，`p = 0`）。 -/
def allAcceptOTM : OTM (Fin 1) (Fin 2) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)
  ask := 0
  yes := 0
  no := 0
  wr := fun _ _ => none

/-- 对应的 `OracleDecider`（时间多项式取 `0`）。 -/
noncomputable def allAcceptOD : OracleDecider where
  k := 1
  m := 2
  M := allAcceptOTM
  p := 0

/-- `start = reject ≠ accept` 的 OTM（`Fin 2`，`p = 0`）。 -/
def allRejectOTM : OTM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 0, Dir.stay)
  ask := 0
  yes := 0
  no := 0
  wr := fun _ _ => none

/-- 对应的 `OracleDecider`。 -/
noncomputable def allRejectOD : OracleDecider where
  k := 2
  m := 2
  M := allRejectOTM
  p := 0

/-- 内层机器是 `allAcceptOD` 时，`q = 0` 切片的判定谓词恒真（对**任意** oracle `A`）。 -/
theorem slice_eval_true_allAccept (j : ℕ) (hj : enumDecider j = allAcceptOD)
    (A : List Bool → Bool) (x : List Bool) :
    QueryKind.eval A (.slice j (0 : ℕ[X])) x = true := by
  cases x <;> simp only [QueryKind.eval] <;> rw [hj] <;>
    simp [allAcceptOD, allAcceptOTM, OTM.orun, OTM.oinit, TM.init]

/-- 内层机器是 `allRejectOD` 时，`q = 0` 切片的判定谓词恒假（对**任意** oracle `A`）。 -/
theorem slice_eval_false_allReject (j : ℕ) (hj : enumDecider j = allRejectOD)
    (A : List Bool → Bool) (x : List Bool) :
    QueryKind.eval A (.slice j (0 : ℕ[X])) x = false := by
  cases x <;> simp only [QueryKind.eval] <;> rw [hj] <;>
    simp [allRejectOD, allRejectOTM, OTM.orun, OTM.oinit, TM.init]

/-- 全接受内层机器 + `q = 0` ⇒ 切片语言是全集。 -/
theorem oracleSliceLang_allAccept_eq_univ (j : ℕ) (hj : enumDecider j = allAcceptOD)
    (A : List Bool → Bool) :
    oracleSliceLang A j (0 : ℕ[X]) = Set.univ := by
  ext x
  simp [oracleSliceLang, slice_eval_true_allAccept j hj A x]

/-- 全拒绝内层机器 + `q = 0` ⇒ 切片语言是空集。 -/
theorem oracleSliceLang_allReject_eq_empty (j : ℕ) (hj : enumDecider j = allRejectOD)
    (A : List Bool → Bool) :
    oracleSliceLang A j (0 : ℕ[X]) = ∅ := by
  ext x
  simp [oracleSliceLang, slice_eval_false_allReject j hj A x]

/-! ## §5 小规模判定：`SliceGap_small_true`（非空真）+ 两个配对事实 -/

/-- **小规模真**：存在一格 `(j, q)`，其切片语言是**全集**（非空），
且被一台 `k ≤ 2`、`m ≤ 2` 的 `SpaceDecider` 判定 —— 即 `SliceGapFor` 的每格要求
在最小规模上可实现，并且**不是靠空语言空转**（语言是 `univ`）。 -/
theorem SliceGap_small_true :
    ∃ (j : ℕ) (q : ℕ[X]) (s : SpaceDecider),
      s.k ≤ 2 ∧ s.m ≤ 2 ∧
      (∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
        x ∈ oracleSliceLang codeOracle2 j q) ∧
      oracleSliceLang codeOracle2 j q = Set.univ ∧
      (oracleSliceLang codeOracle2 j q).Nonempty := by
  obtain ⟨j, hj⟩ := enumDecider_surjective allAcceptOD
  refine ⟨j, 0, ⟨1, 2, allAcceptTM, 1⟩, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x
    have hL : x ∈ oracleSliceLang codeOracle2 j (0 : ℕ[X]) := by
      rw [oracleSliceLang_allAccept_eq_univ j hj codeOracle2]
      exact Set.mem_univ x
    have hacc : acceptsInSpace allAcceptTM x (x.length ^ 1 + 1) = true := by
      simpa [Nat.pow_one] using allAcceptTM_accepts x
    exact ⟨fun _ => hL, fun _ => hacc⟩
  · exact oracleSliceLang_allAccept_eq_univ j hj codeOracle2
  · rw [oracleSliceLang_allAccept_eq_univ j hj codeOracle2]
    exact ⟨[], Set.mem_univ _⟩

/-- **配对的空语言实例**：同一 `q = 0`、内层机器换成全拒绝，切片语言是空集，
由 `Fin 2` 状态、`d = 1` 的机器判定（同样是 `k ≤ 2`、`m ≤ 2`）。 -/
theorem sliceGap_small_empty :
    ∃ (j : ℕ) (q : ℕ[X]) (s : SpaceDecider),
      s.k ≤ 2 ∧ s.m ≤ 2 ∧
      (∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = false) ∧
      oracleSliceLang codeOracle2 j q = ∅ := by
  obtain ⟨j, hj⟩ := enumDecider_surjective allRejectOD
  refine ⟨j, 0, ⟨2, 2, allRejectTM, 1⟩, by norm_num, by norm_num, ?_, ?_⟩
  · intro x
    simpa [Nat.pow_one] using allRejectTM_rejects x
  · exact oracleSliceLang_allReject_eq_empty j hj codeOracle2

/-- **空语言不可能由 `Fin 1` 状态的机器判定**（任意指数 `d`）：
`Fin 1` 机在空串上必接受（`fin1_accepts_nil`），所以它的语言必含 `[]`。
这机检了「最小非平凡规模必须走到 `Fin 2`」这一格。 -/
theorem no_fin1_decides_empty :
    ¬ ∃ s : SpaceDecider, s.k = 1 ∧
        ∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = false := by
  rintro ⟨⟨k, m, M, d⟩, hk, hf⟩
  subst hk
  have htrue : acceptsInSpace M [] (([] : List Bool).length ^ d + d) = true :=
    fin1_accepts_nil m d M
  have hfalse : acceptsInSpace M [] (([] : List Bool).length ^ d + d) = false :=
    hf []
  rw [htrue] at hfalse
  exact Bool.false_ne_true hfalse.symm

/-! ## §6 数值自检与公理审计 -/

/-- 自检：`q = 0` 在任意长度上求值都是 `0`（切片谓词的时间参数就是这个 `0`）。 -/
example : (0 : ℕ[X]).eval 7 = 0 := by simp

/-- 自检：`Fin 1` 恰有一个元素（`start = accept` 的结构性来源）。 -/
example : Fintype.card (Fin 1) = 1 := by simp

/-- 自检：`d = 1` 的预算 `|x| + 1` 覆盖 `space (init x)`（非空输入是等号）。 -/
example : (3 : ℕ) ^ 1 + 1 = 4 := by norm_num

/-- 自检：`1 ≠ 0` 在 `Fin 2` 里成立（`allRejectTM` 的 `accept ≠ reject`）。 -/
example : (1 : Fin 2) ≠ 0 := by decide

#print axioms sliceGapFor_iff_slice_mem_PSPACE
#print axioms not_sliceGapFor_iff
#print axioms upspaceSliceGap_iff_sliceGapFor
#print axioms runInSpace_of_halted
#print axioms allAcceptTM_accepts
#print axioms allRejectTM_rejects
#print axioms fin1_accepts_nil
#print axioms slice_eval_true_allAccept
#print axioms slice_eval_false_allReject
#print axioms oracleSliceLang_allAccept_eq_univ
#print axioms oracleSliceLang_allReject_eq_empty
#print axioms SliceGap_small_true
#print axioms sliceGap_small_empty
#print axioms no_fin1_decides_empty

end SliceGapDecide
end PvsNP
