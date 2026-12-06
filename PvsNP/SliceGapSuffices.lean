/-
# SliceGapSuffices · 把坍缩前提 `SliceGapFor` 换成「可验证的充分条件」

本文件只新建，不改任何已有模块。零 `sorry` / `admit` / 新 `axiom`。
公理只许 `propext` / `Classical.choice` / `Quot.sound`（§8 自检）。

## 0. 问题

仓库里的坍缩前提（`PvsNP/TqbfRoute.lean:130`）：

```
def SliceGapFor (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
    ∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
      x ∈ oracleSliceLang A j q
```

已知它逐字等价于「每格切片语言 ∈ PSPACE」（`SliceGapDecide.sliceGapFor_iff_slice_mem_PSPACE`）：

```
SliceGapFor A ↔ ∀ j q, oracleSliceLang A j q ∈ PSPACE
```

任务：找一条「真正更弱」的充分条件 `sufficientCond A`，证 `sufficientCond A → SliceGapFor A`；
若与前提等价（只是改名），如实写「没有弱化」并给理由；再机检一个**非空真**的最小实例。

## 1. 结论先说（三条，均在本文件机检）

**(a) 逻辑上不存在「严格更弱的充分条件」。**
若条件 `C` 既是 `SliceGapFor` 的**必要条件**（`SliceGapFor → C`）又能推出前提
（`C → SliceGapFor`），则 `C ↔ SliceGapFor`（§6 `necessary_to_suffices_iff`）。
「更弱」= 被前提蕴含；「充分」= 蕴含前提；两者同时成立就只能是等价。
所以任何「可验证的充分条件」都不可能严格弱于原前提 —— 这不是技术限制，是命题逻辑。

**(b) 能做到的真东西：把前提化简到「非常值多项式」的切片上。**
整族**常值多项式切片**（`q.eval` 不随长度变，含 `q = 0`）的语言恒为 `univ` 或 `∅`，
因而**无条件**属于 `PSPACE`（§1 `constSlice_mem_PSPACE`，`IsConstPoly` 类严格非平凡：
`0`、`C 5` 在类内，`X` 不在类内）。于是

```
SliceGapFor A ↔ ∀ j q, ¬ IsConstPoly q → oracleSliceLang A j q ∈ PSPACE
```

（§4 `sliceGapFor_iff_nonconst`）。这条把无穷多格 `(j, 0)` 等常值切片的义务**整族删除**，
义务更少、仍等价 —— 这是「可验证化简」，不是逻辑弱化。

**(c) 具名见证函数形式（Hint 里的「每格切片由一条具名多项式空间机器判定」）与前提等价。**
§5 定义 `SliceGapNamed A := ∃ G : ℕ → ℕ[X] → SpaceDecider, ∀ j q x, ...`，
证 `SliceGapNamed A ↔ SliceGapFor A`：正向取 `G j q` 即可（`sliceGapNamed_suffices`），
反向对 `∀ j q ∃ s` 用 `Classical.choice`（`sliceGapFor_to_named`）。
所以具名化是**改名/重排**，`Classical.choice` 下同义，**没有弱化**。

**(d) 非空真实例（§7）。** `q = 0` 切片可取成全 `univ`（`allAcceptTM`，`k = 1`、`m = 2`、`d = 1`，
语言非空）或全 `∅`（`allRejectTM`，`k = 2`、`m = 2`、`d = 1`）；两档都真的用得上
（空语言不可能由 `Fin 1` 机器判定，见 `SliceGapDecide.no_fin1_decides_empty`）。

## 2. 为什么 q = 0 是「免费」的（关键机制）

`QueryKind.eval` 的 `.slice` 分支（`PvsNP/SpaceSim.lean:168`）：

```
| .slice j q, x =>
    let d := enumDecider j
    decide (∃ y : List Bool, y.length = q.eval x.length ∧
      (d.M.orun O (d.p.eval y.length) (d.M.oinit y)).cfg.state = d.M.accept)
```

当 `q` 是常值多项式时 `q.eval x.length` 与 `x` 无关（恒等于 `q.eval 0`），
于是整个谓词与 `x` 无关：它对**所有** `x` 取同一个 Bool。语言只能是 `univ`（取 `true`）
或 `∅`（取 `false`）。这两个语言分别由 `allAcceptTM` / `allRejectTM` 在 `d = 1` 预算内判定。
把 `q = 0` 推广到任意常值 `q`（如 `C 5`）用的是同一条机制。
-/
import PvsNP.SliceGapDecide

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceGapSuffices

open Polynomial

/-! ## §1 常值多项式切片：语言只能是 `univ` / `∅`，无条件 ∈ `PSPACE` -/

/-- 常值多项式（求值不随长度变）：`q.eval n = q.eval 0` 对所有 `n`。 -/
def IsConstPoly (q : ℕ[X]) : Prop := ∀ n : ℕ, q.eval n = q.eval 0

/-- `0` 是常值多项式（`q = 0` 是任务里点名的例子）。 -/
theorem isConstPoly_zero : IsConstPoly (0 : ℕ[X]) := by
  intro n; simp

/-- `C c` 是常值多项式 —— 类里还有非零元，说明 `IsConstPoly` 不是只装了 `0`。 -/
theorem isConstPoly_C (c : ℕ) : IsConstPoly (Polynomial.C c : ℕ[X]) := by
  intro n; simp

/-- `X` **不是**常值多项式 —— 说明 `IsConstPoly` 是真子类，§4 的化简删的是一部分而非全部。 -/
theorem not_isConstPoly_X : ¬ IsConstPoly (Polynomial.X : ℕ[X]) := by
  intro h
  have h1 : (Polynomial.X : ℕ[X]).eval 1 = (Polynomial.X : ℕ[X]).eval 0 := h 1
  simp at h1

/-- 常值切片的关键一步：内层谓词与 `x` 无关，`x` 与 `[]` 给出同一个 Bool。 -/
theorem slice_eval_eq_of_const (A : List Bool → Bool) (j : ℕ) (q : ℕ[X])
    (hq : IsConstPoly q) (x : List Bool) :
    QueryKind.eval A (.slice j q) x = QueryKind.eval A (.slice j q) [] := by
  simp only [QueryKind.eval]
  rw [hq x.length]
  rfl

/-- 常值切片的语言只能是全集或空集（二选一）。 -/
theorem oracleSliceLang_const_eq_univ_or_empty (A : List Bool → Bool) (j : ℕ) (q : ℕ[X])
    (hq : IsConstPoly q) :
    oracleSliceLang A j q = Set.univ ∨ oracleSliceLang A j q = ∅ := by
  by_cases h : QueryKind.eval A (.slice j q) [] = true
  · left; ext x; simp [oracleSliceLang, slice_eval_eq_of_const A j q hq x, h]
  · right; ext x; simp [oracleSliceLang, slice_eval_eq_of_const A j q hq x, h]

/-- **常值切片无条件属于 `PSPACE`**：全集用 `allAcceptTM`（`d = 1`），空集用
`allRejectTM`（`d = 1`），两台都是 `Fin 1 / Fin 2` 状态的最小机器。 -/
theorem constSlice_mem_PSPACE (A : List Bool → Bool) (j : ℕ) (q : ℕ[X])
    (hq : IsConstPoly q) : oracleSliceLang A j q ∈ PSPACE := by
  rcases oracleSliceLang_const_eq_univ_or_empty A j q hq with h | h
  · refine ⟨⟨1, 2, SliceGapDecide.allAcceptTM, 1⟩, ?_⟩
    intro x
    rw [h]
    have ha := SliceGapDecide.allAcceptTM_accepts x
    simp only [Nat.pow_one] at ha ⊢
    rw [ha]; simp
  · refine ⟨⟨2, 2, SliceGapDecide.allRejectTM, 1⟩, ?_⟩
    intro x
    rw [h]
    have hr := SliceGapDecide.allRejectTM_rejects x
    simp only [Nat.pow_one] at hr ⊢
    rw [hr]; simp

/-! ## §2 q = 0 特例：坍缩前提里最显眼的一族义务其实是免费的 -/

/-- `q = 0` 切片语言 ∈ `PSPACE`（对**任意** oracle `A`，任意 `j`）。 -/
theorem zeroSlice_mem_PSPACE (A : List Bool → Bool) (j : ℕ) :
    oracleSliceLang A j (0 : ℕ[X]) ∈ PSPACE :=
  constSlice_mem_PSPACE A j 0 isConstPoly_zero

/-! ## §3 「每格切片 ∈ PSPACE」的一个真弱化——但它是**无条件**成立的，故不够充分 -/

/-- 只要求 `q = 0` 这一族切片 ∈ `PSPACE`。它是 `SliceGapFor` 的必要条件（§3 正向），
且**严格**弱于 `SliceGapFor`（少掉了所有 `q ≠ 0` 的坐标）。 -/
def SliceGapQ0 (A : List Bool → Bool) : Prop :=
  ∀ j : ℕ, oracleSliceLang A j (0 : ℕ[X]) ∈ PSPACE

/-- 弱化方向（真的）：`SliceGapFor → SliceGapQ0`。 -/
theorem sliceGapFor_implies_Q0 (A : List Bool → Bool) (h : SliceGapFor A) :
    SliceGapQ0 A := by
  intro j
  exact (SliceGapDecide.sliceGapFor_iff_slice_mem_PSPACE A).1 h j 0

/-- **`SliceGapQ0` 对每个 `A` 都成立**（§2）。所以它虽然是必要的真弱化，
却携带零信息：它不能区分「满足 `SliceGapFor` 的 `A`」与「其它 `A`」。 -/
theorem sliceGapQ0_unconditional (A : List Bool → Bool) : SliceGapQ0 A :=
  fun j => zeroSlice_mem_PSPACE A j

/-- 如果 `SliceGapQ0` 竟然足以推出前提，那么**每个** oracle 都满足 `SliceGapFor`。
这把「q = 0 够不够」的问题化归成一个明显过强、不成立的命题 —— 说明 q = 0 这族
只做必要条件是免费的，做充分条件则等于宣称「所有 oracle 都能坍缩」。 -/
theorem Q0_suffices_would_give_all_sliceGap
    (h : ∀ A : List Bool → Bool, SliceGapQ0 A → SliceGapFor A) :
    ∀ A : List Bool → Bool, SliceGapFor A :=
  fun A => h A (sliceGapQ0_unconditional A)

/-! ## §4 主化简：常值切片整族删除后仍与前提等价 -/

/-- **核心化简**：`SliceGapFor` 只在**非常值**多项式 `q` 上验证即可。
常值 `q`（含 `q = 0`）那一整族的义务自动成立（§1），可以整族删掉。
这不是逻辑弱化（§6 会说明不可能严格弱化），而是**义务削减的等价改写**。 -/
theorem sliceGapFor_iff_nonconst (A : List Bool → Bool) :
    SliceGapFor A ↔
      ∀ (j : ℕ) (q : ℕ[X]), ¬ IsConstPoly q → oracleSliceLang A j q ∈ PSPACE := by
  rw [SliceGapDecide.sliceGapFor_iff_slice_mem_PSPACE]
  constructor
  · intro h j q _; exact h j q
  · intro h j q
    by_cases hq : IsConstPoly q
    · exact constSlice_mem_PSPACE A j q hq
    · exact h j q hq

/-- 化简后的「充分条件」（用于 §5、§6 的对照）：非常值切片逐格 ∈ `PSPACE`。 -/
def SliceGapNonconst (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ¬ IsConstPoly q → oracleSliceLang A j q ∈ PSPACE

/-- 化简形式作为一个（等价）充分条件：`SliceGapNonconst A → SliceGapFor A`。 -/
theorem sliceGapNonconst_suffices (A : List Bool → Bool) (h : SliceGapNonconst A) :
    SliceGapFor A :=
  (sliceGapFor_iff_nonconst A).2 h

/-- 反向：前提推出化简形式（它就是必要条件）。 -/
theorem sliceGapFor_to_nonconst (A : List Bool → Bool) (h : SliceGapFor A) :
    SliceGapNonconst A :=
  (sliceGapFor_iff_nonconst A).1 h

/-- 对照：`SliceGapFor ↔ SliceGapNonconst`（§4 的等价，显式成定义间的 `↔`）。 -/
theorem sliceGapNonconst_iff (A : List Bool → Bool) :
    SliceGapFor A ↔ SliceGapNonconst A :=
  sliceGapFor_iff_nonconst A

/-! ## §5 具名见证函数（Hint 里的形式）：与前提等价，是重排不是弱化 -/

/-- 「每格切片由一条**具名**多项式空间机器判定」：把 `∀ j q ∃ s` 提成一个显式
见证函数 `G : (j, q) ↦ SpaceDecider`。名字可数（`SpaceDecider` 可数），
`Classical.choice` 下与 `SliceGapFor` 同义。 -/
def SliceGapNamed (A : List Bool → Bool) : Prop :=
  ∃ G : ℕ → ℕ[X] → SpaceDecider,
    ∀ (j : ℕ) (q : ℕ[X]) (x : List Bool),
      acceptsInSpace (G j q).M x (x.length ^ (G j q).d + (G j q).d) = true ↔
        x ∈ oracleSliceLang A j q

/-- 任务要求的正向：具名形式 ⇒ 前提（直接取 `s := G j q`）。 -/
theorem sliceGapNamed_suffices (A : List Bool → Bool) (h : SliceGapNamed A) :
    SliceGapFor A := by
  obtain ⟨G, hG⟩ := h
  intro j q
  exact ⟨G j q, hG j q⟩

/-- 反向：前提 ⇒ 具名形式（对 `∀ j q ∃ s` 用 `Classical.choice`：`choose`）。 -/
theorem sliceGapFor_to_named (A : List Bool → Bool) (h : SliceGapFor A) :
    SliceGapNamed A := by
  choose G hG using h
  exact ⟨G, hG⟩

/-- **具名形式与前提等价** —— 所以「具名化」没有弱化，只是把 `∃` 提成函数。 -/
theorem sliceGapNamed_iff (A : List Bool → Bool) :
    SliceGapNamed A ↔ SliceGapFor A :=
  ⟨sliceGapNamed_suffices A, sliceGapFor_to_named A⟩

/-! ## §6 「严格更弱的充分条件」不存在：命题逻辑层面的说明（机检）

对任意条件 `C`：若它既是前提的必要条件，又能推出前提，则必与前提等价。
因此「更弱」（被前提蕴含）与「充分」（蕴含前提）不能同时真，除非等价。
这是本任务「找真正更弱的充分条件」在逻辑上无解的直接理由。 -/

/-- 必要 + 充分 ⇒ 等价。 -/
theorem necessary_to_suffices_iff (A : List Bool → Bool) (C : Prop)
    (h_nec : SliceGapFor A → C) (h_suf : C → SliceGapFor A) :
    C ↔ SliceGapFor A :=
  ⟨h_suf, h_nec⟩

/-- 把 §6 套到具名形式上：它充分，但由 §5 反向也必要，故只能等价 —— 不是弱化。 -/
theorem named_is_not_weaker (A : List Bool → Bool) :
    SliceGapNamed A ↔ SliceGapFor A :=
  sliceGapNamed_iff A

/-- 把 §6 套到化简形式上：`SliceGapNonconst` 也等价（因此是等价改写，不是弱化）。 -/
theorem nonconst_is_not_weaker (A : List Bool → Bool) :
    SliceGapNonconst A ↔ SliceGapFor A :=
  (sliceGapFor_iff_nonconst A).symm

/-! ## §7 非空真：最小规模具体实例（不许空真）

`SliceGapFor` 的每格要求 `∃ s, ∀ x, acceptsInSpace … ↔ x ∈ 切片` 在最小规模上可实现，
而且**语言非空**（是 `univ`，不是靠空语言空转）。两档机器 `Fin 1`（全接受）/ `Fin 2`（全拒绝）
都真的用得上（空语言不可能由 `Fin 1` 机器判定）。 -/

/-- 最小规模非空真：存在一格 `(j, q)`，其切片语言是**全集**（非空），
由 `k ≤ 2`、`m ≤ 2` 的机器判定。直接引用 `SliceGapDecide.SliceGap_small_true`。 -/
theorem sliceGapFiber_nonvacuous :
    ∃ (j : ℕ) (q : ℕ[X]) (s : SpaceDecider),
      s.k ≤ 2 ∧ s.m ≤ 2 ∧
      (∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
        x ∈ oracleSliceLang codeOracle2 j q) ∧
      oracleSliceLang codeOracle2 j q = Set.univ ∧
      (oracleSliceLang codeOracle2 j q).Nonempty :=
  SliceGapDecide.SliceGap_small_true

/-- `q = 0` 这一格的具体见证：确实存在 `j` 使 `q = 0` 切片等于全集（非空）。
这正是 §1「常值切片 ∈ `PSPACE`」在 `codeOracle2` 上的实例化。 -/
theorem zeroSlice_univ_instance :
    ∃ j : ℕ, oracleSliceLang codeOracle2 j (0 : ℕ[X]) = Set.univ := by
  obtain ⟨j, hj⟩ := enumDecider_surjective SliceGapDecide.allAcceptOD
  exact ⟨j, SliceGapDecide.oracleSliceLang_allAccept_eq_univ j hj codeOracle2⟩

/-- 配对的空语言实例（`q = 0`、全拒绝内层机器），同样 `k ≤ 2`、`m ≤ 2`。 -/
theorem zeroSlice_empty_instance :
    ∃ j : ℕ, oracleSliceLang codeOracle2 j (0 : ℕ[X]) = ∅ := by
  obtain ⟨j, hj⟩ := enumDecider_surjective SliceGapDecide.allRejectOD
  exact ⟨j, SliceGapDecide.oracleSliceLang_allReject_eq_empty j hj codeOracle2⟩

/-- 数值自检：`q = 0` 的切片谓词时间参数恒 `0`（常值切片的源头）。 -/
example : (0 : ℕ[X]).eval 7 = 0 := by simp

/-- 数值自检：`C 5` 的求值与长度无关（`IsConstPoly` 的非零成员）。 -/
example : (Polynomial.C 5 : ℕ[X]).eval 0 = (Polynomial.C 5 : ℕ[X]).eval 9 := by simp

/-! ## §8 公理审计 -/

#print axioms isConstPoly_zero
#print axioms isConstPoly_C
#print axioms not_isConstPoly_X
#print axioms slice_eval_eq_of_const
#print axioms oracleSliceLang_const_eq_univ_or_empty
#print axioms constSlice_mem_PSPACE
#print axioms zeroSlice_mem_PSPACE
#print axioms sliceGapFor_implies_Q0
#print axioms sliceGapQ0_unconditional
#print axioms Q0_suffices_would_give_all_sliceGap
#print axioms sliceGapFor_iff_nonconst
#print axioms sliceGapNonconst_suffices
#print axioms sliceGapFor_to_nonconst
#print axioms sliceGapNamed_suffices
#print axioms sliceGapFor_to_named
#print axioms sliceGapNamed_iff
#print axioms necessary_to_suffices_iff
#print axioms sliceGapFiber_nonvacuous
#print axioms zeroSlice_univ_instance
#print axioms zeroSlice_empty_instance

end SliceGapSuffices
end PvsNP
