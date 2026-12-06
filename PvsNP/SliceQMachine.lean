/-
# SliceQMachine · 非常值切片 `q = X` 的可判定性形状，与剩下的两条显式义务

本文件只新建，不改任何已有模块。零 `sorry` / `admit` / 新 `axiom`。

## 0. 任务

`SliceGapSuffices.sliceGapFor_iff_nonconst` 已把坍缩前提 `SliceGapFor A` 化简成
「**非常值**多项式切片逐格 ∈ `PSPACE`」。剩下唯一非平凡的一格就是最小非常值切片
`q = X`（一次多项式，`q.eval n = n`）。本文件：

1. 把 `oracleSliceLang A j X` 的语义**逐字展开**（§1，全部是真定理）；
2. 给出它与「多项式长见证的存在投影」`witnessSearch` 的**精确分解**（§1、§2）；
3. 把卡点写成**两条具名义务**并机检「义务 ⇒ 目标」（§3）；
4. 给出**无条件成立**的一大类实例（§4：内层机器一上来就停机），
   证明目标的结论在最简单的一族机器上真的成立、且不依赖 oracle（真定理，不是义务）。

## 1. 已证 / 未证 的分界（读之前必须先看这一段）

**已证（真定理，全部零 sorry）：**

* §1 `mem_oracleSliceLang_X_iff` / `oracleSliceLang_X_eq_setOf`：
  `x ∈ oracleSliceLang A j X ↔ ∃ y, |y| = |x| ∧ 内层 OTM 在 oracle A 上跑 `p.eval |y|` 步后停在接受态`；
* §1 `oracleSliceLang_eq_witnessSearch`（任意 `q`，不只 `X`）：
  `oracleSliceLang A j q = witnessSearch (relRunLang A j) q`；
* §1 `relRunLang_eq_relative`：`relRunLang A j` 就是 `.relative j` 这一类查询的语言；
* §1 `sliceX_mem_congr`：`q = X` 切片的隶属只依赖 `|x|`（与 `x` 的内容无关）；
* §2 `witnessSearch_const_mem_PSPACE`：常值 `q` 的见证投影**无条件** ∈ `PSPACE`（任意 `L`）；
* §3 `sliceX_mem_PSPACE_of_obligation`：`SliceXObligation A j → oracleSliceLang A j X ∈ PSPACE`（**机检的接线**，真证明）；
* §3 `sliceGapFor_of_sliceQ`：两条全族义务 ⇒ 整个 `SliceGapFor A`（真证明，走既有的等价化简）；
* §4 `sliceX_PSPACE_nonvacuous`：对**任意** `A`，至少有一格 `j` 使 `oracleSliceLang A j X ∈ PSPACE`
  （目标结论的非空真实例，走 `allAcceptOD` 这一格，**不依赖任何义务**）；
* §4 `relRunLang_PSPACE_nonvacuous`：对**任意** `A`，至少有一格 `j` 使 `relRunLang A j ∈ PSPACE`
  （义务合取项 1 的非空真实例，防止 `SliceXObligation` 被读成空真）。

**未证（`Prop`，不是定理，不许当定理引用）：**

* `SliceXObligation A j` / `SliceQObligation A`（§3）。它们把卡点拆成两件**机器层工程**：
  1. `relRunLang A j ∈ PSPACE`：把「内层 OTM 带 oracle `A` 跑 `p.eval |y|` 步」这台**带 oracle 的机器**
     编译成一台**不带 oracle** 的 `SpaceDecider`（即 `P^A ⊆ PSPACE` 在该族语言上的实例）；
  2. `WitnessSearchClosureNonconst`：`PSPACE` 对「多项式长见证的存在投影」封闭
     （计数枚举 + 空间复用；这是「计数上界 `spaceBound`」那一层机器构造）。
  两件都**没有**在本文件里构造出来，仓库里也还没有：`SpaceQuery2.OraclePSimObligation`
  与 `CertSearchAssemble.CertSearchComponent` 记的是同一个缺口（后者明说「缺的不是空间，是 `M` 本身」）。

**边界（不许读成更强的结论）：**

* 本文件**没有**证明 `SliceGapFor A`（也没有证明 `SliceXObligation`）；
* 对**任意**（可能不可计算的）oracle `A`，`oracleSliceLang A j X ∈ PSPACE` 在数学上就不可能无条件成立
  —— 判定器必须自己重算 `A` 的应答，所以义务里的 `A` 只能当作「已经给定的、可被有限空间复算的函数」；
  这正是上一条义务 1 的难点；
* §4 的真定理走的是一族**不查 oracle** 的内层机器（`oinit` 即接受/拒绝态），
  它证明了「目标在非空子类上成立」，**不**证明全族，也**不**证明义务本身。

## 2. 为什么 `q = X` 比 `q = 0` 难（一句话）

`q = 0` 时 `q.eval |x| = 0`，见证长度与 `x` 无关，语言只能取 `univ`/`∅`（`SliceGapSuffices` 已证，免费）。
`q = X` 时见证长度 `= |x|` 随输入增长：判定器要**枚举** `2^|x|` 个候选（只需 `|x|` 位的计数器，
空间仍多项式，时间指数），并对每个候选把内层 OTM 重跑一遍（空间多项式）。
空间账是平的；缺的是**两台机器**（枚举机 + 带 oracle 的解释器），不是空间。
-/
import PvsNP.SliceGapSuffices
import PvsNP.SliceGapDecide

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceQMachine

open Polynomial

/-! ## §1 `q = X` 切片的语言形状（全部真定理） -/

/-- 内层 OTM 在 oracle `A` 上、预算 `p.eval |y|` 跑完后停在接受态的 `y` 全体。
这就是 `.relative j` 这一类查询对应的语言（见 `relRunLang_eq_relative`）。 -/
noncomputable def relRunLang (A : List Bool → Bool) (j : ℕ) : Language :=
  {y | ((enumDecider j).M.orun A ((enumDecider j).p.eval y.length)
        ((enumDecider j).M.oinit y)).cfg.state = (enumDecider j).M.accept}

/-- 「多项式长见证的存在投影」：`x` 在语言里 ⇔ 存在长度为 `q.eval |x|` 的见证 `y` 落在 `L` 里。
这是 `NP`/`PSPACE` 里「存在量化 + 证书枚举」的形状。 -/
def witnessSearch (L : Language) (q : ℕ[X]) : Language :=
  {x | ∃ y : List Bool, y.length = q.eval x.length ∧ y ∈ L}

/-- `q = X` 切片的隶属谓词**逐字展开**：`x` 在切片里 ⇔ 存在 `|y| = |x|` 的 `y`，
使内层 OTM 在 oracle `A` 上跑 `p.eval |y|` 步后停在接受态。 -/
theorem mem_oracleSliceLang_X_iff (A : List Bool → Bool) (j : ℕ) (x : List Bool) :
    x ∈ oracleSliceLang A j (Polynomial.X : ℕ[X]) ↔
      ∃ y : List Bool, y.length = x.length ∧
        ((enumDecider j).M.orun A ((enumDecider j).p.eval y.length)
          ((enumDecider j).M.oinit y)).cfg.state = (enumDecider j).M.accept := by
  simp [oracleSliceLang, QueryKind.eval]

/-- 同一件事的集合形式：`q = X` 的切片语言 = 长度为 `|x|` 的 `relRunLang` 见证的投影。 -/
theorem oracleSliceLang_X_eq_setOf (A : List Bool → Bool) (j : ℕ) :
    oracleSliceLang A j (Polynomial.X : ℕ[X])
      = {x | ∃ y : List Bool, y.length = x.length ∧ y ∈ relRunLang A j} := by
  ext x
  rw [mem_oracleSliceLang_X_iff]
  rfl

/-- **任意**（不只 `X`）切片语言都等于「见证投影」形式 —— 把两种卡点（带 oracle 的解释器、
见证枚举机）从定义层彻底分开。 -/
theorem oracleSliceLang_eq_witnessSearch (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) :
    oracleSliceLang A j q = witnessSearch (relRunLang A j) q := by
  ext x
  simp [oracleSliceLang, QueryKind.eval, witnessSearch, relRunLang]

/-- `relRunLang A j` 就是 `.relative j` 这种查询算出来的语言（切片在 `q` 只影响见证长度，
见证本身的接受谓词与 `q` 无关）。 -/
theorem relRunLang_eq_relative (A : List Bool → Bool) (j : ℕ) :
    relRunLang A j = {y | QueryKind.eval A (.relative j) y = true} := by
  ext y
  simp [relRunLang, QueryKind.eval]

/-- **长度类常值性**：`q = X` 切片的隶属只由 `x.length` 决定，与 `x` 的内容无关。
（证明只用了 `|y| = |x|` 与 `p.eval |y|`：右端出现 `x` 的地方只有 `x.length`。） -/
theorem sliceX_mem_congr (A : List Bool → Bool) (j : ℕ) {x x' : List Bool}
    (h : x.length = x'.length) :
    (x ∈ oracleSliceLang A j (Polynomial.X : ℕ[X])) ↔
      (x' ∈ oracleSliceLang A j (Polynomial.X : ℕ[X])) := by
  rw [mem_oracleSliceLang_X_iff, mem_oracleSliceLang_X_iff, h]

/-- 推论：同一长度上的所有串同进退（`q = X` 切片在每一层 `|x| = n` 上是常量）。 -/
theorem sliceX_mem_eq_of_length (A : List Bool → Bool) (j : ℕ) (n : ℕ)
    (x x' : List Bool) (hx : x.length = n) (hx' : x'.length = n) :
    (x ∈ oracleSliceLang A j (Polynomial.X : ℕ[X])) ↔
      (x' ∈ oracleSliceLang A j (Polynomial.X : ℕ[X])) :=
  sliceX_mem_congr A j (by omega)

/-! ## §2 见证投影的两条真性质：常值 `q` 免费、单调性 -/

/-- `witnessSearch` 对语言单调。 -/
theorem witnessSearch_mono {L L' : Language} (h : L ⊆ L') (q : ℕ[X]) :
    witnessSearch L q ⊆ witnessSearch L' q := by
  rintro x ⟨y, hy, hyL⟩
  exact ⟨y, hy, h hyL⟩

/-- 常值 `q` 时，见证投影与 `x` 无关：要么是全集，要么是空集。 -/
theorem witnessSearch_const_eq_univ_or_empty (L : Language) (q : ℕ[X])
    (hq : SliceGapSuffices.IsConstPoly q) :
    witnessSearch L q = Set.univ ∨ witnessSearch L q = ∅ := by
  by_cases h : ∃ y : List Bool, y.length = q.eval 0 ∧ y ∈ L
  · left
    ext x
    constructor
    · intro _; exact Set.mem_univ x
    · intro _
      refine ⟨h.choose, ?_, h.choose_spec.2⟩
      rw [hq x.length]
      exact h.choose_spec.1
  · right
    ext x
    constructor
    · rintro ⟨y, hy, hyL⟩
      exact h ⟨y, by rw [hq x.length] at hy; exact hy, hyL⟩
    · intro hx
      exact absurd hx (by simp)

/-- 全集 ∈ `PSPACE`（`Fin 1` 全接受机，`d = 1`）。 -/
theorem univ_mem_PSPACE : (Set.univ : Language) ∈ PSPACE := by
  refine ⟨⟨1, 2, SliceGapDecide.allAcceptTM, 1⟩, ?_⟩
  intro x
  have ha : acceptsInSpace SliceGapDecide.allAcceptTM x (x.length ^ 1 + 1) = true := by
    simpa [Nat.pow_one] using SliceGapDecide.allAcceptTM_accepts x
  exact ⟨fun _ => ha, fun _ => Set.mem_univ x⟩

/-- 空集 ∈ `PSPACE`（`Fin 2` 全拒绝机，`d = 1`）。 -/
theorem empty_mem_PSPACE : (∅ : Language) ∈ PSPACE := by
  refine ⟨⟨2, 2, SliceGapDecide.allRejectTM, 1⟩, ?_⟩
  intro x
  have hr : acceptsInSpace SliceGapDecide.allRejectTM x (x.length ^ 1 + 1) = false := by
    simpa [Nat.pow_one] using SliceGapDecide.allRejectTM_rejects x
  exact ⟨fun hx => absurd hx (by simp), fun h => by
    rw [h] at hr
    exact Bool.false_ne_true hr.symm⟩

/-- **常值 `q` 的见证投影无条件 ∈ `PSPACE`**（任意 `L`，连 `L ∈ PSPACE` 都不用）。
这是 §3 义务里唯一能免费拿掉的那一半 —— 义务只需要覆盖**非常值** `q`。 -/
theorem witnessSearch_const_mem_PSPACE (L : Language) (q : ℕ[X])
    (hq : SliceGapSuffices.IsConstPoly q) : witnessSearch L q ∈ PSPACE := by
  rcases witnessSearch_const_eq_univ_or_empty L q hq with h | h
  · rw [h]; exact univ_mem_PSPACE
  · rw [h]; exact empty_mem_PSPACE

/-! ## §3 卡点：两条具名义务 + 机检的接线

`SliceXObligation A j` 把 `q = X` 这一格的卡点拆成两条：

* `relRunLang A j ∈ PSPACE` —— 带 oracle 的内层机器要变成不带 oracle 的 `SpaceDecider`；
* `WitnessSearchClosureNonconst` —— `PSPACE` 对多项式长见证的存在投影封闭（计数枚举机器）。

`SliceQObligation A` 是「所有 `j` 都对」的版本，配合 §1 的分解可以一路接到 `SliceGapFor A`。
**这两条义务都没有被证明，也不是定理。** -/

/-- **义务 2（机器层闭包）**：`PSPACE` 对「非常值多项式长的见证存在投影」封闭。
证明它需要的正是「计数枚举 + 空间复用」那台机器（计数器 `|x|^k` 位，逐候选重跑判定器）。 -/
def WitnessSearchClosureNonconst : Prop :=
  ∀ (L : Language) (q : ℕ[X]), ¬ SliceGapSuffices.IsConstPoly q →
    L ∈ PSPACE → witnessSearch L q ∈ PSPACE

/-- **`q = X` 这一格的义务**：内层相对语言 ∈ `PSPACE`，且见证投影闭包成立。 -/
def SliceXObligation (A : List Bool → Bool) (j : ℕ) : Prop :=
  relRunLang A j ∈ PSPACE ∧ WitnessSearchClosureNonconst

/-- **全族义务**：每个 `j` 的相对语言 ∈ `PSPACE`，加同一条闭包。 -/
def SliceQObligation (A : List Bool → Bool) : Prop :=
  (∀ j : ℕ, relRunLang A j ∈ PSPACE) ∧ WitnessSearchClosureNonconst

/-- **任务要求的接线（机检，真证明）**：`SliceXObligation A j` 足以推出
`oracleSliceLang A j X ∈ PSPACE`。证明只做两件事：把切片改写成见证投影（§1），
再把义务的闭包用到 `relRunLang` 上；`q = X` 非常值由 `SliceGapSuffices.not_isConstPoly_X` 提供。 -/
theorem sliceX_mem_PSPACE_of_obligation (A : List Bool → Bool) (j : ℕ)
    (h : SliceXObligation A j) :
    oracleSliceLang A j (Polynomial.X : ℕ[X]) ∈ PSPACE := by
  obtain ⟨hrel, hclos⟩ := h
  rw [oracleSliceLang_eq_witnessSearch]
  exact hclos _ _ SliceGapSuffices.not_isConstPoly_X hrel

/-- 全族义务 ⇒ 单格义务（`q = X` 只是其中一格）。 -/
theorem sliceX_obligation_of_sliceQ (A : List Bool → Bool) (j : ℕ)
    (h : SliceQObligation A) : SliceXObligation A j :=
  ⟨h.1 j, h.2⟩

/-- 全族义务 ⇒ 化简后的前提 `SliceGapNonconst A`（§1 的分解 + §2 的常值免费 + 义务闭包）。 -/
theorem sliceGapNonconst_of_sliceQ (A : List Bool → Bool) (h : SliceQObligation A) :
    SliceGapSuffices.SliceGapNonconst A := by
  intro j q hq
  rw [oracleSliceLang_eq_witnessSearch]
  exact h.2 _ _ hq (h.1 j)

/-- **全族义务 ⇒ 坍缩前提 `SliceGapFor A`**（机检的真证明；义务本身仍是未证的 `Prop`）。
这是本文件能给出的最强接线：剩下的全部工程就是 `SliceQObligation` 那两个合取项。 -/
theorem sliceGapFor_of_sliceQ (A : List Bool → Bool) (h : SliceQObligation A) :
    SliceGapFor A :=
  SliceGapSuffices.sliceGapNonconst_suffices A (sliceGapNonconst_of_sliceQ A h)

/-- 义务**不弱于**目标格：`SliceXObligation` 的两个合取项分别对应「解释器机器」与
「枚举机器」；把任一合取项删掉，接线就断（下面两条说明各自的用处，防止有人把它读成
「等价改写」就当成已证）。这里只机检「拆开后仍是充分条件」。 -/
theorem sliceXObligation_split (A : List Bool → Bool) (j : ℕ) :
    SliceXObligation A j ↔ relRunLang A j ∈ PSPACE ∧ WitnessSearchClosureNonconst :=
  Iff.rfl

/-! ## §4 无条件成立的一族实例（真定理，不用任何义务）

内层机器若**一上来就停在接受/拒绝态**（`oinit` 已 halt），则 `orun` 原地不动，
`q = X` 切片的 `∃ y` 只需取任意长度 `|x|` 的串（如 `replicate |x| false`），语言变成
全集/空集 —— 与 oracle `A` 完全无关，因此对**任意**（含不可计算）`A` 都成立。
这证明目标的结论在非空子类上为真，也说明 `SliceXObligation` 的结论不是空话。 -/

/-- 内层机器 `oinit` 即停在接受态 ⇒ `q = X` 切片是全集（对任意 `A`）。 -/
theorem sliceX_eq_univ_of_immediate_accept (A : List Bool → Bool) (j : ℕ)
    (h : ∀ y : List Bool,
      (enumDecider j).M.toTM.halted ((enumDecider j).M.oinit y).cfg ∧
        ((enumDecider j).M.oinit y).cfg.state = (enumDecider j).M.accept) :
    oracleSliceLang A j (Polynomial.X : ℕ[X]) = Set.univ := by
  ext x
  rw [mem_oracleSliceLang_X_iff]
  constructor
  · intro _; exact Set.mem_univ x
  · intro _
    refine ⟨List.replicate x.length false, by simp, ?_⟩
    have hh := (h (List.replicate x.length false)).1
    have hst := (h (List.replicate x.length false)).2
    rw [OTM.orun_of_halted (M := (enumDecider j).M) A hh]
    exact hst

/-- 内层机器 `oinit` 即停在拒绝态且 `accept ≠ reject` ⇒ `q = X` 切片是空集（对任意 `A`）。 -/
theorem sliceX_eq_empty_of_immediate_reject (A : List Bool → Bool) (j : ℕ)
    (hacc : (enumDecider j).M.accept ≠ (enumDecider j).M.reject)
    (h : ∀ y : List Bool,
      (enumDecider j).M.toTM.halted ((enumDecider j).M.oinit y).cfg ∧
        ((enumDecider j).M.oinit y).cfg.state = (enumDecider j).M.reject) :
    oracleSliceLang A j (Polynomial.X : ℕ[X]) = ∅ := by
  ext x
  constructor
  · intro hx
    rw [mem_oracleSliceLang_X_iff] at hx
    obtain ⟨y, -, hst⟩ := hx
    have hh := (h y).1
    rw [OTM.orun_of_halted (M := (enumDecider j).M) A hh] at hst
    exact hacc (hst.symm.trans (h y).2)
  · intro hx
    exact absurd hx (by simp)

/-- 上一族里接受那一半的**目标**（真定理）：`q = X` 切片 ∈ `PSPACE`，不依赖任何义务。 -/
theorem sliceX_mem_PSPACE_of_immediate_accept (A : List Bool → Bool) (j : ℕ)
    (h : ∀ y : List Bool,
      (enumDecider j).M.toTM.halted ((enumDecider j).M.oinit y).cfg ∧
        ((enumDecider j).M.oinit y).cfg.state = (enumDecider j).M.accept) :
    oracleSliceLang A j (Polynomial.X : ℕ[X]) ∈ PSPACE := by
  rw [sliceX_eq_univ_of_immediate_accept A j h]
  exact univ_mem_PSPACE

/-- 拒绝那一半的目标（真定理）。 -/
theorem sliceX_mem_PSPACE_of_immediate_reject (A : List Bool → Bool) (j : ℕ)
    (hacc : (enumDecider j).M.accept ≠ (enumDecider j).M.reject)
    (h : ∀ y : List Bool,
      (enumDecider j).M.toTM.halted ((enumDecider j).M.oinit y).cfg ∧
        ((enumDecider j).M.oinit y).cfg.state = (enumDecider j).M.reject) :
    oracleSliceLang A j (Polynomial.X : ℕ[X]) ∈ PSPACE := by
  rw [sliceX_eq_empty_of_immediate_reject A j hacc h]
  exact empty_mem_PSPACE

/-- `allAcceptOD` 满足「`oinit` 即接受」：`start = accept = 0`、`p = 0`。 -/
theorem allAcceptOD_immediate (y : List Bool) :
    SliceGapDecide.allAcceptOD.M.toTM.halted
        (SliceGapDecide.allAcceptOD.M.oinit y).cfg ∧
      (SliceGapDecide.allAcceptOD.M.oinit y).cfg.state =
        SliceGapDecide.allAcceptOD.M.accept := by
  cases y <;>
    exact ⟨Or.inl (by simp [SliceGapDecide.allAcceptOD, SliceGapDecide.allAcceptOTM,
        OTM.oinit, TM.init]),
      by simp [SliceGapDecide.allAcceptOD, SliceGapDecide.allAcceptOTM, OTM.oinit, TM.init]⟩

/-- **目标结论的非空真实例**：对任意 `A`，存在一格 `j` 使 `q = X` 切片 ∈ `PSPACE`。
（取 `enumDecider j = allAcceptOD`；`enumDecider_surjective` 保证这格存在。） -/
theorem sliceX_PSPACE_nonvacuous (A : List Bool → Bool) :
    ∃ j : ℕ, oracleSliceLang A j (Polynomial.X : ℕ[X]) ∈ PSPACE := by
  obtain ⟨j, hj⟩ := enumDecider_surjective SliceGapDecide.allAcceptOD
  refine ⟨j, sliceX_mem_PSPACE_of_immediate_accept A j ?_⟩
  intro y
  rw [hj]
  exact allAcceptOD_immediate y

/-- **义务合取项 1 的真实例**（防止 `SliceXObligation` 读成空真）：内层机器取
`allAcceptOD`（`start = accept`、`p = 0`）时 `relRunLang A j = Set.univ`，无条件 ∈ `PSPACE`。
所以 `relRunLang A j ∈ PSPACE` 这一半至少在一个非退化实例上为真 —— 难的只是它依赖 oracle
的那些 `j`。 -/
theorem relRunLang_allAccept_eq_univ (A : List Bool → Bool) (j : ℕ)
    (hj : enumDecider j = SliceGapDecide.allAcceptOD) :
    relRunLang A j = Set.univ := by
  ext y
  rw [relRunLang]
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [hj]
  cases y <;>
    simp [SliceGapDecide.allAcceptOD, SliceGapDecide.allAcceptOTM, OTM.orun, OTM.oinit,
      TM.init]

/-- 合取项 1 的非空真实例：存在一格 `j` 使 `relRunLang A j ∈ PSPACE`（对任意 `A`）。 -/
theorem relRunLang_PSPACE_nonvacuous (A : List Bool → Bool) :
    ∃ j : ℕ, relRunLang A j ∈ PSPACE := by
  obtain ⟨j, hj⟩ := enumDecider_surjective SliceGapDecide.allAcceptOD
  exact ⟨j, by rw [relRunLang_allAccept_eq_univ A j hj]; exact univ_mem_PSPACE⟩

/-! ## §5 数值自检与公理审计 -/

/-- 自检：`X` 的求值就是长度（`q = X` 的见证长度参数）。 -/
example (n : ℕ) : (Polynomial.X : ℕ[X]).eval n = n := by simp

/-- 自检：`X` 非常值（`SliceGapSuffices` 已证，这里再点名一次以便本文件自含）。 -/
example : ¬ SliceGapSuffices.IsConstPoly (Polynomial.X : ℕ[X]) :=
  SliceGapSuffices.not_isConstPoly_X

/-- 自检：见证长度在 `q = X`、`|x| = 3` 时恰为 `3`（枚举机的计数器宽度）。 -/
example : (Polynomial.X : ℕ[X]).eval 3 = 3 := by norm_num

/-- 自检：`2 ^ 3 = 8` 个候选见证（`|x| = 3` 的枚举规模；空间只要 3 位计数器）。 -/
example : 2 ^ 3 = 8 := by norm_num

#print axioms mem_oracleSliceLang_X_iff
#print axioms oracleSliceLang_X_eq_setOf
#print axioms oracleSliceLang_eq_witnessSearch
#print axioms relRunLang_eq_relative
#print axioms sliceX_mem_congr
#print axioms sliceX_mem_eq_of_length
#print axioms witnessSearch_mono
#print axioms witnessSearch_const_eq_univ_or_empty
#print axioms witnessSearch_const_mem_PSPACE
#print axioms sliceX_mem_PSPACE_of_obligation
#print axioms sliceX_obligation_of_sliceQ
#print axioms sliceGapNonconst_of_sliceQ
#print axioms sliceGapFor_of_sliceQ
#print axioms sliceX_eq_univ_of_immediate_accept
#print axioms sliceX_eq_empty_of_immediate_reject
#print axioms sliceX_mem_PSPACE_of_immediate_accept
#print axioms sliceX_mem_PSPACE_of_immediate_reject
#print axioms allAcceptOD_immediate
#print axioms sliceX_PSPACE_nonvacuous
#print axioms relRunLang_allAccept_eq_univ
#print axioms relRunLang_PSPACE_nonvacuous

end SliceQMachine
end PvsNP
