import PvsNP.BudgetGap
import PvsNP.TqbfRoute

/-!
# 空间口径审计：`acceptsInSpace` 现行口径 vs 标准 `DSPACE` 口径

本文件**只读**现有定义（`PvsNP/SpaceSim.lean` 一个字没改），把两种口径显式写出来、
把差别定位到**一个合取项**上，并把它和 `codeOracle` 路线那条假命题
（`BudgetGap.naive_padLen_bridge_fails`）钉在一起。

## 两种口径

* `InSpaceWeakly M L S`（**仓库现行**，`PSPACE` 用的就是这个）：
  `∀ x, x ∈ L ↔ acceptsInSpace M x (S |x|)`。
  它只约束**接受侧**：`x ∉ L` 时机器可以**永不停机**（越界返回 `none`、或在预算内死循环），
  两种都算「不接受」。
* `InSpaceStrictly M L S`（**标准 DSPACE**）：在上一行前面加一个合取项
  `HaltsInSpace M x (S |x|)` —— 接受和拒绝都必须在预算内**停机**。

于是 `InSpaceStrictly ⇒ InSpaceWeakly` 是单向的（`strictly_imp_weakly`），
反方向**在同一台见证机上就假**（`weakly_not_strictly_ceTM`，用 `BudgetGap.ceTM` 算出来）。
本文件还把这条差别和路线直接挂钩：

* `strictly_accepts_padLen` / `strictly_lang_eq_padLen`：**只要见证机停机**，
  打印机吐的 `padLen (d+1) |x|` 预算与 `PSPACE` 口径的 `|x|^d + d` 给同一个答案 ——
  即「改口径」之后 `CodePrinter` 那条链**正好**够用；
* `weakly_not_enough_padLen`：**不停机的见证机**上这条是假的（同一台 `ceTM`）——
  即现行口径下，打印机那条链**不可能**给出 `PSPACE ⊆ P^codeOracle2`。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

/-! ## 1. 两条 `def`：差别就是一个合取项 -/

/-- **停机**（在预算 `S` 内跑到一个 halted 格局）。

`acceptsInSpace` 里没有这一条：`runInSpace` 返回 `none`（越界）或跑到 `configCount`
还没停，`acceptsInSpace` 都只答 `false`，不区分原因。 -/
def HaltsInSpace {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (S : ℕ) : Prop :=
  ∃ c : Cfg (Fin k) (Fin m),
    M.runInSpace S (configCount k m S) (M.init x) = some c ∧ M.halted c

/-- **口径 A（仓库现行）**：接受 ⟺ 属于语言。拒绝侧允许永不停机。 -/
def InSpaceWeakly {k m : ℕ} (M : TM (Fin k) (Fin m)) (L : Language)
    (S : ℕ → ℕ) : Prop :=
  ∀ x : List Bool, x ∈ L ↔ acceptsInSpace M x (S x.length) = true

/-- **口径 B（标准 `DSPACE`）**：在预算内**停机**，且接受 ⟺ 属于语言。
比口径 A **强**一个 `HaltsInSpace`（`strictly_imp_weakly` 是单向的）。 -/
def InSpaceStrictly {k m : ℕ} (M : TM (Fin k) (Fin m)) (L : Language)
    (S : ℕ → ℕ) : Prop :=
  ∀ x : List Bool, HaltsInSpace M x (S x.length) ∧
    (x ∈ L ↔ acceptsInSpace M x (S x.length) = true)

/-- B ⇒ A（单向；反方向见 `weakly_not_strictly_ceTM`）。 -/
theorem strictly_imp_weakly {k m : ℕ} {M : TM (Fin k) (Fin m)} {L : Language}
    {S : ℕ → ℕ} (h : InSpaceStrictly M L S) : InSpaceWeakly M L S :=
  fun x => (h x).2

/-- 标准口径下的 `PSPACE`（`SpaceSim.PSPACE` 的加强版，本文件**不**替换它）。 -/
def DSPACEStrict : Set Language :=
  {L | ∃ s : SpaceDecider, InSpaceStrictly s.M L (fun n => n ^ s.d + s.d)}

/-- 标准口径的成员一定是现行口径的成员。**反方向不在本文件里，也不该有**：
那正是 `codeOracle` 路线缺的那一条（要 clocked 解释器）。 -/
theorem DSPACEStrict_subset_PSPACE : DSPACEStrict ⊆ PSPACE :=
  fun _L ⟨s, hs⟩ => ⟨s, strictly_imp_weakly hs⟩

/-! ## 1b. 两条**修 Proof 的砖**（改口径时要复用的正是这一类） -/

/-- 初始格局就是 halted ⇒ 在够大的预算下**停机**（run 一步都不动）。
修 `SpaceBasics.empty_mem_PSPACE` / `univ_mem_PSPACE` 一类的站点只需这一条。 -/
theorem haltsInSpace_of_init_halted {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {S : ℕ} (hh : M.halted (M.init x)) (hs : (M.init x).space ≤ S) :
    HaltsInSpace M x S := by
  refine ⟨M.init x, ?_, hh⟩
  have key : ∀ t : ℕ, M.runInSpace S t (M.init x) = some (M.init x) := by
    intro t
    induction t with
    | zero => simp [TM.runInSpace, hs]
    | succ t ih => simp [TM.runInSpace, hs, hh]
  exact key _

/-- 停机对预算单调（**不用**改 `acceptsInSpace`；缺的只是这一条包装）。 -/
theorem haltsInSpace_mono {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) {S S' : ℕ}
    (hSS : S ≤ S') (h : HaltsInSpace M x S) : HaltsInSpace M x S' := by
  obtain ⟨c, hrun, hh⟩ := h
  refine ⟨c, TM.runInSpace_some_mono_space M hSS
    (runInSpace_some_mono M hrun hh (configCount_mono hSS)), hh⟩

/-! ## 2. 反例：同一台见证机上，A 与 B 不是一回事 -/

/-- 预算 1 下 `ceTM` 跑不完（第一步右移就撑到空间 2）⇒ 没有 halted 格局。 -/
theorem ceTM_not_halts_one : ¬ HaltsInSpace ceTM [true] 1 := by
  rintro ⟨c, hrun, -⟩
  -- `configCount 3 2 1 = 19`，一步就够了：初始空间 1 ≤ 1，但每一步右移把空间撑到 2
  have hnone : ceTM.runInSpace 1 (configCount 3 2 1) (ceTM.init [true]) = none := by decide
  rw [hnone] at hrun
  cases hrun

/-- **口径真的不同**：`L = {x | acc(ceTM,x,1)}` 在预算 1 下满足**现行**口径，
但不满足**标准**口径（差的就是 `[true]` 这一格）。 -/
theorem weakly_not_strictly_ceTM :
    InSpaceWeakly ceTM {x : List Bool | acceptsInSpace ceTM x 1 = true} (fun _ => 1) ∧
      ¬ InSpaceStrictly ceTM {x : List Bool | acceptsInSpace ceTM x 1 = true}
        (fun _ => 1) := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  intro h
  exact ceTM_not_halts_one (h [true]).1

/-! ## 3. 改口径之后，现成的打印机**正好**够用

`CodePrinter` 的链在非空输入上吐 `padLen (d+1) |x|`，而 `PSPACE` 口径是 `|x|^d + d`。
标准口径下这两者给同一个答案，因为见证机**停机**，而 `acceptsInSpace_eq_of_le_of_halts`
说明停机之后就与预算大小无关。

（空串由 `CodePrinter` 的守卫单独处理，`x = []` 时预算 `0^d + d` 是常数。） -/

/-- **关键引理**：停机 ⇒ `padLen` 预算与 `PSPACE` 预算答案一致。 -/
theorem strictly_accepts_padLen {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (x : List Bool)
    (hx : 1 ≤ x.length) (hh : HaltsInSpace M x (x.length ^ d + d)) :
    acceptsInSpace M x (padLen (d + 1) x.length) =
      acceptsInSpace M x (x.length ^ d + d) := by
  obtain ⟨c, hrun, hhalt⟩ := hh
  exact acceptsInSpace_eq_of_le_of_halts M x (pow_add_le_padLen_succ d x.length hx) hrun hhalt

/-- **语言级**：标准口径的见证机，在打印机预算下判定的就是同一个语言（非空输入）。 -/
theorem strictly_lang_eq_padLen {k m : ℕ} {M : TM (Fin k) (Fin m)} {d : ℕ} {L : Language}
    (h : InSpaceStrictly M L (fun n => n ^ d + d)) :
    ∀ x : List Bool, 1 ≤ x.length →
      (x ∈ L ↔ acceptsInSpace M x (padLen (d + 1) x.length) = true) := by
  intro x hx
  rw [strictly_accepts_padLen M d x hx (h x).1]
  exact (h x).2

/-! ## 4. 现行口径下这条**不可能**（和 `naive_padLen_bridge_fails` 是同一件事） -/

/-- **`弱`口径不够**：存在合法见证（现行口径的成员）与输入 `x`，使打印机预算下接受、但 `x ∉ L`。
和 `BudgetGap.naive_padLen_bridge_fails` 同源，这里写成「口径」的形状。 -/
theorem weakly_not_enough_padLen :
    ¬ ∀ (M : TM (Fin 3) (Fin 2)) (d : ℕ) (L : Language),
        InSpaceWeakly M L (fun n => n ^ d + d) →
        ∀ x : List Bool, 1 ≤ x.length →
          (x ∈ L ↔ acceptsInSpace M x (padLen (d + 1) x.length) = true) := by
  intro h
  have hL := h ceTM 0 {x : List Bool | acceptsInSpace ceTM x (x.length ^ 0 + 0) = true}
    (fun _ => Iff.rfl) [true] (by decide)
  have hR : acceptsInSpace ceTM [true] (padLen (0 + 1) [true].length) = true := by
    rw [show ([true] : List Bool).length = 1 from rfl, padLen_one_one]
    exact ceTM_acc_fortySix
  have hmem : acceptsInSpace ceTM [true] 1 = true := by
    have := hL.2 hR
    simpa using this
  rw [ceTM_acc_one] at hmem
  exact absurd hmem (by decide)

/-! ## 5. 加法式能不能走通（`PSPACE` 定义一字不改）

结论：**能，但必须同时把切片义务加强成「停机版」**。下面这条定理就是证据：

* `DSPACEStrict ⊆ OracleP A`（打印机那条链在严格口径下正好给这个，
  `strictly_lang_eq_padLen` + `CodePrinter` 的守卫）；
* `SliceGapStrictFor A`（把 `SliceGapFor` 的见证机加一个 `HaltsInSpace`）；

⇒ 坍缩。**既有文件一个字不动，既有 104 条 `acceptsInSpace` 定理、25 条 `PSPACE`
定理都不用重证**（旧结论仍然成立，只是它们说的是弱口径那个类）。 -/

/-- `SliceGapFor` 的**停机版**：见证机必须在 `n^d + d` 内停机。 -/
def SliceGapStrictFor (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : Polynomial ℕ), ∃ s : SpaceDecider,
    (∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) ∧
      (∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
        x ∈ oracleSliceLang A j q)

/-- **严格口径的装配**：`TqbfRoute.bgs_collapse_of_pspace_and_slice` 逐字搬，
只把 hPS 的输入换成严格见证（多带一条 `HaltsInSpace`）。 -/
theorem bgs_collapse_of_dspace_and_slice (A : List Bool → Bool)
    (hPS : DSPACEStrict ⊆ OracleP A) (hSlice : SliceGapStrictFor A) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' := by
  classical
  refine ⟨A, ?_⟩
  ext L
  constructor
  · intro h; exact Or.inl h
  · intro h
    rcases h with hP | hS
    · exact hP
    · obtain ⟨W, hW, q, hq⟩ := hS
      obtain ⟨j, hdec⟩ := OracleP.exists_enum hW
      have hL : L = oracleSliceLang A j q := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy, hyW⟩ := (hq x).1 hx
          have hacc := (hdec y).2.2 hyW
          simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval]
          exact decide_eq_true ⟨y, hy, hacc⟩
        · intro hev
          simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval] at hev
          obtain ⟨y, hy, hacc⟩ := of_decide_eq_true hev
          have hyW : y ∈ W := (hdec y).2.1 hacc
          exact (hq x).2 ⟨y, hy, hyW⟩
      rw [hL]
      obtain ⟨s, hhalt, hs⟩ := hSlice j q
      exact hPS ⟨s, fun x => ⟨hhalt x, (hs x).symm⟩⟩

/-- 严格口径下这两条义务的**名字**（`CodeOracleObligations` 的严格版）。 -/
def CodeOracleObligationsStrict : Prop :=
  DSPACEStrict ⊆ OracleP codeOracle2 ∧ SliceGapStrictFor codeOracle2

theorem codeOracle_route_of_obligations_strict (h : CodeOracleObligationsStrict) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  bgs_collapse_of_dspace_and_slice codeOracle2 h.1 h.2

end PvsNP

#print axioms PvsNP.strictly_imp_weakly
#print axioms PvsNP.haltsInSpace_of_init_halted
#print axioms PvsNP.haltsInSpace_mono
#print axioms PvsNP.DSPACEStrict_subset_PSPACE
#print axioms PvsNP.ceTM_not_halts_one
#print axioms PvsNP.weakly_not_strictly_ceTM
#print axioms PvsNP.strictly_accepts_padLen
#print axioms PvsNP.strictly_lang_eq_padLen
#print axioms PvsNP.weakly_not_enough_padLen
#print axioms PvsNP.bgs_collapse_of_dspace_and_slice
#print axioms PvsNP.codeOracle_route_of_obligations_strict
