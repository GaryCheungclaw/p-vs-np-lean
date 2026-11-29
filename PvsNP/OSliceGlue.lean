/-
# G9 · 把「带 oracle 的空间判定」接成 `OracleP` 成员（粘合）

## 老实说在前面（结论）

* 任务书第 1 条「`configCount k m (n^d+d) ≤ p.eval n`」**是假的**：
  `configCount k m S = k*(S+1)*(m+1)^S + 1`，把 `S = n^d + d` 代进去是**指数级**。
  本文件给出证否 `not_oconfigCount_poly`（用已有的 `poly_lt_two_pow_infinitely_often`）。
* 所以「`OAcceptsInSpace`（步数预算 = `configCount`）⇒ `∈ OracleP A`」**不可能无前提成立**：
  `OracleP` 是**多项式时间**，而空间只给到**指数时间**。精确的、能证的无条件版本是
  `oAccepts_to_ODecidesInTime_self`：同一台机、预算 `configCount`，就已经是判定器
  （口径：指数时间）。
* 想把指数压回多项式，**唯一**可用的额外前提就是任务书第 1 条那条不等式；本文件把它
  写成显式前提 `hTime`，给出 `oAccepts_to_ODecidesInTime`（3 条前提，逐条写清）
  与逐切片的 `slice_mem_oracleP_of_witness`。
* 装配 `bgs_collapse_of_pspace_and_sliceO`：照 `TqbfRoute.lean:149` 的接法，切片那一格
  换成「每个切片都在 `P^A`」(`hSliceP`)。注意：**`SliceGapStrictForO` 单独不够**
  （它只给指数时间见证），剩下的缺口就是「切片 ∈ `P^A`」这一条 `Prop`。

零 sorry / 零 admit。公理只 `propext / Quot.sound / Classical.choice`。
-/
import PvsNP.OracleInline
import PvsNP.TqbfRoute
import PvsNP.Budget
import PvsNP.PolyBound

set_option synthInstance.maxSize 4000

namespace PvsNP

open Polynomial

/-! ## 1. `configCount` 在 `n^d+d` 上**不是**多项式：任务书第 1 条证否 -/

/-- **第 1 条是假的**。只要 `1 ≤ k, 1 ≤ m, 1 ≤ d`，`n ↦ configCount k m (n^d+d)`
不被任何多项式压住（`configCount ≥ 2^S`，而 `S = n^d+d ≥ n+1`）。
所以「空间 `n^d+d` ⇒ 多项式步数」这条转写**不存在**。 -/
theorem not_oconfigCount_poly (k m d : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ¬ ∃ p : ℕ[X], ∀ n : ℕ, configCount k m (n ^ d + d) ≤ p.eval n := by
  rintro ⟨p, hp⟩
  obtain ⟨n, hn1, hlt⟩ := poly_lt_two_pow_infinitely_often p 1
  have hn : 1 ≤ n := hn1
  have hnd : n ≤ n ^ d := by
    have h1 : n ^ 1 ≤ n ^ d := Nat.pow_le_pow_right hn hd
    simpa using h1
  have hexp : 2 ^ n < 2 ^ (n ^ d + d) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hle : 2 ^ (n ^ d + d) ≤ configCount k m (n ^ d + d) := two_pow_le_configCount hk hm
  have hpn : p.eval n < 2 ^ n := hlt
  have hchain : p.eval n < configCount k m (n ^ d + d) := lt_of_lt_of_le (lt_trans hpn hexp) hle
  exact absurd (hp n) (not_le.mpr hchain)

/-! ## 2. 空间判定 ⇒ 判定器（先把口径钉死：**指数时间**） -/

/-- 接受侧 ↔（双向）。`OAcceptsInSpace` **只**带了接受侧的「带长 ≤ S」，所以把
它升级成「停在 accept ↔ 所属语言」需要**另外**显式给出「每步带长 ≤ S」：
* 右到左（`x ∈ L` ⇒ accept）从 `OAcceptsInSpace` 直接来；
* 左到右（accept ⇒ `x ∈ L`）必须补上空间界，否则 `OAcceptsInSpace` 的前件拼不出来。 -/
theorem accept_iff_of_oAccepts_space {k m : ℕ} (M : OTM (Fin k) (Fin m))
    (A : List Bool → Bool) (L : Language) (S T : ℕ → ℕ)
    (hAcc : ∀ x : List Bool, OAcceptsInSpace M A x (S x.length) (T x.length) ↔ x ∈ L)
    (hSpace : ∀ x : List Bool, ∀ t ≤ T x.length,
      (M.orun A t (M.oinit x)).cfg.space ≤ S x.length) :
    ∀ x : List Bool, (M.orun A (T x.length) (M.oinit x)).cfg.state = M.accept ↔ x ∈ L := by
  intro x
  constructor
  · intro hs
    exact (hAcc x).1 ⟨hs, hSpace x⟩
  · intro hx
    exact ((hAcc x).2 hx).1

/-- **无条件的桥（口径 = 指数时间）**：空间 `|x|^d+d`、步数 `configCount k m (|x|^d+d)`
的 oracle 机器就已经是判定器。前提 3 条（全是显式的）：
1. `hAcc`：`OAcceptsInSpace ↔ x ∈ L`（`SliceGapStrictForO` 给的就是这一条）；
2. `hSpace`：**每步**带长 ≤ `|x|^d+d`（`SliceGapStrictForO` 没写，但见证机实际满足）；
3. `hHalt`：判负侧也要在 `configCount` 步内停机（空间界不可推出，见第 1 节）。 -/
theorem oAccepts_to_ODecidesInTime_self {k m : ℕ} (M : OTM (Fin k) (Fin m))
    (A : List Bool → Bool) (L : Language) (d : ℕ)
    (hAcc : ∀ x : List Bool,
      OAcceptsInSpace M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d)) ↔ x ∈ L)
    (hSpace : ∀ x : List Bool, ∀ t ≤ configCount k m (x.length ^ d + d),
      (M.orun A t (M.oinit x)).cfg.space ≤ x.length ^ d + d)
    (hHalt : ∀ x : List Bool,
      M.toTM.halted (M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg) :
    ODecidesInTime M A L (fun n => configCount k m (n ^ d + d)) := by
  intro x
  exact ⟨hHalt x,
    accept_iff_of_oAccepts_space M A L (fun n => n ^ d + d)
      (fun n => configCount k m (n ^ d + d)) hAcc hSpace x⟩

/-! ## 3. 把指数压成多项式：**唯一**的额外前提 `hTime`（任务书第 1 条） -/

/-- **带显式时间前提的桥**（任务书第 2 条的诚实版本）。前提 4 条：
`hTime`、`hAcc`、`hSpace`、`hHalt`（语义见上）。

`hTime`（`configCount k m (n^d+d) ≤ p.eval n`）由 `not_oconfigCount_poly` 可知
**对 `1 ≤ m, 1 ≤ d, 1 ≤ k` 不可满足**：所以本定理是「若空间能压进多项式，则切片 ∈ P^A」
的**条件式**；它把缺口**精确**定位在这一条不等式上，而不是含糊地说「差不多能接」。 -/
theorem oAccepts_to_ODecidesInTime {k m : ℕ} (M : OTM (Fin k) (Fin m))
    (A : List Bool → Bool) (L : Language) (d : ℕ) (p : ℕ[X])
    (hTime : ∀ n : ℕ, configCount k m (n ^ d + d) ≤ p.eval n)
    (hAcc : ∀ x : List Bool,
      OAcceptsInSpace M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d)) ↔ x ∈ L)
    (hSpace : ∀ x : List Bool, ∀ t ≤ configCount k m (x.length ^ d + d),
      (M.orun A t (M.oinit x)).cfg.space ≤ x.length ^ d + d)
    (hHalt : ∀ x : List Bool,
      M.toTM.halted (M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg) :
    ODecidesInTime M A L (fun n => p.eval n) := by
  intro x
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (hTime x.length)
  have hstab : M.orun A (p.eval x.length) (M.oinit x)
      = M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x) := by
    rw [he, OTM.orun_add, OTM.orun_of_halted M A (hHalt x) e]
  have hDec := accept_iff_of_oAccepts_space M A L (fun n => n ^ d + d)
    (fun n => configCount k m (n ^ d + d)) hAcc hSpace x
  exact ⟨by rw [hstab]; exact hHalt x, by rw [hstab]; exact hDec⟩

/-! ## 4. 逐切片：切片进 `P^A`（需要第 3 节那条时间前提 + 空间/停机） -/

/-- 一台**多项式时间**（`hTime`）的 oracle 判定器判某切片 ⇒ 该切片 `∈ OracleP A`。 -/
theorem slice_mem_oracleP_of_witness (A : List Bool → Bool) (j : ℕ) (q : ℕ[X])
    {k m : ℕ} (M : OTM (Fin k) (Fin m)) (d : ℕ) (p : ℕ[X])
    (hTime : ∀ n : ℕ, configCount k m (n ^ d + d) ≤ p.eval n)
    (hAcc : ∀ x : List Bool,
      OAcceptsInSpace M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))
        ↔ x ∈ oracleSliceLang A j q)
    (hSpace : ∀ x : List Bool, ∀ t ≤ configCount k m (x.length ^ d + d),
      (M.orun A t (M.oinit x)).cfg.space ≤ x.length ^ d + d)
    (hHalt : ∀ x : List Bool,
      M.toTM.halted (M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg) :
    oracleSliceLang A j q ∈ OracleP A :=
  ⟨k, m, M, p, oAccepts_to_ODecidesInTime M A (oracleSliceLang A j q) d p hTime hAcc hSpace hHalt⟩

/-! ## 5. 装配：`PSPACE ⊆ P^A` + 「切片全在 `P^A`」 ⇒ BGS 坍缩 -/

/-- **装配定理**（`TqbfRoute.lean` 的接法原样搬，只换切片那一格）。

* `SliceGapStrictForO A` 只给**指数时间**见证（第 2 节 + `not_oconfigCount_poly`），
  单独**不足以**给出切片 ∈ `P^A`；所以切片那一格直接作为前提 `hSliceP`。
* `hPS` 保留是为了与 `bgs_collapse_of_pspace_and_slice` 同形（`hSliceP` 到手后它用不到）。 -/
theorem bgs_collapse_of_pspace_and_sliceO (A : List Bool → Bool)
    (_hPS : PSPACE ⊆ OracleP A)
    (hSliceP : ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang A j q ∈ OracleP A) :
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
      exact hSliceP j q

/-- 合成版：`PSPACE ⊆ P^A` + 每个切片都有**多项式时间**见证（4 条前提齐全）⇒ 坍缩。
这是「真接上了」的形状；缺口 = 逐切片的 `hTime`，见 `not_oconfigCount_poly`。 -/
theorem bgs_collapse_of_pspace_and_sliceO_of_time (A : List Bool → Bool)
    (hPS : PSPACE ⊆ OracleP A)
    (hW : ∀ (j : ℕ) (q : ℕ[X]), ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ) (p : ℕ[X]),
      (∀ n : ℕ, configCount k m (n ^ d + d) ≤ p.eval n) ∧
      (∀ x : List Bool, OAcceptsInSpace M A x (x.length ^ d + d)
        (configCount k m (x.length ^ d + d)) ↔ x ∈ oracleSliceLang A j q) ∧
      (∀ x : List Bool, ∀ t ≤ configCount k m (x.length ^ d + d),
        (M.orun A t (M.oinit x)).cfg.space ≤ x.length ^ d + d) ∧
      (∀ x : List Bool,
        M.toTM.halted (M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg)) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' := by
  refine bgs_collapse_of_pspace_and_sliceO A hPS (fun j q => ?_)
  obtain ⟨k, m, M, d, p, hT, hA, hS, hH⟩ := hW j q
  exact slice_mem_oracleP_of_witness A j q M d p hT hA hS hH

end PvsNP
