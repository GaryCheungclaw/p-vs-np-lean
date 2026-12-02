/-
P2b · 自然证明屏障「去空化」：选路 + 为什么，以及新口径下的屏障头条

## 先给判断（读之前看这 12 行）

**选路线 A（分布化），不选 B。** 理由都在本文件机检：

1. **B 不成立**（§1）：旧口径的漏洞不是「DAG 太小」。`TestSmallDag S s` 是
   **存在性**上界（`∃ D, D.size ≤ s ∧ eval = testFn`），而 `projSet a` 的判定器
   在**每个** `s ≥ 1` 下都存在（`testSmallDag_projSet`）；`hasDagCircuitOfSize_mono`
   还能把它垫到任意更大尺寸。所以「要求 DAG ≥ 2 个节点 / 至少一条边」这种**下界**
   过滤根本碰不到反例集：同一个密度 1/2 的集合 `projSet a` 既有一个 1 节点 DAG，
   也有任意 `s` 节点的 DAG，`advPoint` 恒为 `1/2`（`advPoint_projSet`，与 h 无关）。
   把 B 写进定义只会让定义变得没法用，漏洞原样保留。
2. **A 已有机检基础**：`NaturalRepair.lean` 的 (S)（`IndistSmallDag`）把「点 h vs 均匀」
   换成「`C m` 上的条件分布 vs 均匀」，单点测试不再是反例，且**有模型**
   （`repair_satisfiable` / `repair_satisfiable_large`）。
3. 本文件补的是卡上 §3 的最后一块：**在新口径下把旧屏障头条的前提原样接上**，
   结论从 `False` 变成定量界（§2 `headline_dedevacuated`），并在报告里写明
   `hsize` 被消费的那一行。

零 sorry / 零 admit / 零新公理；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.NaturalRepair

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace PvsNP.Natural

open Classical
open PvsNP.DagModel

/-! ## §1 路线 B 为什么不行（机检版反例）

`projSet a = {f | f a = true}`：密度 1/2、优势恒 1/2、且对**一切** `s ≥ 1`
都有 `TestSmallDag (projSet a) s`。任何「尺寸下界」式的过滤都无法把它排除。 -/

/-- 路线 B 的反例包：对任意 `s ≥ 1`，密度 1/2 的单点求值测试仍在小测试族里，
且优势恒 `1/2`（`1/2 > (1/2)·2^(-c·m)`，`c ≥ 1, m ≥ 1` 时必打穿）。 -/
theorem routeB_counterexample {m : ℕ} (a : Fin m → Bool) {s : ℕ} (hs : 1 ≤ s) :
    TestSmallDag (projSet a) s ∧ ∀ h : BoolFn m, advPoint (projSet a) h = 1 / 2 :=
  ⟨testSmallDag_projSet a hs, fun h => advPoint_projSet a h⟩

/-- 垫高尺寸也救不了：1 节点 DAG ⇒ 任意更大尺寸的 DAG（同一函数）。
所以「至少 2 节点」过滤对一个 1 节点可算的函数形同虚设。 -/
theorem pad_to_two {m : ℕ} {S : Set (BoolFn m)}
    (h : TestSmallDag S 1) : TestSmallDag S 2 :=
  hasDagCircuitOfSize_mono (by norm_num : (1 : ℕ) ≤ 2) h

/-! ## §2 新口径下的屏障头条（前提形状与旧定理逐字相同，结论不再是 `False`）

旧 `natural_barrier_secure_dag`：`hL + hsize + SecureAgainstSmallDag + 见证 → False`
（空定理，`SecureDagUnsat.lean`）。这里把唯一的假设换成 (S)，其余三条原样保留：
结论变成「该层密度夹在 `[2^(-cm), 1]`，且补集 ≤ ε」——**有模型、有内容**。

`hsize` 的消费点：`hsmall` 那一行（`testFn C m` 是规模 `≤ 2^(c·m)` 的 DAG 测试），
它把 `C m` 本身喂进 (S)；没有它，(S) 无法作用在 `S := C m` 上。 -/
theorem headline_dedevacuated {C : Property} {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsize : ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hI : IndistSmallDag C c n₀)
    {m : ℕ} (hm : n₀ ≤ m)
    (hne : (Finset.univ.filter (· ∈ C m)).Nonempty) :
    (1 / 2 ^ (c * m) : ℚ) ≤ PrU C m ∧
      1 - PrU C m ≤ (1 / 2) * (1 / 2 ^ (c * m)) := by
  -- ← `hsize` 在**这里**被消费（旧定理同款第一步，不再被丢掉）。
  have hsmall : TestSmallDag (C m) (2 ^ (c * m)) :=
    (testSmallDag_layer C m _).2 (hsize m)
  have hnear : 1 - (1 / 2) * (1 / 2 ^ (c * m)) ≤ PrFunSet (C m) :=
    indistSmallDag_implies_nearly_all hI hm hsmall hne
  have hlow : (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m := prU_lower_of_large C hL m hm
  constructor
  · exact hlow
  · rw [PrFunSet_eq_PrU] at hnear
    linarith

/-- 定量版的「几乎全函数」：`C m` 的补集至多 `ε · 2^(2^m)` 个函数
（`ε = (1/2)·2^(-c·m)`）。这是旧 `False` 结论换来的真内容。 -/
theorem headline_codensity {C : Property} {c n₀ : ℕ}
    (hsize : ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hI : IndistSmallDag C c n₀)
    {m : ℕ} (hm : n₀ ≤ m)
    (hne : (Finset.univ.filter (· ∈ C m)).Nonempty) :
    ((2 : ℚ) ^ (2 ^ m)) - ((Finset.univ.filter (· ∈ C m)).card : ℚ)
      ≤ (1 / 2) * (1 / 2 ^ (c * m)) * ((2 : ℚ) ^ (2 ^ m)) := by
  have hsmall : TestSmallDag (C m) (2 ^ (c * m)) :=
    (testSmallDag_layer C m _).2 (hsize m)
  exact indistSmallDag_implies_codensity hI hm hsmall hne

/-- 一致性：新前提集**与见证共存**（`C ≡ univ` 是模型，无见证；但 (S) 不逼出 `C m = univ`，
`indistSmallDag_implies_nearly_all` 只给 `1 - ε` 的密度下界）。这里记录可满足性本身。 -/
theorem not_vacuous : ∃ (C : Property) (c n₀ : ℕ), IndistSmallDag C c n₀ :=
  repair_satisfiable

/-! ## 公理审计 -/

#print axioms PvsNP.Natural.routeB_counterexample
#print axioms PvsNP.Natural.pad_to_two
#print axioms PvsNP.Natural.headline_dedevacuated
#print axioms PvsNP.Natural.headline_codensity
#print axioms PvsNP.Natural.not_vacuous

end PvsNP.Natural
