/-
S2-N131 · 修 D13：给自然证明屏障一个**可满足**的前提

## 这份文件在做什么（读之前先看这 20 行）

D13（`SecureDagUnsat.lean`）机检了：`SecureAgainstSmallDag C c n₀` 在 `c ≥ 1` 且某一层
`m ≥ max n₀ 1` 有见证 `h ∉ C m` 时**不可满足**。原因只有一条：

> 单点求值测试 `S := {f | f a = true}` 的 DAG 规模是 1、密度恰 `1/2`，
> 而 `advPoint S h = 1/2` **对一切 h 成立**（点质量 vs 均匀，单比特边际必然差 `1/2`）。

于是界 `(1/2)·2^(-c·m) ≤ 1/4 < 1/2` 被一举打穿，26 条屏障头条全是空定理。

**这不是 RR 的问题，是「点 vs 均匀」这个口径的问题。** 真正的 RR 里被区分的是
「伪随机生成器的输出分布」和「真均匀」，不是某个固定函数 h 和均匀。任何固定 h
的单比特边际都只有 0 或 1，不可能是 `≈ 1/2`，所以「所有小测试都区分不出 h 和均匀」
永远不可能成立 —— 这个前提天生没有模型。本文件修的就是这个前提。

## 三条候选口径，先摆判断（本文件逐一机检）

记 `p(S) := PrFunSet S`（`S` 在全部 `BoolFn m` 上的均匀比例），
`p := p(C m)`。

**(P) 概率化** —— 把「∀ h ∉ C m」换成「对 h ← uniform(C m) 求期望」：

    ∀ m ≥ n₀, ∀ S 小, ∀ (C m 非空),  (1/|C m|) Σ_{h ∈ C m} advPoint S h ≤ (1/2)·2^(-c·m)

**判：死。** 单点测试的每一项都恰是 `1/2`，所以期望恰是 `1/2`，与 h 无关
（§3 `avgAdv_projSet`、`probSecureDag_false`）。只要某层 `m ≥ max n₀ 1` 的 `C m` 非空、
`c ≥ 1`，就 `1/2 > (1/2)·2^(-c·m)`。**只改量化对象、不改界，照样不可满足**——卡上
§4 提醒的正是这一点，这里把它证成定理。要让它可满足只能把界抬到 `≥ 1/2`（因为
`advPoint ≤ 1`），那就变成恒真，没有内容。故 (P) 不是修复。

**(Q) 密度浮动** —— 界随测试密度走，取 `δ(S) := |p(S) - 1/2|`：

    ∀ S 小, ∀ h ∉ C m,  advPoint S h ≤ 1/2 - |p(S) - 1/2|   （即 ≤ min(p(S), 1 - p(S))）

**判：空。** 由 §4 的二分引理（`densitySecureDag_dichotomy`），任何见证 `h ∉ C m` 都被迫
「在一切密度 > 1/2 的小测试里、不在一切密度 < 1/2 的小测试里」。取
`S₁ := {f | f a ∧ f b}`（密度 1/4）与 `S₂ := {f | f a ∨ f b}`（密度 3/4），对三个互不相同的
点 `a,b,c` 会逼出 `h a ≠ h b`、`h a ≠ h c`、`h b ≠ h c` 的矛盾（`m ≥ 3`；两个测试的 DAG
规模都是 3，还需要尺寸预算 `2^(c·m) ≥ 3`）。换言之 (Q) 只剩「该层没有见证」一种模型，
和 D13 一样空。（本文件把二分引理机检了；构造 S₁/S₂ 的 DAG 不在本文件范围，故这一段
是论证 + 机检的中间结论，不冒充完整机检。）

**(R) 只对 `S = C m` 要求** —— `∀ h ∉ C m, advPoint (C m) h ≤ (1/2)·2^(-c·m)`。

**判：可满足，但纯测度、无电路内容。** `advPoint (C m) h = p` 对 `h ∉ C m` 成立
（点质量为 0），再配 largeness 的 `p ≥ 2^(-c·m)` 就得到 `2^(-c·m) ≤ p ≤ (1/2)·2^(-c·m)`，
于是 `C m = univ`。证出来只有「大层必须是全集」，**小电路从未进入**——和 D13 §5
同一个结论、更弱的前提，不算新内容。

**(S) 本文件选的修复：分布化（「C 这一层对小测试像均匀」）。**

    ∀ S 小, ∀ (C m 非空),
      |p(S ∩ C m) - p(S)·p(C m)| ≤ (1/2)·2^(-c·m)·p(C m)

除以 `p(C m) > 0` 就是 `|Pr(S | C m) - Pr(S)| ≤ (1/2)·2^(-c·m)`：
**`C m` 上的条件均匀分布，对所有小测试都与全局均匀不可区分。** 这是把 D13 里
「点 vs 均匀」换成「`C m` 的条件分布 vs 均匀」——单点测试不再是反例（§6
`indistSmallDag_bit_marginal` 机检：单比特边际被压在 `1/2 ± (1/2)·2^(-c·m)` 内）。

* **可满足**（§5）：`C := fun _ => univ`、`c = 1`、`n₀ = 0` 就是一个模型
  （`repair_satisfiable`），而且它与 largeness 相容（`repair_satisfiable_large`）。
  `C = ∅` 也是模型（`indistSmallDag_empty`）。注意这两者都没有见证——(S) 和 D13 的
  假设一样，只在「该层非空」时才说话，但 (S) 在非空层上是**有模型**的，D13 不是。
* **有内容**（§6）：`小 DAG 判定器 + (S)` 逼出该层「几乎全是函数」：

      p(C m) ≥ 1 - (1/2)·2^(-c·m)，
      即补集大小 ≤ (1/2)·2^(-c·m)·2^(2^m)（`indistSmallDag_implies_nearly_all` / `_codensity`）。

  这才是 RR 的形状：**性质自己的小电路一跑，就把「`C m` 上的均匀」和「全局均匀」
  分开了（接受率 1 vs p ≥ 1 - ε）**，所以满足 (S) 的性质只能排除指数薄的一层函数；
  小电路 `hsmall` 在证明里被真正消费，且**不需要 largeness**（结论本身就是密度下界）。

## 诚实的边界（必须写清）

* **这修的是前提，不是推翻 RR。** RR 的屏障方向（「自然性质 ⇒ 无 PRF」）本文件
  没有、也无法证：库里没有 PRF 的形式化。本文件只证明 RR 的组合内核：
  largeness + 小判定器 + 分布化不可区分 ⇒ 该层平凡（几乎全函数）。
* 旧文件里 `hsize` 进了 `natural_barrier_secure_dag` 的证明，但在 (S) 里它只是
  「`S := C m` 满足 `TestSmallDag`」这一条实例化；**(S) 不声称推出了 RR 的
  「小电路 ⇒ 可区分」的完整版本**，只证出「该层接受率 ≥ 1 - ε」这一具体分离。
* (S) 仍允许「几乎全函数但排除极少函数」的性质存在，因此**不能**直接推出
  「有用性质不存在」；这是 (S) 弱于空前提的代价，也是它可满足的原因。

零 sorry / 零 admit / 零新公理；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.SecureDagUnsat

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace PvsNP.Natural

open Classical
open PvsNP.DagModel

/-! ## §1 `PrFunSet` 的基本算术（`PrFunSet` 与 `PrU` 逐字同源） -/

theorem PrFunSet_nonneg {m : ℕ} (S : Set (BoolFn m)) : 0 ≤ PrFunSet S := by
  unfold PrFunSet
  positivity

theorem PrFunSet_le_one {m : ℕ} (S : Set (BoolFn m)) : PrFunSet S ≤ 1 := by
  unfold PrFunSet
  have hle : (Finset.univ.filter (· ∈ S)).card ≤ 2 ^ (2 ^ m) := by
    calc (Finset.univ.filter (· ∈ S)).card
        ≤ (Finset.univ : Finset (BoolFn m)).card := Finset.card_filter_le _ _
      _ = Fintype.card (BoolFn m) := Finset.card_univ
      _ = 2 ^ (2 ^ m) := by simp [BoolFn]
  have hden : (0 : ℚ) < 2 ^ (2 ^ m) := by positivity
  rw [div_le_one hden]
  exact_mod_cast hle

theorem PrFunSet_univ {m : ℕ} : PrFunSet (Set.univ : Set (BoolFn m)) = 1 := by
  unfold PrFunSet
  simp [BoolFn]

theorem PrFunSet_pos {m : ℕ} {S : Set (BoolFn m)}
    (hne : (Finset.univ.filter (· ∈ S)).Nonempty) : 0 < PrFunSet S := by
  unfold PrFunSet
  have hpos : 0 < (Finset.univ.filter (· ∈ S)).card := Finset.card_pos.mpr hne
  exact div_pos (by exact_mod_cast hpos) (by positivity)

theorem PrPoint_one_of_mem {m : ℕ} {h : BoolFn m} {S : Set (BoolFn m)} (hmem : h ∈ S) :
    PrPoint h S = 1 := by
  unfold PrPoint
  rw [ite_eq_left hmem]

/-! ## §2 `advPoint` 的两条常用展开

`h ∉ S` 时 `advPoint S h = p(S)`；`h ∈ S` 时 `advPoint S h = 1 - p(S)`。 -/

theorem advPoint_of_not_mem {m : ℕ} {S : Set (BoolFn m)} {h : BoolFn m} (hout : h ∉ S) :
    advPoint S h = PrFunSet S := by
  unfold advPoint
  rw [PrPoint_zero_of_not_mem hout, sub_zero, abs_of_nonneg (PrFunSet_nonneg S)]

theorem advPoint_of_mem {m : ℕ} {S : Set (BoolFn m)} {h : BoolFn m} (hmem : h ∈ S) :
    advPoint S h = 1 - PrFunSet S := by
  unfold advPoint
  rw [PrPoint_one_of_mem hmem]
  rw [abs_of_nonpos (by linarith [PrFunSet_le_one S])]
  ring

/-! ## §3 口径 (P)：概率化 —— 单点测试的期望恰是 `1/2`，故可满足性失败

「对 h ← uniform(C m) 求期望」不改变单点测试每一项的值（恒 `1/2`），
所以只要 `C m` 非空、`c·m ≥ 1`，期望就严格大于界 `(1/2)·2^(-c·m)`。 -/

/-- 在有限函数集 `T` 上对 `advPoint S ·` 求平均。`T` 为空时无定义（本文件只在非空时用）。 -/
noncomputable def avgAdv {m : ℕ} (T : Finset (BoolFn m)) (S : Set (BoolFn m)) : ℚ :=
  (T.sum (fun h => advPoint S h)) / T.card

theorem sum_advPoint_projSet {m : ℕ} (a : Fin m → Bool) (T : Finset (BoolFn m)) :
    T.sum (fun h => advPoint (projSet a) h) = T.card * (1 / 2) := by
  classical
  simp [advPoint_projSet]

/-- **单点测试在概率化口径下的期望恰为 `1/2`**（与 `C m` 的形状无关，只要非空）。 -/
theorem avgAdv_projSet {m : ℕ} (a : Fin m → Bool) {T : Finset (BoolFn m)} (hT : T.Nonempty) :
    avgAdv T (projSet a) = 1 / 2 := by
  classical
  unfold avgAdv
  rw [sum_advPoint_projSet]
  have hc : (T.card : ℚ) ≠ 0 := by
    have hpos : 0 < T.card := Finset.card_pos.mpr hT
    exact_mod_cast ne_of_gt hpos
  rw [div_eq_iff hc]
  ring

/-- **(P) 的形式化口径**：对小测试的期望优势 `≤ (1/2)·2^(-c·m)`。 -/
noncomputable def ProbSecureDag (C : Property) (c n₀ : ℕ) : Prop :=
  ∀ m ≥ n₀, ∀ S : Set (BoolFn m), TestSmallDag S (2 ^ (c * m)) →
    ∀ (_ : (Finset.univ.filter (· ∈ C m)).Nonempty),
      avgAdv (Finset.univ.filter (· ∈ C m)) S ≤ (1 / 2) * (1 / 2 ^ (c * m))

/-- `c ≥ 1`、`m ≥ 1` 时 `(1/2)·2^(-c·m) ≤ 1/4`。 -/
theorem half_pow_le_quarter {c m : ℕ} (hc : 0 < c) (hm : 1 ≤ m) :
    (1 / 2 : ℚ) * (1 / 2 ^ (c * m)) ≤ 1 / 4 := by
  have hcm : c * m ≠ 0 := by positivity
  have h2nat : 2 ≤ 2 ^ (c * m) := Nat.succ_le_of_lt (Nat.one_lt_two_pow hcm)
  have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (c * m) := by exact_mod_cast h2nat
  have hinv : (1 : ℚ) / 2 ^ (c * m) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h2
  have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℚ) ≤ 1 / 2)
  linarith

/-- **(P) 不可满足**（只要某层 `m ≥ max n₀ 1` 的 `C m` 非空且 `c ≥ 1`）。

注意：这里**不需要见证 `h ∉ C m`**，只需要 `C m` 非空——比 D13 的门槛更低，
因为单点测试的优势对 `C m` 内外的 h 都恒为 `1/2`。 -/
theorem probSecureDag_false {C : Property} {c n₀ : ℕ} (hc : 0 < c) {m : ℕ}
    (hm : n₀ ≤ m) (hm1 : 1 ≤ m) (hne : (Finset.univ.filter (· ∈ C m)).Nonempty) :
    ¬ ProbSecureDag C c n₀ := by
  intro hP
  have hsmall : TestSmallDag (projSet (fun _ => false)) (2 ^ (c * m)) :=
    testSmallDag_projSet (m := m) (fun _ => false) Nat.one_le_two_pow
  have hb := hP m hm (projSet (fun _ => false)) hsmall hne
  rw [avgAdv_projSet _ hne] at hb
  have hq := half_pow_le_quarter hc hm1
  linarith

/-- **(R) 的机检结论**（记录它为什么被弃）：只对 `S = C m` 要求 `advPoint (C m) h ≤ ε`，
配上 largeness 的 `p ≥ 2^(-c·m)`，就逼出 `C m = univ`——纯测度、小电路从未进入。
（这是 D13 §5 同一结论的更弱前提版，故不算新内容。） -/
theorem selfTestSecure_forces_univ {C : Property} {c n₀ m : ℕ} (hm : n₀ ≤ m)
    (hL : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m))
    (hR : ∀ h : BoolFn m, h ∉ C m → advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m))) :
    C m = Set.univ := by
  by_contra hne
  have hsub : ¬ (Set.univ ⊆ C m) :=
    fun hs => hne (Set.eq_univ_iff_forall.2 fun x => hs (Set.mem_univ x))
  obtain ⟨h, -, hout⟩ := Set.not_subset.1 hsub
  have hlow : (1 : ℚ) / 2 ^ (c * m) ≤ PrFunSet (C m) := by
    have hE : (0 : ℚ) < 2 ^ (c * m) := by positivity
    have hD : (0 : ℚ) < 2 ^ (2 ^ m) := by positivity
    have hQ : ((2 : ℚ) ^ (2 ^ m))
        ≤ ((Finset.univ.filter (· ∈ C m)).card : ℚ) * (2 : ℚ) ^ (c * m) :=
      by exact_mod_cast hL
    unfold PrFunSet
    rw [div_le_div_iff₀ hE hD]
    simpa using hQ
  have hle := hR h hout
  rw [advPoint_of_not_mem hout] at hle
  have hpos : (0 : ℚ) < 1 / 2 ^ (c * m) := by positivity
  linarith

/-! ## §4′ 口径 (Q)：密度浮动 —— 二分引理（见证被密度逼到「恰好交界」）

界取 `1/2 - |p(S) - 1/2| = min(p(S), 1 - p(S))`。它把任何见证 `h ∉ C m` 逼成：
密度 > 1/2 的小测试必须收 h，密度 < 1/2 的小测试必须不收 h。两者对
「`f a ∧ f b`（密度 1/4）」与「`f a ∨ f b`（密度 3/4）」同时成立时，
在 `m ≥ 3` 上矛盾（需要这两个测试的 DAG 规模 3 ≤ `2^(c·m)`）。 -/

/-- **(Q) 的形式化口径**：界随测试密度浮动。 -/
def DensitySecureDag (C : Property) (c n₀ : ℕ) : Prop :=
  ∀ m ≥ n₀, ∀ S : Set (BoolFn m), TestSmallDag S (2 ^ (c * m)) →
    ∀ h : BoolFn m, h ∉ C m →
      advPoint S h ≤ (1 / 2) - |PrFunSet S - 1 / 2|

/-- **(Q) 的二分引理**（纯代数，机检）：见证 `h ∉ C m` 在小测试上的成员资格
完全由该测试的密度是 `> 1/2` 还是 `< 1/2` 决定。 -/
theorem densitySecureDag_dichotomy {C : Property} {c n₀ : ℕ}
    (hD : DensitySecureDag C c n₀) {m : ℕ} (hm : n₀ ≤ m)
    {S : Set (BoolFn m)} (hS : TestSmallDag S (2 ^ (c * m)))
    {h : BoolFn m} (hout : h ∉ C m) :
    ((1 / 2 : ℚ) < PrFunSet S → h ∈ S) ∧ (PrFunSet S < 1 / 2 → h ∉ S) := by
  have hb := hD m hm S hS h hout
  have hnn : (0 : ℚ) ≤ |PrFunSet S - 1 / 2| := abs_nonneg _
  constructor
  · intro hp
    by_contra hh
    rw [advPoint_of_not_mem hh] at hb
    linarith
  · intro hp
    by_contra hh
    rw [advPoint_of_mem hh] at hb
    linarith

/-! ## §5 口径 (S)：分布化 —— 定义与可满足性

`(S)` 说：`C m` 上的条件均匀分布，对所有小测试都与全局均匀 `ε`-不可区分
（`ε = (1/2)·2^(-c·m)`）。这是把「点 vs 均匀」换成「`C` 上的分布 vs 均匀」。 -/

/-- **(S) 的形式化口径**（本文件采用的修复）。

`hne` 处理 `C m = ∅`（空集上的条件分布无定义）：空层上前提真空成立。 -/
noncomputable def IndistSmallDag (C : Property) (c n₀ : ℕ) : Prop :=
  ∀ m ≥ n₀, ∀ S : Set (BoolFn m), TestSmallDag S (2 ^ (c * m)) →
    ∀ (_ : (Finset.univ.filter (· ∈ C m)).Nonempty),
      |PrFunSet (S ∩ C m) - PrFunSet S * PrFunSet (C m)|
        ≤ (1 / 2) * (1 / 2 ^ (c * m)) * PrFunSet (C m)

/-- **`C ≡ univ` 是 (S) 的模型**：`S ∩ univ = S`、`p(univ) = 1`，左边恒 0。 -/
theorem indistSmallDag_univ (c n₀ : ℕ) :
    IndistSmallDag (fun _ => (Set.univ : Set (BoolFn _))) c n₀ := by
  intro m _ S _ _
  have h1 : S ∩ (Set.univ : Set (BoolFn m)) = S := Set.inter_univ S
  have h2 : PrFunSet (Set.univ : Set (BoolFn m)) = 1 := PrFunSet_univ
  rw [h1, h2, mul_one, sub_self, abs_zero]
  positivity

/-- **`C ≡ ∅` 也是 (S) 的模型**（空层前提真空）。 -/
theorem indistSmallDag_empty (c n₀ : ℕ) :
    IndistSmallDag (fun _ => (∅ : Set (BoolFn _))) c n₀ := by
  intro m _ _ _ hne
  simp at hne

/-- **② 可满足性**（卡上要求的形状）：`∃ C c n₀, (S) C c n₀`。

见证：`C ≡ univ`、`c = 1`、`n₀ = 0`——与 D13 不可满足的区间 `c ≥ 1` 重叠；
`C ≡ univ` 没有见证，这正是它与 largeness 相容的原因（`repair_satisfiable_large`）。 -/
theorem repair_satisfiable : ∃ (C : Property) (c n₀ : ℕ), IndistSmallDag C c n₀ :=
  ⟨fun _ => Set.univ, 1, 0, indistSmallDag_univ 1 0⟩

/-- **可满足性 + largeness 相容**：修复后的前提不是「只有小性质能满足」的假修复。
（`large_univ` 已由 `NaturalProofs.lean` 提供。） -/
theorem repair_satisfiable_large :
    ∃ (C : Property) (c n₀ : ℕ), IndistSmallDag C c n₀ ∧ Large C :=
  ⟨fun _ => Set.univ, 1, 0, indistSmallDag_univ 1 0, large_univ⟩

/-! ## §6 口径 (S) 的内容：小判定器 ⇒ 该层「几乎全是函数」

`S := C m` 代入 (S)（这里 `hsmall` 被真正消费，这是 D13 缺的一步）：
`p - p² = p(1-p) ≤ ε·p`，除以 `p > 0` 得 `p ≥ 1 - ε`。**不需要 largeness。** -/

/-- **③ 内容主定理**：小 DAG 判定器 + (S) ⇒ 该层密度 `≥ 1 - ε`。

与 D13 的区别：**不假设见证**（结论是密度下界，不是 False），小电路 `hsmall`
进入证明，证明走「`S := C m` 自身的接受率」而不是单点求值；也不假设 largeness。 -/
theorem indistSmallDag_implies_nearly_all {C : Property} {c n₀ : ℕ}
    (hI : IndistSmallDag C c n₀) {m : ℕ} (hm : n₀ ≤ m)
    (hsmall : TestSmallDag (C m) (2 ^ (c * m)))
    (hne : (Finset.univ.filter (· ∈ C m)).Nonempty) :
    1 - (1 / 2) * (1 / 2 ^ (c * m)) ≤ PrFunSet (C m) := by
  classical
  have hb := hI m hm (C m) hsmall hne
  rw [Set.inter_self] at hb
  have hp0 : 0 ≤ PrFunSet (C m) := PrFunSet_nonneg (C m)
  have hp1 : PrFunSet (C m) ≤ 1 := PrFunSet_le_one (C m)
  have hnn : 0 ≤ PrFunSet (C m) - PrFunSet (C m) * PrFunSet (C m) := by nlinarith
  have habs : |PrFunSet (C m) - PrFunSet (C m) * PrFunSet (C m)|
      = PrFunSet (C m) * (1 - PrFunSet (C m)) := by
    rw [abs_of_nonneg hnn]
    ring
  rw [habs] at hb
  have hb' : (1 - PrFunSet (C m)) * PrFunSet (C m)
      ≤ ((1 / 2) * (1 / 2 ^ (c * m))) * PrFunSet (C m) := by
    calc (1 - PrFunSet (C m)) * PrFunSet (C m)
        = PrFunSet (C m) * (1 - PrFunSet (C m)) := by ring
      _ ≤ ((1 / 2) * (1 / 2 ^ (c * m))) * PrFunSet (C m) := hb
  have hle : 1 - PrFunSet (C m) ≤ (1 / 2) * (1 / 2 ^ (c * m)) :=
    le_of_mul_le_mul_right hb' (PrFunSet_pos hne)
  linarith

/-- **内容的计数版**：该层补集不超过 `ε · 2^(2^m)` 个函数。 -/
theorem indistSmallDag_implies_codensity {C : Property} {c n₀ : ℕ}
    (hI : IndistSmallDag C c n₀) {m : ℕ} (hm : n₀ ≤ m)
    (hsmall : TestSmallDag (C m) (2 ^ (c * m)))
    (hne : (Finset.univ.filter (· ∈ C m)).Nonempty) :
    ((2 : ℚ) ^ (2 ^ m)) - ((Finset.univ.filter (· ∈ C m)).card : ℚ)
      ≤ (1 / 2) * (1 / 2 ^ (c * m)) * ((2 : ℚ) ^ (2 ^ m)) := by
  have h := indistSmallDag_implies_nearly_all hI hm hsmall hne
  have hD : (0 : ℚ) < (2 : ℚ) ^ (2 ^ m) := by positivity
  have hp : PrFunSet (C m)
      = ((Finset.univ.filter (· ∈ C m)).card : ℚ) / (2 : ℚ) ^ (2 ^ m) := rfl
  rw [hp] at h
  have h' : (1 - (1 / 2) * (1 / 2 ^ (c * m))) * (2 : ℚ) ^ (2 ^ m)
      ≤ ((Finset.univ.filter (· ∈ C m)).card : ℚ) := (le_div_iff₀ hD).mp h
  linarith

/-- **单点测试不再是否证者**：在 (S) 下，任何单比特测试在 `C m` 上的接受率
被压在 `1/2 ± ε` 内（对比 D13：旧口径下它恒为 `1/2`，一击打穿界）。 -/
theorem indistSmallDag_bit_marginal {C : Property} {c n₀ : ℕ}
    (hI : IndistSmallDag C c n₀) {m : ℕ} (hm : n₀ ≤ m) (a : Fin m → Bool)
    (hne : (Finset.univ.filter (· ∈ C m)).Nonempty) :
    |PrFunSet (projSet a ∩ C m) - (1 / 2) * PrFunSet (C m)|
      ≤ (1 / 2) * (1 / 2 ^ (c * m)) * PrFunSet (C m) := by
  have hb := hI m hm (projSet a)
    (testSmallDag_projSet (m := m) a (Nat.one_le_two_pow (n := c * m))) hne
  rwa [PrFunSet_projSet] at hb

/-! ## 公理审计 -/

#print axioms PvsNP.Natural.PrFunSet_le_one
#print axioms PvsNP.Natural.advPoint_of_mem
#print axioms PvsNP.Natural.avgAdv_projSet
#print axioms PvsNP.Natural.probSecureDag_false
#print axioms PvsNP.Natural.selfTestSecure_forces_univ
#print axioms PvsNP.Natural.densitySecureDag_dichotomy
#print axioms PvsNP.Natural.repair_satisfiable
#print axioms PvsNP.Natural.repair_satisfiable_large
#print axioms PvsNP.Natural.indistSmallDag_implies_nearly_all
#print axioms PvsNP.Natural.indistSmallDag_implies_codensity
#print axioms PvsNP.Natural.indistSmallDag_bit_marginal

end PvsNP.Natural
