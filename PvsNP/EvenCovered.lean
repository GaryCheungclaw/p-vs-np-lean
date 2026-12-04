/-
  PvsNP/EvenCovered.lean — §WWW1 文档里那句「必要条件」变成定理

  `Width3Capacity{,5,6,7}.lean` 里的 `Definable3_n A` 说：
  「区间内每个不在 `A` 的点都被某条 codim ≤3 子立方隔开」。
  配上 `A ⊆ OddSet_n`（`A` 全是奇重量点），立刻得到一句单向必要条件：

      **每个偶重量点都被覆盖。**

  理由一句话：偶点不属于全奇的 `A`，所以它在 `A` 之外，而 `A` 之外的点全被覆盖。

  ⚠️ 方向：只证 `Definable ⇒ 偶点全被覆盖`。反向是**假的**
  （反例：`A` 取全体奇点，则偶点可以随便覆盖，而奇点全不在 `A` 外、无需被覆盖；
  更直接的：`Definable` 还要求「`A` 之外的奇点」也被覆盖，这一条不被偶点条件蕴含）。

  内容：
  * §1 四个具体版本（n = 4/5/6/7），直接落在**已有定义**上：
      `even_covered_of_definable`（n=4，即 `Width3Capacity.lean` 的 `Definable3`）、
      `even_covered_of_definable_n5 / _n6 / _n7`；
  * §2 一般 `n` 版本：`Definable3` 一族在仓库里是逐 n 手写的（`OddSet`、`Subcubes5`…
    没有统一的 `n` 参数定义），所以这里把**同一套定义按 n 参数化**写成
    `bitN / weightN / SubcubesN / CoveredN / Definable3N`，给出一般 `n` 的
    `even_covered_of_definableN`，并附上与 n=4 旧定义的兼容等式（`rfl` 级）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import PvsNP.Width3Capacity
import PvsNP.Width3Capacity5
import PvsNP.Width3Capacity6
import PvsNP.Width3Capacity7

namespace PvsNP.EvenCovered

set_option linter.unusedVariables false

/-! ## §1 具体版本（n = 4, 5, 6, 7），落在已有定义上 -/

/-- n = 4：`Definable3` + `A ⊆ OddSet` ⇒ 每个偶重量点被覆盖。 -/
theorem even_covered_of_definable (A : Finset Nat)
    (hA : A ⊆ PvsNP.Width3Capacity.OddSet)
    (hdef : PvsNP.Width3Capacity.Definable3 A) :
    ∀ x ∈ Finset.range 16, PvsNP.Width3Capacity.w4 x % 2 = 0 →
      PvsNP.Width3Capacity.Covered A x := by
  intro x hx hxEven
  have hxA : x ∉ A := by
    intro h
    have hodd : PvsNP.Width3Capacity.w4 x % 2 = 1 :=
      (PvsNP.Width3Capacity.mem_OddSet.mp (hA h)).2
    omega
  exact hdef x hx hxA

/-- n = 5。 -/
theorem even_covered_of_definable_n5 (A : Finset Nat)
    (hA : A ⊆ PvsNP.Width3Capacity5.OddSet5)
    (hdef : PvsNP.Width3Capacity5.Definable3_5 A) :
    ∀ x ∈ Finset.range 32, PvsNP.Width3Capacity5.w5 x % 2 = 0 →
      PvsNP.Width3Capacity5.Covered A x := by
  intro x hx hxEven
  have hxA : x ∉ A := by
    intro h
    have hodd : PvsNP.Width3Capacity5.w5 x % 2 = 1 :=
      (PvsNP.Width3Capacity5.mem_OddSet5.mp (hA h)).2
    omega
  exact hdef x hx hxA

/-- n = 6。 -/
theorem even_covered_of_definable_n6 (A : Finset Nat)
    (hA : A ⊆ PvsNP.Width3Capacity6.OddSet6)
    (hdef : PvsNP.Width3Capacity6.Definable3_6 A) :
    ∀ x ∈ Finset.range 64, PvsNP.Width3Capacity6.w6 x % 2 = 0 →
      PvsNP.Width3Capacity6.Covered A x := by
  intro x hx hxEven
  have hxA : x ∉ A := by
    intro h
    have hodd : PvsNP.Width3Capacity6.w6 x % 2 = 1 :=
      (PvsNP.Width3Capacity6.mem_OddSet6.mp (hA h)).2
    omega
  exact hdef x hx hxA

/-- n = 7。 -/
theorem even_covered_of_definable_n7 (A : Finset Nat)
    (hA : A ⊆ PvsNP.Width3Capacity7.OddSet7)
    (hdef : PvsNP.Width3Capacity7.Definable3_7 A) :
    ∀ x ∈ Finset.range 128, PvsNP.Width3Capacity7.w7 x % 2 = 0 →
      PvsNP.Width3Capacity7.Covered A x := by
  intro x hx hxEven
  have hxA : x ∉ A := by
    intro h
    have hodd : PvsNP.Width3Capacity7.w7 x % 2 = 1 :=
      (PvsNP.Width3Capacity7.mem_OddSet7.mp (hA h)).2
    omega
  exact hdef x hx hxA

/-! ## §2 一般 n（把同一套定义按 n 参数化） -/

/-- 第 `i` 位。 -/
def bitN (k i : Nat) : Nat := (k / 2 ^ i) % 2

/-- `n` 位重量。 -/
def weightN (n k : Nat) : Nat := ∑ i ∈ Finset.range n, bitN k i

/-- `{0,…,2^n−1}` 中的奇重量点。 -/
def OddSetN (n : Nat) : Finset Nat :=
  (Finset.range (2 ^ n)).filter (fun x => weightN n x % 2 = 1)

theorem mem_OddSetN {n x : Nat} : x ∈ OddSetN n ↔ x < 2 ^ n ∧ weightN n x % 2 = 1 := by
  simp [OddSetN, Finset.mem_range]

/-- 在 `i ∈ S` 上逐位一致。 -/
def agreeN (a x : Nat) (S : Finset Nat) : Prop := ∀ i ∈ S, bitN a i = bitN x i

instance decAgreeN (a x : Nat) (S : Finset Nat) : Decidable (agreeN a x S) :=
  inferInstanceAs (Decidable (∀ i ∈ S, bitN a i = bitN x i))

/-- 全部 codim ≤3 子立方（`S ⊆ {0,…,n−1}` 且 `|S| ≤ 3`）。 -/
def SubcubesN (n : Nat) : Finset (Finset Nat) :=
  (Finset.range n).powerset.filter (fun S => S.card ≤ 3)

/-- 点 `x` 被 `A` 用某个 codim ≤3 子立方隔开。 -/
def CoveredN (n : Nat) (A : Finset Nat) (x : Nat) : Prop :=
  ∃ T ∈ SubcubesN n, ∀ a ∈ A, ¬ agreeN a x T

instance decCoveredN (n : Nat) (A : Finset Nat) (x : Nat) : Decidable (CoveredN n A x) :=
  inferInstanceAs (Decidable (∃ T ∈ SubcubesN n, ∀ a ∈ A, ¬ agreeN a x T))

/-- `A` 是 3-CNF 可定义的。 -/
def Definable3N (n : Nat) (A : Finset Nat) : Prop :=
  ∀ x ∈ Finset.range (2 ^ n), x ∉ A → CoveredN n A x

instance decDefinable3N (n : Nat) (A : Finset Nat) : Decidable (Definable3N n A) :=
  inferInstanceAs (Decidable (∀ x ∈ Finset.range (2 ^ n), x ∉ A → CoveredN n A x))

/-- **一般 n**：`A ⊆ OddSetN n` 且 3-CNF 可定义 ⇒ 每个偶重量点都被覆盖。 -/
theorem even_covered_of_definableN (n : Nat) (A : Finset Nat)
    (hA : A ⊆ OddSetN n) (hdef : Definable3N n A) :
    ∀ x ∈ Finset.range (2 ^ n), weightN n x % 2 = 0 → CoveredN n A x := by
  intro x hx hxEven
  have hxA : x ∉ A := by
    intro h
    have hodd : weightN n x % 2 = 1 := (mem_OddSetN.mp (hA h)).2
    omega
  exact hdef x hx hxA

/-! ## §3 与 n=4 旧定义的一致性（确认 §2 不是另起炉灶） -/

theorem subcubesN_four : SubcubesN 4 = PvsNP.Width3Capacity.Subcubes := rfl

theorem coveredN_four (A : Finset Nat) (x : Nat) :
    CoveredN 4 A x ↔ PvsNP.Width3Capacity.Covered A x := Iff.rfl

theorem definable3N_four (A : Finset Nat) :
    Definable3N 4 A ↔ PvsNP.Width3Capacity.Definable3 A := Iff.rfl

/-! ## §4 非空性：n=5 的显式实例（定理不是空真的） -/

/-- 八点集既 ⊆ 奇重量集，又 3-CNF 可定义（`decide` 逐点验 32 个点）。 -/
theorem witness_n5 :
    ({4, 7, 8, 11, 14, 16, 19, 21} : Finset Nat) ⊆ PvsNP.Width3Capacity5.OddSet5 ∧
      PvsNP.Width3Capacity5.Definable3_5 ({4, 7, 8, 11, 14, 16, 19, 21} : Finset Nat) := by
  constructor <;> decide

/-- 在该实例上推出结论：全部偶重量点被覆盖。 -/
theorem witness_n5_even_covered :
    ∀ x ∈ Finset.range 32, PvsNP.Width3Capacity5.w5 x % 2 = 0 →
      PvsNP.Width3Capacity5.Covered ({4, 7, 8, 11, 14, 16, 19, 21} : Finset Nat) x :=
  even_covered_of_definable_n5 _ witness_n5.1 witness_n5.2

/-- 具体数值：n=5 的偶重量点恰 16 个（= 32/2，`decide` 验）。 -/
theorem witness_n5_even_card :
    ((Finset.range 32).filter (fun x => PvsNP.Width3Capacity5.w5 x % 2 = 0)).card = 16 := by
  decide

end PvsNP.EvenCovered
