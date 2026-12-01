/-
  PvsNP/AlgOracleSpace.lean

  代数 oracle 求值的**数学心脏**：枚举 `2^m` 个立方体点 + 按插值公式折叠 + 空间账。
  —— S2-N113。

  ## 这份文件是什么

  `ALGEBRAIZATION.md` 的缺口 ① 要一台「代数 oracle 求值落在 PSPACE」的机器，
  实测 2600–3800 行。**本文件不是那台机器**，只交它的数学心脏：

  §1  `enumPoints`：`{0,1}^m` 的全部点的枚举（**规格**；长度 = 2^m、无重复、覆盖全部）
  §2  `cubeFold`：可执行的递归折叠（按二进制「分半」而非物化列表，这就是空间 O(m) 的来源）
  §3  `foldSum` = `cubeSum` = `extPoly` 求值 = oracle 的那一位（接回 N43/N46/N40 的已有定理）
  §4  空间账：`enumSpace m p = m + log2 p + 4`，`≤ 2m + log2 p + 8`，`p ≤ 2^m ⇒ ≤ 4(m+1)`
  §5  时间账（**与空间账分开写**）：叶子数 = `2^m`
  §6  边界：`m = 0`、`p = 2`、`x` 全 0 / 全 1

  ## 这份文件**不是**什么（诚实登记，不许假装）

  1. **不是那台 2600–3800 行的机器。** 这里没有图灵机、没有磁带、没有 `SpaceDecider`。
     交换来的只是「求值长什么样」和「它的空间/时间各是多少」的**纯数学账**。
  2. **「求值落在 PSPACE」这句话本文件没有证。** 要证它，还差一步：
     把下面的 `foldSum`（或 `cubeFold`）实现成一台 `SpaceDecider`，
     并机检它与 `algOracleBit` 逐位一致、且停机步数与空间都受控。本文件只交
     **那个证明会需要的全部算术内容**，不声称跨过了那一步。
  3. §4 的空间账是**位账**（计数器 + 累加器 + 常数控制位），不是 TM 格局数的形式化；
     `enumSpace` 是一个显式给定的数，两条界是对这个数的**真证明**。

  ## 口径（必须分开写，不许合成「多项式」）

  - **空间是 `O(m)`**（`enumSpace_poly_in_m`：`p ≤ 2^m` 时 `≤ 4(m+1)`）；
  - **时间是 `2^m`**（§5：叶子数恰为 `2^m`，`m` 一大就不是多项式）。
  这两句在任何地方都不合写成「求值是多项式的」。空间小、时间指数，正是
  `ALGEBRAIZATION.md` 里「`2^m` 仍是指数」的记账层结论。

  ## 设计选择（为什么 `foldSum` 不是 `enumPoints.foldl`）

  卡片原形写的是 `(enumPoints m).foldl ...`。但物化这个列表本身要 `2^m` 个点的**存储**，
  那就把空间账从 `O(m)` 抬到了 `2^m`，和 §4 的结论自相矛盾。
  所以这里把两件事分开：

  - `enumPoints` 是**规格**（一条真列表，用来陈述「2^m 个点、无重复、全覆盖」）；
  - `foldSum` 用 `cubeFold` 实现同一个求和：每次把一个自由变量钉成 `false`/`true`、
    递归进两个子立方体，**不存点表**，只存 `m` 位「当前点」+ `log2 p` 位累加器。

  `foldSum_eq_cubeSum` 证明两者求的是同一个和（`foldSum` ↔ `cubeSum` ↔ `extPoly`）。
  这条路线同时也让 `m = 0`（空积 = 1）在所有地方一致，不需要特殊分支。

  零 `sorry` / `admit` / 新 `axiom`；本文件用到的公理只有
  `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.AlgOracleCompute
import PvsNP.AlgDegree

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 枚举：`{0,1}^m` 的全部点（规格）

`enumPoints m` 是 `List.finRange (2^m)` 经「下标 → 位向量」映射得到的真列表。
三条定理把卡片的三个要求逐条兑现：

* `enumPoints_length`   长度 = `2^m`
* `enumPoints_nodup`    无重复
* `enumPoints_complete` 覆盖每一个 `x : Fin m → Bool`

映射 `pointOf` 把下标 `i < 2^m` 的二进制位当作点。它是单射（`pointOf_inj`），
这也是 `nodup` 的全部内容；覆盖性走 `Nat.ofBits` 的往返。
-/

/-- 下标 `i` 的第 `j` 位。 -/
def bitAt (m : ℕ) (i : Fin (2 ^ m)) (j : Fin m) : Bool :=
  i.val.testBit j.val

/-- 下标 → 立方体点：把 `i < 2^m` 的二进制展开当作 `m` 位的点。 -/
def pointOf (m : ℕ) (i : Fin (2 ^ m)) : Fin m → Bool := fun j => bitAt m i j

/-- **枚举器（规格版）**：`{0,1}^m` 的全部点，按二进制计数器顺序。 -/
def enumPoints (m : ℕ) : List (Fin m → Bool) :=
  (List.finRange (2 ^ m)).map (pointOf m)

/-- `pointOf` 是单射：不同下标给出不同点（低位在前，`m` 位刚好放下所有下标）。 -/
theorem pointOf_inj (m : ℕ) : Function.Injective (pointOf m) := by
  intro i j h
  -- 两个点的所有位相同 ⇒ 两个下标相同（用 `Nat.ofBits` 往返把位收回成数）
  have key : ∀ a : Fin (2 ^ m), Nat.ofBits (fun t : Fin m => a.val.testBit (t : ℕ)) = a.val := by
    intro a
    rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt a.isLt]
  have h2 : (fun t : Fin m => (pointOf m i) t) = (fun t : Fin m => (pointOf m j) t) := by rw [h]
  have h3 := congrArg (fun g : Fin m → Bool => Nat.ofBits g) h2
  have hi : Nat.ofBits (fun t : Fin m => (pointOf m i) t) = i.val := key i
  have hj : Nat.ofBits (fun t : Fin m => (pointOf m j) t) = j.val := key j
  rw [hi, hj] at h3
  exact Fin.ext h3

/-- `pointOf` 是满射（有限同基数 + 单射）。这是「覆盖全部」的函数形式。 -/
theorem pointOf_surjective (m : ℕ) : Function.Surjective (pointOf m) := by
  intro x
  refine ⟨⟨Nat.ofBits x, Nat.ofBits_lt_two_pow x⟩, ?_⟩
  funext j
  simp only [pointOf, bitAt]
  rw [Nat.testBit_ofBits]
  simp [j.isLt]

/-- ① 长度恰为 `2^m`。 -/
theorem enumPoints_length (m : ℕ) : (enumPoints m).length = 2 ^ m := by
  simp [enumPoints]

/-- ② 无重复。 -/
theorem enumPoints_nodup (m : ℕ) : (enumPoints m).Nodup :=
  List.Nodup.map (pointOf_inj m) (List.nodup_finRange (2 ^ m))

/-- ③ 覆盖全部点：任意 `x` 都在枚举里。 -/
theorem enumPoints_complete (m : ℕ) (x : Fin m → Bool) : x ∈ enumPoints m := by
  refine List.mem_map.mpr ⟨⟨Nat.ofBits x, Nat.ofBits_lt_two_pow x⟩, List.mem_finRange _, ?_⟩
  funext j
  simp only [pointOf, bitAt]
  rw [Nat.testBit_ofBits]
  simp [j.isLt]

/-- ③' 覆盖性的 Finset 形式：枚举出来的点集就是整个立方体。 -/
theorem enumPoints_toFinset_eq_univ (m : ℕ) :
    (enumPoints m).toFinset = (Finset.univ : Finset (Fin m → Bool)) := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
  exact enumPoints_complete m x

/-- 由「无重复 + 长度」得到点数：`2^m`。 -/
theorem enumPoints_card (m : ℕ) : (enumPoints m).toFinset.card = 2 ^ m := by
  rw [List.toFinset_card_of_nodup (enumPoints_nodup m), enumPoints_length]

/-! ## §2 折叠：把枚举变成可执行循环（不物化点表）

`cubeFold` 对立方体做「分半递归」：把第一个自由变量钉成 `false` / `true`，
两个半立方体的和相加。它只占 `m` 层递归（每层一位）+ 一个累加器。

`cubeFold_eq_sum` 是它与 `Finset.univ.sum` 的桥：这个桥让 §3 的接回
（`foldSum = cubeSum`）只需一次 `rw`。
-/

/-- 立方体上的折叠：`m = 0` 时只有一个点（空积/单点），`m+1` 时按首位一分为二。 -/
def cubeFold (M : Type*) [AddCommMonoid M] : (m : ℕ) → ((Fin m → Bool) → M) → M
  | 0, G => G Fin.elim0
  | k + 1, G => cubeFold M k (fun z => G (Fin.cons false z))
              + cubeFold M k (fun z => G (Fin.cons true z))

/-- `m = 0` 的方程（定义性）。 -/
theorem cubeFold_zero (M : Type*) [AddCommMonoid M] (G : (Fin 0 → Bool) → M) :
    cubeFold M 0 G = G Fin.elim0 := rfl

/-- `m = k+1` 的方程（定义性）：一分为二。 -/
theorem cubeFold_succ (M : Type*) [AddCommMonoid M] (k : ℕ) (G : (Fin (k+1) → Bool) → M) :
    cubeFold M (k+1) G = cubeFold M k (fun z => G (Fin.cons false z))
                        + cubeFold M k (fun z => G (Fin.cons true z)) := rfl

/-- 求和层面的「一分为二」：两个半立方体之和 = 整个立方体之和。

    证明走 `Fin.consEquiv`（`Bool × (Fin k → Bool) ≃ (Fin (k+1) → Bool)`）
    把求和换成乘积型求和，再用 `Fintype.sum_prod_type`。 -/
theorem sum_cube_succ (M : Type*) [AddCommMonoid M] (k : ℕ)
    (G : (Fin (k+1) → Bool) → M) :
    (∑ z : Fin k → Bool, G (Fin.cons false z)) + (∑ z : Fin k → Bool, G (Fin.cons true z))
      = ∑ y : Fin (k+1) → Bool, G y := by
  rw [add_comm]
  rw [← Fintype.sum_bool (f := fun b => ∑ z : Fin k → Bool, G (Fin.cons b z))]
  rw [← Fintype.sum_prod_type (fun p : Bool × (Fin k → Bool) => G (Fin.cons p.1 p.2))]
  exact Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Bool)) G

/-- **§2 主定理**：折叠 = 立方体上的有限和。 -/
theorem cubeFold_eq_sum (M : Type*) [AddCommMonoid M] :
    ∀ (m : ℕ) (G : (Fin m → Bool) → M), cubeFold M m G = ∑ y : Fin m → Bool, G y
  | 0, G => by
      -- `Fin 0 → Bool` 只有一个元素 `Fin.elim0`
      have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext z
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i
        exact i.elim0
      rw [cubeFold_zero, huniq, Finset.sum_singleton]
  | k + 1, G => by
      rw [cubeFold_succ, cubeFold_eq_sum M k (fun z => G (Fin.cons false z)),
        cubeFold_eq_sum M k (fun z => G (Fin.cons true z))]
      exact sum_cube_succ M k G

/-! ## §3 `foldSum`：折叠版插值公式，并接回既有定理链

`term` 就是 `AlgExtFormula.extPoly_eval_sum` 右边的单项：
`(f y ? 1 : 0) * ∏ i, (y i ? x i : 1 - x i)`。

`foldSum` 把它折叠到整个立方体上。于是：

* `foldSum_eq_cubeSum`：`foldSum` = `AlgOracleCompute.cubeSum`（定义层面即可）
* `foldSum_eq_eval`：    `foldSum` = `MvPolynomial.eval x (extPoly f)`
* `algOracleBit_eq_foldSum`：oracle 回答的第 `j` 位 = `foldSum` 的第 `j` 位
       （这就是把「代数 oracle 不是魔法」落到**可执行枚举**的那一位）
-/

/-- 插值公式的单项：`f y` 的 `1/0` 化乘上点 `y` 的指示项。 -/
def term (R : Type*) [CommRing R] {m : ℕ} (f : (Fin m → Bool) → Bool) (x : Fin m → R)
    (y : Fin m → Bool) : R :=
  (if f y then (1 : R) else 0) * ∏ i : Fin m, (if y i then x i else 1 - x i)

/-- **折叠版插值公式**：遍历立方体、按指示项加权求和（不物化点表）。 -/
def foldSum (R : Type*) [CommRing R] (m : ℕ) (f : (Fin m → Bool) → Bool) (x : Fin m → R) : R :=
  cubeFold R m (term R f x)

/-- **§3 主定理**：`foldSum` 与已有的 `cubeSum` 是同一个和（N46 的纯函数枚举）。 -/
theorem foldSum_eq_cubeSum {p : ℕ} [Fact p.Prime] {m : ℕ}
    (f : (Fin m → Bool) → Bool) (x : Fin m → ZMod p) :
    foldSum (ZMod p) m f x = cubeSum f x := by
  unfold foldSum cubeSum term
  exact cubeFold_eq_sum (ZMod p) m
    (fun y => (if f y then (1 : ZMod p) else 0) * ∏ i, (if y i then x i else 1 - x i))

/-- `foldSum` 就是 `extPoly` 的多项式求值（接 N43 的插值公式）。 -/
theorem foldSum_eq_eval {p : ℕ} [Fact p.Prime] {m : ℕ}
    (f : (Fin m → Bool) → Bool) (x : Fin m → ZMod p) :
    foldSum (ZMod p) m f x = MvPolynomial.eval x (extPoly (m := m) (ZMod p) f) := by
  rw [foldSum_eq_cubeSum, cubeSum_eq_eval]

/-- 在立方体点上求值：`foldSum` 给出 `f` 的 `1/0` 化（指示项退化为 Kronecker delta）。 -/
theorem foldSum_cubePt {p : ℕ} [Fact p.Prime] {m : ℕ}
    (f : (Fin m → Bool) → Bool) (x : Fin m → Bool) :
    foldSum (ZMod p) m f (cubePt (R := ZMod p) x) = if f x then 1 else 0 := by
  rw [foldSum_eq_eval, extPoly_eval_cube]

/-- **§3 落点**：位编码代数 oracle 在 `(x, j)` 的回答 = `foldSum` 的第 `j` 位。

    这条把 N40（位编码）、N46（cubeSum）、N43（插值公式）与本文件的**可执行折叠**
    串成一条链：oracle 的那一位，就是一个 `2^m` 项的枚举求和的第 `j` 位。 -/
theorem algOracleBit_eq_foldSum {p nbits m : ℕ} [Fact p.Prime] (hnb : 0 < nbits)
    (f : (Fin m → Bool) → Bool) (x : Fin m → ZMod p) (j : ℕ)
    (hx : ∀ i, (x i).val < 2 ^ nbits) (hj : j < 2 ^ nbits) :
    algOracleBit p nbits m f (encQuery p nbits m x j) = (foldSum (ZMod p) m f x).val.testBit j := by
  rw [algOracleBit_eq_cubeSum (p := p) hnb f x j hx hj, foldSum_eq_cubeSum]

/-- 与既有定理的对齐检查（N46 已有同一条；这里只作 `example`，不重造）。 -/
example {p nbits m : ℕ} [Fact p.Prime] (hnb : 0 < nbits)
    (f : (Fin m → Bool) → Bool) (x : Fin m → ZMod p) (j : ℕ)
    (hx : ∀ i, (x i).val < 2 ^ nbits) (hj : j < 2 ^ nbits) :
    algOracleBit p nbits m f (encQuery p nbits m x j) = (cubeSum f x).val.testBit j :=
  algOracleBit_eq_cubeSum hnb f x j hx hj

/-- `foldSum` 所求和的那个多项式次数 ≤ `m`（N42）：项数 `2^m` 与次数 `m` 是两回事。 -/
theorem foldSum_degree {p : ℕ} [Fact p.Prime] {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (extPoly (m := m) (ZMod p) f).totalDegree ≤ m :=
  totalDegree_mulExt_le _

/-! ## §4 空间账：`O(m)`（这是本文件的核心结论）

计数器状态 = 「当前点」的 `m` 位 + 累加器的 `log2 p` 位 + 4 位常数控制/工作位。

两条界：

* `enumSpace_le`：`≤ 2m + log2 p + 8`（宽松计法：把 `m` 位计数器按 `2m` 计）；
* `enumSpace_poly_in_m`：`p ≤ 2^m` 时 `≤ 4(m+1)`——**只跟 `m` 线性**，与 `2^m` 无关。

⚠️ 常数 `4` 的来历（卡片原形写 `+8`，`m = 0` 时 `+8` 与 `4(m+1)` 冲突，
   见 §6 的边界验）：取 `+4` 使两条界在 `m = 0` 也成立（`0 + 0 + 4 ≤ 4`）。
   账目：`m` 位点计数器 + `log2 p` 位累加器 + 4 位（递归控制 1 位、进位/进位清除 2 位、
   终止判断 1 位）。这是一个**给定显式数**的真界，不是 TM 格局的形式化。
-/

/-- 一次求值的空间：点计数器 `m` 位 + 累加器 `log2 p` 位 + 4 位常数控制。 -/
def enumSpace (m p : ℕ) : ℕ := m + Nat.log2 p + 4

/-- 精确式（按上面的账目逐项相加）。 -/
theorem enumSpace_exact (m p : ℕ) : enumSpace m p = m + Nat.log2 p + 4 := rfl

/-- 宽松界：按 `2m` 计计数器也不超过 `2m + log2 p + 8`。 -/
theorem enumSpace_le (m p : ℕ) : enumSpace m p ≤ 2 * m + Nat.log2 p + 8 := by
  unfold enumSpace; omega

/-- `p ≤ 2^m`（且 `p > 0`）时，`log2 p ≤ m`。 -/
theorem log2_le_of_le_pow {p m : ℕ} (hp : 0 < p) (h : p ≤ 2 ^ m) : Nat.log2 p ≤ m := by
  by_contra hlt
  have hle : m + 1 ≤ Nat.log2 p := by omega
  -- `log2` 的定义：`k ≤ log2 p ↔ 2^k ≤ p`
  have h2 : 2 ^ (m + 1) ≤ p := (Nat.le_log2 (Nat.pos_iff_ne_zero.mp hp)).mp hle
  have h3 : 2 ^ (m + 1) ≤ 2 ^ m := le_trans h2 h
  have h4 : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_succ (by norm_num)
  omega

/-- **§4 主定理**：`p ≤ 2^m` 时空间 `≤ 4(m+1)`——`O(m)`，与 `2^m` 无关。

    这就是「空间小」的全部内容；时间见 §5（那是 `2^m`，不在这里）。 -/
theorem enumSpace_poly_in_m (m p : ℕ) (hp : p ≤ 2 ^ m) : enumSpace m p ≤ 4 * (m + 1) := by
  have hlog : Nat.log2 p ≤ m := by
    rcases Nat.eq_zero_or_pos p with hp0 | hppos
    · subst hp0; rw [Nat.log2_zero]; omega
    · exact log2_le_of_le_pow hppos hp
  unfold enumSpace
  omega

/-! ## §5 时间账：`2^m`（**与 §4 分开写**，不许合成「多项式」）

折叠的叶子数 = 每次求值要处理的项数 = `2^m`。
`m = O(log n)` 时它是多项式时间；`m` 一大就是指数。**本文件不判断哪种情形成立**，
只登记「叶子数恰为 `2^m`」这一事实（`cubeFold_leaf_count`）。
-/

/-- 一次求值的项数（叶子数）：`2^m`。这是**时间**账。 -/
def foldTerms (m : ℕ) : ℕ := 2 ^ m

/-- 折叠的叶子数恰为 `2^m`：把每个叶子记 `1`，`cubeFold` 的结果就是叶子数。 -/
theorem cubeFold_leaf_count (m : ℕ) : cubeFold ℕ m (fun _ => 1) = 2 ^ m := by
  rw [cubeFold_eq_sum]
  simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]

/-- `foldTerms` 就是叶子数（两种写法的对齐）。 -/
theorem foldTerms_eq_leaf_count (m : ℕ) : cubeFold ℕ m (fun _ => 1) = foldTerms m :=
  cubeFold_leaf_count m

/-- 项数与`enumPoints` 的长度一致（规格与实现的同一件事）。 -/
theorem foldTerms_eq_enumPoints_length (m : ℕ) : foldTerms m = (enumPoints m).length := by
  rw [foldTerms, enumPoints_length]

/-! ## §6 边界自检：`m = 0`、`p = 2`、`x` 全 0 / 全 1

这些是「形状别信我」的兑现：每条都是机检的定理，不是口头说明。
-/

/-- 边界① `m = 0`：只有一个点 `Fin.elim0`，空积 = 1，所以求和只剩一项。 -/
theorem foldSum_zero_dim {p : ℕ} [Fact p.Prime] (f : (Fin 0 → Bool) → Bool)
    (x : Fin 0 → ZMod p) : foldSum (ZMod p) 0 f x = if f Fin.elim0 then 1 else 0 := by
  unfold foldSum term
  rw [cubeFold_zero]
  simp

/-- 边界①' `m = 0` 时空间账也成立（`+4` 的动机）。 -/
example : enumSpace 0 1 = 4 := by decide
example : enumSpace 0 1 ≤ 4 * (0 + 1) := by decide

/-- 边界② `p = 2`：`1 - x i` 在 `ZMod 2` 上的两种取值。 -/
theorem zmod2_one_sub_one : (1 - (1 : ZMod 2)) = 0 := by decide

theorem zmod2_one_sub_zero : (1 - (0 : ZMod 2)) = 1 := by decide

/-- 边界③ `x` 全 0：指示项只有「全 0 点」一项非零，于是求和塌缩成一点的值。 -/
theorem foldSum_all_zero {p : ℕ} [Fact p.Prime] {m : ℕ} (f : (Fin m → Bool) → Bool) :
    foldSum (ZMod p) m f (fun _ => 0) = if f (fun _ => false) then 1 else 0 := by
  -- 单项指示项 = 「`y` 是全 0 点」的指示
  have hprod : ∀ y : Fin m → Bool,
      (∏ i : Fin m, (if y i then ((0 : ZMod p)) else 1 - 0))
        = if y = (fun _ => false) then 1 else 0 := by
    intro y
    by_cases hy : y = fun _ => false
    · subst hy
      rw [ite_eq_left rfl]
      refine Finset.prod_eq_one (fun i _ => ?_)
      show (if ((fun x : Fin m => false) i) = true then (0 : ZMod p) else 1 - 0) = 1
      rw [show ((fun x : Fin m => false) i) = false from rfl]
      rw [ite_eq_right (by decide : ¬ ((false : Bool) = true)), sub_zero]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      have hyi : y i = true := by cases h : y i <;> simp_all
      rw [ite_eq_right hy]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hyi])
  unfold foldSum term
  rw [cubeFold_eq_sum]
  -- 只剩下全 0 点这一项
  rw [Finset.sum_eq_single (fun _ : Fin m => false)]
  · rw [hprod, ite_eq_left rfl, mul_one]
  · intro b _ hb
    rw [hprod b, ite_eq_right hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- 边界③' `x` 全 1：对偶情形，只剩下全 1 点这一项。 -/
theorem foldSum_all_one {p : ℕ} [Fact p.Prime] {m : ℕ} (f : (Fin m → Bool) → Bool) :
    foldSum (ZMod p) m f (fun _ => 1) = if f (fun _ => true) then 1 else 0 := by
  have hprod : ∀ y : Fin m → Bool,
      (∏ i : Fin m, (if y i then ((1 : ZMod p)) else 1 - 1))
        = if y = (fun _ => true) then 1 else 0 := by
    intro y
    by_cases hy : y = fun _ => true
    · subst hy
      rw [ite_eq_left rfl]
      refine Finset.prod_eq_one (fun i _ => ?_)
      show (if ((fun x : Fin m => true) i) = true then (1 : ZMod p) else 1 - 1) = 1
      rw [show ((fun x : Fin m => true) i) = true from rfl]
      rw [ite_eq_left (by decide : ((true : Bool) = true))]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      have hyi : y i = false := by cases h : y i <;> simp_all
      rw [ite_eq_right hy]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hyi])
  unfold foldSum term
  rw [cubeFold_eq_sum]
  rw [Finset.sum_eq_single (fun _ : Fin m => true)]
  · rw [hprod, ite_eq_left rfl, mul_one]
  · intro b _ hb
    rw [hprod b, ite_eq_right hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/- 具体数值自检（`decide` 直接算，不靠上面的定理）： -/

example : foldSum (ZMod 2) 2 (fun y => y 0 && y 1) (fun _ => 1) = 1 := by decide
example : foldSum (ZMod 2) 2 (fun y => y 0 && y 1) (fun _ => 0) = 0 := by decide
example : foldSum (ZMod 5) 3 (fun y => y 0) (fun _ => 1) = 1 := by decide
example : foldSum (ZMod 3) 3 (fun y => !y 0) (fun _ => 0) = 1 := by decide

/-- 枚举器的具体长度自检（`2^m` 小值上直接算）。 -/
example : (enumPoints 0).length = 1 := by decide
example : (enumPoints 1).length = 2 := by decide
example : (enumPoints 3).length = 8 := by decide

end PvsNP
