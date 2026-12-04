/-
  PvsNP/AndDegree.lean — R26：AND / OR 在 char ≠ 2 的域上的**精确多项式次数 = k**

  Razborov / Smolensky 式的**近似**论证，第一步是「一个门用多项式表示需要多少次数」。
  `Gf3Parity.lean`（R22）做了 parity（GF(3) 上次数 = n）；**AND 是另一半**：k 个文字的
  合取，在字符 ≠ 2 的任意域上，其**精确**表示（在全部 `2^k` 个布尔输入上一致）的最小
  总次数**恰为 k**。

  ## 证明路线
  上界 `andPoly = ∏ i, X i` 直接算（次数 ≤ k）。下界复用 `ModTwoDegree.altSum` 这个
  Möbius / 交替和线性泛函 `altSum p = ∑_{T ⊆ Fin k} (-1)^{k-|T|} · p(1_T)`：
  * `altSum_eq_zero_of_lt`（已有）：`totalDegree < k ⇒ altSum p = 0`（本质是「k 阶受限差分」）；
  * AND 在指示向量 `1_T` 上 = `1` 当且仅当 `T = univ`（delta 于全 1 点），故 `altSum(AND) = 1 ≠ 0`。
  两者相撞即 `k ≤ p.totalDegree`。OR 同理：OR 在 `1_T` 上 = `0` 当且仅当 `T = ∅`，故
  `altSum(OR) = -(-1)^k ≠ 0`。

  ⚠️ **诚实条款（别把本卡当成下界）**：这里证的是**精确表示**需要次数 k；**近似**（允许少量
  错误输入）**可以**用低次数 —— 那是 Razborov 引理 / 低次测试，本文件**不做**，也不声称近似下界。

  内容：§1 函数与多项式；§2 表示正确；§3 上界 ≤ k；§4 下界 k ≤ deg（altSum）；
  §5 精确次数 = k；§6 `deg < k` 不能精确表示 AND/OR；§7 `#eval` 可计算镜像（k=2,3 各 1 项、次数 = k）。
  全部机检，零 sorry / 零 admit / 零新增 axiom（足迹仅 propext / Classical.choice / Quot.sound）。
-/
import PvsNP.ModTwoDegreeLowerBound

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

namespace PvsNP
namespace AndDegree

open MvPolynomial Finset

variable {F : Type*} [Field F]

/-! ## §1 布尔函数与候选多项式 -/

/-- `k` 个文字的合取：全 `true` 时取 `1`，否则 `0`。 -/
def andFn (k : Nat) (x : Fin k → Bool) : F := if (∀ i, x i = true) then (1 : F) else 0

/-- `k` 个文字的析取：有一个 `true` 时取 `1`，否则 `0`。 -/
def orFn (k : Nat) (x : Fin k → Bool) : F := if (∃ i, x i = true) then (1 : F) else 0

/-- AND 多项式：`∏ i, X i`（唯一的多线性表示，次数 k）。 -/
noncomputable def andPoly (k : Nat) : MvPolynomial (Fin k) F := ∏ i : Fin k, X i

/-- OR 多项式：`1 - ∏ i, (1 - X i)`（De Morgan：`OR = 1 - AND(¬x)`）。 -/
noncomputable def orPoly (k : Nat) : MvPolynomial (Fin k) F := 1 - ∏ i : Fin k, (1 - X i)

/-! ## §2 表示正确性 -/

theorem andPoly_represents (k : Nat) (x : Fin k → Bool) :
    MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) (andPoly (F := F) k)
      = andFn k x := by
  unfold andPoly andFn
  rw [MvPolynomial.eval_prod]
  by_cases hall : ∀ i, x i = true
  · rw [if_pos hall]
    refine Finset.prod_eq_one (fun i _ => ?_)
    rw [MvPolynomial.eval_X, ACC0Algebraize.bit, if_pos (hall i)]
  · rw [if_neg hall]
    rw [not_forall] at hall
    obtain ⟨i, hi⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [MvPolynomial.eval_X, ACC0Algebraize.bit, if_neg hi])

theorem orPoly_represents (k : Nat) (x : Fin k → Bool) :
    MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) (orPoly (F := F) k)
      = orFn k x := by
  unfold orPoly orFn
  rw [MvPolynomial.eval_sub, map_one, MvPolynomial.eval_prod]
  have hfac : ∀ i : Fin k,
      MvPolynomial.eval (fun j => ACC0Algebraize.bit (F := F) (x j))
        (1 - X i : MvPolynomial (Fin k) F) = (if x i = true then (0 : F) else 1) := by
    intro i
    rw [MvPolynomial.eval_sub, map_one, MvPolynomial.eval_X, ACC0Algebraize.bit]
    by_cases h : x i = true <;> simp [h]
  simp only [hfac]
  by_cases hex : ∃ i, x i = true
  · rw [if_pos hex]
    obtain ⟨i, hi⟩ := hex
    have hz : (∏ i : Fin k, (if x i = true then (0 : F) else 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_pos hi])
    rw [hz]; ring
  · rw [if_neg hex]
    rw [not_exists] at hex
    have ho : (∏ i : Fin k, (if x i = true then (0 : F) else 1)) = 1 :=
      Finset.prod_eq_one (fun i _ => by rw [if_neg (hex i)])
    rw [ho]; ring

/-! ## §3 次数上界 `≤ k` -/

theorem andPoly_totalDegree_le (k : Nat) : (andPoly (F := F) k).totalDegree ≤ k := by
  calc (andPoly (F := F) k).totalDegree
      ≤ ∑ i : Fin k, (X i : MvPolynomial (Fin k) F).totalDegree := by
        simpa [andPoly] using
          MvPolynomial.totalDegree_finsetProd (s := Finset.univ)
            (f := fun i => (X i : MvPolynomial (Fin k) F))
    _ = k := by simp

theorem orPoly_totalDegree_le (k : Nat) : (orPoly (F := F) k).totalDegree ≤ k := by
  have hfac : ∀ i : Fin k,
      ((1 : MvPolynomial (Fin k) F) - X i).totalDegree ≤ 1 := by
    intro i
    calc ((1 : MvPolynomial (Fin k) F) - X i).totalDegree
        ≤ max (1 : MvPolynomial (Fin k) F).totalDegree (X i).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ = 1 := by rw [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_X]; simp
  have hQ : (∏ i : Fin k, ((1 : MvPolynomial (Fin k) F) - X i)).totalDegree ≤ k := by
    calc (∏ i : Fin k, ((1 : MvPolynomial (Fin k) F) - X i)).totalDegree
        ≤ ∑ i : Fin k, ((1 : MvPolynomial (Fin k) F) - X i).totalDegree :=
          MvPolynomial.totalDegree_finsetProd (s := Finset.univ) _
      _ ≤ ∑ i : Fin k, (1 : ℕ) := by
            apply Finset.sum_le_sum
            intro i _
            exact hfac i
      _ = k := by simp
  unfold orPoly
  calc ((1 : MvPolynomial (Fin k) F) - ∏ i : Fin k, ((1 : MvPolynomial (Fin k) F) - X i)).totalDegree
      ≤ max (1 : MvPolynomial (Fin k) F).totalDegree
          (∏ i : Fin k, ((1 : MvPolynomial (Fin k) F) - X i)).totalDegree :=
        MvPolynomial.totalDegree_sub _ _
    _ ≤ k := by rw [MvPolynomial.totalDegree_one]; exact max_le (Nat.zero_le _) hQ

/-! ## §4 下界：交替和论证 -/

/-- AND 在指示向量 `1_T` 上取值：`1` 当且仅当 `T = univ`。 -/
theorem andFn_indicator (k : Nat) (T : Finset (Fin k)) :
    andFn (F := F) k (fun i => decide (i ∈ T)) = (if T = Finset.univ then (1 : F) else 0) := by
  unfold andFn
  by_cases hT : T = Finset.univ
  · have hP : ∀ i : Fin k, decide (i ∈ T) = true := by
      intro i; rw [decide_eq_true_eq, hT]; exact Finset.mem_univ i
    rw [if_pos hP, if_pos hT]
  · have hP : ¬ ∀ i : Fin k, decide (i ∈ T) = true := by
      intro h; apply hT; rw [Finset.eq_univ_iff_forall]; intro i
      have := h i; rwa [decide_eq_true_eq] at this
    rw [if_neg hP, if_neg hT]

/-- OR 在指示向量 `1_T` 上取值：`0` 当且仅当 `T = ∅`。 -/
theorem orFn_indicator (k : Nat) (T : Finset (Fin k)) :
    orFn (F := F) k (fun i => decide (i ∈ T)) = (if T = ∅ then (0 : F) else 1) := by
  unfold orFn
  by_cases hT : T = ∅
  · have hP : ¬ ∃ i : Fin k, decide (i ∈ T) = true := by
      rintro ⟨i, hi⟩; rw [hT] at hi; simp at hi
    rw [if_neg hP, if_pos hT]
  · have hP : ∃ i : Fin k, decide (i ∈ T) = true := by
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      exact ⟨i, by rw [decide_eq_true_eq]; exact hi⟩
    rw [if_pos hP, if_neg hT]

/-- **AND 的交替和恰为 `1`**：AND 是 delta 于全 1 顶点。 -/
theorem altSum_and (k : Nat) (p : MvPolynomial (Fin k) F)
    (hp : ∀ x : Fin k → Bool,
      MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) p = andFn k x) :
    ModTwoDegree.altSum k p = 1 := by
  classical
  unfold ModTwoDegree.altSum
  have hT : ∀ T : Finset (Fin k),
      MvPolynomial.eval (ModTwoDegree.indVec k T) p
        = (if T = Finset.univ then (1 : F) else 0) := by
    intro T
    have hfun : ModTwoDegree.indVec k T
        = (fun i => ACC0Algebraize.bit (F := F) (decide (i ∈ T))) := by
      funext i; unfold ModTwoDegree.indVec
      exact (ACC0ModExact.bit_decide (F := F) (i ∈ T)).symm
    rw [hfun, hp (fun i => decide (i ∈ T))]
    exact andFn_indicator k T
  simp_rw [hT]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin k))]
  · simp
  · intro T _ hTne; simp [hTne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `(-1)^{n-k} = (-1)^n · (-1)^k`（`k ≤ n`）。 -/
theorem neg_one_pow_sub_card {n k : Nat} (hk : k ≤ n) :
    (-1 : F) ^ (n - k) = (-1 : F) ^ n * (-1 : F) ^ k := by
  have hprod : (-1 : F) ^ n = (-1 : F) ^ (n - k) * (-1 : F) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hsq : (-1 : F) ^ k * (-1 : F) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : F) ^ (n - k) = (-1 : F) ^ (n - k) * 1 := by rw [mul_one]
    _ = (-1 : F) ^ (n - k) * ((-1 : F) ^ k * (-1 : F) ^ k) := by rw [hsq]
    _ = ((-1 : F) ^ (n - k) * (-1 : F) ^ k) * (-1 : F) ^ k := by rw [mul_assoc]
    _ = (-1 : F) ^ n * (-1 : F) ^ k := by rw [← hprod]

/-- **OR 的交替和恰为 `-(-1)^k`**。 -/
theorem altSum_or (k : Nat) (hk : 1 ≤ k) (p : MvPolynomial (Fin k) F)
    (hp : ∀ x : Fin k → Bool,
      MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) p = orFn k x) :
    ModTwoDegree.altSum k p = -((-1 : F) ^ k) := by
  classical
  unfold ModTwoDegree.altSum
  have hT : ∀ T : Finset (Fin k),
      MvPolynomial.eval (ModTwoDegree.indVec k T) p
        = (if T = ∅ then (0 : F) else 1) := by
    intro T
    have hfun : ModTwoDegree.indVec k T
        = (fun i => ACC0Algebraize.bit (F := F) (decide (i ∈ T))) := by
      funext i; unfold ModTwoDegree.indVec
      exact (ACC0ModExact.bit_decide (F := F) (i ∈ T)).symm
    rw [hfun, hp (fun i => decide (i ∈ T))]
    exact orFn_indicator k T
  simp_rw [hT]
  have hS : (∑ T : Finset (Fin k), (-1 : F) ^ (k - T.card)) = 0 := by
    have hbase := ModTwoDegree.sum_neg_one_pow_card_eq_zero (F := F) hk
    calc (∑ T : Finset (Fin k), (-1 : F) ^ (k - T.card))
        = ∑ T : Finset (Fin k), (-1 : F) ^ k * (-1 : F) ^ T.card := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          exact neg_one_pow_sub_card (by simpa using Finset.card_le_univ T)
      _ = (-1 : F) ^ k * ∑ T : Finset (Fin k), (-1 : F) ^ T.card := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hbase, mul_zero]
  have hsplit : ∀ T : Finset (Fin k),
      (-1 : F) ^ (k - T.card) * (if T = ∅ then (0 : F) else 1)
        = (-1 : F) ^ (k - T.card) - (if T = ∅ then (-1 : F) ^ (k - T.card) else 0) := by
    intro T; by_cases h : T = ∅ <;> simp [h]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, hS, zero_sub]
  rw [Finset.sum_eq_single (∅ : Finset (Fin k))]
  · simp
  · intro T _ hTne; simp [hTne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## §5 下界定理 `k ≤ totalDegree` 与精确次数 -/

theorem and_degree_lower (k : Nat) (p : MvPolynomial (Fin k) F)
    (hp : ∀ x : Fin k → Bool,
      MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) p = andFn k x) :
    k ≤ p.totalDegree := by
  by_contra h
  rw [not_le] at h
  have hz := ModTwoDegree.altSum_eq_zero_of_lt (F := F) (p := p) h
  have h1 := altSum_and k p hp
  rw [hz] at h1
  exact zero_ne_one h1

theorem or_degree_lower (k : Nat) (p : MvPolynomial (Fin k) F)
    (hp : ∀ x : Fin k → Bool,
      MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) p = orFn k x) :
    k ≤ p.totalDegree := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; exact Nat.zero_le _
  · by_contra h
    rw [not_le] at h
    have hz := ModTwoDegree.altSum_eq_zero_of_lt (F := F) (p := p) h
    have h1 := altSum_or k hk p hp
    rw [hz] at h1
    have hne : -((-1 : F) ^ k) ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    exact hne h1.symm

/-- **AND 的精确次数 = k**。 -/
theorem and_degree (k : Nat) : (andPoly (F := F) k).totalDegree = k :=
  le_antisymm (andPoly_totalDegree_le k) (and_degree_lower k _ (andPoly_represents k))

/-- **OR 的精确次数 = k**。 -/
theorem or_degree (k : Nat) : (orPoly (F := F) k).totalDegree = k :=
  le_antisymm (orPoly_totalDegree_le k) (or_degree_lower k _ (orPoly_represents k))

/-! ## §6 推论：精确表示的极限 -/

/-- `totalDegree < k` 的多项式**不可能**精确表示 AND_k。 -/
theorem low_degree_cannot_represent_and (k : Nat) (p : MvPolynomial (Fin k) F)
    (hp : ∀ x : Fin k → Bool,
      MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) p = andFn k x)
    (hdeg : p.totalDegree < k) : False :=
  absurd (and_degree_lower k p hp) (Nat.not_le.mpr hdeg)

/-- `totalDegree < k` 的多项式**不可能**精确表示 OR_k。 -/
theorem low_degree_cannot_represent_or (k : Nat) (p : MvPolynomial (Fin k) F)
    (hp : ∀ x : Fin k → Bool,
      MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) p = orFn k x)
    (hdeg : p.totalDegree < k) : False :=
  absurd (or_degree_lower k p hp) (Nat.not_le.mpr hdeg)

/-- **AND 与 OR 的对偶**：两者的精确表示次数**都**是 `k`。 -/
theorem and_or_dual (k : Nat) :
    (andPoly (F := F) k).totalDegree = k ∧ (orPoly (F := F) k).totalDegree = k :=
  ⟨and_degree k, or_degree k⟩

/-! ## §7 `#eval` 计算证据（可计算镜像，不是内核证明）：`MvPolynomial` 不可计算，用「项表 = (指数向量, 系数) 列表」的镜像真乘出 `∏ X i`。 -/

def expVec (k i : Nat) : List Nat := (List.range k).map (fun j => if j = i then 1 else 0)

def mulTerms (p q : List (List Nat × Nat)) : List (List Nat × Nat) :=
  (p.product q).map (fun t => (t.1.1.zipWith (· + ·) t.2.1, t.1.2 * t.2.2))

def mergeTerms : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | (m, c) :: rest =>
      let rest' := mergeTerms rest
      let hit := rest'.filter (fun t => t.1 = m)
      let miss := rest'.filter (fun t => t.1 ≠ m)
      (m, c + (hit.map (fun t => t.2)).sum) :: miss

/-- 可计算镜像：`∏ i, X i` 的展开（k 个线性因子的乘积）。 -/
def andMirror (k : Nat) : List (List Nat × Nat) :=
  mergeTerms ((List.range k).foldl
    (fun acc i => mulTerms acc [(expVec k i, 1)])
    [((List.range k).map (fun _ => 0), 1)])

-- k = 2：1 项，指数和 = 2；k = 3：1 项，指数和 = 3
#eval (andMirror 2).length
#eval (andMirror 2).map (fun t => t.1.sum)
#eval (andMirror 3).length
#eval (andMirror 3).map (fun t => t.1.sum)
-- 公理足迹：仅 propext / Classical.choice / Quot.sound
#print axioms and_degree
#print axioms or_degree
#print axioms low_degree_cannot_represent_and
#print axioms and_degree_lower

end AndDegree
end PvsNP
