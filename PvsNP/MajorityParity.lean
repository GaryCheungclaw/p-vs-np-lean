/-
  PvsNP/MajorityParity.lean — §T2/T3：多数封闭 + 同奇偶 ⇒ `|A| ≤ 2^⌊n/2⌋`

  ## 定理（T2，一般 n，无条件）

  `A : Finset (Fin n → ZMod 2)` 对逐坐标多数封闭、所有点同奇偶（都奇：`∀ a ∈ A, ∑ᵢ aᵢ = 1`）
  ⇒ `|A| ≤ 2^(n/2)`。

  ## 证明结构（对应 `/tmp/pnp3/RESULT_AC.md §T2.2`）

  取 `e ∈ A`，`V := span{a + e | a ∈ A}`（F₂ 上 `a − e = a + e`），`d := dim V`。
  1. `|A| ≤ 2^d`：平移 `a ↦ a + e` 单射。
  2. `V` 全迷向：`(aᵢ+cᵢ)(bᵢ+cᵢ) = cᵢ + majᵢ` 求和得 `⟨a+e,b+e⟩ = ∑eᵢ + ∑majᵢ = 0`，
     双线性推到整个 `V`（`span_isotropic`）。
  3. 非退化 ⇒ `dim V^⊥ = n − d`；`V ⊆ V^⊥ ⇒ 2d ≤ n`（`dim_le_half`）。
  4. 合成：`|A| ≤ 2^d ≤ 2^(n/2)`（`card_le`）。

  只用已编译的 Mathlib 模块（`BilinearForm.Properties.toDual` +
  `Dual.Lemmas.finrank_add_finrank_dualAnnihilator_eq`），不碰未编译的
  `BilinearForm.Orthogonal`。零 sorry / admit / 新 axiom。
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
import PvsNP.TermCapacity
import PvsNP.Depth3LowerGeneral

open PvsNP.ShortClause
open PvsNP.TermCapacity (odd wsum maj)

namespace PvsNP.MajorityParity

set_option maxHeartbeats 1000000

/-! ## §1 ZMod 2 上的逐坐标多数与坐标恒等式 -/

/-- 逐坐标多数（ZMod 2 形式）：`ab + ac + bc`。在 `{0,1}` 上与布尔多数一致。 -/
def majZ {n : ℕ} (a b c : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i => a i * b i + a i * c i + b i * c i

/-- **坐标恒等式**：`(a+c)(b+c) = c + maj(a,b,c)`（F₂ 上 `a−c = a+c`）。
    8 种情形逐一机检。 -/
lemma maj_coord_id (a b c : ZMod 2) :
    (a + c) * (b + c) = c + (a * b + a * c + b * c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- 求和版 `⟨a+c, b+c⟩ = ∑cᵢ + ∑majᵢ`。 -/
lemma inner_eq_parity_sum {n : ℕ} (a b c : Fin n → ZMod 2) :
    (∑ i, (a i + c i) * (b i + c i)) = (∑ i, c i) + ∑ i, majZ a b c i := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact maj_coord_id (a i) (b i) (c i)

/-! ## §2 `F₂ⁿ` 上的标准内积（非退化双线性型） -/

/-- 标准内积 `⟨u,w⟩ = ∑ᵢ uᵢ·wᵢ`，作为双线性型。 -/
noncomputable def dotB (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  dotProductBilin (ZMod 2) (ZMod 2)

/-- `dotB` 的取值公式（定义即 `dotProduct`）。 -/
@[simp] lemma dotB_apply {n : ℕ} (u w : Fin n → ZMod 2) :
    dotB n u w = ∑ i, u i * w i := rfl

/-- 内积对称。 -/
lemma dotB_comm {n : ℕ} (u w : Fin n → ZMod 2) : dotB n u w = dotB n w u := by
  simp [dotB, dotProduct_comm]

/-- 标准内积左分离。 -/
lemma dotB_sepLeft (n : ℕ) : (dotB n).SeparatingLeft := by
  intro u hu
  funext i
  have h := hu (Pi.single i 1)
  simpa [Pi.single_apply] using h

/-- 标准内积非退化（有限维 ⇒ 左分离即非退化）。 -/
lemma dotB_nondegenerate (n : ℕ) : (dotB n).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft (dotB_sepLeft n)

/-! ## §3 迷向子空间的维数 ≤ n/2 -/

/-- **维数定理**：全迷向子空间 `W`（任意两向量内积为零）的维数 `≤ n/2`。
    用 `V ⊆ V^⊥`、`dim V^⊥ = n − dim V`（经 `toDual` 同构转到对偶的零化子）推出。 -/
theorem dim_le_half {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hW : ∀ u ∈ W, ∀ v ∈ W, dotB n u v = 0) :
    Module.finrank (ZMod 2) W ≤ n / 2 := by
  classical
  have hBnd : (dotB n).Nondegenerate := dotB_nondegenerate n
  let E := (dotB n).toDual hBnd
  let eL : (Fin n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin n → ZMod 2) :=
    (E : (Fin n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin n → ZMod 2))
  let Wperp : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.comap eL W.dualAnnihilator
  -- 关键：`Wperp` 恰是 `V^⊥`
  have hmem : ∀ u : Fin n → ZMod 2, u ∈ Wperp ↔ ∀ x ∈ W, dotB n u x = 0 := by
    intro u
    have h1 : ∀ x : Fin n → ZMod 2, eL u x = dotB n u x := fun x =>
      LinearMap.BilinForm.toDual_def (b := hBnd) (m := u) (n := x)
    rw [show u ∈ Wperp ↔ eL u ∈ W.dualAnnihilator from Iff.rfl,
      Submodule.mem_dualAnnihilator]
    constructor
    · intro h x hx
      rw [← h1 x]
      exact h x hx
    · intro h x hx
      rw [h1 x]
      exact h x hx
  have hle : W ≤ Wperp := fun u hu => (hmem u).mpr (fun x hx => hW u hu x hx)
  have hmono : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) Wperp :=
    Submodule.finrank_mono hle
  -- `Wperp` 与对偶零化子同维（`toDual` 是同构）
  have hfin : Module.finrank (ZMod 2) Wperp
      = Module.finrank (ZMod 2) W.dualAnnihilator := by
    change Module.finrank (ZMod 2)
        (Submodule.comap (E : (Fin n → ZMod 2) →ₗ[ZMod 2]
          Module.Dual (ZMod 2) (Fin n → ZMod 2)) W.dualAnnihilator)
      = Module.finrank (ZMod 2) W.dualAnnihilator
    rw [Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq _ _
  have hsum : Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) W.dualAnnihilator
      = Module.finrank (ZMod 2) (Fin n → ZMod 2) :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hdim : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by
    rw [Module.finrank_pi]; simp
  omega


/-! ## §4 平移单射 + 全迷向张成 ⇒ 基数界 -/

/-- 平移 `a ↦ a + e` 单射。 -/
lemma add_right_injective' {n : ℕ} (e : Fin n → ZMod 2) :
    Function.Injective (fun a : Fin n → ZMod 2 => a + e) := by
  intro a b h
  exact add_right_cancel h

/-- 张成空间全迷向：若 `S` 中任意两向量内积为零，则 `span S` 全迷向。 -/
lemma span_isotropic {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (hS : ∀ x ∈ S, ∀ y ∈ S, dotB n x y = 0) :
    ∀ u ∈ Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2)),
      ∀ v ∈ Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2)), dotB n u v = 0 := by
  intro u hu
  have huS : ∀ y ∈ (S : Set (Fin n → ZMod 2)), dotB n u y = 0 := by
    refine Submodule.span_induction (p := fun u _ => ∀ y ∈ (S : Set _), dotB n u y = 0) ?_ ?_ ?_ ?_ hu
    · intro x hx y hy
      exact hS x hx y hy
    · intro y _
      simp
    · intro x y _ _ hx hy z hz
      simp only [LinearMap.map_add, LinearMap.add_apply, hx z hz, hy z hz, add_zero]
    · intro c x _ hx z hz
      simp only [LinearMap.map_smul, LinearMap.smul_apply, hx z hz, smul_zero]
  intro v hv
  refine Submodule.span_induction (p := fun v _ => dotB n u v = 0) ?_ ?_ ?_ ?_ hv
  · intro y hy
    exact huS y hy
  · simp
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy, add_zero]
  · intro c x _ hx
    simp only [map_smul, hx, smul_zero]

/-- **T2 主定理（ZMod 2 形式）**：`A` 对逐坐标多数封闭、所有点奇偶性相同（都奇）
    ⇒ `|A| ≤ 2^(n/2)`。 -/
theorem card_le {n : ℕ} (A : Finset (Fin n → ZMod 2)) (e : Fin n → ZMod 2)
    (he : e ∈ A)
    (hmaj : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, majZ a b c ∈ A)
    (hpar : ∀ a ∈ A, ∑ i, a i = 1) :
    A.card ≤ 2 ^ (n / 2) := by
  classical
  set S : Finset (Fin n → ZMod 2) := A.image (fun a => a + e) with hS
  have hScard : S.card = A.card := by
    rw [hS]
    exact Finset.card_image_of_injective _ (add_right_injective' e)
  -- 平移后两两正交
  have hSorth : ∀ x ∈ S, ∀ y ∈ S, dotB n x y = 0 := by
    intro x hx y hy
    rw [hS] at hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [dotB_apply]
    simp only [Pi.add_apply]
    rw [inner_eq_parity_sum a b e, hpar e he,
      hpar (majZ a b e) (hmaj a ha b hb e he)]
    decide
  -- 张成空间全迷向
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2))
  have hSsub : ∀ x ∈ S, x ∈ W := fun x hx => Submodule.subset_span hx
  have hWiso : ∀ u ∈ W, ∀ v ∈ W, dotB n u v = 0 := span_isotropic S hSorth
  have hdim : Module.finrank (ZMod 2) W ≤ n / 2 := dim_le_half W hWiso
  -- 基数：|A| = |S| ≤ |W| = 2^dim W ≤ 2^(n/2)
  have hWfin : Fintype W := Fintype.ofFinite W
  have hcardW : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]
  have hSW : S.card ≤ Fintype.card W := by
    rw [← Finset.card_univ (α := W), ← Finset.card_attach (s := S)]
    refine Finset.card_le_card_of_injOn
      (fun x : {x // x ∈ S} => (⟨x.1, hSsub x.1 x.2⟩ : W)) ?_ ?_
    · intro x _
      exact Finset.mem_univ _
    · intro x _ y _ hxy
      have hv : (x.1 : Fin n → ZMod 2) = y.1 :=
        congrArg (fun w : W => (w : Fin n → ZMod 2)) hxy
      exact Subtype.ext hv
  calc A.card = S.card := hScard.symm
    _ ≤ Fintype.card W := hSW
    _ = 2 ^ Module.finrank (ZMod 2) W := hcardW
    _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by norm_num) hdim


/-! ## §5 接回 Bool 世界（`{0,1}ⁿ → ZMod 2ⁿ` 的搬运） -/
/-- Bool 点嵌入 `{0,1} ⊆ ZMod 2`。 -/
def toZ {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 := fun i => if x i then 1 else 0

lemma toZ_injective {n : ℕ} : Function.Injective (@toZ n) := by
  intro x y h
  funext i
  have hi : toZ x i = toZ y i := congrFun h i
  simp only [toZ] at hi
  by_cases hx : x i <;> by_cases hy : y i <;> simp [hx, hy] at hi ⊢

/-- `toZ` 与布尔多数交换。 -/
lemma toZ_maj {n : ℕ} (x y z : Fin n → Bool) :
    toZ (maj x y z) = majZ (toZ x) (toZ y) (toZ z) := by
  funext i
  simp only [toZ, majZ]
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;>
    simp [maj, hx, hy, hz]
  all_goals decide

/-- `∑ toZ xᵢ` 就是真值个数（模 2 的倍数）。 -/
lemma sum_toZ {n : ℕ} (x : Fin n → Bool) :
    (∑ i, toZ x i) = ((wsum x : ℕ) : ZMod 2) := by
  simp only [toZ, wsum]
  exact (Finset.natCast_card_filter (fun i => x i) Finset.univ).symm

lemma natCast_eq_one_zmod2 (m : ℕ) : ((m : ZMod 2) = 1) ↔ m % 2 = 1 := by
  rw [show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by norm_num,
    ZMod.natCast_eq_natCast_iff (a := m) (b := 1) (c := 2)]
  simp [Nat.ModEq]

/-- 点奇校验 ⟺ 其 `ZMod 2` 坐标和 = 1。 -/
lemma toZ_sum_eq_one_iff {n : ℕ} (x : Fin n → Bool) :
    (∑ i, toZ x i = 1) ↔ odd x = true := by
  rw [sum_toZ, natCast_eq_one_zmod2]
  simp [odd]

/-! ## §6 单个 term 的无条件容量界（接到 `hcap`） -/
/-- **无条件容量界**：宽 ≤ 2、只接受奇点的 term，其真值集大小 ≤ `2^(n/2)`。 -/
theorem capacity_le_uncond {n : ℕ} {T : Term3 n}
    (hwidth : ∀ c ∈ T, c.length ≤ 2)
    (hval : ∀ x : Fin n → Bool, term3Eval x T = true → odd x = true) :
    (Finset.univ.filter (fun x : Fin n → Bool => term3Eval x T = true)).card
      ≤ 2 ^ (n / 2) := by
  classical
  set Struth : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x : Fin n → Bool => term3Eval x T = true) with hS
  by_cases hemp : Struth = ∅
  · rw [hemp]; simp
  · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    set A : Finset (Fin n → ZMod 2) := Struth.image toZ with hA
    have hAcard : A.card = Struth.card := by
      rw [hA]; exact Finset.card_image_of_injective _ toZ_injective
    have he : toZ y ∈ A := by
      rw [hA]; exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hmaj : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, majZ a b c ∈ A := by
      intro a ha b hb c hc
      rw [hA] at ha hb hc ⊢
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨x3, hx3, rfl⟩ := Finset.mem_image.mp hc
      refine Finset.mem_image.mpr ⟨maj x x2 x3, ?_, toZ_maj x x2 x3⟩
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2 hx3 ⊢
      exact PvsNP.TermCapacity.term_eval_maj hwidth hx hx2 hx3
    have hpar : ∀ a ∈ A, ∑ i, a i = 1 := by
      intro a ha
      rw [hA] at ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      rw [toZ_sum_eq_one_iff]
      exact hval x (by simpa [hS] using hx)
    have := card_le A (toZ y) he hmaj hpar
    rwa [hAcard] at this

/-! ## §7 消掉 `hcap`：无条件的项数下界 -/
/-- **无条件项数下界（锐利版）**：算 PARITY 的宽 ≤2 深度 3 DNF 至少 `2^(n−1−⌊n/2⌋)` 个 term。
    注意 `2^(n−1−⌊n/2⌋) = 2^(⌈n/2⌉−1)`（n≥1），**与已知上界咬合**：
    n=2..7 分别给 1,2,2,4,4,8，正是 `Parity6Search` 表里的最优值。 -/
theorem depth3_lower_sharp {n : ℕ} (hn : 2 ≤ n) {D : DNF3 n}
    (hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2)
    (hval : ∀ T ∈ D, ∀ x : Fin n → Bool, term3Eval x T = true → odd x = true)
    (hcov : ∀ x : Fin n → Bool, odd x = true → ∃ T ∈ D, term3Eval x T = true) :
    2 ^ (n - 1 - n / 2) ≤ D.length := by
  have hcap : ∀ T ∈ D,
      (Finset.univ.filter (fun x : Fin n → Bool => term3Eval x T = true)).card
        ≤ 2 ^ (n / 2) := fun T hT => capacity_le_uncond (hwidth T hT) (hval T hT)
  have hcount := PvsNP.Depth3LowerGeneral.count_lower_bound (C := 2 ^ (n / 2)) hcap hcov
  rw [PvsNP.Depth3LowerGeneral.oddCount n (by omega)] at hcount
  have hpos : 0 < (2 : ℕ) ^ (n / 2) := Nat.pow_pos (by norm_num)
  have hsplit : (2 : ℕ) ^ (n - 1) = 2 ^ (n - 1 - n / 2) * 2 ^ (n / 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit] at hcount
  exact Nat.le_of_mul_le_mul_right hcount hpos

/-- 任务书要求的弱形式 `2^(⌊n/2⌋−1)`：由锐利版直接推出（`⌊n/2⌋−1 ≤ n−1−⌊n/2⌋`）。 -/
theorem depth3_lower_uncond {n : ℕ} (hn : 2 ≤ n) {D : DNF3 n}
    (hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2)
    (hval : ∀ T ∈ D, ∀ x : Fin n → Bool, term3Eval x T = true → odd x = true)
    (hcov : ∀ x : Fin n → Bool, odd x = true → ∃ T ∈ D, term3Eval x T = true) :
    2 ^ (n / 2 - 1) ≤ D.length :=
  (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
    (depth3_lower_sharp hn hwidth hval hcov)

end PvsNP.MajorityParity
