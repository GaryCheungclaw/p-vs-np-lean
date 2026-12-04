/-
  PvsNP/PRFStrength.lean — §B5 `PRFExists` 的口径强度（A / B / C）

  屏障（`e8cf1b6`、`3922efa`）只剩 `PRFExists` 未证。本文件不证它（公开难题），
  只把「假设了什么」摊开并机检强弱。固定层 `n` 上三种口径：
  * **A（单函数）** `∃ f, ∀ 小电路 D, prfAdvAt D f ≤ δ`（G 取单点 `{f}`）。
  * **B（家族）** `∃ G, |G|>0 ∧ ∀ f∈G, f 满足 A`（非空家族，逐成员好）。
  * **C（不可区分 / 现状）** `∀ 小电路 D, advAgainst (判定集 D) G ≤ δ`
    （均匀随机函数 vs G 上均匀）—— 正是 `PRFExists` 的逐层形状。

  机检结论：
  1. `B ⇔ A`：家族版**不**比单函数版强（任取一元 / 单点即家族）。
  2. `B ⇒ C`（凸性），`A ⇒ C`（G=`{f}`），且 C 在单点族上 **⇔** A。
  3. `C ⇏ A`：G=全集时 `fracIn=density` ⇒ 优势恒 0，C 对任意 δ≥0 平凡真；
     n=2,s=1,δ=1/4 时 A 假（`var` 优势恒 1/2）。C 的真值依 G 而定。
  4. n=2,3 真值表（s=1）：δ=1/2 时 A、B、C(全集) 全真；δ=1/4 时 A、B 假、C(全集) 真。
     A 与 B 不可区分（已证等价），A 与 C **能**分开。
  5. `barrier_minimal_gap` 用的是 **C**（`PRFExists ↔ ∀ n, VersionC (s n) δ (G n)`）。

  ⚠️ 零 sorry / admit / 新 axiom；不用 `native_decide`；不假装证了 PRF 存在。
-/
import PvsNP.AdvantageBarrierCircuit
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

set_option linter.style.haveILetI false

namespace PvsNP.Advantage
open Classical PvsNP.NatMech PvsNP.Natural
open scoped BigOperators

noncomputable section

/-! ## 1. 判定集、单函数优势、三种口径 -/
/-- 小电路 `D`（吃真值表）所判定的函数集。 -/
def prfAccSet {n : ℕ} (D : Circuit (2 ^ n)) : Property n :=
  fun f => D.eval (truthTableFn f) = true
/-- 单函数区分优势：`D` 的判定集在「均匀随机函数」与「单点 `{f}`」上的输出概率之差。 -/
def prfAdvAt {n : ℕ} (D : Circuit (2 ^ n)) (f : Fn n) : ℚ :=
  |density (prfAccSet D) - (if prfAccSet D f then (1 : ℚ) else 0)|
/-- 单函数口径的「好」：每个 `size ≤ s` 的电路都区分不了 `f`。 -/
def GoodAt {n : ℕ} (s : ℕ) (δ : ℚ) (f : Fn n) : Prop :=
  ∀ D : Circuit (2 ^ n), D.size ≤ s → prfAdvAt D f ≤ δ
/-- **口径 A（单函数存在性）**。 -/
def VersionA {n : ℕ} (s : ℕ) (δ : ℚ) : Prop := ∃ f : Fn n, GoodAt s δ f
/-- **口径 B（家族存在性）**：存在非空家族，且其中**每个成员**都满足 A。 -/
def VersionB {n : ℕ} (s : ℕ) (δ : ℚ) : Prop :=
  ∃ G : Finset (Fn n), 0 < G.card ∧ ∀ f ∈ G, GoodAt s δ f

/-- **口径 C（不可区分 / 标准 PRF 形状）**：对全体系族 `G`，所有小电路都区分不了。 -/
def VersionC {n : ℕ} (s : ℕ) (δ : ℚ) (G : Finset (Fn n)) : Prop :=
  ∀ D : Circuit (2 ^ n), D.size ≤ s → advAgainst (prfAccSet D) G ≤ δ

/-! ## 2. 基本计数引理 -/
/-- 单点族的 `fracIn` 就是指示函数。 -/
lemma fracIn_singleton {n : ℕ} (P : Property n) (f : Fn n) :
    fracIn P {f} = if P f then (1 : ℚ) else 0 := by
  unfold fracIn
  by_cases h : P f
  · rw [if_pos h, Finset.filter_singleton, if_pos h]
    simp
  · rw [if_neg h, Finset.filter_singleton, if_neg h]
    simp

/-- 单点优势与 `prfAdvAt` 一致。 -/
lemma prfAdvAt_eq {n : ℕ} (D : Circuit (2 ^ n)) (f : Fn n) :
    prfAdvAt D f = advAgainst (prfAccSet D) {f} := by
  unfold prfAdvAt advAgainst
  rw [fracIn_singleton]

/-- 半空间（某一位 = true）在全体函数里恰占一半。 -/
lemma density_halfspace {n : ℕ} (x : Fin n → Bool) :
    density (fun f : Fn n => f x = true) = 1 / 2 := by
  unfold density
  change (Nat.card {f : Fn n // f x = true} : ℚ) / ((2 ^ (2 ^ n) : ℕ) : ℚ) = 1 / 2
  have h := card_half (n := n) x
  have hc : 2 * (Nat.card {f : Fn n // f x = true} : ℚ)
      = ((2 ^ (2 ^ n) : ℕ) : ℚ) := by
    exact_mod_cast h
  have hN : ((2 ^ (2 ^ n) : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  linarith
lemma natCard_subtype_true (n : ℕ) : Nat.card {f : Fn n // True} = Nat.card (Fn n) :=
  Nat.card_congr
    { toFun := fun x => x.1
      invFun := fun f => ⟨f, trivial⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun f => rfl }
/-- 常值判定集的密度。 -/
lemma density_const {n : ℕ} (b : Bool) :
    density (fun _ : Fn n => b = true) = if b then (1 : ℚ) else 0 := by
  cases b
  · have h : (fun _ : Fn n => (false : Bool) = true) = (fun _ => False) := by
      funext f; simp
    rw [h]
    unfold density
    have hz : Nat.card {f : Fn n // False} = 0 := by
      have e : {f : Fn n // False} ≃ Empty :=
        { toFun := fun x => x.2.elim, invFun := fun x => x.elim
          left_inv := fun x => x.2.elim, right_inv := fun x => x.elim }
      rw [Nat.card_congr e]
      simp
    rw [hz]
    simp
  · have h : (fun _ : Fn n => (true : Bool) = true) = (fun _ => True) := by
      funext f; simp
    rw [h]
    unfold density
    have ho : Nat.card {f : Fn n // True} = 2 ^ (2 ^ n) := by
      rw [natCard_subtype_true, natCard_Fn]
    rw [ho]
    have hN : ((2 ^ (2 ^ n) : ℕ) : ℚ) ≠ 0 := by
      positivity
    rw [div_self hN]
    simp
/-- `pred` 电路的优势恰 1/2（半空间）。 -/
lemma prfAdvAt_var {n : ℕ} (i : Fin (2 ^ n)) (f : Fn n) :
    prfAdvAt (Circuit.var i) f = 1 / 2 := by
  unfold prfAdvAt prfAccSet
  have hev : (Circuit.var i).eval (truthTableFn f) = f ((ttEquiv n).symm i) := by
    simp [Circuit.eval, truthTableFn]
  rw [hev]
  have h : (fun g : Fn n => (Circuit.var i).eval (truthTableFn g) = true)
      = (fun g : Fn n => g ((ttEquiv n).symm i) = true) := by
    funext g; simp [Circuit.eval, truthTableFn]
  rw [h, density_halfspace]
  by_cases hf : f ((ttEquiv n).symm i) = true <;> simp [hf] <;> norm_num
/-- 常值电路的优势恰 0。 -/
lemma prfAdvAt_const {n : ℕ} (b : Bool) (f : Fn n) :
    prfAdvAt (Circuit.const b) f = 0 := by
  unfold prfAdvAt prfAccSet
  have hev : (Circuit.const b).eval (truthTableFn f) = b := by simp [Circuit.eval]
  rw [hev]
  have h : (fun g : Fn n => (Circuit.const b).eval (truthTableFn g) = true)
      = (fun _ : Fn n => b = true) := by funext g; simp [Circuit.eval]
  rw [h, density_const]
  cases b <;> simp
/-- `size ≤ 1` 的电路只有变量与常值两种。 -/
lemma size_le_one_cases {n : ℕ} {D : Circuit n} (h : D.size ≤ 1) :
    (∃ i, D = Circuit.var i) ∨ (∃ b, D = Circuit.const b) := by
  cases D with
  | var i => exact Or.inl ⟨i, rfl⟩
  | const b => exact Or.inr ⟨b, rfl⟩
  | not c =>
      have hc := Circuit.size_pos c
      simp only [Circuit.size] at h
      omega
  | and c d =>
      have hc := Circuit.size_pos c
      simp only [Circuit.size] at h
      omega
  | or c d =>
      have hc := Circuit.size_pos c
      simp only [Circuit.size] at h
      omega

/-! ## 3. δ = 1/2 与 δ < 1/2 在 `s = 1` 的精确行为 -/
/-- δ = 1/2 时，**每个**函数都满足 A（size-1 电路：变量 1/2，常值 0）。 -/
theorem goodAt_half_one {n : ℕ} (f : Fn n) : GoodAt (n := n) 1 (1 / 2) f := by
  intro D hD
  rcases size_le_one_cases hD with ⟨i, rfl⟩ | ⟨b, rfl⟩
  · rw [prfAdvAt_var]
  · rw [prfAdvAt_const]; norm_num

/-- δ < 1/2 时，**没有**函数满足 A（`var` 电路在 `{out0}` 上优势 = 1/2）。 -/
theorem goodAt_false_of_lt_half {n : ℕ} {δ : ℚ} (hδ : δ < 1 / 2) :
    ∀ f : Fn n, ¬ GoodAt (n := n) 1 δ f := by
  intro f hgood
  have h := hgood (Circuit.var (ttEquiv n (fun _ : Fin n => false)))
    (by simp [Circuit.size])
  rw [prfAdvAt_var] at h
  linarith

/-! ## 4. B ⇔ A（家族版不比单函数版强） -/
theorem versionB_iff_versionA {n : ℕ} {s : ℕ} {δ : ℚ} :
    VersionB (n := n) s δ ↔ VersionA (n := n) s δ := by
  constructor
  · rintro ⟨G, hG, hall⟩
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hG
    exact ⟨f, hall f hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨{f}, by simp, ?_⟩
    intro g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    exact hf

/-! ## 5. 凸性：逐成员好 ⇒ 家族不可区分（B ⇒ C，A ⇒ C） -/
/-- 凸性内核：每个成员的 `|d − 指示| ≤ δ` ⇒ 平均值也满足 `|d − 平均| ≤ δ`。 -/
lemma abs_sub_fracIn_le {n : ℕ} (P : Property n) (G : Finset (Fn n)) (d δ : ℚ)
    (hG : 0 < G.card) (h : ∀ f ∈ G, |d - (if P f then (1 : ℚ) else 0)| ≤ δ) :
    |d - fracIn P G| ≤ δ := by
  have hc : (0 : ℚ) < (G.card : ℚ) := by exact_mod_cast hG
  have hsum : G.sum (fun f => (if P f then (1 : ℚ) else 0)) = ((G.filter P).card : ℚ) := by
    rw [Finset.sum_boole]
  have hlow : ∀ f ∈ G, d - δ ≤ (if P f then (1 : ℚ) else 0) := fun f hf => by
    have := (abs_le.mp (h f hf)).2; linarith
  have hupp : ∀ f ∈ G, (if P f then (1 : ℚ) else 0) ≤ d + δ := fun f hf => by
    have := (abs_le.mp (h f hf)).1; linarith
  have h1 : (G.card : ℚ) * (d - δ) ≤ ((G.filter P).card : ℚ) := by
    have hs := Finset.sum_le_sum hlow
    rw [hsum, Finset.sum_const, nsmul_eq_mul] at hs
    exact hs
  have h2 : ((G.filter P).card : ℚ) ≤ (G.card : ℚ) * (d + δ) := by
    have hs := Finset.sum_le_sum hupp
    rw [hsum, Finset.sum_const, nsmul_eq_mul] at hs
    exact hs
  have hsc1 : d - δ ≤ ((G.filter P).card : ℚ) / (G.card : ℚ) := by
    rw [le_div_iff₀ hc]; linarith
  have hsc2 : ((G.filter P).card : ℚ) / (G.card : ℚ) ≤ d + δ := by
    rw [div_le_iff₀ hc]; linarith
  rw [abs_le, fracIn]
  constructor <;> linarith

/-- **B ⇒ C**：逐成员不可区分 ⇒ 整个非空家族不可区分。 -/
theorem versionB_to_versionC {n : ℕ} {s : ℕ} {δ : ℚ} {G : Finset (Fn n)}
    (hG : 0 < G.card) (hall : ∀ f ∈ G, GoodAt s δ f) : VersionC s δ G := by
  intro D hD
  exact abs_sub_fracIn_le (prfAccSet D) G (density (prfAccSet D)) δ hG
    (fun f hf => hall f hf D hD)

/-- **A ⇒ C**（把 G 取成 `{f}`）。 -/
theorem versionA_to_versionC {n : ℕ} {s : ℕ} {δ : ℚ} {f : Fn n}
    (hf : GoodAt s δ f) : VersionC s δ {f} := by
  intro D hD
  rw [← prfAdvAt_eq]
  exact hf D hD

/-- C 在**单点族**上恰好就是 A（不是弱化）。 -/
theorem versionC_singleton_iff {n : ℕ} {s : ℕ} {δ : ℚ} (f : Fn n) :
    VersionC s δ ({f} : Finset (Fn n)) ↔ GoodAt s δ f := by
  constructor
  · intro hC D hD
    rw [prfAdvAt_eq]
    exact hC D hD
  · intro hf
    exact versionA_to_versionC hf

/-! ## 6. C 的退化：全集族使 `fracIn = density` ⇒ 优势恒 0 -/
lemma fracIn_univ {n : ℕ} (P : Property n) :
    fracIn P (Finset.univ : Finset (Fn n)) = density P := by
  unfold fracIn density
  have hcard : (Finset.univ : Finset (Fn n)).card = 2 ^ (2 ^ n) := by
    rw [Finset.card_univ, Fintype.card_fun]
    simp
  have hfil : ((Finset.univ : Finset (Fn n)).filter P).card = Nat.card {f : Fn n // P f} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, hfil]

/-- **C 在全集族上平凡成立**（任意 `δ ≥ 0`）——所以 C 本身不带熵/稀疏约束。 -/
theorem versionC_univ {n : ℕ} (s : ℕ) {δ : ℚ} (hδ : 0 ≤ δ) :
    VersionC (n := n) s δ (Finset.univ : Finset (Fn n)) := by
  intro D _
  rw [advAgainst, fracIn_univ, sub_self, abs_zero]
  exact hδ

/-- **`C ⇏ A` 的机检见证**（n=2, s=1, δ=1/4）：
    全集族让 C 真，而 A 假。故 C 的真值**依 G 而定**，不能单独推出 A。 -/
theorem versionC_depends_on_family :
    VersionC (n := 2) 1 (1 / 4) (Finset.univ : Finset (Fn 2)) ∧
    ¬ VersionC (n := 2) 1 (1 / 4) ({constFalse 2} : Finset (Fn 2)) := by
  refine ⟨versionC_univ 1 (by norm_num), ?_⟩
  intro hC
  exact goodAt_false_of_lt_half (n := 2) (by norm_num) (constFalse 2)
    ((versionC_singleton_iff (constFalse 2)).mp hC)

/-! ## 7. n = 2, 3 真值表（s = 1） -/
/-- **`prf_strength_table`**：A / B / C(全集) 在 n=2,3、δ=1/2 与 1/4 上的真值。
    要点：δ=1/4 时 A、B 假而 C(全集) 真 ⇒ A 与 C 可区分；A 与 B 永不区分（等价）。 -/
theorem prf_strength_table :
    VersionA (n := 2) 1 (1 / 2) ∧ VersionB (n := 2) 1 (1 / 2) ∧
    VersionC (n := 2) 1 (1 / 2) (Finset.univ : Finset (Fn 2)) ∧
    VersionA (n := 3) 1 (1 / 2) ∧ VersionB (n := 3) 1 (1 / 2) ∧
    VersionC (n := 3) 1 (1 / 2) (Finset.univ : Finset (Fn 3)) ∧
    ¬ VersionA (n := 2) 1 (1 / 4) ∧ ¬ VersionB (n := 2) 1 (1 / 4) ∧
    VersionC (n := 2) 1 (1 / 4) (Finset.univ : Finset (Fn 2)) ∧
    ¬ VersionA (n := 3) 1 (1 / 4) ∧ ¬ VersionB (n := 3) 1 (1 / 4) ∧
    VersionC (n := 3) 1 (1 / 4) (Finset.univ : Finset (Fn 3)) := by
  refine ⟨⟨constFalse 2, goodAt_half_one _⟩, ?_, versionC_univ 1 (by norm_num), ?_,
    ?_, versionC_univ 1 (by norm_num), ?_, ?_, versionC_univ 1 (by norm_num), ?_, ?_,
    versionC_univ 1 (by norm_num)⟩
  · exact versionB_iff_versionA.mpr ⟨constFalse 2, goodAt_half_one _⟩
  · exact ⟨constFalse 3, goodAt_half_one _⟩
  · exact versionB_iff_versionA.mpr ⟨constFalse 3, goodAt_half_one _⟩
  · rintro ⟨f, hf⟩
    exact goodAt_false_of_lt_half (n := 2) (by norm_num) f hf
  · intro hB
    exact (goodAt_false_of_lt_half (n := 2) (by norm_num) _
      ((versionB_iff_versionA.mp hB).choose_spec))
  · rintro ⟨f, hf⟩
    exact goodAt_false_of_lt_half (n := 3) (by norm_num) f hf
  · intro hB
    exact (goodAt_false_of_lt_half (n := 3) (by norm_num) _
      ((versionB_iff_versionA.mp hB).choose_spec))

/-! ## 8. `barrier_minimal_gap` 实际用的是哪一条 -/
/-- **口径归属**：`PRFExists`（屏障的唯一假设）**逐层就等价于 C**，不是 A/B。 -/
theorem PRFExists_iff_forall_versionC {s : ℕ → ℕ} {G : ∀ n, Finset (Fn n)} {δ : ℚ} :
    PRFExists s G δ ↔ ∀ n, VersionC (s n) δ (G n) :=
  Iff.rfl

/-- 屏障里出现的唯一假设按 C 消费（照 `barrier_minimal_gap` 的签名读）。 -/
theorem barrier_uses_versionC {s : ℕ → ℕ} {G : ∀ n, Finset (Fn n)} {δ : ℚ}
    (hPRF : PRFExists s G δ) : ∀ n, VersionC (s n) δ (G n) :=
  PRFExists_iff_forall_versionC.mp hPRF

end
end PvsNP.Advantage
