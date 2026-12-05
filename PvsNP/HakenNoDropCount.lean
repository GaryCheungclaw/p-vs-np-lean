/-
  PvsNP/HakenNoDropCount.lean — `noDropSet` 的精确计数：`|noDrop| = 2^v`、`4·2^v ≤ 3^v`

  ## 做什么

  `HakenWidthWFix.size_lower_of_iteration_noDrop` 的主定理把「至多 1/4 的限制 μ 不降」
  留成假设 `hno : 4·|noDropSet| ≤ |ι|`。本文件把这句假设在**标准全限制族**上证掉：

  * `v = n(n+1)` 是 `php n` 的变元数（`n+1` 只鸽子 × `n` 个洞）；
  * 全限制族 `ι = Fin (3^v)`：每个变元三值等可能（`none` / `some false` / `some true`），
    共 `3^v` 条限制，经 `decode` 与 `Fin v → RV` 一一对应；
  * `noDrop`（没有任何鸽子被钉死）= 每条限制里**没有变元取 `some true`**；
    每个变元只剩 `none` / `some false` 两种选法，故恰有 `2^v` 条；
  * 纯算术：`4·2^v ≤ 3^v`（`v ≥ 6`；基例 `4·2^6 = 256 ≤ 729 = 3^6`，
    之后每步 `×2` 对 `×3`）；
  * 收口 `hno_all : 4 * |noDropSet| ≤ |ι| = 3^v`，可直接喂主定理。

  ## 口径

  与 `HakenMeasure` 一致：`Partial = ℕ → Option Bool`，`pinned n ρ p := ∃ h < n,
  ρ (phpVar p h) = some true`。这里只把 `Fin (n(n+1))` 按
  `finProdFinEquiv` 解成「洞 `h < n` × 鸽子 `p < n+1`」，再把三值函数铺成 `Partial`
  （范围外一律 `none`）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`；只读 import `HakenWidthWFix`（它转手
  import 了 `HakenMeasure` / `HakenSurvival` / `HakenIterate`）。只写本文件。
-/
import PvsNP.HakenWidthWFix
import PvsNP.HakenMeasure

namespace PvsNP.HakenNoDropCount

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure
open PvsNP.HakenSurvival (RV card_surv_local)

/-! ## §1 变元编号：`Fin (n(n+1))` ↔ 洞 × 鸽子 -/

/-- `Fin (n(n+1))` 与「洞 `Fin n` × 鸽子 `Fin (n+1)`」的双射。 -/
noncomputable def pairOf {n : ℕ} (x : Fin (n * (n + 1))) : Fin n × Fin (n + 1) :=
  (finProdFinEquiv (m := n) (n := n + 1)).symm x

/-- 第 `x` 个变元在 `phpVar` 编号下的名字：`(洞 h, 鸽子 p) ↦ phpVar p h`。 -/
noncomputable def varOf {n : ℕ} (x : Fin (n * (n + 1))) : ℕ :=
  phpVar (pairOf x).2.val (pairOf x).1.val

/-- `varOf` 单射（两个坐标都由 `phpVar` 的单射性 + 双射还原）。 -/
theorem varOf_injective {n : ℕ} : Function.Injective (varOf (n := n)) := by
  intro x y h
  have hp := phpVar_inj h
  have hpair : pairOf x = pairOf y := by
    refine Prod.ext ?_ ?_
    · exact Fin.ext hp.2
    · exact Fin.ext hp.1
  exact (finProdFinEquiv (m := n) (n := n + 1)).symm.injective hpair

/-! ## §2 三值函数 → `Partial` -/

/-- 把 `Fin (n(n+1)) → RV` 铺成 `Partial`：`vars` 范围外一律 `none`。 -/
noncomputable def toPartial {n : ℕ} (g : Fin (n * (n + 1)) → RV) : Partial :=
  fun w => if h : ∃ x, varOf x = w then g (Classical.choose h) else none

/-- 在变元自己的位置上取回原值。 -/
theorem toPartial_varOf {n : ℕ} (g : Fin (n * (n + 1)) → RV) (x : Fin (n * (n + 1))) :
    toPartial g (varOf x) = g x := by
  unfold toPartial
  have hex : ∃ y, varOf y = varOf x := ⟨x, rfl⟩
  rw [dite_eq_left hex]
  have hc : Classical.choose hex = x := varOf_injective (Classical.choose_spec hex)
  rw [hc]

/-- 不在变元范围内的编号一律 `none`。 -/
theorem toPartial_none_of_not_mem {n : ℕ} {g : Fin (n * (n + 1)) → RV} {w : ℕ}
    (h : ¬ ∃ x, varOf (n := n) x = w) : toPartial g w = none := by
  unfold toPartial
  rw [dite_eq_right h]

/-! ## §3 「被钉」的语义桥 -/

/-- **`pinned` 的坐标读数**：`toPartial g` 把鸽子 `p` 钉死，当且仅当某个变元
    （对应洞 `h < n`、鸽子 `p`）在 `g` 里取 `some true`。 -/
theorem pinned_toPartial_iff {n p : ℕ} {g : Fin (n * (n + 1)) → RV} :
    pinned n (toPartial g) p ↔
      ∃ x : Fin (n * (n + 1)),
        (pairOf x).2.val = p ∧ (pairOf x).1.val < n ∧ g x = some true := by
  constructor
  · rintro ⟨h, hh, hv⟩
    have hex : ∃ x, varOf (n := n) x = phpVar p h := by
      by_contra hno
      rw [toPartial_none_of_not_mem hno] at hv
      exact (by cases hv)
    have hvx : varOf (Classical.choose hex) = phpVar p h := Classical.choose_spec hex
    have hpj := phpVar_inj (by simpa [varOf] using hvx)
    refine ⟨Classical.choose hex, hpj.1, ?_, ?_⟩
    · omega
    · have ht := toPartial_varOf g (Classical.choose hex)
      rw [hvx] at ht
      exact ht.symm.trans hv
  · rintro ⟨x, hp, hh, hx⟩
    refine ⟨(pairOf x).1.val, hh, ?_⟩
    have hvx : varOf x = phpVar p (pairOf x).1.val := by
      simp [varOf, hp]
    rw [← hvx, toPartial_varOf, hx]

/-! ## §4 测度满值 ⇔ 没有任何变元取 `some true` -/

/-- **μ 的饱和条件**：`μ = n+1`（所有鸽子都活着）当且仅当 `g` 里没有 `some true`。 -/
theorem mu_toPartial_eq_succ_iff {n : ℕ} {g : Fin (n * (n + 1)) → RV} :
    mu n (toPartial g) = n + 1 ↔ ∀ x, g x ≠ some true := by
  constructor
  · intro hμ x hx
    set p := (pairOf x).2.val with hpdef
    have hp : p < n + 1 := (pairOf x).2.isLt
    have hh : (pairOf x).1.val < n := (pairOf x).1.isLt
    have hpin : pinned n (toPartial g) p :=
      pinned_toPartial_iff.mpr ⟨x, rfl, hh, hx⟩
    have hle := mu_le_of_pinned (n := n) (ρ := toPartial g) (p₀ := p) hp hpin
    omega
  · intro hall
    have halive : alive n (toPartial g) = Finset.range (n + 1) := by
      ext p
      rw [mem_alive, Finset.mem_range]
      constructor
      · rintro ⟨h1, -⟩; exact h1
      · intro hp
        refine ⟨hp, ?_⟩
        intro hpin
        obtain ⟨x, -, -, hx⟩ := pinned_toPartial_iff.mp hpin
        exact hall x hx
    unfold mu
    rw [halive, Finset.card_range]

/-- **`noDropB` 的计数化**：以空限制为基准，「μ 没降」⇔ 没有变元取 `some true`。 -/
theorem noDropB_toPartial_iff {n : ℕ} {g : Fin (n * (n + 1)) → RV} :
    noDropB n (fun _ => (none : Option Bool)) (toPartial g) = true ↔
      ∀ x, g x ≠ some true := by
  have hμ0 : mu n (fun _ => (none : Option Bool)) = n + 1 := mu_empty n
  have hiff := mu_toPartial_eq_succ_iff (n := n) (g := g)
  have hle : mu n (toPartial g) ≤ n + 1 := mu_le_succ n _
  constructor
  · intro hb
    have hnot : ¬ (mu n (toPartial g) < n + 1) := by
      intro hlt
      unfold noDropB at hb
      rw [hμ0, decide_eq_true hlt] at hb
      exact Bool.false_ne_true hb
    exact hiff.mp (by omega)
  · intro hall
    have heq : mu n (toPartial g) = n + 1 := hiff.mpr hall
    unfold noDropB
    rw [hμ0, heq]
    simp

/-! ## §5 全限制族 `Fin (3^v)` 与 `noDropSet` 的精确基数 -/

/-- `Fin (3^v)` 与三值函数空间的双射（两边都是 `3^v` 个元素）。 -/
noncomputable def decode (v : ℕ) : Fin (3 ^ v) ≃ (Fin v → RV) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_pi_const]
    simp)

/-- 标准限制族：第 `i` 个三值串铺成的 `Partial`。 -/
noncomputable def rhoOf (n : ℕ) : Fin (3 ^ (n * (n + 1))) → Partial :=
  fun i => toPartial ((decode (n * (n + 1))) i)

/-- **主计数等式**：空限制下，`noDropSet` 的基数恰为 `2^(n(n+1))`
    （每个变元只能 `none` 或 `some false`）。 -/
theorem card_noDropSet (n : ℕ) :
    (noDropSet n (fun _ => (none : Option Bool)) (rhoOf n)).card
      = 2 ^ (n * (n + 1)) := by
  classical
  let P : Fin (3 ^ (n * (n + 1))) → Prop := fun i =>
    noDropB n (fun _ => (none : Option Bool)) (rhoOf n i) = true
  have hPeq : ∀ i, P i ↔ ∀ x, (decode (n * (n + 1)) i) x ≠ some true := by
    intro i
    exact noDropB_toPartial_iff (n := n) (g := decode (n * (n + 1)) i)
  change (Finset.univ.filter P).card = 2 ^ (n * (n + 1))
  have hsp : Nat.card {i : Fin (3 ^ (n * (n + 1))) // P i}
      = (Finset.univ.filter P).card :=
    Nat.subtype_card (Finset.univ.filter P) (fun i => by simp)
  rw [← hsp]
  have he : Nat.card {i : Fin (3 ^ (n * (n + 1))) // P i}
      = Nat.card {g : Fin (n * (n + 1)) → RV // ∀ x, g x ≠ some true} := by
    refine Nat.card_congr ?_
    exact (decode (n * (n + 1))).subtypeEquiv (fun i => hPeq i)
  rw [he]
  simpa using card_surv_local (n * (n + 1)) (fun _ : Fin (n * (n + 1)) => true)

/-! ## §6 纯算术：`4·2^v ≤ 3^v`（`v ≥ 6`） -/

/-- 从 `v = 6` 起，`4·2^v ≤ 3^v` 对一切 `v ≥ 6` 成立（每步 `×2` 对 `×3`）。 -/
theorem four_mul_two_pow_le_three_pow_add (k : ℕ) :
    4 * 2 ^ (6 + k) ≤ 3 ^ (6 + k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have e : 6 + (k + 1) = (6 + k) + 1 := by omega
      rw [e, pow_succ, pow_succ]
      calc 4 * (2 ^ (6 + k) * 2) = 2 * (4 * 2 ^ (6 + k)) := by ring
        _ ≤ 2 * 3 ^ (6 + k) := Nat.mul_le_mul_left 2 ih
        _ ≤ 3 * 3 ^ (6 + k) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 3 ^ (6 + k) * 3 := by ring

theorem four_mul_two_pow_le_three_pow_of_ge {v : ℕ} (hv : 6 ≤ v) :
    4 * 2 ^ v ≤ 3 ^ v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
  exact four_mul_two_pow_le_three_pow_add k

/-- `php n` 的变元数 `v = n(n+1)` 在 `n ≥ 2` 时至少 `6`。 -/
theorem six_le_vars {n : ℕ} (hn : 2 ≤ n) : 6 ≤ n * (n + 1) := by
  have h2 : 3 ≤ n + 1 := by omega
  have h := Nat.mul_le_mul hn h2
  simpa using h

/-- **算术收口**：`v = n(n+1)`、`n ≥ 2` 时 `4·2^v ≤ 3^v`。 -/
theorem four_mul_two_pow_le_three_pow_php {n : ℕ} (hn : 2 ≤ n) :
    4 * 2 ^ (n * (n + 1)) ≤ 3 ^ (n * (n + 1)) :=
  four_mul_two_pow_le_three_pow_of_ge (six_le_vars hn)

/-! ## §7 收口：`hno_all` 与主定理接口 -/

/-- **`hno_all`**：标准全限制族上 `4·|noDropSet| ≤ |ι|`（`ι = Fin (3^(n(n+1)))`）。
    这正是 `size_lower_of_iteration_noDrop` 的 `hno` 参数。 -/
theorem hno_all (n : ℕ) (hn : 2 ≤ n) :
    4 * (noDropSet n (fun _ => (none : Option Bool)) (rhoOf n)).card
      ≤ Fintype.card (Fin (3 ^ (n * (n + 1)))) := by
  rw [card_noDropSet n, Fintype.card_fin]
  exact four_mul_two_pow_le_three_pow_php hn

/-- **接上主定理**：把 `hno_all` 代进 `size_lower_of_iteration_noDrop`，
    其余假设原样保留，得到 `2^t ≤ proofSize π`。 -/
theorem size_lower_of_iteration_noDrop_hnoAll {n W t B : ℕ} (hn : 2 ≤ n)
    {φ : CNF} {π : ResProof}
    (href : IsRefutation π φ)
    (hB : ∀ c ∈ clausesOf π, (wideSet W (rhoOf n) c).card ≤ B)
    (hcard : 4 * B * 2 ^ t ≤ Fintype.card (Fin (3 ^ (n * (n + 1)))))
    (hpos : 0 < B)
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n (fun _ => (none : Option Bool)) W π (rhoOf n)) :
    2 ^ t ≤ proofSize π :=
  PvsNP.HakenWidthWFix.size_lower_of_iteration_noDrop n
    (fun _ => (none : Option Bool)) W φ π (rhoOf n)
    href hB hcard hpos (hno_all n hn) hnotbad

/-! ## §8 具体数字（`#eval`，非证明） -/

-- n = 2：v = 6；noDrop 计数 2^6 = 64，全族 3^6 = 729；4·64 = 256 ≤ 729
#eval (2 ^ (2 * 3), 3 ^ (2 * 3), 4 * 2 ^ (2 * 3))

end PvsNP.HakenNoDropCount
