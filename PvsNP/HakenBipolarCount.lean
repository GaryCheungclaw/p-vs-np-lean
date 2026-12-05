/-
  PvsNP/HakenBipolarCount.lean — 双极限制的联合计数：好限制有多少、阈值在哪、`W` 与 `k` 的关系
  在**全限制空间** `v = vOf n = (n+1)^2`（每坐标三值，共 `3^v` 条）上，好限制 = 同时满足
  (i) `NoHoleDoubleTrue`（每个洞至多一只鸽子赋 `true`）；(ii) `NoPigeonOver ρ n (n-k)`
  （每只鸽子被赋值的洞数 `≤ n-k`）；(iii) `k ≤ #hs ρ n`（至少 `k` 个洞没被占）。
  **结论 1（好限制下界，§4）**：好限制至少 `(3·C(n,k))^(n+1)` 条。显式单射：每只鸽子
  `p < n+1` 选 `n-k` 个洞赋 `false`（`C(n,n-k)=C(n,k)` 种），盒外 `n+1` 个自由坐标三选一
  （`3^(n+1)`）；盒内不赋 `true`，故 (i) 空真、`#hs = n ≥ k`（需 `k ≤ n`）。与 `3^v` 之比
  是 `(C(n,k)/3^n)^(n+1)`：均匀三值下「很多洞存活」稀有，好限制只有指数级少。
  **结论 2（阈值，§5）**：坏集 `Bad_W = {ρ | ∃c∈π, W ≤ 宽(ρ↾c)}` 用 `HakenTailBound` 的
  `c=19/20` 尾界 `|Bad_W|·20^W ≤ 3|π|·3^v·19^W`。只要 `3|π|3^v19^W < (3C(n,k))^(n+1)·20^W`，
  就存在既好、又把 `π` 每条子句压窄到 `< W` 的限制；即阈值
  `|π| < (C(n,k)/3^n)^(n+1)·(20/19)^W/3`。
  **结论 3（`W > k`，§6，关键自检）**：`W ≤ k` 时「好」与「全窄」直接矛盾 —— 好的
  `NoPigeonOver` 使每只鸽子残余子句宽 `≥ k ≥ W`，而反驳必含一条鸽子公理，全窄要它 `< W`。
  故阈值在 `W ≤ k` 时**永远空**，单发清洗必须 `W ≥ k+1`；机检为 `threshold_forces_W_gt_k`。
  口径：`Partial = ℕ → Option Bool`，`toPartialV`/`rhoOf` 与 `HakenWideSetCount` 一致；
  好限制直接抄 `HakenBipolar.NoPigeonOver` 与 `PHPRestrictBridge.hs`。**没有** Haken size
  下界，不声称 `|π| ≥ 2^(n/8)`。零 `sorry`/`admit`/新 `axiom`；只读 import 三个既有文件。
-/
import PvsNP.HakenBipolar
import PvsNP.HakenTailBound
import PvsNP.HakenOneShotJoint
set_option linter.unusedVariables false
namespace PvsNP.HakenBipolarCount
open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure (clausesOf clausesOf_length wideSet wideSurvivesB)
open PvsNP.HakenEncode (vOf phpVar_lt_vOf phpVar_lt_sq)
open PvsNP.HakenSurvival (RV)
open PvsNP.HakenWideSetCount (toPartialV toPartialV_of_lt decode rhoOf)
open PvsNP.ResolutionWidth (clauseWidth)
open PvsNP.ResolutionRestriction (restrictClause)
open PvsNP.HakenBipolar (assignedPigeon NoPigeonOver NoPigeonOver_width_ge)
open PvsNP.PHPRestrictBridge (hs occupied pinned)
variable {n : ℕ}
/-! ## §1 定义 -/
def NoHoleDoubleTrue (n : ℕ) (g : Fin (vOf n) → RV) : Prop :=
  ∀ h, h < n → ∀ p q, p < n + 1 → q < n + 1 →
    toPartialV (vOf n) g (phpVar p h) = some true →
    toPartialV (vOf n) g (phpVar q h) = some true → p = q
def Good (n k : ℕ) (g : Fin (vOf n) → RV) : Prop :=
  NoHoleDoubleTrue n g ∧ NoPigeonOver (toPartialV (vOf n) g) n (n - k) ∧
    k ≤ (hs (toPartialV (vOf n) g) n).length
noncomputable def goodSet (n k : ℕ) : Finset (Fin (vOf n) → RV) :=
  by classical exact Finset.univ.filter (Good n k)
/-! ## §2 坐标分解 `(Fin(n+1) × Fin n) ⊕ Fin(n+1) ≃ Fin v` 与 `mkG` -/
def boxCoord (t : Fin (n + 1) × Fin n) : Fin (vOf n) :=
  ⟨phpVar t.1.1 t.2.1, phpVar_lt_vOf t.1.2 t.2.2⟩
def freeCoord (p : Fin (n + 1)) : Fin (vOf n) :=
  ⟨phpVar p.1 n, by
    have h := phpVar_lt_sq (p := p.1) (h := n) (n := n) (by omega) (by omega)
    simpa [vOf] using h⟩
theorem box_free_inj : Function.Injective (Sum.elim (boxCoord (n := n)) (freeCoord (n := n))) := by
  intro a b hab
  cases a with
  | inl a => cases b with
    | inl b =>
        simp only [Sum.elim_inl] at hab
        obtain ⟨h1, h2⟩ := phpVar_inj (Fin.ext_iff.mp hab)
        exact congrArg Sum.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
    | inr b =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact absurd (phpVar_inj (Fin.ext_iff.mp hab)).2 (by omega)
  | inr a => cases b with
    | inl b =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact absurd (phpVar_inj (Fin.ext_iff.mp hab)).2 (by omega)
    | inr b =>
        simp only [Sum.elim_inr] at hab
        exact congrArg Sum.inr (Fin.ext (phpVar_inj (Fin.ext_iff.mp hab)).1)
theorem box_free_card (n : ℕ) :
    Fintype.card ((Fin (n + 1) × Fin n) ⊕ Fin (n + 1)) = Fintype.card (Fin (vOf n)) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; unfold vOf; ring
noncomputable def coordEquiv : ((Fin (n + 1) × Fin n) ⊕ Fin (n + 1)) ≃ Fin (vOf n) :=
  Equiv.ofBijective (Sum.elim (boxCoord (n := n)) (freeCoord (n := n)))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨box_free_inj (n := n), box_free_card n⟩)
noncomputable def mkG (A : Fin (n + 1) → Finset (Fin n)) (w : Fin (n + 1) → RV)
    (x : Fin (vOf n)) : RV :=
  match (coordEquiv (n := n)).symm x with
  | Sum.inl t => if t.2 ∈ A t.1 then some false else none
  | Sum.inr p => w p
theorem mkG_box (A : Fin (n + 1) → Finset (Fin n)) (w : Fin (n + 1) → RV)
    (p : Fin (n + 1)) (h : Fin n) :
    mkG A w (boxCoord (p, h)) = (if h ∈ A p then some false else none) := by
  have h1 : coordEquiv (n := n) (Sum.inl (p, h)) = boxCoord (p, h) := rfl
  unfold mkG; rw [← h1, Equiv.symm_apply_apply]
theorem mkG_free (A : Fin (n + 1) → Finset (Fin n)) (w : Fin (n + 1) → RV)
    (p : Fin (n + 1)) : mkG A w (freeCoord p) = w p := by
  have h1 : coordEquiv (n := n) (Sum.inr p) = freeCoord p := rfl
  unfold mkG; rw [← h1, Equiv.symm_apply_apply]
theorem toPartialV_mkG_box (A : Fin (n + 1) → Finset (Fin n)) (w : Fin (n + 1) → RV)
    {p h : ℕ} (hp : p < n + 1) (hh : h < n) :
    toPartialV (vOf n) (mkG A w) (phpVar p h)
      = (if (⟨h, hh⟩ : Fin n) ∈ A ⟨p, hp⟩ then some false else none) := by
  rw [toPartialV_of_lt _ (phpVar_lt_vOf hp hh)]
  simpa [boxCoord] using mkG_box A w ⟨p, hp⟩ ⟨h, hh⟩
theorem mkG_inj {A A' : Fin (n + 1) → Finset (Fin n)} {w w' : Fin (n + 1) → RV}
    (h : ∀ x, mkG A w x = mkG A' w' x) : A = A' ∧ w = w' := by
  refine ⟨?_, ?_⟩
  · funext p; apply Finset.ext; intro hh
    have hb := h (boxCoord (p, hh)); rw [mkG_box, mkG_box] at hb
    by_cases h1 : hh ∈ A p
    · by_cases h2 : hh ∈ A' p
      · simp [h1, h2]
      · exact absurd hb (by simp [h1, h2])
    · by_cases h2 : hh ∈ A' p
      · exact absurd hb (by simp [h1, h2])
      · simp [h1, h2]
  · funext p; have hf := h (freeCoord p); rwa [mkG_free, mkG_free] at hf
/-! ## §3 `mkG` 是好限制 -/
theorem mkG_noHoleDoubleTrue (A : Fin (n + 1) → Finset (Fin n)) (w : Fin (n + 1) → RV) :
    NoHoleDoubleTrue n (mkG A w) := by
  intro h hh p q hp hq h1 h2
  have e1 : toPartialV (vOf n) (mkG A w) (phpVar p h)
      = (if (⟨h, hh⟩ : Fin n) ∈ A ⟨p, hp⟩ then some false else none) :=
    toPartialV_mkG_box A w hp hh
  rw [e1] at h1
  by_cases hc : (⟨h, hh⟩ : Fin n) ∈ A ⟨p, hp⟩ <;> simp [hc] at h1
theorem length_filter_range (N : ℕ) (T : Finset ℕ) (hT : ∀ x ∈ T, x < N) :
    ((List.range N).filter (fun x => decide (x ∈ T))).length = T.card := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
    List.toFinset_filter, List.toFinset_range]
  have hfilter : (Finset.range N).filter (fun x => decide (x ∈ T) = true)
      = (Finset.range N).filter (fun x => x ∈ T) := by
    apply Finset.filter_congr; intro x _; simp
  have hEq : (Finset.range N).filter (fun x => x ∈ T) = T := by
    apply Finset.Subset.antisymm
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hT x hx), hx⟩
  rw [hfilter, hEq]
theorem assignedPigeon_mkG (A : Fin (n + 1) → Finset (Fin n)) (w : Fin (n + 1) → RV)
    {p : ℕ} (hp : p < n + 1) :
    assignedPigeon (toPartialV (vOf n) (mkG A w)) n p = (A ⟨p, hp⟩).card := by
  unfold assignedPigeon
  have hcongr : (List.range n).filter
        (fun h => !(toPartialV (vOf n) (mkG A w) (phpVar p h)).isNone)
      = (List.range n).filter (fun h => decide (h ∈ (A ⟨p, hp⟩).image Fin.val)) := by
    apply List.filter_congr; intro h hmem
    have hlt : h < n := List.mem_range.mp hmem
    have hmemimg : (⟨h, hlt⟩ : Fin n) ∈ A ⟨p, hp⟩ ↔ h ∈ (A ⟨p, hp⟩).image Fin.val := by
      constructor
      · intro hx; exact Finset.mem_image.mpr ⟨⟨h, hlt⟩, hx, rfl⟩
      · intro hx; obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp hx
        rwa [show y = ⟨h, hlt⟩ from Fin.ext hyv] at hy
    rw [toPartialV_mkG_box A w hp hlt]
    by_cases hc : (⟨h, hlt⟩ : Fin n) ∈ A ⟨p, hp⟩
    · simp [hc, hmemimg.mp hc]
    · have himg : h ∉ (A ⟨p, hp⟩).image Fin.val := fun hx => hc (hmemimg.mpr hx)
      simp [hc, himg]
  rw [hcongr, length_filter_range n _ (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact y.2)]
  exact Finset.card_image_of_injective _ (fun a b hab => Fin.ext hab)
theorem mkG_noPigeonOver (A : Fin (n + 1) → Finset (Fin n)) (w : Fin (n + 1) → RV)
    (hA : ∀ p, (A p).card = n - k) :
    NoPigeonOver (toPartialV (vOf n) (mkG A w)) n (n - k) := by
  intro p hp; rw [assignedPigeon_mkG A w hp]; exact le_of_eq (hA ⟨p, hp⟩)
theorem filter_true_eq_self {α : Type*} {p : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.filter_cons, h a List.mem_cons_self]
      simp only [ite_true, List.cons.injEq, true_and]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem mkG_hs_length (A : Fin (n + 1) → Finset (Fin n)) (w : Fin (n + 1) → RV) :
    (hs (toPartialV (vOf n) (mkG A w)) n).length = n := by
  have hocc : ∀ h, h < n → occupied (toPartialV (vOf n) (mkG A w)) n h = false := by
    intro h hlt; unfold occupied; rw [List.any_eq_false]; intro p hp
    have hp' : p < n + 1 := List.mem_range.mp hp
    have hval := toPartialV_mkG_box A w hp' hlt
    unfold pinned; rw [hval]
    by_cases hc : (⟨h, hlt⟩ : Fin n) ∈ A ⟨p, hp'⟩ <;> simp [hc]
  have hself : (List.range n).filter
        (fun h => !occupied (toPartialV (vOf n) (mkG A w)) n h) = List.range n := by
    apply filter_true_eq_self; intro h hmem
    rw [hocc h (List.mem_range.mp hmem)]; rfl
  unfold hs; rw [hself, List.length_range]
theorem mkG_good (A : Fin (n + 1) → Finset (Fin n)) (w : Fin (n + 1) → RV)
    (hA : ∀ p, (A p).card = n - k) (hk : k ≤ n) : Good n k (mkG A w) :=
  ⟨mkG_noHoleDoubleTrue A w, mkG_noPigeonOver A w hA, by rw [mkG_hs_length]; exact hk⟩
/-! ## §4 好限制下界 `(3·C(n,k))^(n+1)` -/
theorem card_holeSubsets (m : ℕ) :
    Nat.card {s : Finset (Fin n) // s.card = m} = n.choose m := by
  have hsp : Nat.card {s : Finset (Fin n) // s.card = m}
      = ((Finset.univ : Finset (Fin n)).powersetCard m).card :=
    Nat.subtype_card _ (fun s => by rw [Finset.mem_powersetCard]; simp)
  rw [hsp, Finset.card_powersetCard m]; simp
theorem mkIdx_inj {k : ℕ} :
    Function.Injective (fun z : ((p : Fin (n + 1)) → {s : Finset (Fin n) // s.card = n - k})
      × (Fin (n + 1) → RV) => mkG (fun p => (z.1 p).1) z.2) := by
  rintro ⟨A, w⟩ ⟨A', w'⟩ h
  obtain ⟨hA, hw⟩ := mkG_inj (n := n) (A := fun p => (A p).1) (A' := fun p => (A' p).1)
    (w := w) (w' := w') (fun x => congrFun h x)
  rw [show A = A' from funext fun p => Subtype.ext (congrFun hA p), hw]
theorem card_good_ge (hk : k ≤ n) :
    (3 * n.choose k) ^ (n + 1) ≤ (goodSet n k).card := by
  classical
  have hinj : Function.Injective
      (fun z : ((p : Fin (n + 1)) → {s : Finset (Fin n) // s.card = n - k})
          × (Fin (n + 1) → RV) =>
        (⟨mkG (fun p => (z.1 p).1) z.2, mkG_good (fun p => (z.1 p).1) z.2 (fun p => (z.1 p).2) hk⟩
          : {g : Fin (vOf n) → RV // Good n k g})) := by
    rintro z z' hzz; exact mkIdx_inj (congrArg Subtype.val hzz)
  have hle : Nat.card (((p : Fin (n + 1)) → {s : Finset (Fin n) // s.card = n - k})
      × (Fin (n + 1) → RV)) ≤ Nat.card {g : Fin (vOf n) → RV // Good n k g} :=
    Nat.card_le_card_of_injective _ hinj
  have hI : Nat.card ((p : Fin (n + 1)) → {s : Finset (Fin n) // s.card = n - k})
      = (n.choose (n - k)) ^ (n + 1) := by
    rw [Nat.card_pi, Finset.prod_congr rfl (fun p _ => card_holeSubsets (n := n) (n - k)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hJ : Nat.card (Fin (n + 1) → RV) = 3 ^ (n + 1) := by
    rw [Nat.card_fun, Nat.card_fin, PvsNP.HakenTailBound.card_RV_eq]
  rw [Nat.card_prod, hI, hJ, Nat.choose_symm hk] at hle
  rw [show Nat.card {g : Fin (vOf n) → RV // Good n k g} = (goodSet n k).card from
    Nat.subtype_card (goodSet n k) (fun g => by simp [goodSet])] at hle
  calc (3 * n.choose k) ^ (n + 1) = 3 ^ (n + 1) * n.choose k ^ (n + 1) := by rw [mul_pow]
    _ = n.choose k ^ (n + 1) * 3 ^ (n + 1) := Nat.mul_comm _ _
    _ ≤ (goodSet n k).card := hle
/-! ## §5 坏集上界与 `|π|` 阈值（`HakenTailBound` 的 `c = 19/20`） -/
noncomputable def badClause (n W : ℕ) (c : Clause) : Finset (Fin (vOf n) → RV) :=
  Finset.univ.filter (fun g => W ≤ clauseWidth (restrictClause (toPartialV (vOf n) g) c))
noncomputable def badW (n W : ℕ) (π : ResProof) : Finset (Fin (vOf n) → RV) :=
  Finset.univ.filter (fun g => ∃ c ∈ clausesOf π,
    W ≤ clauseWidth (restrictClause (toPartialV (vOf n) g) c))
theorem card_badClause_le (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n) (hW1 : 1 ≤ W)
    (hcond : clauseWidth c ≤ 2 * W + 1) :
    (badClause n W c).card * 20 ^ W ≤ 3 ^ (vOf n) * 19 ^ W := by
  classical
  have hbridge : (badClause n W c).card
      = (Finset.univ.filter (fun i : Fin (3 ^ vOf n) =>
          W ≤ clauseWidth (restrictClause (rhoOf n i) c))).card := by
    rw [badClause,
      ← Fintype.card_subtype (fun g : Fin (vOf n) → RV =>
        W ≤ clauseWidth (restrictClause (toPartialV (vOf n) g) c)),
      ← Fintype.card_subtype (fun i : Fin (3 ^ vOf n) =>
        W ≤ clauseWidth (restrictClause (rhoOf n i) c))]
    exact (Fintype.card_congr ((decode (vOf n)).subtypeEquiv (fun i => Iff.rfl))).symm
  rw [hbridge]
  have hwide : (Finset.univ.filter (fun i : Fin (3 ^ vOf n) =>
        W ≤ clauseWidth (restrictClause (rhoOf n i) c))) = wideSet W (rhoOf n) c := by
    ext i
    simp only [wideSet, Finset.mem_filter, Finset.mem_univ, true_and, wideSurvivesB,
      decide_eq_true_eq]
  rw [hwide]
  exact PvsNP.HakenTailBound.card_wideSet_tail c hin hW1 hcond
theorem card_badW_le {π : ResProof} {W : ℕ}
    (hper : ∀ c ∈ clausesOf π,
      (badClause n W c).card * 20 ^ W ≤ 3 ^ (vOf n) * 19 ^ W) :
    (badW n W π).card * 20 ^ W ≤ 3 * π.length * (3 ^ (vOf n) * 19 ^ W) := by
  classical
  set B := 3 ^ (vOf n) * 19 ^ W with hB
  have hsub : badW n W π ⊆ (clausesOf π).toFinset.biUnion (badClause n W) := by
    intro g hg
    rw [badW, Finset.mem_filter] at hg
    obtain ⟨-, c, hc, hWc⟩ := hg
    exact Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hc, by
      rw [badClause, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hWc⟩⟩
  have h1 : (badW n W π).card ≤ ((clausesOf π).toFinset.biUnion (badClause n W)).card :=
    Finset.card_le_card hsub
  have h2 : ((clausesOf π).toFinset.biUnion (badClause n W)).card
      ≤ (clausesOf π).toFinset.card * (B / 20 ^ W) := by
    refine le_trans Finset.card_biUnion_le ?_
    have hle : ∀ c ∈ (clausesOf π).toFinset, (badClause n W c).card ≤ B / 20 ^ W := by
      intro c hc; rw [hB]
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (hper c (List.mem_toFinset.mp hc))
    calc ∑ c ∈ (clausesOf π).toFinset, (badClause n W c).card
        ≤ ∑ c ∈ (clausesOf π).toFinset, (B / 20 ^ W) := Finset.sum_le_sum hle
      _ = (clausesOf π).toFinset.card * (B / 20 ^ W) := by rw [Finset.sum_const, smul_eq_mul]
  have hlen : (clausesOf π).toFinset.card ≤ 3 * π.length := by
    have h := List.toFinset_card_le (l := clausesOf π); rwa [clausesOf_length] at h
  calc (badW n W π).card * 20 ^ W
      ≤ ((clausesOf π).toFinset.card * (B / 20 ^ W)) * 20 ^ W :=
          Nat.mul_le_mul_right _ (le_trans h1 h2)
    _ = (clausesOf π).toFinset.card * ((B / 20 ^ W) * 20 ^ W) := by rw [mul_assoc]
    _ ≤ (clausesOf π).toFinset.card * B :=
          Nat.mul_le_mul_left _ (Nat.div_mul_le_self B (20 ^ W))
    _ ≤ (3 * π.length) * B := Nat.mul_le_mul_right _ hlen
    _ = 3 * π.length * (3 ^ (vOf n) * 19 ^ W) := by rw [hB]
theorem exists_good_narrow {k W : ℕ} {π : ResProof}
    (hW1 : 1 ≤ W) (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hcond : ∀ c ∈ clausesOf π, clauseWidth c ≤ 2 * W + 1) (hk : k ≤ n)
    (hthresh : 3 * π.length * (3 ^ (vOf n) * 19 ^ W) < (3 * n.choose k) ^ (n + 1) * 20 ^ W) :
    ∃ g : Fin (vOf n) → RV,
      Good n k g ∧ ∀ c ∈ clausesOf π, clauseWidth (restrictClause (toPartialV (vOf n) g) c) < W := by
  classical
  have hGle : (3 * n.choose k) ^ (n + 1) ≤ (goodSet n k).card := card_good_ge (n := n) hk
  have hper : ∀ c ∈ clausesOf π,
      (badClause n W c).card * 20 ^ W ≤ 3 ^ (vOf n) * 19 ^ W :=
    fun c hc => card_badClause_le (n := n) c (hin c hc) hW1 (hcond c hc)
  have hBadLt : (badW n W π).card < (goodSet n k).card := by
    rw [← Nat.mul_lt_mul_right (show 0 < 20 ^ W by positivity)]
    calc (badW n W π).card * 20 ^ W
        ≤ 3 * π.length * (3 ^ (vOf n) * 19 ^ W) := card_badW_le (n := n) hper
      _ < (3 * n.choose k) ^ (n + 1) * 20 ^ W := hthresh
      _ ≤ (goodSet n k).card * 20 ^ W := Nat.mul_le_mul_right _ hGle
  have hnotsub : ¬ goodSet n k ⊆ badW n W π := by
    intro hsub; have := Finset.card_le_card hsub; omega
  obtain ⟨g, hgG, hgBad⟩ := Finset.not_subset.mp hnotsub
  refine ⟨g, (Finset.mem_filter.mp hgG).2, fun c hc => ?_⟩
  by_contra hle
  exact hgBad (by
    rw [badW, Finset.mem_filter]
    exact ⟨Finset.mem_univ g, c, hc, Nat.le_of_not_lt hle⟩)
/-! ## §6 关键自检：`W ≤ k` 时「好 ∧ 全窄」为空 ⇒ 阈值必须 `W > k` -/
theorem no_good_narrow_of_W_le_k {k W : ℕ} {π : ResProof}
    (href : IsRefutation π (php n)) (hk : k ≤ n) (hWk : W ≤ k)
    (g : Fin (vOf n) → RV) :
    ¬ (Good n k g ∧
        ∀ c ∈ clausesOf π, clauseWidth (restrictClause (toPartialV (vOf n) g) c) < W) := by
  rintro ⟨⟨-, hpo, -⟩, hnarrow⟩
  obtain ⟨p, hp, hpc⟩ :=
    PvsNP.HakenOneShotJoint.exists_pigeonClause_mem_clausesOf (n := n) href
  have hge : k ≤ clauseWidth (restrictClause (toPartialV (vOf n) g) (pigeonClause n p)) :=
    PvsNP.HakenBipolar.NoPigeonOver_width_ge (ρ := toPartialV (vOf n) g) (n := n)
      (m := n - k) (p := p) (k := k) rfl hk hp hpo
  have hlt := hnarrow (pigeonClause n p) hpc
  omega
theorem threshold_forces_W_gt_k {k W : ℕ} {π : ResProof}
    (hW1 : 1 ≤ W) (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hcond : ∀ c ∈ clausesOf π, clauseWidth c ≤ 2 * W + 1)
    (hk : k ≤ n) (href : IsRefutation π (php n))
    (hthresh : 3 * π.length * (3 ^ (vOf n) * 19 ^ W) < (3 * n.choose k) ^ (n + 1) * 20 ^ W) :
    k < W := by
  obtain ⟨g, hgood, hnarrow⟩ := exists_good_narrow (n := n) hW1 hin hcond hk hthresh
  by_contra hcon
  exact no_good_narrow_of_W_le_k (n := n) href hk (Nat.le_of_not_lt hcon) g ⟨hgood, hnarrow⟩
theorem threshold_empty_at_W_eq_k {k : ℕ} {π : ResProof}
    (hk1 : 1 ≤ k) (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hcond : ∀ c ∈ clausesOf π, clauseWidth c ≤ 2 * k + 1)
    (hk : k ≤ n) (href : IsRefutation π (php n)) :
    ¬ (3 * π.length * (3 ^ (vOf n) * 19 ^ k) < (3 * n.choose k) ^ (n + 1) * 20 ^ k) := by
  intro hthresh
  obtain ⟨g, hgood, hnarrow⟩ :=
    exists_good_narrow (n := n) (k := k) (W := k) hk1 hin hcond hk hthresh
  exact no_good_narrow_of_W_le_k (n := n) href hk (le_refl k) g ⟨hgood, hnarrow⟩
/-! ## §7 界面非空与数值读数 -/
example : ∃ g : Fin (vOf n) → RV, Good n n g :=
  ⟨mkG (fun _ => ∅) (fun _ => none),
    mkG_good (fun _ => ∅) (fun _ => none) (fun p => by simp) (le_refl n)⟩
example (k W : ℕ) (hk : k ≤ n) :
    3 * ([] : ResProof).length * (3 ^ (vOf n) * 19 ^ W)
      < (3 * n.choose k) ^ (n + 1) * 20 ^ W := by
  have hC : 0 < n.choose k := Nat.choose_pos hk
  simp; positivity
-- 好限制下界 `(3·C(n,n/4))^(n+1)` 与全空间之比（指数级小）；阈值因子 `C(n,k)/3^n`。
#eval List.map (fun n => (n, (3 * Nat.choose n (n / 4)) ^ (n + 1),
    ((3 * Nat.choose n (n / 4) : ℚ) ^ (n + 1)) / (3 : ℚ) ^ (vOf n),
    ((Nat.choose n (n / 4) : ℚ) / 3 ^ n))) [4, 8, 12]
end PvsNP.HakenBipolarCount
