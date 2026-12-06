/-
  PvsNP/HakenTailBound.lean — 把 OneShotCount 的 `C(w,W)` 换成二项尾界（纯算术）

  ## 做什么

  `HakenOneShotCount.card_wideSet_le_choose` 把一条宽 `w` 的子句的坏限制数
  上界成 `C(w,W)·3^(v-W)`（挑 `W` 个变元全 `none`，其余坐标任意三选一）。
  本文件把它升级成**二项尾界**：坏限制恰是「子句的 `w` 个变元里至少 `W` 个读 `none`」，
  于是那 `w` 个坐标上的赋值数是

    `tail w W = Σ_{j=W}^{w} C(w,j)·2^(w-j)`，

  其余 `v-w` 个坐标任意三选一。关键事实是 `tail w W ≤ 2·C(w,W)·2^(w-W)`（相邻项比 ≥2 的几何级数），
  而当 `W ≥ (w-1)/2` 时 `2·C(w,W)·2^(w-W)·20^W ≤ 3^w·19^W`（`c = 19/20`）。

  这给出逐子句

    `|wideSet W (rhoOf n) c| · 20^W ≤ 3^v · 19^W`，

  并进而把 union bound 的阈值从「衰减」翻成「指数增长」：
  `3·|π|·19^W < 20^W`（`W = n/2`）即可 ⇒ 存在一条限制把全部子句压到宽度 `< W`。
  即 `|π| < (20/19)^(n/2) / 3`，约为 `2^(0.037n)/3`。

  ## 诚实条款

  * 本文件**没有**完整 Haken size 下界；只交「二项尾界 + 更强的一次清洗阈值」。
  * 零 `sorry` / 零新增 `axiom`；只读 import `HakenOneShotCount`，只写本文件。
-/
import PvsNP.HakenOneShotCount

namespace PvsNP.HakenTailBound
open PvsNP.ProofAnalysis
open PvsNP.HakenMeasure
open PvsNP.HakenEncode (vOf)
open PvsNP.HakenSurvival (RV)
open PvsNP.ResolutionWidth (clauseWidth clauseVars clauseWidth_mono)
open PvsNP.ResolutionRestriction (restrictClause mem_restrictClause)
open PvsNP.HakenWideSetCount
  (toPartialV toPartialV_of_lt decode rhoOf varSet mem_varSet varSet_card)
open PvsNP.HakenOneShotCount (le_noneSet_of_wide)

variable {n : ℕ}

/-! ## §1 二项尾和与几何级数上界 -/

/-- 单项：`C(w,j)·2^(w-j)`。 -/
def term (w j : ℕ) : ℕ := w.choose j * 2 ^ (w - j)

/-- 二项尾和（平移成 range 形式）：`Σ_{j=W}^{w} C(w,j)·2^(w-j)`。 -/
def tail (w W : ℕ) : ℕ := ∑ k ∈ Finset.range (w - W + 1), term w (W + k)

/-- 中央二项系数在 `j ≥ w/2` 上单调不增：`C(w,j+1) ≤ C(w,j)`。 -/
theorem choose_succ_le_self {w j : ℕ} (hjw : j < w) (h : w ≤ 2 * j + 1) :
    w.choose (j + 1) ≤ w.choose j := by
  have hkey : w.choose (j + 1) * (j + 1) = w.choose j * (w - j) :=
    Nat.choose_succ_right_eq w j
  have hle : w - j ≤ j + 1 := by omega
  have h2 : w.choose j * (w - j) ≤ w.choose j * (j + 1) := Nat.mul_le_mul_left _ hle
  rw [← hkey] at h2
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

/-- 相邻尾项至少减半：`2·term w (j+1) ≤ term w j`（`j ≥ W`, `w ≤ 2W+1`）。 -/
theorem term_halves {w W j : ℕ} (hW : w ≤ 2 * W + 1) (hjW : W ≤ j) (hjw : j < w) :
    2 * term w (j + 1) ≤ term w j := by
  unfold term
  have hwj : w ≤ 2 * j + 1 := by omega
  have hch : w.choose (j + 1) ≤ w.choose j := choose_succ_le_self hjw hwj
  have hexp : 2 * 2 ^ (w - (j + 1)) = 2 ^ (w - j) := by
    rw [Nat.mul_comm, ← pow_succ]
    congr 1
    omega
  calc 2 * (w.choose (j + 1) * 2 ^ (w - (j + 1)))
      = w.choose (j + 1) * (2 * 2 ^ (w - (j + 1))) := by ring
    _ = w.choose (j + 1) * 2 ^ (w - j) := by rw [hexp]
    _ ≤ w.choose j * 2 ^ (w - j) := Nat.mul_le_mul_right _ hch

/-- 部分尾和：`Σ_{k=0}^{d} term w (W+k) + term w (W+d) ≤ 2·term w W`。 -/
theorem tail_aux {w W : ℕ} (hW : w ≤ 2 * W + 1) (hWw : W ≤ w) :
    ∀ d, d ≤ w - W →
      (∑ k ∈ Finset.range (d + 1), term w (W + k)) + term w (W + d)
        ≤ 2 * term w W := by
  intro d
  induction d with
  | zero =>
      intro _
      simp only [Nat.zero_add, Nat.add_zero, Finset.sum_range_one]
      rw [Nat.two_mul]
  | succ d ih =>
      intro hd
      have hd' : d ≤ w - W := by omega
      have hprev := ih hd'
      have hstep : 2 * term w (W + (d + 1)) ≤ term w (W + d) := by
        have hjw : W + d < w := by omega
        have := term_halves (w := w) (W := W) (j := W + d) hW (by omega) hjw
        simpa [Nat.add_assoc] using this
      rw [Finset.sum_range_succ]
      have hgoal : (∑ k ∈ Finset.range (d + 1), term w (W + k)) + term w (W + (d + 1))
            + term w (W + (d + 1))
          = (∑ k ∈ Finset.range (d + 1), term w (W + k))
            + 2 * term w (W + (d + 1)) := by ring
      rw [hgoal]
      calc (∑ k ∈ Finset.range (d + 1), term w (W + k)) + 2 * term w (W + (d + 1))
          ≤ (∑ k ∈ Finset.range (d + 1), term w (W + k)) + term w (W + d) :=
            Nat.add_le_add_left hstep _
        _ ≤ 2 * term w W := by simpa [Nat.add_assoc] using hprev

/-- **几何级数上界**：`tail w W ≤ 2·C(w,W)·2^(w-W)`（`W ≥ (w-1)/2`）。 -/
theorem tail_le_two_term {w W : ℕ} (hW : w ≤ 2 * W + 1) (hWw : W ≤ w) :
    tail w W ≤ 2 * term w W := by
  unfold tail
  have hmain := tail_aux (w := w) (W := W) hW hWw (w - W) (le_refl _)
  exact le_trans (Nat.le_add_right _ _) hmain

/-! ## §2 关键数值不等式 `2·C(w,W)·2^(w-W)·20^W ≤ 3^w·19^W` -/

/-- 纯指数恒等式。 -/
theorem pow_id (w W : ℕ) (h : W ≤ w) :
    2 * 2 ^ w * 2 ^ (w - W) * 20 ^ W = 2 * 40 ^ W * 4 ^ (w - W) := by
  have e20 : (20 : ℕ) ^ W = 2 ^ (2 * W) * 5 ^ W := by
    rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num, mul_pow, ← pow_mul]
  have e40 : (40 : ℕ) ^ W = 2 ^ (3 * W) * 5 ^ W := by
    rw [show (40 : ℕ) = 2 ^ 3 * 5 by norm_num, mul_pow, ← pow_mul]
  have e4 : (4 : ℕ) ^ (w - W) = 2 ^ (2 * (w - W)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hw : w + (w - W) + 2 * W = 2 * w + W := by omega
  have hw2 : 3 * W + 2 * (w - W) = 2 * w + W := by omega
  have lhs_eq : 2 * 2 ^ w * 2 ^ (w - W) * 20 ^ W = 2 * 2 ^ (2 * w + W) * 5 ^ W := by
    rw [e20]
    rw [show 2 * 2 ^ w * 2 ^ (w - W) * (2 ^ (2 * W) * 5 ^ W)
        = 2 * (2 ^ w * 2 ^ (w - W) * 2 ^ (2 * W)) * 5 ^ W by ring]
    rw [← pow_add, ← pow_add, hw]
  have rhs_eq : 2 * 40 ^ W * 4 ^ (w - W) = 2 * 2 ^ (2 * w + W) * 5 ^ W := by
    rw [e40, e4]
    rw [show 2 * (2 ^ (3 * W) * 5 ^ W) * 2 ^ (2 * (w - W))
        = 2 * (2 ^ (3 * W) * 2 ^ (2 * (w - W))) * 5 ^ W by ring]
    rw [← pow_add, hw2]
  exact lhs_eq.trans rhs_eq.symm

/-- 基例：`W = 15` 时 `8·160^15 ≤ 3·171^15`。 -/
theorem base15 : 8 * 160 ^ 15 ≤ 3 * 171 ^ 15 := by norm_num

/-- **大 `W` 核**：`W ≥ 15` 时 `2·40^W·4^t ≤ 57^W·3^t`（`t ≤ W+1`）。 -/
theorem key_large {W t : ℕ} (hW : 15 ≤ W) (ht : t ≤ W + 1) :
    2 * 40 ^ W * 4 ^ t ≤ 57 ^ W * 3 ^ t := by
  have hmono : 8 * 160 ^ W ≤ 3 * 171 ^ W := by
    have hs1 : 160 ^ W = 160 ^ 15 * 160 ^ (W - 15) := by
      rw [← pow_add]; congr 1; omega
    have hs2 : 171 ^ W = 171 ^ 15 * 171 ^ (W - 15) := by
      rw [← pow_add]; congr 1; omega
    rw [hs1, hs2]
    calc 8 * (160 ^ 15 * 160 ^ (W - 15))
        = (8 * 160 ^ 15) * 160 ^ (W - 15) := by ring
      _ ≤ (3 * 171 ^ 15) * 160 ^ (W - 15) := Nat.mul_le_mul_right _ base15
      _ ≤ (3 * 171 ^ 15) * 171 ^ (W - 15) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = 3 * (171 ^ 15 * 171 ^ (W - 15)) := by ring
  have hkey : 2 * 40 ^ W * 4 ^ t * 3 ^ (W + 1 - t) ≤ 57 ^ W * 3 ^ (W + 1) := by
    have h1 : 4 ^ t * 3 ^ (W + 1 - t) ≤ 4 ^ (W + 1) := by
      calc 4 ^ t * 3 ^ (W + 1 - t) ≤ 4 ^ t * 4 ^ (W + 1 - t) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
        _ = 4 ^ (t + (W + 1 - t)) := by rw [← pow_add]
        _ = 4 ^ (W + 1) := by congr 1; omega
    calc 2 * 40 ^ W * 4 ^ t * 3 ^ (W + 1 - t)
        = 2 * 40 ^ W * (4 ^ t * 3 ^ (W + 1 - t)) := by ring
      _ ≤ 2 * 40 ^ W * 4 ^ (W + 1) := Nat.mul_le_mul_left _ h1
      _ = 8 * 160 ^ W := by
            rw [pow_succ]
            rw [show 2 * 40 ^ W * (4 ^ W * 4) = 8 * (40 ^ W * 4 ^ W) by ring]
            rw [← mul_pow]; norm_num
      _ ≤ 3 * 171 ^ W := hmono
      _ = 57 ^ W * 3 ^ (W + 1) := by
            rw [show (171 : ℕ) = 57 * 3 by norm_num, mul_pow, pow_succ]; ring
  have hpow : 57 ^ W * 3 ^ (W + 1) = (57 ^ W * 3 ^ t) * 3 ^ (W + 1 - t) := by
    rw [mul_assoc, ← pow_add, show t + (W + 1 - t) = W + 1 by omega]
  rw [hpow] at hkey
  have hlhs : 2 * 40 ^ W * 4 ^ t * 3 ^ (W + 1 - t)
      = (2 * 40 ^ W * 4 ^ t) * 3 ^ (W + 1 - t) := by ring
  rw [hlhs] at hkey
  exact Nat.le_of_mul_le_mul_right hkey (by positivity)

/-- **逐子句数值核**：`1 ≤ W`，`W ≤ w ≤ 2W+1` ⇒ `2·term w W·20^W ≤ 3^w·19^W`。 -/
theorem perClause {w W : ℕ} (hW1 : 1 ≤ W) (hWw : W ≤ w) (hw2 : w ≤ 2 * W + 1) :
    2 * term w W * 20 ^ W ≤ 3 ^ w * 19 ^ W := by
  rcases Nat.lt_or_ge W 15 with hsmall | hbig
  · have hsmall' : W ≤ 14 := by omega
    -- 内核 `decide`：133 个闭合自然数不等式，`Nat.choose`/`Nat.pow` 结构递归可约简
    interval_cases W <;> interval_cases w <;> unfold term <;> decide
  · have hch : w.choose W ≤ 2 ^ w := Nat.choose_le_two_pow w W
    have ht : w - W ≤ W + 1 := by omega
    have hTerm : term w W ≤ 2 ^ w * 2 ^ (w - W) := by
      unfold term; exact Nat.mul_le_mul_right _ hch
    have hstep1 : 2 * term w W * 20 ^ W ≤ 2 * (2 ^ w * 2 ^ (w - W)) * 20 ^ W :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hTerm)
    have heq : 2 * (2 ^ w * 2 ^ (w - W)) * 20 ^ W = 2 * 2 ^ w * 2 ^ (w - W) * 20 ^ W :=
      by ring
    rw [heq] at hstep1
    have hid : 2 * 2 ^ w * 2 ^ (w - W) * 20 ^ W = 2 * 40 ^ W * 4 ^ (w - W) :=
      pow_id w W hWw
    rw [hid] at hstep1
    have hkey := key_large (W := W) (t := w - W) hbig ht
    have hkey' : 2 * 40 ^ W * 4 ^ (w - W) ≤ 3 ^ w * 19 ^ W := by
      have e : 57 ^ W * 3 ^ (w - W) = 3 ^ w * 19 ^ W := by
        rw [show (57 : ℕ) = 3 * 19 by norm_num, mul_pow]
        rw [mul_assoc, mul_comm (19 ^ W) (3 ^ (w - W)), ← mul_assoc, ← pow_add,
          show W + (w - W) = w by omega]
      rwa [e] at hkey
    exact le_trans hstep1 hkey'

/-! ## §3 逐子句坏限制计数 = 二项尾界 -/

/-- 赋值在 `S` 上的 `none` 集恰为 `T`。 -/
def fiberPred (S T : Finset (Fin (vOf n))) (g : Fin (vOf n) → RV) : Prop :=
  ∀ x, x ∈ S → (g x = none ↔ x ∈ T)

/-- `RV` 中非 `none` 的有 2 个。 -/
theorem card_neq_none : Nat.card {v : RV // v ≠ none} = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `RV` 一共 3 个。 -/
theorem card_RV_eq : Nat.card RV = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- **三区分解**：`none` 集恰为 `T` 的赋值 ↔ 其余两区自由赋值。 -/
noncomputable def fiberEquiv (S T : Finset (Fin (vOf n))) (hTS : T ⊆ S) :
    {g : Fin (vOf n) → RV // fiberPred S T g} ≃
    (({x : Fin (vOf n) // x ∈ S ∧ x ∉ T}) → {v : RV // v ≠ none}) ×
    (({x : Fin (vOf n) // x ∉ S}) → RV) where
  toFun g :=
    (fun x => ⟨g.1 x.1, fun h => x.2.2 ((g.2 x.1 x.2.1).mp h)⟩, fun x => g.1 x.1)
  invFun p :=
    ⟨fun x => if hxT : x ∈ T then none
              else if hxS : x ∈ S then (p.1 ⟨x, ⟨hxS, hxT⟩⟩).1
              else p.2 ⟨x, hxS⟩,
     by
       intro x hxS
       simp only []
       by_cases hxT : x ∈ T
       · rw [dif_pos hxT]; exact ⟨fun _ => hxT, fun _ => rfl⟩
       · rw [dif_neg hxT, dif_pos hxS]
         exact ⟨fun h => absurd h (p.1 ⟨x, ⟨hxS, hxT⟩⟩).2, fun h => absurd h hxT⟩⟩
  left_inv g := by
    apply Subtype.ext
    funext x
    simp only []
    by_cases hxT : x ∈ T
    · rw [dif_pos hxT]
      exact ((g.2 x (hTS hxT)).mpr hxT).symm
    · rw [dif_neg hxT]
      by_cases hxS : x ∈ S
      · rw [dif_pos hxS]
      · rw [dif_neg hxS]
  right_inv p := by
    apply Prod.ext
    · funext x
      apply Subtype.ext
      change (if hxT : x.1 ∈ T then none
              else if hxS : x.1 ∈ S then (p.1 ⟨x.1, ⟨hxS, hxT⟩⟩).1
              else p.2 ⟨x.1, hxS⟩) = (p.1 x).1
      rw [dif_neg x.2.2, dif_pos x.2.1]
    · funext x
      change (if hxT : x.1 ∈ T then none
              else if hxS : x.1 ∈ S then (p.1 ⟨x.1, ⟨hxS, hxT⟩⟩).1
              else p.2 ⟨x.1, hxS⟩) = p.2 x
      rw [dif_neg (fun h => x.2 (hTS h)), dif_neg x.2]

/-- **fiber 基数**：`none` 集恰为 `T` 的赋值数 `= 2^(|S|-|T|)·3^(v-|S|)`。 -/
theorem card_fiber (S T : Finset (Fin (vOf n))) (hTS : T ⊆ S) :
    Nat.card {g : Fin (vOf n) → RV // fiberPred S T g}
      = 2 ^ (S.card - T.card) * 3 ^ (vOf n - S.card) := by
  rw [Nat.card_congr (fiberEquiv S T hTS), Nat.card_prod, Nat.card_fun, Nat.card_fun]
  have hA : Nat.card {x : Fin (vOf n) // x ∈ S ∧ x ∉ T} = S.card - T.card := by
    rw [Nat.subtype_card (S \ T) (fun x => Finset.mem_sdiff)]
    rw [Finset.card_sdiff_of_subset hTS]
  have hB : Nat.card {x : Fin (vOf n) // x ∉ S} = vOf n - S.card := by
    rw [Nat.subtype_card (Finset.univ \ S) (fun x => by simp)]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]; simp
  rw [hA, hB, card_neq_none, card_RV_eq]

/-! ## §4 按 `none` 集分解的尾和 == `tail` -/

/-- 把 `range` 里的 `ite` 和变成 `tail`。 -/
theorem sum_range_ite_eq_tail (w W : ℕ) (hWw : W ≤ w) :
    (∑ m ∈ Finset.range (w + 1), (if W ≤ m then term w m else 0)) = tail w W := by
  rw [← Finset.sum_filter]
  have himg : (Finset.range (w + 1)).filter (fun m => W ≤ m)
      = (Finset.range (w - W + 1)).image (fun k => W + k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hm, hWm⟩
      refine ⟨m - W, ?_, ?_⟩
      · omega
      · exact Nat.add_sub_cancel' hWm
    · rintro ⟨k, hk, hkm⟩
      subst hkm
      refine ⟨?_, Nat.le_add_right W k⟩
      have hk' : k ≤ w - W := Nat.lt_succ_iff.mp hk
      calc W + k ≤ W + (w - W) := Nat.add_le_add_left hk' W
        _ = w := Nat.add_sub_cancel' hWw
        _ < w + 1 := Nat.lt_succ_self w
  rw [himg, Finset.sum_image]
  · rfl
  · intro a _ b _ hab; exact Nat.add_left_cancel hab

/-- **尾和 = 幂集上按基数的加权和**。 -/
theorem sum_powerset_card_eq_tail (S : Finset (Fin (vOf n))) (W : ℕ) (hW : W ≤ S.card) :
    (∑ T ∈ S.powerset.filter (fun T => W ≤ T.card), 2 ^ (S.card - T.card))
      = tail S.card W := by
  rw [Finset.sum_filter]
  rw [Finset.sum_powerset_apply_card (f := fun k => if W ≤ k then 2 ^ (S.card - k) else 0)]
  trans ∑ m ∈ Finset.range (S.card + 1), (if W ≤ m then term S.card m else 0)
  · apply Finset.sum_congr rfl
    intro m _
    rw [show (if W ≤ m then term S.card m else 0)
        = S.card.choose m • (if W ≤ m then 2 ^ (S.card - m) else 0) by
      by_cases h : W ≤ m
      · rw [if_pos h, if_pos h, nsmul_eq_mul]; rfl
      · rw [if_neg h, if_neg h, nsmul_eq_mul, Nat.mul_zero]]
  · exact sum_range_ite_eq_tail S.card W hW

/-! ## §5 逐子句坏限制数 ≤ 尾界 -/

/-- **函数级坏集 ≤ `tail·3^(v-|S|)`**（按 `none` 集分层 + 逐 fiber 计数）。 -/
theorem card_funBad_le_tail (S : Finset (Fin (vOf n))) (W : ℕ) (hW : W ≤ S.card) :
    (Finset.univ.filter (fun g : Fin (vOf n) → RV => W ≤ (S.filter (fun x => g x = none)).card)).card
      ≤ tail S.card W * 3 ^ (vOf n - S.card) := by
  classical
  set f : (Fin (vOf n) → RV) → Finset (Fin (vOf n)) :=
    fun g => S.filter (fun x => g x = none) with hf
  set bad : Finset (Fin (vOf n) → RV) :=
    Finset.univ.filter (fun g => W ≤ (S.filter (fun x => g x = none)).card) with hbad
  have himg : bad.image f ⊆ S.powerset.filter (fun T => W ≤ T.card) := by
    intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨g, hg, rfl⟩ := hT
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have : g ∈ bad := hg
    rw [hbad, Finset.mem_filter] at this
    exact this.2
  have hfiber : ∀ T ∈ bad.image f,
      (bad.filter (fun g => f g = T)).card ≤ 2 ^ (S.card - T.card) * 3 ^ (vOf n - S.card) := by
    intro T hT
    have hTsub : T ⊆ S := by
      have h1 := (Finset.mem_filter.mp (himg hT)).1
      rwa [Finset.mem_powerset] at h1
    have hsub2 : bad.filter (fun g => f g = T) ⊆ Finset.univ.filter (fiberPred S T) := by
      intro g hg
      rw [Finset.mem_filter] at hg
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro x hxS
      have hxT : x ∈ T ↔ x ∈ S.filter (fun x => g x = none) := by rw [← hg.2, hf]
      rw [Finset.mem_filter] at hxT
      exact ⟨fun h => hxT.mpr ⟨hxS, h⟩, fun h => (hxT.mp h).2⟩
    calc (bad.filter (fun g => f g = T)).card
        ≤ (Finset.univ.filter (fiberPred S T)).card := Finset.card_le_card hsub2
      _ = Nat.card {g : Fin (vOf n) → RV // fiberPred S T g} :=
            (Nat.subtype_card (Finset.univ.filter (fiberPred S T))
              (fun g => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])).symm
      _ = 2 ^ (S.card - T.card) * 3 ^ (vOf n - S.card) := card_fiber S T hTsub
  calc bad.card
      = ∑ T ∈ bad.image f, (bad.filter (fun g => f g = T)).card :=
          Finset.card_eq_sum_card_fiberwise (s := bad) (t := bad.image f) (f := f)
            (fun x hx => Finset.mem_image_of_mem f hx)
    _ ≤ ∑ T ∈ bad.image f, 2 ^ (S.card - T.card) * 3 ^ (vOf n - S.card) :=
          Finset.sum_le_sum hfiber
    _ = (∑ T ∈ bad.image f, 2 ^ (S.card - T.card)) * 3 ^ (vOf n - S.card) := by
          rw [Finset.sum_mul]
    _ ≤ (∑ T ∈ S.powerset.filter (fun T => W ≤ T.card), 2 ^ (S.card - T.card))
          * 3 ^ (vOf n - S.card) := by
          apply Nat.mul_le_mul_right
          exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun x _ _ => Nat.zero_le _)
    _ = tail S.card W * 3 ^ (vOf n - S.card) := by
          rw [sum_powerset_card_eq_tail S W hW]

/-! ## §6 接回 `wideSet` 与 union bound -/

/-- 宽度 `< W` 的子句，`wideSet` 为空。 -/
theorem wideSet_eq_empty_of_lt {c : Clause} {W : ℕ} (hlt : clauseWidth c < W) :
    wideSet W (rhoOf n) c = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨i, hi⟩
  rw [wideSet, Finset.mem_filter] at hi
  have h1 : W ≤ clauseWidth (restrictClause (rhoOf n i) c) := of_decide_eq_true hi.2
  have h2 := PvsNP.HakenWideSetCount.clauseWidth_restrict_le (rhoOf n i) c
  omega

/-- **逐子句坏限制数 ≤ 尾界**：宽 `w` 的子句，`|wideSet| ≤ tail w W·3^(v-w)`。 -/
theorem card_wideSet_le_tail (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n) {W : ℕ}
    (hW : W ≤ clauseWidth c) :
    (wideSet W (rhoOf n) c).card ≤ tail (clauseWidth c) W * 3 ^ (vOf n - clauseWidth c) := by
  classical
  have hw : wideSet W (rhoOf n) c =
      Finset.univ.filter (fun i => W ≤ clauseWidth (restrictClause (rhoOf n i) c)) := by
    ext i
    simp only [wideSet, Finset.mem_filter, Finset.mem_univ, true_and, wideSurvivesB,
      decide_eq_true_eq]
  rw [hw]
  have hsub : Finset.univ.filter (fun i => W ≤ clauseWidth (restrictClause (rhoOf n i) c))
      ⊆ Finset.univ.filter
          (fun i => W ≤ ((varSet (n := n) c).filter (fun x => decode (vOf n) i x = none)).card) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, le_noneSet_of_wide (n := n) (g := decode (vOf n) i) hin
      (by simpa [rhoOf] using hi.2)⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  have hbridge :
      (Finset.univ.filter (fun i : Fin (3 ^ vOf n) =>
        W ≤ ((varSet (n := n) c).filter (fun x => decode (vOf n) i x = none)).card)).card
        = (Finset.univ.filter (fun g : Fin (vOf n) → RV =>
            W ≤ ((varSet (n := n) c).filter (fun x => g x = none)).card)).card := by
    rw [← Fintype.card_subtype (fun i : Fin (3 ^ vOf n) =>
            W ≤ ((varSet (n := n) c).filter (fun x => decode (vOf n) i x = none)).card),
        ← Fintype.card_subtype (fun g : Fin (vOf n) → RV =>
            W ≤ ((varSet (n := n) c).filter (fun x => g x = none)).card)]
    exact Fintype.card_congr ((decode (vOf n)).subtypeEquiv (fun i => Iff.rfl))
  rw [hbridge]
  have := card_funBad_le_tail (varSet (n := n) c) W (by rw [varSet_card (n := n) hin]; exact hW)
  rwa [varSet_card (n := n) hin] at this

/-- **逐子句乘上 `20^W`**：`|wideSet|·20^W ≤ 3^v·19^W`。 -/
theorem card_wideSet_tail (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n) {W : ℕ} (hW1 : 1 ≤ W)
    (hcond : clauseWidth c ≤ 2 * W + 1) :
    (wideSet W (rhoOf n) c).card * 20 ^ W ≤ 3 ^ (vOf n) * 19 ^ W := by
  have hwv : clauseWidth c ≤ vOf n := by
    rw [← varSet_card (n := n) hin]
    calc (varSet (n := n) c).card ≤ (Finset.univ : Finset (Fin (vOf n))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = vOf n := by simp
  rcases Nat.lt_or_ge (clauseWidth c) W with hlt | hge
  · rw [wideSet_eq_empty_of_lt (n := n) hlt]; simp
  · have hle := card_wideSet_le_tail (n := n) c hin hge
    have htail := tail_le_two_term hcond hge
    calc (wideSet W (rhoOf n) c).card * 20 ^ W
        ≤ (tail (clauseWidth c) W * 3 ^ (vOf n - clauseWidth c)) * 20 ^ W :=
            Nat.mul_le_mul_right _ hle
      _ ≤ (2 * term (clauseWidth c) W * 3 ^ (vOf n - clauseWidth c)) * 20 ^ W :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htail)
      _ = (2 * term (clauseWidth c) W * 20 ^ W) * 3 ^ (vOf n - clauseWidth c) := by ring
      _ ≤ (3 ^ (clauseWidth c) * 19 ^ W) * 3 ^ (vOf n - clauseWidth c) :=
            Nat.mul_le_mul_right _ (perClause hW1 hge hcond)
      _ = 3 ^ (vOf n) * 19 ^ W := by
            rw [show (3 ^ (clauseWidth c) * 19 ^ W) * 3 ^ (vOf n - clauseWidth c)
                = (3 ^ (clauseWidth c) * 3 ^ (vOf n - clauseWidth c)) * 19 ^ W by ring]
            rw [← pow_add, Nat.add_sub_cancel' hwv]

/-- 列表逐项界求和。 -/
theorem list_sum_map_le_length_mul {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have ha : f a ≤ B := h a (by simp)
      have ht : (t.map f).sum ≤ t.length * B := ih (fun x hx => h x (by simp [hx]))
      omega

/-- **一次清洗（尾界版）**：`3·|π|·19^W < 20^W` ⇒ 存在一条限制把所有子句压窄于 `W`。 -/
theorem exists_all_narrow_tail {π : ResProof} {W : ℕ} (hW1 : 1 ≤ W)
    (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hkn : ∀ c ∈ clausesOf π, clauseWidth c ≤ 2 * W + 1)
    (hsize : 3 * π.length * 19 ^ W < 20 ^ W) :
    ∃ i : Fin (3 ^ vOf n), ∀ c ∈ clausesOf π,
      clauseWidth (restrictClause (rhoOf n i) c) < W := by
  classical
  let P : Fin (3 ^ vOf n) → Prop :=
    fun i => ∃ c ∈ clausesOf π, W ≤ clauseWidth (restrictClause (rhoOf n i) c)
  have hsub : Finset.univ.filter P ⊆ wideUnion W (rhoOf n) (clausesOf π) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨c, hc, hW⟩ := hi.2
    exact mem_wideUnion hc (by simp [wideSet, wideSurvivesB, hW])
  have hper : ∀ c ∈ clausesOf π, (wideSet W (rhoOf n) c).card * 20 ^ W ≤ 3 ^ (vOf n) * 19 ^ W :=
    fun c hc => card_wideSet_tail c (hin c hc) hW1 (hkn c hc)
  have hU : (wideUnion W (rhoOf n) (clausesOf π)).card * 20 ^ W
      ≤ 3 * π.length * (3 ^ (vOf n) * 19 ^ W) := by
    refine le_trans (Nat.mul_le_mul_right _ (card_wideUnion_le_sum W (rhoOf n) (clausesOf π))) ?_
    rw [← List.sum_map_mul_right]
    refine le_trans (list_sum_map_le_length_mul (clausesOf π) (fun c => (wideSet W (rhoOf n) c).card * 20 ^ W) (3 ^ (vOf n) * 19 ^ W) (fun c hc => hper c hc)) ?_
    rw [clausesOf_length]
  have hlt : (wideUnion W (rhoOf n) (clausesOf π)).card < 3 ^ (vOf n) := by
    apply (Nat.mul_lt_mul_right (by positivity : 0 < 20 ^ W)).mp
    calc (wideUnion W (rhoOf n) (clausesOf π)).card * 20 ^ W
        ≤ 3 * π.length * (3 ^ (vOf n) * 19 ^ W) := hU
      _ = 3 ^ (vOf n) * (3 * π.length * 19 ^ W) := by ring
      _ < 3 ^ (vOf n) * 20 ^ W := Nat.mul_lt_mul_of_pos_left hsize (by positivity)
  have hcard : (Finset.univ.filter P).card < Fintype.card (Fin (3 ^ vOf n)) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt
  have hne : Finset.univ.filter P ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hcard
    exact lt_irrefl _ hcard
  have hex : ∃ i, ¬ P i := by
    by_contra hcon
    push_neg at hcon
    exact hne (Finset.eq_univ_of_forall
      (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcon i⟩))
  obtain ⟨i, hiP⟩ := hex
  exact ⟨i, fun c hc => by
    rcases Nat.lt_or_ge (clauseWidth (restrictClause (rhoOf n i) c)) W with h | h
    · exact h
    · exact absurd ⟨c, hc, h⟩ hiP⟩

/-! ## §7 明确指数与数值核对 -/

/- 把阈值写成 `|π| < (20/19)^W / 3`（`W = n/2`），即 `(20/19)^(n/2)/3`。
  因为 `log₂(20/19) ≈ 0.0740`，所以 `(20/19)^(n/2) = 2^(0.0370 n)`，阈值 `≈ 2^(n/27)/3`。
  这比旧版 `C(w,W)` 阈值（`~0.866^n` 衰减）是真正的指数增长。
  注意：`2^(n/12)` **达不到**：那需要 `c ≤ 2^(-1/6) ≈ 0.891`，而本步尾界的最优 `c` 约 `0.9428`（本文件取 `0.95`）。
  差距是底数：本文件指数 `0.0370 n`，`n/12` 指数 `0.0833 n`，差约 `2^(0.046 n)`。 -/

/-- n=8（W=4）：阈值 `20^4/(3·19^4) < 1`（仅能推出 `|π| = 0`）。 -/
example : 20 ^ 4 < 3 * 19 ^ 4 := by norm_num

/-- n=12（W=6）：阈值 `20^6/(3·19^6) < 1`。 -/
example : 20 ^ 6 < 3 * 19 ^ 6 := by norm_num

/-- n=16（W=8）：阈值 `20^8/(3·19^8) < 1`。 -/
example : 20 ^ 8 < 3 * 19 ^ 8 := by norm_num

/-- n=44（W=22）起阈值 `(20/19)^22/3 > 1`，即允许 `|π| ≥ 1` 的非平凡结论。 -/
example : 3 * 19 ^ 22 < 20 ^ 22 := by norm_num

end PvsNP.HakenTailBound
