/-
  PvsNP/NatWidth2Structural.lean — §N1：不规范化，直接在「自然电路」上做结构归纳。
  （审计 §L1/§M1，commit bcc6423：normA 只摊平不拆细，原生「每门 ≤2 孩子」的深度 3 电路
   归一化后可能违反 widthOK ⇒ coverage_bridge 只盖「NatWidth2 ∧ 门型交替」。本文件不碰 normA。）
  成果（零 sorry/admit/新 axiom，不用 native_decide）：
  * accOdd_card_le（归纳引理）：任意 De Morgan 电路（任意深度/扇入）有
    |{x 奇 | evalC c x}| ≤ sizeC c · 2^(n-2)（n ≥ 2）。文字取等，∨ 并集界，∧ 子集界。
  * parity_size_ge_two：任何逐点算 PARITY 的电路（n ≥ 2）有 sizeC c ≥ 2。
  * nat_width2_lower_upto4：2 ≤ n ≤ 4 时 2^(n-1-⌊n/2⌋) ≤ sizeC c（不需 NatWidth2/depth）。
  * nonvacuous：n=2 的 xor2 全前提成立；par4 机检不是 PARITY，且非门型交替。
  诚实：常数 2^(n-2) 在单文字处取等、无法整体改进；k=3、n ≥ 5 需结构分析，本卡未形式化。
-/
import PvsNP.NatWidth2Bridge
set_option linter.unusedVariables false
namespace PvsNP.NatWidthStructural
open PvsNP.Target PvsNP.ParityDnf
open PvsNP.Target (Circuit evalC evalAll evalAny depthC sizeC sizeL)
open PvsNP.Depth3Capstone (parity_eq_odd evalAll_eq evalAny_eq)
variable {n : ℕ}
def oddSet : Finset (Fin n → Bool) := Finset.univ.filter (fun x => parity x = true)
lemma oddSet_card (hn : 1 ≤ n) : (oddSet (n := n)).card = 2 ^ (n - 1) := by
  unfold oddSet
  rw [show (Finset.univ.filter (fun x : Fin n → Bool => parity x = true))
      = (Finset.univ.filter (fun x => PvsNP.TermCapacity.odd x = true)) from by
    apply Finset.filter_congr; intro x _; rw [parity_eq_odd]]
  exact PvsNP.Depth3LowerGeneral.oddCount n hn
def accOdd (c : Circuit n) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => parity x = true ∧ evalC c x = true)
lemma mem_accOdd {c : Circuit n} {x : Fin n → Bool} :
    x ∈ accOdd c ↔ parity x = true ∧ evalC c x = true := by simp [accOdd]
/-- 恒真电路（仅用于排除空 ∧ 门退化 `∧[]`：恒真且零字面量）。 -/
def TrueConst (c : Circuit n) : Prop := ∀ x, evalC c x = true
lemma trueConst_and {cs : List (Circuit n)} (h : ∀ c ∈ cs, TrueConst c) :
    TrueConst (.and cs) := by
  intro x
  rw [show evalC (.and cs) x = evalAll cs x from rfl, evalAll_eq]
  exact List.all_eq_true.mpr (fun c hc => h c hc x)
lemma trueConst_or {cs : List (Circuit n)} (h : ∃ c ∈ cs, TrueConst c) :
    TrueConst (.or cs) := by
  obtain ⟨c, hc, htc⟩ := h
  intro x
  rw [show evalC (.or cs) x = evalAny cs x from rfl, evalAny_eq]
  exact List.any_eq_true.mpr ⟨c, hc, htc x⟩
lemma exists_not_trueConst_and {cs : List (Circuit n)} (h : ¬ TrueConst (.and cs)) :
    ∃ c ∈ cs, ¬ TrueConst c := by
  by_contra hc; push_neg at hc; exact h (trueConst_and hc)

lemma forall_not_trueConst_or {cs : List (Circuit n)} (h : ¬ TrueConst (.or cs)) :
    ∀ c ∈ cs, ¬ TrueConst c := by
  intro c hc htc; exact h (trueConst_or ⟨c, hc, htc⟩)
lemma flip_flip (j : Fin n) (x : Fin n → Bool) :
    PvsNP.ParityDnf.flip j (PvsNP.ParityDnf.flip j x) = x := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [PvsNP.ParityDnf.flip, Function.update_self]
  · simp [PvsNP.ParityDnf.flip, hk]

/-- 固定一位有 `2^(n-1)` 个输入。 -/
lemma card_fixed (hn : 2 ≤ n) (i : Fin n) (b : Bool) :
    (Finset.univ.filter (fun x : Fin n → Bool => x i = b)).card = 2 ^ (n - 1) := by
  have hunion : (Finset.univ : Finset (Fin n → Bool))
      = Finset.univ.filter (fun x => x i = b) ∪ Finset.univ.filter (fun x => x i = !b) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    cases hx : x i <;> cases b <;> simp
  have hdisj : Disjoint (Finset.univ.filter (fun x : Fin n → Bool => x i = b))
      (Finset.univ.filter (fun x : Fin n → Bool => x i = !b)) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rw [hx] at hy; simp at hy
  have hbij : (Finset.univ.filter (fun x : Fin n → Bool => x i = b)).card
      = (Finset.univ.filter (fun x : Fin n → Bool => x i = !b)).card := by
    refine Finset.card_bij (fun x _ => Function.update x i (!b)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [Function.update_self]
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      funext k
      by_cases hk : k = i
      · subst hk; rw [hx1, hx2]
      · have hthis := congrArg (fun f => f k) heq
        rw [Function.update_apply, Function.update_apply] at hthis
        simpa [hk] using hthis
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨Function.update y i b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [Function.update_self]
      · rw [Function.update_idem, ← hy]; exact Function.update_eq_self i y
  have hc : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hbij] at hc
  have hp : (2 : ℕ) ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  omega

/-- 固定一位且为奇点有 `2^(n-2)` 个（翻另一位的对合给出两半各半）。 -/
lemma parity_fixed_card (hn : 2 ≤ n) (i : Fin n) (b : Bool) :
    (Finset.univ.filter (fun x : Fin n → Bool => parity x = true ∧ x i = b)).card
      = 2 ^ (n - 2) := by
  have hpos : 0 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hflip_i : ∀ x : Fin n → Bool, PvsNP.ParityDnf.flip j x i = x i := by
    intro x
    show Function.update x j (!x j) i = x i
    rw [Function.update_apply]; simp [Ne.symm hji]
  have hpart : (Finset.univ.filter (fun x : Fin n → Bool => x i = b)).card
      = (Finset.univ.filter (fun x => parity x = true ∧ x i = b)).card
        + (Finset.univ.filter (fun x => parity x = false ∧ x i = b)).card := by
    have hEq : (Finset.univ.filter (fun x : Fin n → Bool => x i = b))
        = (Finset.univ.filter (fun x => parity x = true ∧ x i = b))
          ∪ (Finset.univ.filter (fun x => parity x = false ∧ x i = b)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hx
        by_cases hp : parity x = true
        · exact Or.inl ⟨hp, hx⟩
        · have hp' : parity x = false := by
            cases hpx : parity x with
            | false => rfl
            | true => exact absurd hpx hp
          exact Or.inr ⟨hp', hx⟩
      · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
    have hdisj : Disjoint (Finset.univ.filter (fun x : Fin n → Bool => parity x = true ∧ x i = b))
        (Finset.univ.filter (fun x : Fin n → Bool => parity x = false ∧ x i = b)) := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rw [hx.1] at hy; exact absurd hy.1 (by simp)
    rw [hEq, Finset.card_union_of_disjoint hdisj]
  have hbij : (Finset.univ.filter (fun x : Fin n → Bool => parity x = true ∧ x i = b)).card
      = (Finset.univ.filter (fun x : Fin n → Bool => parity x = false ∧ x i = b)).card := by
    refine Finset.card_bij (fun x _ => PvsNP.ParityDnf.flip j x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨by rw [PvsNP.Cnf3Parity.parity_flip, hx.1]; rfl, by rw [hflip_i]; exact hx.2⟩
    · intro x1 _ x2 _ heq
      have h2 := congrArg (PvsNP.ParityDnf.flip j) heq
      rwa [flip_flip, flip_flip] at h2
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨PvsNP.ParityDnf.flip j y, ?_, flip_flip j y⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [PvsNP.Cnf3Parity.parity_flip, hy.1]; rfl, by rw [hflip_i]; exact hy.2⟩
  rw [card_fixed hn i b] at hpart
  have hp : (2 : ℕ) ^ (n - 1) = 2 ^ (n - 2) * 2 := by rw [← pow_succ]; congr 1; omega
  omega

/-- 文字接受的奇点 ≤ `2^(n-2)`。 -/
lemma literal_accOdd_card (hn : 2 ≤ n) (i : Fin n) (b : Bool) :
    (accOdd (.lit i b)).card ≤ 2 ^ (n - 2) := by
  have hEq : accOdd (n := n) (.lit i b)
      = Finset.univ.filter (fun x : Fin n → Bool => parity x = true ∧ x i = b) := by
    unfold accOdd
    apply Finset.filter_congr
    intro x _
    have hval : evalC (.lit i b) x = (x i == b) := rfl
    rw [hval, beq_iff_eq]
  rw [hEq, parity_fixed_card hn i b]
lemma sizeC_le_sizeL : ∀ {cs : List (Circuit n)} {c : Circuit n}, c ∈ cs → sizeC c ≤ sizeL cs
  | [], _, h => by simp at h
  | d :: ds, c, h => by
      rw [show sizeL (d :: ds) = sizeC d + sizeL ds from rfl]
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := sizeC_le_sizeL h'; omega

mutual
/-- **归纳引理**：任意电路的「接受的奇点」≤ sizeC · 2^(n-2)（恒真电路单独排除）。 -/
lemma accOdd_card_le (hn : 2 ≤ n) : ∀ (c : Circuit n), ¬ TrueConst c →
    (accOdd c).card ≤ sizeC c * 2 ^ (n - 2)
  | .lit i b, _ => by
      rw [show sizeC (Circuit.lit i b) = 1 from rfl, one_mul]
      exact literal_accOdd_card hn i b
  | .and cs, h => by
      have hEx : ∃ c ∈ cs, ¬ TrueConst c := exists_not_trueConst_and h
      have hEq : accOdd (.and cs)
          = Finset.univ.filter (fun x => parity x = true ∧ evalAll cs x = true) := rfl
      rw [hEq]; exact accOdd_all_le hn cs hEx
  | .or cs, h => by
      have hall : ∀ c ∈ cs, ¬ TrueConst c := forall_not_trueConst_or h
      have hEq : accOdd (.or cs)
          = Finset.univ.filter (fun x => parity x = true ∧ evalAny cs x = true) := rfl
      rw [hEq]; exact accOdd_any_le hn cs hall
/-- 合取列表：有非常真项就被它压住（合取只会缩小）。 -/
lemma accOdd_all_le (hn : 2 ≤ n) : ∀ (cs : List (Circuit n)), (∃ e ∈ cs, ¬ TrueConst e) →
    (Finset.univ.filter (fun x => parity x = true ∧ evalAll cs x = true)).card
      ≤ sizeL cs * 2 ^ (n - 2)
  | [], h => by obtain ⟨e, he, _⟩ := h; simp at he
  | c0 :: cs, h => by
      rcases h with ⟨d, hd, hnd⟩
      rcases List.mem_cons.mp hd with hEq0 | hd'
      · subst d
        have hsub : (Finset.univ.filter (fun x => parity x = true ∧ evalAll (c0 :: cs) x = true))
            ⊆ accOdd c0 := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [mem_accOdd]; refine ⟨hx.1, ?_⟩
          rw [show evalAll (c0 :: cs) x = (evalC c0 x && evalAll cs x) from rfl,
            Bool.and_eq_true] at hx
          exact hx.2.1
        calc (Finset.univ.filter (fun x => parity x = true ∧ evalAll (c0 :: cs) x = true)).card
            ≤ (accOdd c0).card := Finset.card_le_card hsub
          _ ≤ sizeC c0 * 2 ^ (n - 2) := accOdd_card_le hn c0 hnd
          _ ≤ sizeL (c0 :: cs) * 2 ^ (n - 2) := Nat.mul_le_mul_right _ (by
              rw [show sizeL (c0 :: cs) = sizeC c0 + sizeL cs from rfl]; omega)
      · have hsub : (Finset.univ.filter (fun x => parity x = true ∧ evalAll (c0 :: cs) x = true))
            ⊆ (Finset.univ.filter (fun x => parity x = true ∧ evalAll cs x = true)) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          refine ⟨hx.1, ?_⟩
          rw [show evalAll (c0 :: cs) x = (evalC c0 x && evalAll cs x) from rfl,
            Bool.and_eq_true] at hx
          exact hx.2.2
        have hrec := accOdd_all_le hn cs ⟨d, hd', hnd⟩
        calc (Finset.univ.filter (fun x => parity x = true ∧ evalAll (c0 :: cs) x = true)).card
            ≤ (Finset.univ.filter (fun x => parity x = true ∧ evalAll cs x = true)).card :=
              Finset.card_le_card hsub
          _ ≤ sizeL cs * 2 ^ (n - 2) := hrec
          _ ≤ sizeL (c0 :: cs) * 2 ^ (n - 2) := Nat.mul_le_mul_right _ (by
              rw [show sizeL (c0 :: cs) = sizeC c0 + sizeL cs from rfl]; omega)
/-- 析取列表：并集界（计数可加）。 -/
lemma accOdd_any_le (hn : 2 ≤ n) : ∀ (cs : List (Circuit n)), (∀ c ∈ cs, ¬ TrueConst c) →
    (Finset.univ.filter (fun x => parity x = true ∧ evalAny cs x = true)).card
      ≤ sizeL cs * 2 ^ (n - 2)
  | [], _ => by simp [evalAny]
  | c0 :: cs, h => by
      have hsub : (Finset.univ.filter (fun x => parity x = true ∧ evalAny (c0 :: cs) x = true))
          ⊆ accOdd c0 ∪ (Finset.univ.filter (fun x => parity x = true ∧ evalAny cs x = true)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
        rcases hx with ⟨hp, hany⟩
        rw [show evalAny (c0 :: cs) x = (evalC c0 x || evalAny cs x) from rfl,
          Bool.or_eq_true] at hany
        rcases hany with h' | h'
        · exact Or.inl (mem_accOdd.mpr ⟨hp, h'⟩)
        · exact Or.inr ⟨hp, h'⟩
      calc (Finset.univ.filter (fun x => parity x = true ∧ evalAny (c0 :: cs) x = true)).card
          ≤ (accOdd c0 ∪ Finset.univ.filter (fun x => parity x = true ∧ evalAny cs x = true)).card :=
            Finset.card_le_card hsub
        _ ≤ (accOdd c0).card
            + (Finset.univ.filter (fun x => parity x = true ∧ evalAny cs x = true)).card :=
              Finset.card_union_le _ _
        _ ≤ sizeC c0 * 2 ^ (n - 2) + sizeL cs * 2 ^ (n - 2) :=
            Nat.add_le_add (accOdd_card_le hn c0 (h c0 (by simp)))
              (accOdd_any_le hn cs (fun d hd => h d (by simp [hd])))
        _ = sizeL (c0 :: cs) * 2 ^ (n - 2) := by
            rw [show sizeL (c0 :: cs) = sizeC c0 + sizeL cs from rfl]; ring
end
lemma parity_allFalse : parity (fun _ : Fin n => false) = false := by
  unfold parity PvsNP.ParityDnf.psum; simp

/-- 任何逐点算 PARITY 的电路，字面量至少 2 个（n ≥ 2）。 -/
theorem parity_size_ge_two (hn : 2 ≤ n) (c : Circuit n)
    (h : ∀ x : Fin n → Bool, evalC c x = parity x) : 2 ≤ sizeC c := by
  have hnot : ¬ TrueConst c := by
    intro htc
    have h0 : evalC c (fun _ : Fin n => false) = true := htc _
    rw [h _] at h0; rw [parity_allFalse] at h0
    exact Bool.noConfusion h0
  have hcap := accOdd_card_le hn c hnot
  have hacc : (accOdd c).card = 2 ^ (n - 1) := by
    have hEq : accOdd c = oddSet (n := n) := by
      unfold accOdd oddSet
      apply Finset.filter_congr; intro x _; rw [h x]; tauto
    rw [hEq, oddSet_card (by omega)]
  rw [hacc] at hcap
  have hp : (2 : ℕ) ^ (n - 1) = 2 ^ (n - 2) * 2 := by rw [← pow_succ]; congr 1; omega
  have hpos : 0 < (2 : ℕ) ^ (n - 2) := Nat.pow_pos (by norm_num)
  rw [hp, mul_comm (sizeC c)] at hcap
  exact Nat.le_of_mul_le_mul_left hcap hpos

/-- **本卡目标下界**（n ≤ 4）：不需 NatWidth2 / depth ≤3，对所有电路成立。 -/
theorem nat_width2_lower_upto4 (hn : 2 ≤ n) (hn4 : n ≤ 4) (c : Circuit n)
    (hd : depthC c ≤ 3) (hnat : PvsNP.NatWidthBridge.NatWidth2 c)
    (h : ∀ x : Fin n → Bool, evalC c x = parity x) :
    2 ^ (n - 1 - n / 2) ≤ sizeC c := by
  have hexp : n - 1 - n / 2 ≤ 1 := by omega
  have hb : (2 : ℕ) ^ (n - 1 - n / 2) ≤ 2 := by
    simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hexp
  exact le_trans hb (parity_size_ge_two hn c h)

/-! ## 非空真：n=2 的 xor2（全前提成立）；par4 机检不是 PARITY，且非门型交替 -/
def lit2 (i : Fin 2) (b : Bool) : Circuit 2 := .lit i b
def xor2 : Circuit 2 :=
  .or [.and [lit2 0 true, lit2 1 false], .and [lit2 0 false, lit2 1 true]]
lemma xor2_nat : PvsNP.NatWidthBridge.NatWidth2 xor2 := by
  rw [← PvsNP.NatWidthBridge.NatWidth2b_eq]; decide
lemma xor2_depth : depthC xor2 ≤ 3 := by decide
lemma xor2_size : sizeC xor2 = 4 := by decide
lemma xor2_parity : ∀ x : Fin 2 → Bool, evalC xor2 x = parity x := by decide
theorem xor2_bound : 2 ^ (2 - 1 - 2 / 2) ≤ sizeC xor2 :=
  nat_width2_lower_upto4 (by norm_num) (by norm_num) xor2 xor2_depth xor2_nat xor2_parity

def lit4 (i : Fin 4) (b : Bool) : Circuit 4 := .lit i b
/-- `(x₀⊕x₁)∧(x₂⊕x₃)` 的 DNF 形：深度 3、每门 ≤2 孩子、8 个字面量。 -/
def par4 : Circuit 4 :=
  .and [.and [.or [lit4 0 true, lit4 1 true], .or [lit4 0 false, lit4 1 false]],
        .and [.or [lit4 2 true, lit4 3 true], .or [lit4 2 false, lit4 3 false]]]
lemma par4_nat : PvsNP.NatWidthBridge.NatWidth2 par4 := by
  rw [← PvsNP.NatWidthBridge.NatWidth2b_eq]; decide
/-- 诚实：`(x₀⊕x₁)∧(x₂⊕x₃)` **不是** PARITY_4（要的是 ⊕ 不是 ∧）；机检反例，
    与公式下界 `n²=16 > 8` 一致（深度 3、每门 ≤2 最多 8 个字面量）。 -/
lemma par4_not_parity : ¬ (∀ x : Fin 4 → Bool, evalC par4 x = parity x) := by decide
lemma par4_not_alt : ¬ PvsNP.NatWidthBridge.Alt par4 := by
  rw [PvsNP.NatWidthBridge.Alt]; decide

#eval (List.range 6).map (fun k => (k + 2, 2 ^ (k + 2 - 1 - (k + 2) / 2)))
#eval (sizeC xor2, depthC xor2, sizeC par4, depthC par4)
#eval (PvsNP.NatWidthBridge.NatWidth2b xor2, PvsNP.NatWidthBridge.NatWidth2b par4,
  PvsNP.NatWidthBridge.Altb par4, PvsNP.NatWidthBridge.Altb xor2)
#print axioms accOdd_card_le
#print axioms parity_size_ge_two
#print axioms nat_width2_lower_upto4
#print axioms par4_not_alt
end PvsNP.NatWidthStructural
