/-
  PvsNP/SubcubeHalf.lean — §R1：补 N1 卡点「维数 ≥1 的子立方体上奇偶各半」。
  成果（零 sorry/admit/新 axiom，不用 native_decide）：
  * `Subcube n := Fin n → Option Bool`（some b 固定 / none 自由），`dim` = 自由坐标数。
  * `carrier_card`：子立方体点数 = 2^dim（与自由坐标赋值空间显式双射）。
  * `subcube_parity_half`：dim ≥ 1 ⇒ 奇点数 = 偶点数 = 2^(dim-1)（取自由位 j，翻 j 是对合）。
  * `odd_cover_bound`：一族 dim ≥ 1 立方体覆盖全部奇点 ⇒ #奇点 ≤ Σ 2^(dᵢ-1)。
  * `accOdd_eq_half_of_carrier`：若电路接受集恰是某 dim ≥ 1 立方体，则 accOdd = 2^(dim-1)。
  * 具体：n=4 的 `x₀∧x₁` 项 accOdd = 2；旧估计 `sizeC·2^(n-2)` = 8，紧 4 倍（#eval 交叉核对）。
  注：同目录已有的 `SubcubeParity.lean`（R23）证的是「受限 PARITY 的 DNF 求值」，不是本文件的计数命题。
  诚实：只覆盖「项 = ∧ of literals」这一子类；一般深度 3 电路的接受集不是
  「维数 ≥1 立方体之并」（root ∨/∧ 交替、子门可能是否立方体），故 n ≥ 5 目标界未推进；
  还缺一条「DNF 形电路 = 子立方体之并」的语法桥，本卡未形式化。
-/
import PvsNP.NatWidth2Structural
set_option linter.unusedVariables false
namespace PvsNP.SubcubeHalf
open PvsNP.Target PvsNP.ParityDnf
open PvsNP.Target (Circuit evalC sizeC)
variable {n : ℕ}

/-- 子立方体：每个坐标「固定成某值」(some b) 或「自由」(none)。 -/
abbrev Subcube (n : ℕ) := Fin n → Option Bool

namespace Subcube

/-- 自由坐标集合。 -/
def free (S : Subcube n) : Finset (Fin n) := Finset.univ.filter (fun i => S i = none)

/-- 维数 = 自由坐标数。 -/
def dim (S : Subcube n) : ℕ := (free S).card

/-- 点集：与所有固定坐标一致。 -/
def carrier (S : Subcube n) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => ∀ i, S i = some (x i) ∨ S i = none)

lemma mem_free {S : Subcube n} {i : Fin n} : i ∈ free S ↔ S i = none := by
  classical simp [free]

lemma mem_carrier {S : Subcube n} {x : Fin n → Bool} :
    x ∈ carrier S ↔ ∀ i, S i = some (x i) ∨ S i = none := by
  classical simp [carrier]

/-- 把「自由坐标的赋值」拼成一个全输入（固定坐标照抄，自由坐标取 g）。 -/
def extend (S : Subcube n) (g : {i : Fin n // i ∈ free S} → Bool) : Fin n → Bool :=
  fun i => if h : S i = none then g ⟨i, by simpa [mem_free] using h⟩ else (S i).getD false

lemma extend_free {S : Subcube n} {g : {i : Fin n // i ∈ free S} → Bool} {i : Fin n}
    (h : S i = none) :
    extend S g i = g ⟨i, by simpa [mem_free] using h⟩ := by
  classical
  simp only [extend]
  simp [h]

lemma extend_fixed {S : Subcube n} {g : {i : Fin n // i ∈ free S} → Bool} {i : Fin n} {b : Bool}
    (h : S i = some b) : extend S g i = b := by
  classical
  simp only [extend]
  simp [h]

lemma extend_mem (S : Subcube n) (g : {i : Fin n // i ∈ free S} → Bool) :
    extend S g ∈ carrier S := by
  rw [mem_carrier]
  intro i
  by_cases h : S i = none
  · exact Or.inr h
  · obtain ⟨b, hb⟩ : ∃ b, S i = some b := by
      cases hh : S i with
      | none => exact absurd hh h
      | some b => exact ⟨b, rfl⟩
    exact Or.inl (by rw [hb, extend_fixed hb])

lemma extend_extend (S : Subcube n) (x : Fin n → Bool) (hx : x ∈ carrier S) :
    extend S (fun i => x i.val) = x := by
  funext i
  rw [mem_carrier] at hx
  rcases hx i with h | h
  · exact extend_fixed h
  · exact extend_free h

lemma extend_restrict (S : Subcube n) (g : {i : Fin n // i ∈ free S} → Bool) :
    (fun i => extend S g i.val) = g := by
  funext i
  have h : S i.val = none := mem_free.mp i.2
  simpa using extend_free h

/-- 子立方体的点数恰为 `2^维数`。 -/
theorem carrier_card (S : Subcube n) : (carrier S).card = 2 ^ dim S := by
  classical
  have hbij : (carrier S).card = (Finset.univ : Finset ({i : Fin n // i ∈ free S} → Bool)).card := by
    refine Finset.card_bij (fun x _ => fun i => x i.val) ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x1 hx1 x2 hx2 heq
      rw [mem_carrier] at hx1 hx2
      funext i
      by_cases h : S i = none
      · have := congrFun heq ⟨i, by simpa [mem_free] using h⟩
        simpa using this
      · obtain ⟨b, hb⟩ : ∃ b, S i = some b := by
          cases hh : S i with
          | none => exact absurd hh h
          | some b => exact ⟨b, rfl⟩
        have h1i : x1 i = b := by
          rcases hx1 i with h1 | h1
          · exact Option.some.inj (by rw [← h1, hb])
          · exact absurd h1 h
        have h2i : x2 i = b := by
          rcases hx2 i with h2 | h2
          · exact Option.some.inj (by rw [← h2, hb])
          · exact absurd h2 h
        rw [h1i, h2i]
    · intro y _
      refine ⟨extend S y, extend_mem S y, ?_⟩
      exact extend_restrict S y
  rw [hbij, Finset.card_univ, Fintype.card_fun]
  simp [dim, Fintype.card_coe]

end Subcube
end PvsNP.SubcubeHalf

namespace PvsNP.SubcubeHalf
open PvsNP.Target PvsNP.ParityDnf

namespace Subcube

/-- 子立方体里的奇点。 -/
def oddPart (S : Subcube n) : Finset (Fin n → Bool) :=
  (carrier S).filter (fun x => parity x = true)

/-- 子立方体里的偶点。 -/
def evenPart (S : Subcube n) : Finset (Fin n → Bool) :=
  (carrier S).filter (fun x => parity x = false)

lemma flip_apply_self (j : Fin n) (x : Fin n → Bool) :
    PvsNP.ParityDnf.flip j x j = !x j := by
  simp [PvsNP.ParityDnf.flip]

lemma flip_apply_ne {i j : Fin n} (h : i ≠ j) (x : Fin n → Bool) :
    PvsNP.ParityDnf.flip j x i = x i := by
  simp [PvsNP.ParityDnf.flip, h]

lemma flip_mem_carrier {S : Subcube n} {j : Fin n} (hj : S j = none) {x : Fin n → Bool}
    (hx : x ∈ carrier S) : PvsNP.ParityDnf.flip j x ∈ carrier S := by
  rw [mem_carrier] at hx ⊢
  intro i
  rcases hx i with h | h
  · have hij : i ≠ j := by intro e; subst e; rw [hj] at h; cases h
    exact Or.inl (by rw [h, flip_apply_ne hij])
  · exact Or.inr h

lemma odd_even_card_eq {S : Subcube n} {j : Fin n} (hj : S j = none) :
    (oddPart S).card = (evenPart S).card := by
  classical
  refine Finset.card_bij (fun x _ => PvsNP.ParityDnf.flip j x) ?_ ?_ ?_
  · intro x hx
    simp only [oddPart, evenPart, Finset.mem_filter] at hx ⊢
    exact ⟨flip_mem_carrier hj hx.1, by rw [PvsNP.Cnf3Parity.parity_flip, hx.2]; rfl⟩
  · intro x1 _ x2 _ heq
    have h2 := congrArg (PvsNP.ParityDnf.flip j) heq
    rwa [PvsNP.NatWidthStructural.flip_flip, PvsNP.NatWidthStructural.flip_flip] at h2
  · intro y hy
    simp only [oddPart, evenPart, Finset.mem_filter] at hy ⊢
    refine ⟨PvsNP.ParityDnf.flip j y, ⟨flip_mem_carrier hj hy.1, ?_⟩,
      PvsNP.NatWidthStructural.flip_flip j y⟩
    rw [PvsNP.Cnf3Parity.parity_flip, hy.2]; rfl

lemma odd_union_even (S : Subcube n) : oddPart S ∪ evenPart S = carrier S := by
  classical
  ext x
  simp only [oddPart, evenPart, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hp : parity x = true
    · exact Or.inl ⟨h, hp⟩
    · refine Or.inr ⟨h, ?_⟩
      cases hh : parity x with
      | false => rfl
      | true => exact absurd hh hp

lemma odd_disjoint_even (S : Subcube n) : Disjoint (oddPart S) (evenPart S) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [oddPart, evenPart, Finset.mem_filter] at hx hy
  rw [hx.2] at hy
  exact absurd hy.2 (by simp)

/-- **核心引理**：维数 ≥ 1 的子立方体上，奇点数 = 偶点数 = `2^(维数-1)`。
    （证法：取一个自由坐标 j，翻 j 是子立方体到自身的对合，且翻转奇偶。） -/
theorem subcube_parity_half (S : Subcube n) (hd : 1 ≤ dim S) :
    (oddPart S).card = 2 ^ (dim S - 1) ∧ (evenPart S).card = 2 ^ (dim S - 1) := by
  classical
  have hpos : 0 < (free S).card := by
    have : (free S).card = dim S := rfl
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  have hjn : S j = none := mem_free.mp hj
  have hpart : (oddPart S).card + (evenPart S).card = 2 ^ dim S := by
    rw [← Finset.card_union_of_disjoint (odd_disjoint_even S), odd_union_even, carrier_card]
  have heq := odd_even_card_eq hjn
  have hpow : (2 : ℕ) ^ dim S = 2 * 2 ^ (dim S - 1) := by
    conv_lhs => rw [show dim S = (dim S - 1) + 1 from by omega]
    rw [pow_succ]; ring
  have h2 : (oddPart S).card + (oddPart S).card = 2 * 2 ^ (dim S - 1) := by
    calc (oddPart S).card + (oddPart S).card
        = (oddPart S).card + (evenPart S).card := by rw [← heq]
      _ = 2 ^ dim S := hpart
      _ = 2 * 2 ^ (dim S - 1) := hpow
  constructor
  · omega
  · rw [← heq]; omega

end Subcube
end PvsNP.SubcubeHalf

namespace PvsNP.SubcubeHalf
open PvsNP.Target PvsNP.ParityDnf

/-- **覆盖引理**（细分的抽象版）：一族「维数 ≥1 的子立方体」若覆盖全部奇点，
    则奇点总数 ≤ Σ_i 2^(d_i-1) = ½·（这些子立方体的点数之和）。 -/
theorem odd_cover_bound {ι : Type*} [Fintype ι] (S : ι → Subcube n)
    (hd : ∀ i, 1 ≤ Subcube.dim (S i))
    (hcover : ∀ x : Fin n → Bool, parity x = true → ∃ i, x ∈ Subcube.carrier (S i)) :
    (Finset.univ.filter (fun x : Fin n → Bool => parity x = true)).card
      ≤ ∑ i, 2 ^ (Subcube.dim (S i) - 1) := by
  classical
  have hsub : (Finset.univ.filter (fun x : Fin n → Bool => parity x = true))
      ⊆ Finset.univ.biUnion (fun i => Subcube.oddPart (S i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
      simp only [Subcube.oddPart, Finset.mem_filter]
      exact ⟨hi, hx⟩⟩
  calc (Finset.univ.filter (fun x : Fin n → Bool => parity x = true)).card
      ≤ (Finset.univ.biUnion (fun i => Subcube.oddPart (S i))).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ (Finset.univ : Finset ι), (Subcube.oddPart (S i)).card := Finset.card_biUnion_le
    _ = ∑ i, 2 ^ (Subcube.dim (S i) - 1) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (Subcube.subcube_parity_half (S i) (hd i)).1

/-- **桥**：若电路接受的恰是某子立方体（维数 ≥1），则它的「接受奇点」恰为该立方体的一半。 -/
theorem accOdd_eq_half_of_carrier {c : Circuit n} {S : Subcube n}
    (h : ∀ x : Fin n → Bool, evalC c x = true ↔ x ∈ Subcube.carrier S)
    (hd : 1 ≤ Subcube.dim S) :
    (PvsNP.NatWidthStructural.accOdd c).card = 2 ^ (Subcube.dim S - 1) := by
  classical
  have hEq : PvsNP.NatWidthStructural.accOdd c = Subcube.oddPart S := by
    ext x
    simp only [PvsNP.NatWidthStructural.accOdd, Subcube.oddPart, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [h]
    tauto
  rw [hEq]
  exact (Subcube.subcube_parity_half S hd).1

/-! ## 具体数字：n=4 的两文字项，精确一半 vs 旧估计 `accOdd_card_le` -/

/-- n=4 的子立方体：`x₀ = true, x₁ = true`，其余自由（2 维）。 -/
def cube01 : Subcube 4 := ![some true, some true, none, none]

/-- 对应的项 `x₀ ∧ x₁`。 -/
def term01 : Circuit 4 := .and [.lit 0 true, .lit 1 true]

/-- 机检：项接受的点集正是这个子立方体。 -/
theorem term01_carrier : ∀ x : Fin 4 → Bool,
    evalC term01 x = true ↔ x ∈ Subcube.carrier cube01 := by
  intro x
  have hval : evalC term01 x = true ↔ (x 0 = true ∧ x 1 = true) := by
    simp [term01, evalC, evalAll]
  rw [hval, Subcube.mem_carrier]
  constructor
  · rintro ⟨h0, h1⟩ i
    fin_cases i <;> simp [cube01, h0, h1]
  · intro hcc
    have h0 := hcc 0
    have h1 := hcc 1
    simp [cube01] at h0 h1
    exact ⟨h0, h1⟩

theorem cube01_dim : Subcube.dim cube01 = 2 := by decide

/-- 精确：接受奇点 = `2^(2-1) = 2`。 -/
theorem term01_accOdd : (PvsNP.NatWidthStructural.accOdd term01).card = 2 := by
  rw [accOdd_eq_half_of_carrier term01_carrier (by rw [cube01_dim]; norm_num), cube01_dim]
  norm_num

/-- 旧估计：`sizeC · 2^(n-2) = 2 · 4 = 8`。新结论给 2，紧 4 倍。 -/
theorem term01_old_bound : (PvsNP.NatWidthStructural.accOdd term01).card
    ≤ sizeC term01 * 2 ^ (4 - 2) :=
  PvsNP.NatWidthStructural.accOdd_card_le (by norm_num) term01 (by
    intro h; have := h (fun _ => false); simp [term01, evalC, evalAll] at this)

/-! ## 可计算的交叉检验（`#eval`） -/

/-- 可计算的奇偶。 -/
def parityB4 (x : Fin 4 → Bool) : Bool :=
  (List.finRange 4).countP (fun i => x i) % 2 == 1

/-- 可计算的子立方体成员判定。 -/
def inCubeB (S : Fin 4 → Option Bool) (x : Fin 4 → Bool) : Bool :=
  (List.finRange 4).all (fun i => match S i with
    | some b => x i == b
    | none => true)

/-- 0..15 解码成 4 位向量（低位在前）。 -/
def vec4 (k : ℕ) : Fin 4 → Bool := fun i => (k / 2 ^ (3 - i.val)) % 2 == 1

#eval (List.range 16).filter (fun k => inCubeB cube01 (vec4 k) && parityB4 (vec4 k)) |>.length
#eval (List.range 16).filter (fun k => inCubeB cube01 (vec4 k) && !parityB4 (vec4 k)) |>.length
#eval (List.range 16).filter (fun k => inCubeB cube01 (vec4 k)) |>.length
#eval (List.range 16).filter (fun k => evalC term01 (vec4 k) && parityB4 (vec4 k)) |>.length
#eval (sizeC term01, sizeC term01 * 2 ^ (4 - 2), 2 ^ (4 - 1 - 4 / 2))

#print axioms Subcube.subcube_parity_half
#print axioms Subcube.carrier_card
#print axioms odd_cover_bound
#print axioms term01_accOdd
end PvsNP.SubcubeHalf