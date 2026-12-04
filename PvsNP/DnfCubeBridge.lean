/-
  PvsNP/DnfCubeBridge.lean — §X1：补上 R1 差的**语法桥**「DNF 形电路的接受集 = 子立方体之并」。
  结论（零 sorry/admit/新 axiom，不用 native_decide）：
  1. `term_carrier`：`termEval x T = true ↔ Consistent T ∧ x ∈ carrier (cubeOf T)`。
     朴素版（不带一致性）是**假的**，反例 `naive_term_carrier_false`（矛盾项 `x₀∧¬x₀`：
     接受集空，carrier 却全空间）。修正版为真 ⇒ 桥成立，只是必须带 `Consistent`。
  2. `dnf_accepts_union`：整个 DNF 的接受集 = 各 term carrier 之并。
  3. `dnf_odd_cover`（**修正** R1 的第 3 条）：算 PARITY 时每个被接受的奇点都落在某个
     **dim = 0** 的 carrier 里。R1 说的「dim ≥ 1 的那些 cover 奇点」是假的：
     `live_dim_zero` 证明所有活项的 dim 都是 0（dim ≥ 1 的立方体奇偶各半，
     一接受就必带偶点）。所以 `odd_cover_bound`（前提 dim ≥ 1）对本问题空转——
     这正是 R1 没看出的地方，那条经典路线给不出任何非平凡界。
  4. 正确计数：`2^(n-1) ≤ #活项`（每个奇点需要一个只接受它的项），活项提到全部
     n 个变量 ⇒ 项长 ≥ n。故 **`n * 2^(n-1) ≤ size D`**（n ≥ 1）；
     n ≥ 2 时更强形式 `2^n ≤ size D`，远比「≥ 2」强。n = 2 取等（4 = 2·2）。
-/
import PvsNP.SubcubeHalf
import PvsNP.Target
set_option linter.unusedVariables false
namespace PvsNP.DnfCube
open PvsNP.Target PvsNP.ParityDnf PvsNP.SubcubeHalf
variable {n : ℕ}

/-! ## 1. 项的几何：一致性 + 子立方体 -/
/-- 合取项一致：同一变量不出现两种极性（重复同极性无害）。 -/
def Consistent (T : Term n) : Prop :=
  ∀ (i : Fin n) (b b' : Bool), (i, b) ∈ T → (i, b') ∈ T → b = b'
/-- 项对应的子立方体：只出现一种极性的坐标固定，其余自由。
    （矛盾坐标留成自由——故单靠它不足以描述接受集，要配合 `Consistent`。） -/
def cubeOf (T : Term n) : Subcube n := fun i =>
  if (i, true) ∈ T ∧ (i, false) ∉ T then some true
  else if (i, false) ∈ T ∧ (i, true) ∉ T then some false
  else none
lemma cubeOf_eq_some_iff {T : Term n} (hc : Consistent T) (i : Fin n) (b : Bool) :
    cubeOf T i = some b ↔ (i, b) ∈ T := by
  classical
  cases b with
  | false =>
      constructor
      · intro h
        simp only [cubeOf] at h
        by_cases h1 : (i, true) ∈ T ∧ (i, false) ∉ T
        · rw [if_pos h1] at h; exact absurd h (by simp)
        · rw [if_neg h1] at h
          by_cases h2 : (i, false) ∈ T ∧ (i, true) ∉ T
          · exact h2.1
          · rw [if_neg h2] at h; exact absurd h (by simp)
      · intro hmem
        have hne : (i, true) ∉ T := fun hc' => absurd (hc i true false hc' hmem) (by simp)
        simp only [cubeOf]
        rw [if_neg (fun h1 => h1.2 hmem), if_pos ⟨hmem, hne⟩]
  | true =>
      constructor
      · intro h
        simp only [cubeOf] at h
        by_cases h1 : (i, true) ∈ T ∧ (i, false) ∉ T
        · exact h1.1
        · rw [if_neg h1] at h
          by_cases h2 : (i, false) ∈ T ∧ (i, true) ∉ T
          · rw [if_pos h2] at h; exact absurd h (by simp)
          · rw [if_neg h2] at h; exact absurd h (by simp)
      · intro hmem
        have hne : (i, false) ∉ T := fun hc' => absurd (hc i false true hc' hmem) (by simp)
        simp only [cubeOf]
        rw [if_pos ⟨hmem, hne⟩]
lemma cubeOf_eq_none {T : Term n} {i : Fin n} (h : ∀ b, (i, b) ∉ T) : cubeOf T i = none := by
  have h1 : ¬((i, true) ∈ T ∧ (i, false) ∉ T) := fun hc => h true hc.1
  have h2 : ¬((i, false) ∈ T ∧ (i, true) ∉ T) := fun hc => h false hc.1
  simp only [cubeOf]; rw [if_neg h1, if_neg h2]
lemma dim_eq_zero_iff {S : Subcube n} : Subcube.dim S = 0 ↔ ∀ i, S i ≠ none := by
  unfold Subcube.dim Subcube.free
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp
/-- 项求值的逐文字表述。 -/
lemma termEval_true_iff {T : Term n} {x : Fin n → Bool} :
    termEval x T = true ↔ ∀ l ∈ T, x l.1 = l.2 := by
  rw [termEval, List.all_eq_true]
  constructor
  · intro h l hl; simpa [litEval] using h l hl
  · intro h l hl; simpa [litEval] using h l hl

/-! ## 2. 桥（1）：一个 term 的接受集 = 子立方体（带一致性前提） -/
theorem term_carrier {T : Term n} {x : Fin n → Bool} :
    termEval x T = true ↔ Consistent T ∧ x ∈ Subcube.carrier (cubeOf T) := by
  classical
  constructor
  · intro h
    have hlit := termEval_true_iff.mp h
    have hc : Consistent T := fun i b b' hb hb' =>
      (by have h1 : x i = b := hlit (i, b) hb
          have h2 : x i = b' := hlit (i, b') hb'
          rw [← h1, ← h2])
    refine ⟨hc, ?_⟩
    rw [Subcube.mem_carrier]
    intro i
    by_cases hex : ∃ b, (i, b) ∈ T
    · obtain ⟨b, hb⟩ := hex
      left
      have hxb : x i = b := hlit (i, b) hb
      rw [cubeOf_eq_some_iff hc, hxb]
      exact hb
    · push_neg at hex
      right
      rw [cubeOf_eq_none hex]
  · rintro ⟨hc, hx⟩
    rw [Subcube.mem_carrier] at hx
    rw [termEval_true_iff]
    intro l hl
    obtain ⟨i, b⟩ := l
    have hsome : cubeOf T i = some b := (cubeOf_eq_some_iff hc i b).mpr hl
    rcases hx i with h' | h'
    · rw [h'] at hsome; exact Option.some.inj hsome
    · rw [h'] at hsome; exact absurd hsome (by simp)
/-- **诚实条款**：不加一致性前提的朴素 `term_carrier` 是假的。
    反例 `x₀ ∧ ¬x₀`：接受集为空，但 `cubeOf` 把矛盾坐标留成自由，carrier = 全空间。 -/
theorem naive_term_carrier_false :
    ¬ (∀ (T : Term 1) (x : Fin 1 → Bool),
        termEval x T = true ↔ x ∈ Subcube.carrier (cubeOf T)) := by
  intro h
  have hc : (fun _ : Fin 1 => false) ∈
      Subcube.carrier (cubeOf [((0 : Fin 1), true), (0, false)]) := by
    rw [Subcube.mem_carrier]; intro i; right; simp [cubeOf]
  exact absurd ((h [((0 : Fin 1), true), (0, false)] (fun _ => false)).mpr hc) (by decide)

/-! ## 3. 桥（2）：整个 DNF 的接受集 = 各 term carrier 之并 -/
theorem dnf_accepts_union (D : DNF n) (x : Fin n → Bool) :
    dnfEval x D = true ↔ ∃ T ∈ D, Consistent T ∧ x ∈ Subcube.carrier (cubeOf T) := by
  rw [dnfEval, List.any_eq_true]
  exact ⟨fun ⟨T, hT, hx⟩ => ⟨T, hT, term_carrier.mp hx⟩,
    fun ⟨T, hT, hc, hx⟩ => ⟨T, hT, term_carrier.mpr ⟨hc, hx⟩⟩⟩

/-! ## 4. PARITY 逼死 dim ≥ 1 的项（修正 R1 的第 3 条） -/
lemma parity_flip_false {x : Fin n → Bool} (h : parity x = true) (i : Fin n) :
    parity (PvsNP.ParityDnf.flip i x) = false := by
  have hp : psum x = 1 := by simpa [parity] using h
  have h0 : psum (PvsNP.ParityDnf.flip i x) = 0 := by rw [psum_flip, hp]; decide
  simp [parity, h0]
/-- 被接受的点，若某项变量没被提到，翻该位后仍被接受 ⇒ 与 PARITY 矛盾。 -/
theorem no_accept_flip (hd : ∀ x : Fin n → Bool, dnfEval x D = parity x)
    {T : Term n} (hT : T ∈ D) {x : Fin n → Bool} (hx : termEval x T = true)
    (i : Fin n) (hno : ∀ l ∈ T, l.1 ≠ i) : False := by
  have hflip : termEval (PvsNP.ParityDnf.flip i x) T = true := by
    rw [PvsNP.ParityDnf.termEval_flip T x i hno]; exact hx
  have hdx : dnfEval x D = true := by
    rw [dnfEval]; exact List.any_eq_true.mpr ⟨T, hT, hx⟩
  have hdf : dnfEval (PvsNP.ParityDnf.flip i x) D = true := by
    rw [dnfEval]; exact List.any_eq_true.mpr ⟨T, hT, hflip⟩
  have hpx : parity x = true := by rw [← hd x]; exact hdx
  have hpf : parity (PvsNP.ParityDnf.flip i x) = true := by rw [← hd _]; exact hdf
  rw [parity_flip_false hpx i] at hpf
  exact Bool.noConfusion hpf
/-- **核心修正**：算 PARITY 时，任何能接受输入的项都没有自由坐标（dim = 0）。 -/
theorem live_dim_zero (hd : ∀ x : Fin n → Bool, dnfEval x D = parity x)
    {T : Term n} (hT : T ∈ D) {x : Fin n → Bool} (hx : termEval x T = true) :
    Subcube.dim (cubeOf T) = 0 := by
  classical
  have hc : Consistent T := (term_carrier.mp hx).1
  rw [dim_eq_zero_iff]
  intro i hnone
  refine no_accept_flip hd hT hx i ?_
  intro l hl hli
  have hsome : cubeOf T i = some l.2 := by
    rw [← hli]; exact (cubeOf_eq_some_iff hc l.1 l.2).mpr hl
  rw [hnone] at hsome
  cases hsome
/-- 算 PARITY 时，一个项至多接受一个输入。 -/
theorem term_accepts_unique (hd : ∀ x : Fin n → Bool, dnfEval x D = parity x)
    {T : Term n} (hT : T ∈ D) {x y : Fin n → Bool}
    (hx : termEval x T = true) (hy : termEval y T = true) : x = y := by
  classical
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    exact hne (funext fun i => by by_contra h'; exact h ⟨i, h'⟩)
  refine no_accept_flip hd hT hx i ?_
  intro l hl hli
  have hxl : x i = l.2 := by rw [← hli]; exact termEval_true_iff.mp hx l hl
  have hyl : y i = l.2 := by rw [← hli]; exact termEval_true_iff.mp hy l hl
  exact hi (hxl.trans hyl.symm)
/-- **桥（3）修正版**：算 PARITY 的 DNF，每个奇点都落在一个 **dim = 0** 的 carrier 里。 -/
theorem dnf_odd_cover (hd : ∀ x : Fin n → Bool, dnfEval x D = parity x)
    {x : Fin n → Bool} (hpx : parity x = true) :
    ∃ T ∈ D, Consistent T ∧ Subcube.dim (cubeOf T) = 0 ∧ x ∈ Subcube.carrier (cubeOf T) := by
  have hdx : dnfEval x D = true := by rw [hd x]; exact hpx
  obtain ⟨T, hT, hTx⟩ := List.any_eq_true.mp hdx
  exact ⟨T, hT, (term_carrier.mp hTx).1, live_dim_zero hd hT hTx, (term_carrier.mp hTx).2⟩

/-! ## 5. 计数：活项 ≥ 2^(n-1) 个，每个 ≥ n 个字面量 -/
/-- 项「活」：至少接受一个输入。（`abbrev` 让 `DecidablePred live` 能被实例搜索展开出来。） -/
abbrev live (T : Term n) : Prop := ∃ y : Fin n → Bool, termEval y T = true
/-- 给一个被接受的点挑一个接受它的项。 -/
noncomputable def pickTerm (D : DNF n) (x : Fin n → Bool) : Term n :=
  if h : ∃ T ∈ D, termEval x T = true then Classical.choose h else []
lemma pickTerm_mem {D : DNF n} {x : Fin n → Bool}
    (h : ∃ T ∈ D, termEval x T = true) : pickTerm D x ∈ D := by
  unfold pickTerm; rw [dif_pos h]; exact (Classical.choose_spec h).1
lemma pickTerm_accepts {D : DNF n} {x : Fin n → Bool}
    (h : ∃ T ∈ D, termEval x T = true) : termEval x (pickTerm D x) = true := by
  unfold pickTerm; rw [dif_pos h]; exact (Classical.choose_spec h).2
/-- 活项必须提到全部变量，所以至少有 n 个文字。 -/
theorem live_length_ge (hd : ∀ x : Fin n → Bool, dnfEval x D = parity x)
    {T : Term n} (hT : T ∈ D) (hl : live T) : n ≤ T.length := by
  classical
  obtain ⟨y, hy⟩ := hl
  have hdim : ∀ i, cubeOf T i ≠ none := by
    rw [← dim_eq_zero_iff]; exact live_dim_zero hd hT hy
  have hall : ∀ i : Fin n, ∃ b, (i, b) ∈ T := by
    intro i
    by_contra h
    push_neg at h
    exact hdim i (cubeOf_eq_none h)
  have hinj : Function.Injective (fun i : Fin n =>
      (⟨(i, Classical.choose (hall i)),
        List.mem_toFinset.mpr (Classical.choose_spec (hall i))⟩ :
        {l : Fin n × Bool // l ∈ T.toFinset})) := by
    intro i j heq
    exact congrArg Prod.fst (Subtype.ext_iff.mp heq)
  have h1 : n ≤ T.toFinset.card := by
    have h2 := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at h2
    rwa [Fintype.card_coe T.toFinset] at h2
  exact le_trans h1 (List.toFinset_card_le T)
/-- 活项至少 2^(n-1) 个（每个奇点各需一个只接受它的项）。 -/
theorem live_card_ge (hn : 0 < n) (hd : ∀ x : Fin n → Bool, dnfEval x D = parity x) :
    2 ^ (n - 1) ≤ (D.toFinset.filter live).card := by
  classical
  have hpos : ∀ x ∈ PvsNP.NatWidthStructural.oddSet (n := n), pickTerm D x ∈ D.toFinset.filter live := by
    intro x hx
    have hpx : parity x = true := (Finset.mem_filter.mp hx).2
    have hdx : dnfEval x D = true := by rw [hd x]; exact hpx
    obtain ⟨T, hT, hTx⟩ := List.any_eq_true.mp hdx
    have hex : ∃ T ∈ D, termEval x T = true := ⟨T, hT, hTx⟩
    exact Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (pickTerm_mem hex), ⟨x, pickTerm_accepts hex⟩⟩
  have hinj : Set.InjOn (pickTerm D) ↑(PvsNP.NatWidthStructural.oddSet (n := n)) := by
    intro x hx y hy hxy
    have hdx : dnfEval x D = true := by
      rw [hd x]; exact (Finset.mem_filter.mp hx).2
    have hdy : dnfEval y D = true := by
      rw [hd y]; exact (Finset.mem_filter.mp hy).2
    obtain ⟨Tx, hTxD, hTxa⟩ := List.any_eq_true.mp hdx
    obtain ⟨Ty, hTyD, hTya⟩ := List.any_eq_true.mp hdy
    have hax : termEval x (pickTerm D x) = true := pickTerm_accepts ⟨Tx, hTxD, hTxa⟩
    have hay : termEval y (pickTerm D x) = true := by
      rw [hxy]; exact pickTerm_accepts ⟨Ty, hTyD, hTya⟩
    exact term_accepts_unique hd (pickTerm_mem ⟨Tx, hTxD, hTxa⟩) hax hay
  rw [← PvsNP.NatWidthStructural.oddSet_card hn]
  exact Finset.card_le_card_of_injOn (pickTerm D) (fun x hx => hpos x hx) hinj
/-- 列表 sublist 上的取和单调。 -/
lemma sublist_sum_le {α : Type*} (f : α → ℕ) :
    ∀ {s t : List α}, s.Sublist t → (s.map f).sum ≤ (t.map f).sum
  | _, _, .slnil => by simp
  | _, _, .cons a h => by
      have ih := sublist_sum_le f h
      simp only [List.map_cons, List.sum_cons]; omega
  | _, _, .cons_cons a h => by
      have ih := sublist_sum_le f h
      simp only [List.map_cons, List.sum_cons]; omega
/-- **主计数**：活项每个 ≥ n 字 ⇒ `n · #活项 ≤ size D`。 -/
theorem n_mul_live_le_size (hd : ∀ x : Fin n → Bool, dnfEval x D = parity x) :
    n * (D.toFinset.filter live).card ≤ size D := by
  classical
  have h1 : (D.toFinset.filter live).card * n
      ≤ ∑ T ∈ D.toFinset.filter live, List.length T := by
    have hle := Finset.card_nsmul_le_sum (D.toFinset.filter live)
      (fun T => List.length T) n (by
        intro T hT
        exact live_length_ge hd (List.mem_toFinset.mp (Finset.mem_filter.mp hT).1)
          (Finset.mem_filter.mp hT).2)
    simpa [nsmul_eq_mul] using hle
  have h2 : ∑ T ∈ D.toFinset.filter live, List.length T ≤ size D := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => Nat.zero_le _)) ?_
    have h := sublist_sum_le (fun T : Term n => T.length) (List.dedup_sublist D)
    show (D.dedup.map List.length).sum ≤ (D.map List.length).sum
    exact h
  calc n * (D.toFinset.filter live).card = (D.toFinset.filter live).card * n :=
        Nat.mul_comm _ _
    _ ≤ ∑ T ∈ D.toFinset.filter live, List.length T := h1
    _ ≤ size D := h2

/-! ## 6. 结论与搬到电路规模 -/
theorem dnf_size_lower_sharp (hn : 0 < n)
    (hd : ∀ x : Fin n → Bool, dnfEval x D = parity x) :
    n * 2 ^ (n - 1) ≤ size D :=
  le_trans (Nat.mul_le_mul_left n (live_card_ge hn hd)) (n_mul_live_le_size hd)
theorem dnf_size_lower_pow (hn : 2 ≤ n)
    (hd : ∀ x : Fin n → Bool, dnfEval x D = parity x) : 2 ^ n ≤ size D := by
  have hp : 2 * 2 ^ (n - 1) = 2 ^ n := by
    have h1 : n = (n - 1) + 1 := by omega
    rw [h1, pow_succ, show n - 1 + 1 - 1 = n - 1 by omega]
    exact Nat.mul_comm 2 _
  have hmul : 2 * 2 ^ (n - 1) ≤ n * 2 ^ (n - 1) := Nat.mul_le_mul_right _ hn
  rw [hp] at hmul
  exact le_trans hmul (dnf_size_lower_sharp (by omega) hd)
/-- 退化版（R1 想要的「≥ 2」）由强版直接得到。 -/
theorem dnf_size_ge_two (hn : 2 ≤ n)
    (hd : ∀ x : Fin n → Bool, dnfEval x D = parity x) : 2 ≤ size D :=
  le_trans (by calc (2 : ℕ) = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ n))
    (dnf_size_lower_pow hn hd)
/-- **电路版**：DNF 形电路算 PARITY ⇒ `2^n ≤ sizeC`（n ≥ 2）。 -/
theorem dnfShape_size_lower (hn : 2 ≤ n) (C : Circuit n) (hC : isDNF C = true)
    (hev : ∀ x : Fin n → Bool, evalC C x = parityFn n x) : 2 ^ n ≤ sizeC C := by
  have hd : ∀ x : Fin n → Bool, dnfEval x (dnfOf C) = parity x := by
    intro x; rw [← evalC_dnfOf x C hC]; exact hev x
  rw [sizeC_dnfOf C hC]
  exact dnf_size_lower_pow hn hd

/-! ## 7. 具体数字 -/
/-- n = 2 的 PARITY DNF：两个 minterm、4 个字面量 = 2 · 2^(2-1)，取等。 -/
def parityDNF2 : DNF 2 := [[(0, true), (1, false)], [(0, false), (1, true)]]
example : size parityDNF2 = 4 := by decide
example : ∀ x : Fin 2 → Bool, dnfEval x parityDNF2 = parity x := by decide
-- n = 3：标准最小 DNF 是 4 项 × 3 字 = 12（= 3·2^2），与下界取等。
#eval (size parityDNF3, 3 * 2 ^ (3 - 1), 2 ^ 3)
#print axioms term_carrier
#print axioms live_dim_zero
#print axioms dnf_size_lower_sharp
#print axioms dnfShape_size_lower
end PvsNP.DnfCube