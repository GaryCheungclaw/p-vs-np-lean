/-
  PvsNP/ParityDnfLower.lean — PARITY 的 DNF **项数**下界（一般 n，接 AR1）

  本文件在 `PvsNP.Dnf` 的具体语法（`Lit.pos / Lit.neg`、`Term = List Lit`）与
  `PvsNP.CircuitDnfBridge` 的 `parityN / flipAt` 口径上，证明：

    * 若 DNF `d` 逐点等于 `parityN n`（`n ≥ 1`），则**项数** `d.length ≥ 2^(n-1)`；
    * 且每项非空 ⇒ **字面量数** `size d ≥ 2^(n-1)`；
    * 因此任何电路 `C`（`toDNF C = some d`）若其 `circuitEval` 算 `parityN n`，
      则 `d` 的项数 / 字面量数都 ≥ `2^(n-1)`。

  路线（全部展开证明，无黑箱定理）：
    §1  把有限立方体 `Fin n → Bool` 嵌进 `ℕ → Bool`（`extend`），翻转不用的位
        仍保持项为真、但把 `parityN` 取反；
    §2  项的「接受的输入」：在等于 PARITY 的 DNF 里，能接受的项必须提到所有
        变量 `0..n-1`，因此至多接受**一个**立方体点；翻转一个没提的变量会同时
        接受奇、偶两类输入 ⇒ 该项无用；
    §3  奇数立方体点的个数 = `2^(n-1)`（用翻转第 0 位给出奇/偶集合双射）；
    §4  每个奇点被某个项接受 ⇒ 奇点集合嵌入「项」的集合 ⇒ `2^(n-1) ≤ d.length`；
    §5  每项非空 ⇒ `d.length ≤ size d`；
    §6  接 `toDNF_correct`；n = 1/2/3 的 `decide` 机检 + `#eval` 读数。

  零 sorry / 零 admit / 零新增 axiom / 不用 native_decide。
-/
import Mathlib
import PvsNP.CircuitDnfBridge

namespace PvsNP.ParityDnfLower
open PvsNP.Dnf
open PvsNP.CircuitDnfBridge

/-! ## §1 有限立方体嵌入 `ℕ → Bool` -/

/-- 把 `Fin n → Bool` 看成 `ℕ → Bool` 的点：`0..n-1` 用 `a`，其余取 `false`。 -/
def extend (n : ℕ) (a : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then a ⟨i, h⟩ else false

@[simp] theorem extend_lt {n : ℕ} (a : Fin n → Bool) {i : ℕ} (h : i < n) :
    extend n a i = a ⟨i, h⟩ := by simp [extend, h]

@[simp] theorem extend_ge {n : ℕ} (a : Fin n → Bool) {i : ℕ} (h : ¬ i < n) :
    extend n a i = false := by simp [extend, h]

/-- 翻转立方体点的第 `0` 位。 -/
def flipFin {n : ℕ} (hn : 0 < n) (a : Fin n → Bool) : Fin n → Bool :=
  Function.update a ⟨0, hn⟩ (!(a ⟨0, hn⟩))

/-- 翻转有限点的第 0 位 = 在 `ℕ → Bool` 上翻转第 0 位。 -/
theorem extend_flipFin {n : ℕ} (hn : 0 < n) (a : Fin n → Bool) :
    extend n (flipFin hn a) = flipAt (extend n a) 0 := by
  funext i
  by_cases hi : i < n
  · by_cases h0 : i = 0
    · have hfin : (⟨i, hi⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext h0
      have hL : extend n (flipFin hn a) i = !(a ⟨0, hn⟩) := by
        rw [extend_lt (flipFin hn a) hi, flipFin, hfin, Function.update_self]
      have hR : flipAt (extend n a) 0 i = !(a ⟨0, hn⟩) := by
        simp only [flipAt, if_pos h0, extend_lt a hi, hfin]
      rw [hL, hR]
    · have hne : (⟨i, hi⟩ : Fin n) ≠ ⟨0, hn⟩ := by
        intro h; exact h0 (Fin.ext_iff.mp h)
      have hL : extend n (flipFin hn a) i = a ⟨i, hi⟩ := by
        rw [extend_lt (flipFin hn a) hi, flipFin, Function.update_of_ne hne]
      have hR : flipAt (extend n a) 0 i = a ⟨i, hi⟩ := by
        simp only [flipAt, if_neg h0, extend_lt a hi]
      rw [hL, hR]
  · have h0 : i ≠ 0 := by omega
    have hL : extend n (flipFin hn a) i = false := extend_ge _ hi
    have hR : flipAt (extend n a) 0 i = false := by
      simp only [flipAt, if_neg h0]
      exact extend_ge a hi
    rw [hL, hR]

/-- `flipFin` 是对合，因此是单射。 -/
theorem flipFin_invol {n : ℕ} (hn : 0 < n) (a : Fin n → Bool) :
    flipFin hn (flipFin hn a) = a := by
  funext i
  by_cases h : i = ⟨0, hn⟩
  · subst h; simp [flipFin, Bool.not_not]
  · simp [flipFin, h]

theorem flipFin_injective {n : ℕ} (hn : 0 < n) : Function.Injective (flipFin hn) := by
  intro a b hab
  have : flipFin hn (flipFin hn a) = flipFin hn (flipFin hn b) := by rw [hab]
  rwa [flipFin_invol hn a, flipFin_invol hn b] at this

/-! ## §2 项的语义：提到所有变量 ⇒ 至多接受一个立方体点 -/

/-- 一个项若没提变量 `j`，翻转 `j` 后求值不变。 -/
theorem termEval_flipAt_of_notMem {t : Term} (x : ℕ → Bool) (j : ℕ)
    (hj : j ∉ termVars t) : termEval (flipAt x j) t = termEval x t := by
  apply termEval_congr
  intro i hi
  have hne : i ≠ j := fun he => hj (he ▸ hi)
  simp [flipAt, hne]

/-- **§1 的推论**：没固定全部 `n` 个变量的项，同时接受奇、偶两类赋值。 -/
theorem term_accepts_both_parities {n : ℕ} {t : Term} {x : ℕ → Bool}
    (hx : termEval x t = true) {j : ℕ} (hjn : j < n) (hj : j ∉ termVars t) :
    termEval (flipAt x j) t = true ∧ parityN n (flipAt x j) = !(parityN n x) := by
  refine ⟨?_, parityN_flip hjn x⟩
  rw [termEval_flipAt_of_notMem x j hj]; exact hx

/-- **关键引理**：在逐点等于 PARITY 的 DNF 里，任何能接受的项必须提到所有 `0..n-1`。 -/
theorem term_mentions_all {n : ℕ} (hn : 0 < n) {d : DNF}
    (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x)
    {t : Term} (ht : t ∈ d) {x : ℕ → Bool} (hx : termEval x t = true) :
    ∀ j, j < n → j ∈ termVars t := by
  intro j hjn
  by_contra hjn'
  have hx' : termEval (flipAt x j) t = true := by
    rw [termEval_flipAt_of_notMem x j hjn']; exact hx
  have hdx : dnfEval x d = true := by
    rw [dnfEval]; exact List.any_eq_true.mpr ⟨t, ht, hx⟩
  have hdx' : dnfEval (flipAt x j) d = true := by
    rw [dnfEval]; exact List.any_eq_true.mpr ⟨t, ht, hx'⟩
  have hpx : parityN n x = true := by rw [← hpar x]; exact hdx
  have hpx' : parityN n (flipAt x j) = false := by
    rw [parityN_flip hjn x, hpx]; rfl
  have htrue : parityN n (flipAt x j) = true := by rw [← hpar (flipAt x j)]; exact hdx'
  rw [hpx'] at htrue
  exact Bool.noConfusion htrue

/-- 提到所有 `0..n-1` 的项，两个接受的输入在 `0..n-1` 上一致。 -/
theorem term_agree_of_sat {n : ℕ} (hn : 0 < n) {d : DNF}
    (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x)
    {t : Term} (ht : t ∈ d) {x y : ℕ → Bool}
    (hx : termEval x t = true) (hy : termEval y t = true) :
    ∀ j, j < n → x j = y j := by
  intro j hjn
  have hm : j ∈ termVars t := term_mentions_all hn hpar ht hx j hjn
  obtain ⟨l, hl_mem, hl_var⟩ := List.mem_map.mp hm
  have hxall : litEval x l = true := List.all_eq_true.mp hx l hl_mem
  have hyall : litEval y l = true := List.all_eq_true.mp hy l hl_mem
  cases l with
  | pos i =>
      simp only [Lit.var] at hl_var
      rw [← hl_var]
      simpa [litEval] using hxall.trans hyall.symm
  | neg i =>
      simp only [Lit.var] at hl_var
      rw [← hl_var]
      simp [litEval] at hxall hyall
      rw [hxall, hyall]

/-! ## §3 奇偶立方体点的计数：`2^(n-1)` -/

/-- 奇输入集合。 -/
def oddSet (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun a => parityN n (extend n a) = true)

/-- 偶输入集合。 -/
def evenSet (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun a => parityN n (extend n a) = false)

theorem mem_oddSet {n : ℕ} {a : Fin n → Bool} :
    a ∈ oddSet n ↔ parityN n (extend n a) = true := by
  simp [oddSet]

theorem mem_evenSet {n : ℕ} {a : Fin n → Bool} :
    a ∈ evenSet n ↔ parityN n (extend n a) = false := by
  simp [evenSet]

theorem flipFin_mem_even {n : ℕ} (hn : 0 < n) {a : Fin n → Bool}
    (ha : a ∈ oddSet n) : flipFin hn a ∈ evenSet n := by
  rw [mem_evenSet, extend_flipFin hn a, parityN_flip hn (extend n a), mem_oddSet.mp ha]
  rfl

theorem flipFin_mem_odd {n : ℕ} (hn : 0 < n) {a : Fin n → Bool}
    (ha : a ∈ evenSet n) : flipFin hn a ∈ oddSet n := by
  rw [mem_oddSet, extend_flipFin hn a, parityN_flip hn (extend n a), mem_evenSet.mp ha]
  rfl

theorem oddSet_disjoint_evenSet (n : ℕ) : Disjoint (oddSet n) (evenSet n) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have h1 : parityN n (extend n a) = true := mem_oddSet.mp ha
  have h2 : parityN n (extend n a) = false := mem_evenSet.mp hb
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem oddSet_union_evenSet (n : ℕ) : oddSet n ∪ evenSet n = Finset.univ := by
  ext a
  simp only [Finset.mem_union, mem_oddSet, mem_evenSet, Finset.mem_univ, iff_true]
  cases parityN n (extend n a) <;> simp

theorem card_oddSet_eq_evenSet {n : ℕ} (hn : 0 < n) :
    (oddSet n).card = (evenSet n).card := by
  apply le_antisymm
  · have hsub : (oddSet n).image (flipFin hn) ⊆ evenSet n := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact flipFin_mem_even hn ha
    calc (oddSet n).card = ((oddSet n).image (flipFin hn)).card :=
          (Finset.card_image_of_injective _ (flipFin_injective hn)).symm
      _ ≤ (evenSet n).card := Finset.card_le_card hsub
  · have hsub : (evenSet n).image (flipFin hn) ⊆ oddSet n := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact flipFin_mem_odd hn ha
    calc (evenSet n).card = ((evenSet n).image (flipFin hn)).card :=
          (Finset.card_image_of_injective _ (flipFin_injective hn)).symm
      _ ≤ (oddSet n).card := Finset.card_le_card hsub

/-- 奇数立方体点恰有 `2^(n-1)` 个。 -/
theorem card_oddSet {n : ℕ} (hn : 0 < n) : (oddSet n).card = 2 ^ (n - 1) := by
  have hdisj := oddSet_disjoint_evenSet n
  have hunion := oddSet_union_evenSet n
  have heq := card_oddSet_eq_evenSet hn
  have hsum : (oddSet n).card + (evenSet n).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have h2 : 2 * (oddSet n).card = 2 * 2 ^ (n - 1) := by
    calc 2 * (oddSet n).card = (oddSet n).card + (evenSet n).card := by rw [heq]; ring
      _ = 2 ^ n := hsum
      _ = 2 ^ (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
      _ = 2 ^ (n - 1) * 2 := Nat.pow_succ 2 (n - 1)
      _ = 2 * 2 ^ (n - 1) := by ring
  exact Nat.mul_left_cancel (by norm_num : 0 < 2) h2

/-! ## §4 项数下界 -/

/-- 非确定地给一个立方体点选一个「接受它的项」。 -/
noncomputable def pick (n : ℕ) (d : DNF) (a : Fin n → Bool) : Term :=
  if h : ∃ t ∈ d, termEval (extend n a) t = true then Classical.choose h else []

theorem pick_mem {n : ℕ} (hn : 0 < n) {d : DNF}
    (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x)
    {a : Fin n → Bool} (ha : a ∈ oddSet n) : pick n d a ∈ d := by
  have hparity : parityN n (extend n a) = true := mem_oddSet.mp ha
  have hd : dnfEval (extend n a) d = true := by rw [hpar (extend n a), hparity]
  have hex : ∃ t ∈ d, termEval (extend n a) t = true := by
    rw [dnfEval] at hd; exact List.any_eq_true.mp hd
  unfold pick
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).1

theorem pick_sat {n : ℕ} (hn : 0 < n) {d : DNF}
    (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x)
    {a : Fin n → Bool} (ha : a ∈ oddSet n) :
    termEval (extend n a) (pick n d a) = true := by
  have hparity : parityN n (extend n a) = true := mem_oddSet.mp ha
  have hd : dnfEval (extend n a) d = true := by rw [hpar (extend n a), hparity]
  have hex : ∃ t ∈ d, termEval (extend n a) t = true := by
    rw [dnfEval] at hd; exact List.any_eq_true.mp hd
  unfold pick
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).2

/-- 不同的奇点被选到不同的项：`pick` 在 `oddSet` 上单射。 -/
theorem pick_injOn {n : ℕ} (hn : 0 < n) {d : DNF}
    (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x) :
    Set.InjOn (pick n d) ↑(oddSet n) := by
  intro a ha b hb hab
  have hsa := pick_sat hn hpar ha
  have hsb := pick_sat hn hpar hb
  have hsb' : termEval (extend n b) (pick n d a) = true := by rw [hab]; exact hsb
  have hagree := term_agree_of_sat hn hpar (pick_mem hn hpar ha) hsa hsb'
  funext i
  have := hagree i i.isLt
  simpa using this

/-- **主定理**：逐点等于 `parityN n` 的 DNF，项数 `≥ 2^(n-1)`。 -/
theorem parity_term_lower {n : ℕ} (hn : 0 < n) {d : DNF}
    (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x) :
    2 ^ (n - 1) ≤ d.length := by
  classical
  have himgcard : ((oddSet n).image (pick n d)).card = (oddSet n).card :=
    Finset.card_image_of_injOn (pick_injOn hn hpar)
  have hsub : (oddSet n).image (pick n d) ⊆ d.toFinset := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact List.mem_toFinset.mpr (pick_mem hn hpar ha)
  have hle1 : (oddSet n).card ≤ d.toFinset.card := by
    rw [← himgcard]
    exact Finset.card_le_card hsub
  have hle2 : d.toFinset.card ≤ d.length := List.toFinset_card_le d
  calc 2 ^ (n - 1) = (oddSet n).card := (card_oddSet hn).symm
    _ ≤ d.toFinset.card := hle1
    _ ≤ d.length := hle2

/-! ## §5 字面量数（size）下界 -/

theorem xorAll_replicate_false : ∀ k : ℕ, xorAll (List.replicate k false) = false
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ, xorAll_cons, xorAll_replicate_false k]; rfl

/-- `parityN n (fun _ => false) = false`（`n ≥ 1` 无用，其实总为 false）。 -/
theorem parityN_false (n : ℕ) : parityN n (fun _ => false) = false := by
  unfold parityN
  simpa using xorAll_replicate_false (List.range n).length

/-- 在等于 PARITY 的 DNF 里，每一项非空（空项会让 DNF 恒真）。 -/
theorem term_nonempty {n : ℕ} (hn : 0 < n) {d : DNF}
    (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x)
    {t : Term} (ht : t ∈ d) : t ≠ [] := by
  intro hnil
  subst hnil
  have hall : dnfEval (fun _ => false) d = true := by
    rw [dnfEval]
    exact List.any_eq_true.mpr ⟨[], ht, by simp [termEval]⟩
  have htrue : parityN n (fun _ => false) = true := by
    rw [← hpar (fun _ => false)]; exact hall
  rw [parityN_false] at htrue
  exact Bool.noConfusion htrue

theorem length_le_size {n : ℕ} (hn : 0 < n) {d : DNF}
    (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x) : d.length ≤ size d := by
  have h1 : d.length = (d.map List.length).length := by simp
  have h2 : (d.map List.length).length ≤ (d.map List.length).sum := by
    apply List.length_le_sum_of_one_le
    intro k hk
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
    exact List.length_pos_of_ne_nil (term_nonempty hn hpar ht)
  rw [size, h1]; exact h2

/-- **size 版**：逐点等于 `parityN n` 的 DNF，字面量数 `≥ 2^(n-1)`。 -/
theorem parity_size_lower {n : ℕ} (hn : 0 < n) {d : DNF}
    (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x) :
    2 ^ (n - 1) ≤ size d :=
  le_trans (parity_term_lower hn hpar) (length_le_size hn hpar)

/-! ## §6 接 AR1：`toDNF_correct` -/

/-- 电路算 PARITY ⇒ 其 `toDNF` 结果的**项数** `≥ 2^(n-1)`。 -/
theorem toDNF_parity_term_lower {C : ACC0Syntax.Circuit} {d : DNF} {n : ℕ}
    (hd : toDNF C = some d) (hn : 0 < n)
    (hpar : ∀ x : ℕ → Bool, circuitEval C x = parityN n x) :
    2 ^ (n - 1) ≤ d.length :=
  parity_term_lower hn (fun x => by rw [toDNF_correct hd x, hpar x])

/-- 电路算 PARITY ⇒ 其 `toDNF` 结果的**字面量数** `≥ 2^(n-1)`。 -/
theorem toDNF_parity_size_lower {C : ACC0Syntax.Circuit} {d : DNF} {n : ℕ}
    (hd : toDNF C = some d) (hn : 0 < n)
    (hpar : ∀ x : ℕ → Bool, circuitEval C x = parityN n x) :
    2 ^ (n - 1) ≤ size d :=
  parity_size_lower hn (fun x => by rw [toDNF_correct hd x, hpar x])

/-! ## §7 小实例 n = 1/2/3：`decide` 机检 + `#eval` 读数 -/

/-- 输入 `k` 的二进制前 `n` 位（`i ≥ n` 取 false）。 -/
def bits (n k : ℕ) : ℕ → Bool :=
  fun i => decide (i < n ∧ k / 2 ^ i % 2 = 1)

/-- 由输入 `k` 生成的 `n` 变量完整 minterm（每变量一个文字）。 -/
def minterm (n k : ℕ) : Term :=
  (List.range n).map (fun i => if bits n k i then Lit.pos i else Lit.neg i)

/-- 把全部奇输入各做一个 minterm 的 DNF：`2^(n-1)` 项、每项 `n` 字面量。 -/
def parityDNF (n : ℕ) : DNF :=
  ((List.range (2 ^ n)).filter (fun k => parityN n (bits n k) == true)).map (minterm n)

/-- 在全部 `2^n` 个立方体点上核对 DNF 是否等于 PARITY。 -/
def computesParity (n : ℕ) (d : DNF) : Bool :=
  (List.range (2 ^ n)).all (fun k => dnfEval (bits n k) d == parityN n (bits n k))

-- 逐点核对：n = 1/2/3 都等于 PARITY
example : computesParity 1 (parityDNF 1) = true := by decide
example : computesParity 2 (parityDNF 2) = true := by decide
example : computesParity 3 (parityDNF 3) = true := by decide

-- 项数读数：恰好 2^(n-1)
example : (parityDNF 1).length = 1 := by decide
example : (parityDNF 2).length = 2 := by decide
example : (parityDNF 3).length = 4 := by decide

-- 与主定理给出的一般下界对齐（数值核对）
example : 2 ^ (1 - 1) ≤ (parityDNF 1).length := by decide
example : 2 ^ (2 - 1) ≤ (parityDNF 2).length := by decide
example : 2 ^ (3 - 1) ≤ (parityDNF 3).length := by decide

-- #eval 读数（编译时打印真实数字）
#eval (parityDNF 1).length        -- 1
#eval (parityDNF 2).length        -- 2
#eval (parityDNF 3).length        -- 4
#eval size (parityDNF 3)          -- 12 = 4 项 × 3 字面量

end PvsNP.ParityDnfLower
