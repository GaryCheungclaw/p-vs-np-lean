/-
  PvsNP/ParityDnf.lean — §AC2：PARITY 的 DNF 下界（一般 n，零 sorry）

  任何 DNF 若逐点等于 PARITY_n（true 的个数为奇数），则字面量总数 `size D ≥ 2^(n-1)`。
  路线：翻转一位让 `psum` 加 1 ⇒ 能接受的项必须提到所有变量、且至多接受一个输入；
  奇输入恰有 `2^(n-1)` 个、各被某个项接受 ⇒ 项数 ≥ 2^(n-1) ⇒ size ≥ 项数。
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Card

open scoped BigOperators
namespace PvsNP.ParityDnf

/-! ## 1. 最小 DNF 语法与语义 -/

/-- 一个文字：变量 `i` 要取的值。 -/
abbrev Lit (n : ℕ) := Fin n × Bool
/-- 合取项 = 文字的列表。 -/
abbrev Term (n : ℕ) := List (Lit n)
/-- DNF = 合取项的列表（外层是析取）。 -/
abbrev DNF (n : ℕ) := List (Term n)

def litEval {n : ℕ} (x : Fin n → Bool) (l : Lit n) : Bool := x l.1 == l.2
def termEval {n : ℕ} (x : Fin n → Bool) (T : Term n) : Bool := T.all (fun l => litEval x l)
def dnfEval {n : ℕ} (x : Fin n → Bool) (D : DNF n) : Bool := D.any (fun T => termEval x T)
/-- 字面量总数（不是项数）。 -/
def size {n : ℕ} (D : DNF n) : ℕ := (D.map List.length).sum

/-! ## 2. PARITY = ZMod 2 里的求和 -/

/-- `psum x = 1` 当且仅当 `x` 里的 true 个数为奇数。 -/
def psum {n : ℕ} (x : Fin n → Bool) : ZMod 2 := ∑ i, if x i then (1 : ZMod 2) else 0

/-- `ZMod 2` 只有两个元素（它就是 `Fin 2`）。 -/
lemma zmod_two_eq (s : ZMod 2) : s = 0 ∨ s = 1 := by
  fin_cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- 翻转第 `i` 位。 -/
def flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x i (!x i)

/-- 只改一个位置时总和的变化（ZMod 2 里减法 = 加法）。 -/
lemma psum_update {n : ℕ} (x : Fin n → Bool) (i : Fin n) (v : Bool) :
    psum (Function.update x i v)
      = psum x + (if x i then (1 : ZMod 2) else 0) + (if v then 1 else 0) := by
  classical
  unfold psum
  set f : Fin n → ZMod 2 := (fun j => if x j then 1 else 0) with hf
  set g : Fin n → ZMod 2 := (fun j => if Function.update x i v j then 1 else 0) with hg
  set fi : ZMod 2 := (if x i then 1 else 0) with hfi
  set gi : ZMod 2 := (if v then 1 else 0) with hgi
  have hgi' : g i = gi := by rw [hg, hgi]; simp [Function.update]
  have hfi' : f i = fi := by rw [hf, hfi]
  have hoff : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase i, g j = f j := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [hg, hf]; simp [Function.update, hji]
  have hA : ((Finset.univ : Finset (Fin n)).erase i).sum g
      = ((Finset.univ : Finset (Fin n)).erase i).sum f := by
    apply Finset.sum_congr rfl; intro j hj; exact hoff j hj
  have hsp := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) g (Finset.mem_univ i)
  have hspf := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) f (Finset.mem_univ i)
  have hA' : ((Finset.univ : Finset (Fin n)).erase i).sum f
      = (Finset.univ : Finset (Fin n)).sum f + fi := by
    calc ((Finset.univ : Finset (Fin n)).erase i).sum f
        = ((Finset.univ : Finset (Fin n)).erase i).sum f + (f i + f i) := by
            rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (((Finset.univ : Finset (Fin n)).erase i).sum f + f i) + f i :=
            (add_assoc _ _ _).symm
      _ = (Finset.univ : Finset (Fin n)).sum f + f i := by rw [hspf]
      _ = (Finset.univ : Finset (Fin n)).sum f + fi := by rw [hfi']
  calc (Finset.univ : Finset (Fin n)).sum g
      = ((Finset.univ : Finset (Fin n)).erase i).sum g + g i := by rw [← hsp]
    _ = ((Finset.univ : Finset (Fin n)).erase i).sum f + g i := by rw [hA]
    _ = ((Finset.univ : Finset (Fin n)).sum f + fi) + g i := by rw [hA']
    _ = ((Finset.univ : Finset (Fin n)).sum f + fi) + gi := by rw [hgi']

/-- 翻转一位，`psum` 恰好加 1（奇偶性翻转）。 -/
lemma psum_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    psum (flip i x) = psum x + 1 := by
  unfold flip
  rw [psum_update]
  have h : (if x i then (1 : ZMod 2) else 0) + (if !(x i) then 1 else 0) = 1 := by
    cases x i <;> simp
  rw [add_assoc, h]

/-- 在头上加一位（`Fin.cons`）时 `psum` 的展开。 -/
lemma psum_cons {n : ℕ} (a : Bool) (y : Fin n → Bool) :
    psum (Fin.cons a y) = (if a then (1 : ZMod 2) else 0) + psum y := by
  unfold psum
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

/-- 特殊取头位：让加入的那一位正好补足奇偶性。 -/
lemma psum_cons_special {n : ℕ} (y : Fin n → Bool) :
    psum (Fin.cons (psum y == 0) y) = 1 := by
  rw [psum_cons]
  by_cases h : psum y = 0
  · have hb : (psum y == 0) = true := by simpa using h
    rw [hb]; simp [h]
  · have hs : psum y = 1 := by
      rcases zmod_two_eq (psum y) with h0 | h1
      · exact absurd h0 h
      · exact h1
    have hb : (psum y == 0) = false := by simp [h]
    rw [hb]; simp [hs]

/-! ## 3. 合取项的语义 -/

/-- 不涉及变量 `i` 的项，在翻转第 `i` 位前后求值相同。 -/
lemma termEval_flip {n : ℕ} (T : Term n) (x : Fin n → Bool) (i : Fin n)
    (h : ∀ l ∈ T, l.1 ≠ i) : termEval (flip i x) T = termEval x T := by
  induction T with
  | nil => rfl
  | cons l t ih =>
      have hl : l.1 ≠ i := h l (by simp)
      have ih' : termEval (flip i x) t = termEval x t :=
        ih (fun l' hl' => h l' (by simp [hl']))
      have hlE : litEval (flip i x) l = litEval x l := by
        simp [litEval, flip, Function.update, hl]
      show (litEval (flip i x) l && termEval (flip i x) t) = (litEval x l && termEval x t)
      rw [hlE, ih']

/-- 提到所有变量的项，若两个输入都让它为真，则两个输入相等。 -/
lemma term_unique {n : ℕ} {T : Term n} {x y : Fin n → Bool}
    (hm : ∀ i : Fin n, ∃ b : Bool, (i, b) ∈ T)
    (hx : termEval x T = true) (hy : termEval y T = true) : x = y := by
  funext i
  obtain ⟨b, hb⟩ := hm i
  have hx' : x i = b := by
    have := (List.all_eq_true.mp hx) (i, b) hb
    simpa [litEval] using this
  have hy' : y i = b := by
    have := (List.all_eq_true.mp hy) (i, b) hb
    simpa [litEval] using this
  rw [hx', hy']

/-- **关键引理**：在等于 PARITY 的 DNF 里，任何能接受的项必须提到所有变量。 -/
lemma term_mentions_all {n : ℕ} {D : DNF n}
    (hd : ∀ x : Fin n → Bool, dnfEval x D = true ↔ psum x = 1)
    {T : Term n} (hT : T ∈ D) {x : Fin n → Bool} (hx : termEval x T = true) :
    ∀ i : Fin n, ∃ b : Bool, (i, b) ∈ T := by
  classical
  by_contra hcon
  have hex : ∃ i : Fin n, ∀ b : Bool, (i, b) ∉ T := by
    by_contra h
    apply hcon
    intro i
    by_contra hb
    exact h ⟨i, fun b hb' => hb ⟨b, hb'⟩⟩
  obtain ⟨i, hi⟩ := hex
  have hoff : ∀ l ∈ T, l.1 ≠ i := by
    intro l hl
    rintro rfl
    exact hi l.2 hl
  have hx' : termEval (flip i x) T = true := by
    rw [termEval_flip T x i hoff]; exact hx
  have hdx : dnfEval x D = true := by
    rw [dnfEval]; exact List.any_eq_true.mpr ⟨T, hT, hx⟩
  have hdx' : dnfEval (flip i x) D = true := by
    rw [dnfEval]; exact List.any_eq_true.mpr ⟨T, hT, hx'⟩
  have hpx : psum x = 1 := (hd x).mp hdx
  have hpx' : psum (flip i x) = 1 := (hd (flip i x)).mp hdx'
  rw [psum_flip, hpx] at hpx'
  rw [CharTwo.add_self_eq_zero 1] at hpx'
  exact zero_ne_one hpx'

/-- 一个项的「接受的输入」（若存在）：用选择公理取唯一 witness。 -/
noncomputable def termWitness {n : ℕ} (T : Term n) : Option (Fin n → Bool) :=
  if h : ∃ x : Fin n → Bool, termEval x T = true then some (Classical.choose h) else none

/-- 在 PARITY 的 DNF 里，能接受 `x` 的项，其 witness 就是 `x`。 -/
lemma termWitness_eq_some {n : ℕ} {D : DNF n}
    (hd : ∀ x : Fin n → Bool, dnfEval x D = true ↔ psum x = 1)
    {T : Term n} (hT : T ∈ D) {x : Fin n → Bool} (hx : termEval x T = true) :
    termWitness T = some x := by
  classical
  have hm : ∀ i : Fin n, ∃ b : Bool, (i, b) ∈ T := term_mentions_all hd hT hx
  unfold termWitness
  split_ifs with h
  · exact congrArg some (term_unique hm (Classical.choose_spec h) hx)
  · exact absurd ⟨x, hx⟩ h

/-! ## 4. 计数主定理 -/

/-- 奇输入集合。 -/
def trueSet (n : ℕ) : Finset (Fin n → Bool) := Finset.univ.filter (fun x => psum x = 1)

theorem parity_dnf_lower_bound {n : ℕ} (hn : 0 < n) (D : DNF n)
    (hd : ∀ x : Fin n → Bool, dnfEval x D = true ↔ psum x = 1) :
    2 ^ (n - 1) ≤ size D := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  -- (1) 所有项非空（否则 DNF 恒真，与 PARITY 矛盾）
  have hnonempty : ∀ T ∈ D, T ≠ [] := by
    intro T hT hnil
    subst hnil
    have hall : ∀ x : Fin (m + 1) → Bool, dnfEval x D = true := by
      intro x
      rw [dnfEval]
      exact List.any_eq_true.mpr ⟨[], hT, by simp [termEval]⟩
    have hzero : psum (fun _ : Fin (m + 1) => false) = 0 := by unfold psum; simp
    have h1 : psum (fun _ : Fin (m + 1) => false) = 1 := (hd _).mp (hall _)
    rw [hzero] at h1
    exact zero_ne_one h1
  -- (2) 字面量总数 ≥ 项数
  have hlen : D.length ≤ size D := by
    have h1 : D.length = (D.map List.length).length := by simp
    have h2 : (D.map List.length).length ≤ (D.map List.length).sum := by
      apply List.length_le_sum_of_one_le
      intro i hi
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hi
      exact List.length_pos_of_ne_nil (hnonempty T hT)
    rw [size, h1]; exact h2
  -- (3) 至少 2^m 个奇输入：显式注入 Fin m → Bool
  have hinj : Function.Injective
      (fun y : Fin m → Bool =>
        (⟨Fin.cons (psum y == 0) y, psum_cons_special y⟩ :
          {x : Fin (m + 1) → Bool // psum x = 1})) := by
    intro y y' h
    have hv : (Fin.cons (psum y == 0) y : Fin (m + 1) → Bool)
        = Fin.cons (psum y' == 0) y' := congrArg Subtype.val h
    funext i
    have := congrFun hv i.succ
    simpa [Fin.cons_succ] using this
  have hcard_le : Fintype.card (Fin m → Bool)
      ≤ Fintype.card {x : Fin (m + 1) → Bool // psum x = 1} :=
    Fintype.card_le_of_injective _ hinj
  have hcard_eq : Fintype.card {x : Fin (m + 1) → Bool // psum x = 1}
      = (trueSet (m + 1)).card := by rw [Fintype.card_subtype]; rfl
  -- (4) 每个奇输入被某个项接受 ⇒ 奇输入集合嵌入 witness 集合
  let S : Finset (Term (m + 1)) := D.toFinset
  let Img : Finset (Option (Fin (m + 1) → Bool)) := S.image termWitness
  have hsub : (trueSet (m + 1)).image some ⊆ Img := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    have hpx : psum x = 1 := (Finset.mem_filter.mp hx).2
    have hdt : dnfEval x D = true := (hd x).mpr hpx
    obtain ⟨T, hT, hTx⟩ := List.any_eq_true.mp hdt
    exact Finset.mem_image.mpr
      ⟨T, List.mem_toFinset.mpr hT, termWitness_eq_some hd hT hTx⟩
  have hcard1 : (trueSet (m + 1)).card = ((trueSet (m + 1)).image some).card :=
    (Finset.card_image_of_injective _ (Option.some_injective _)).symm
  have hcard2 : ((trueSet (m + 1)).image some).card ≤ Img.card := Finset.card_le_card hsub
  have hcard3 : Img.card ≤ S.card := by
    show (S.image termWitness).card ≤ S.card
    exact Finset.card_image_le
  have hcard4 : S.card ≤ D.length := List.toFinset_card_le D
  have hchain : (trueSet (m + 1)).card ≤ size D := by
    calc (trueSet (m + 1)).card = ((trueSet (m + 1)).image some).card := hcard1
      _ ≤ Img.card := hcard2
      _ ≤ S.card := hcard3
      _ ≤ D.length := hcard4
      _ ≤ size D := hlen
  -- (5) 合并
  have h2m : Fintype.card (Fin m → Bool) = 2 ^ m := by rw [Fintype.card_fun]; simp
  calc 2 ^ ((m + 1) - 1) = 2 ^ m := by simp
    _ = Fintype.card (Fin m → Bool) := h2m.symm
    _ ≤ Fintype.card {x : Fin (m + 1) → Bool // psum x = 1} := hcard_le
    _ = (trueSet (m + 1)).card := hcard_eq
    _ ≤ size D := hchain

/-- PARITY 的 Bool 输出形式（与 `psum x = 1` 等价）。 -/
def parity {n : ℕ} (x : Fin n → Bool) : Bool := psum x == 1

/-- 目标定理的 Bool 版本：DNF 逐点等于 `parity`。 -/
theorem parity_dnf_lower_bound_bool {n : ℕ} (hn : 0 < n) (D : DNF n)
    (h : ∀ x : Fin n → Bool, dnfEval x D = parity x) : 2 ^ (n - 1) ≤ size D := by
  refine parity_dnf_lower_bound hn D ?_
  intro x
  rw [h x]
  exact beq_iff_eq

/-! ## 5. n = 3 的最小例子（穷举，给真实数字） -/

/-- 3 位输入：`k` 的二进制第 i 位当作 xᵢ。 -/
def bits3 (k : ℕ) : Fin 3 → Bool := fun i => decide (k / 2 ^ (i : ℕ) % 2 = 1)
/-- 由输入 `k` 生成 3 变量的完整 minterm（3 个字面量）。 -/
def minterm3 (k : ℕ) : Term 3 := (List.finRange 3).map (fun i => (i, bits3 k i))
/-- n = 3 的标准 PARITY DNF：4 个奇输入各一个 minterm。 -/
def parityDNF3 : DNF 3 := ((List.range 8).filter (fun k => psum (bits3 k) == 1)).map minterm3
/-- 判断一个 DNF 在 8 个输入上是否等于 3 位 PARITY。 -/
def computesParity3 (d : DNF 3) : Bool :=
  (List.range 8).all (fun k => dnfEval (bits3 k) d == (psum (bits3 k) == 1))
/-- 8 个 minterm 的全集。 -/
def allMinterms3 : List (Term 3) := (List.range 8).map minterm3

-- 标准构造：4 项 × 3 字面量 = 12；它在全部 8 个输入上都等于 PARITY。
#eval parityDNF3.length
#eval size parityDNF3
#eval computesParity3 parityDNF3
-- 穷举所有 minterm 子集（2^8 = 256 个 DNF）中能算 PARITY 的字面量总数：唯一最小 = 12。
#eval (allMinterms3.sublists.filter computesParity3).map size
#eval (allMinterms3.sublists.filter computesParity3).length

end PvsNP.ParityDnf
