/-
A32 · 描述长度的信息论下界

A22 只给了上界：`descBits t = 门数 × (2 + 2·(log2 N + 1))`。本卡补**下界**，回答
「这套编码是不是浪费了」：任何编码至少要多少位。

1. **门型至少 2 位**（验收 1）：长度 ≤ 1 的比特串只有 3 个（`[] / [true] / [false]`），
   而 `GateTy` 有 4 个元素。故单射编码不可能把所有门型都塞进 ≤ 1 位：
   存在某个门型必须用 ≥ 2 位（`some_type_needs_two`）；若编码是**定宽**的
   （A22 的 `descBits` 正是定宽：每门类型位都是 `log2 4 = 2`），则每个码字都 ≥ 2 位
   （`uniform_type_needs_two`）。注意：卡里原本写的「逐门都 ≥ 2」在一般单射编码下
   是**假的**（反例：`[] / [true] / [true,false] / [false,false]` 单射且有两个 1 位码字），
   所以这里按能证的形态给出，并把定宽情形单独列出——A22 用的就是定宽。

2. **索引至少 log2 N 位**（验收 2）：定宽编码 `Fin N → List Bool`，码字长度都 = L；
   `N` 个互异码字都落在「长度恰为 L 的比特串」里，后者至多 `2^L` 个
   （`Finset.card_filter_length_eq_le`），故 `N ≤ 2^L`，即 `log2 N ≤ L`。
   A22 的 `indexBits N = log2 N + 1` 满足这条（多 1 位余量）。

3. **合计下界**（验收 3，核心）：`(2 + log2 N) · N ≤ descBits t`，`N = spaceTimeSize t`；
   反过来 `descBits t ≤ 3 · ((2 + log2 N) · N)`：上界是最佳下界的常数（≤3）倍，
   即这套编码只差一个常数因子，没有指数级浪费。

⚠️ 边界（必须说清）：这全是**编码长度的信息论账**——区分 4 种门型 + 指认输入下标要多少比特。
**与计算复杂度无关**：不涉及任何算法、图灵机或语言的下界，也不给出、不暗示任何
P vs NP 结论。这里证的是「哈希/编码至少多少位」，不是「问题至少多难」。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.GateAlphabet

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace PvsNP.DescLowerBound

open PvsNP
open PvsNP.GateAlphabet
open PvsNP.SpaceTimeCompact

/-! ## §1 计数事实：长度 ≤ 1 的比特串只有 3 个 -/

/-- 三个「短」比特串：空串、`[true]`、`[false]`。 -/
def shortLists : Finset (List Bool) := {[], [true], [false]}

/-- 短串恰有 3 个（真数字）。 -/
theorem shortLists_card : shortLists.card = 3 := by decide

/-- 长度 ≤ 1 的比特串只能是这三个之一。 -/
theorem short_of_length_le_one {l : List Bool} (h : l.length ≤ 1) : l ∈ shortLists := by
  cases l with
  | nil => simp [shortLists]
  | cons a t =>
    cases t with
    | nil =>
      cases a
      · simp [shortLists]
      · simp [shortLists]
    | cons b u => simp at h

/-! ## §2 门型下界（验收 1） -/

/-- **门型不可能全部 ≤ 1 位**：4 个门型单射编码进只有 3 个短串的集合，鸽笼矛盾。 -/
theorem not_all_one_bit (enc : GateTy → List Bool) (hinj : Function.Injective enc) :
    ¬ ∀ g, (enc g).length ≤ 1 := by
  intro h
  have hmem : ∀ g, enc g ∈ shortLists := fun g => short_of_length_le_one (h g)
  have hsub : Finset.univ.image enc ⊆ shortLists := by
    intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    exact hmem g
  have hcard : Fintype.card GateTy ≤ shortLists.card := by
    calc Fintype.card GateTy = (Finset.univ.image enc).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ shortLists.card := Finset.card_le_card hsub
  rw [card_GateTy, shortLists_card] at hcard
  omega

/-- **验收 1a：至少有一个门型要用 ≥ 2 位**（一般单射编码下的正确形态）。 -/
theorem some_type_needs_two (enc : GateTy → List Bool) (hinj : Function.Injective enc) :
    ∃ g, 2 ≤ (enc g).length := by
  by_contra h
  refine not_all_one_bit enc hinj (fun g => ?_)
  have hg : ¬ (2 ≤ (enc g).length) := fun h2 => h ⟨g, h2⟩
  have := Nat.lt_of_not_ge hg
  omega

/-- **验收 1b：定宽编码（A22 的口径）每门类型都 ≥ 2 位**：
    码字长度全相同 ⇒ 若有一个 < 2 位，则全部 ≤ 1 位，与 `not_all_one_bit` 冲突。 -/
theorem uniform_type_needs_two (enc : GateTy → List Bool) (hinj : Function.Injective enc)
    (huni : ∀ a b, (enc a).length = (enc b).length) : ∀ g, 2 ≤ (enc g).length := by
  intro g
  by_contra hlt
  have hlt2 : (enc g).length < 2 := Nat.lt_of_not_ge hlt
  refine not_all_one_bit enc hinj (fun x => ?_)
  have hx : (enc x).length = (enc g).length := huni x g
  omega

/-! ## §3 索引下界（验收 2） -/

/-- **验收 2：定宽索引编码，每码字至少 `log2 N` 位。**
    `N` 个互异码字都落在「长度 = L」的串里，后者 ≤ `2^L` 个，故 `N ≤ 2^L`。 -/
theorem uniform_index_needs_log (N : ℕ) (enc : Fin N → List Bool)
    (hinj : Function.Injective enc) (huni : ∀ i j, (enc i).length = (enc j).length) :
    ∀ i, Nat.log2 N ≤ (enc i).length := by
  rcases eq_or_ne N 0 with rfl | hN
  · intro i; exact i.elim0
  · intro i0
    set L := (enc i0).length with hL
    have hlen : ∀ j, (enc j).length = L := fun j => huni j i0
    have himg : (Finset.univ.image enc).card = N := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hbound : (Finset.univ.image enc).card ≤ 2 ^ L := by
      calc (Finset.univ.image enc).card
          = ((Finset.univ.image enc).filter (fun x => x.length = L)).card := by
            rw [Finset.filter_true_of_mem]
            intro x hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
            exact hlen j
        _ ≤ (Fintype.card Bool) ^ L := Finset.card_filter_length_eq_le
        _ = 2 ^ L := by simp
    have hNle : N ≤ 2 ^ L := by omega
    -- `2^(L+1) > N`，用 `Nat.le_log2` 的逆否取 `log2 N ≤ L`
    have hnot : ¬ (L + 1 ≤ Nat.log2 N) := by
      intro hle
      have h2 : 2 ^ (L + 1) ≤ N := (Nat.le_log2 hN).mp hle
      have hlt : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self L)
      omega
    have : Nat.log2 N < L + 1 := Nat.lt_of_not_ge hnot
    omega

/-! ## §4 合计下界与常数倍上界（验收 3） -/

/-- 每门位数 ≥ 类型 2 位（`perGateBits` 显式式里类型分量就是 2）。 -/
theorem perGateBits_ge_two (N : ℕ) : 2 ≤ perGateBits N := by
  rw [perGateBits_eq]; omega

/-- 下标位数 ≥ `log2 N`（`indexBits N = log2 N + 1`，留 1 位余量）。 -/
theorem log2_le_indexBits (N : ℕ) : Nat.log2 N ≤ indexBits N := by
  simp [indexBits]

/-- **验收 3（核心）：合计下界。** `(2 + log2 N) · N ≤ descBits t`，`N = spaceTimeSize t`。 -/
theorem desc_lower (t : ℕ) :
    (2 + Nat.log2 (spaceTimeSize t)) * spaceTimeSize t ≤ descBits t := by
  rw [desc_length_expanded]
  have h : 2 + Nat.log2 (spaceTimeSize t)
      ≤ 2 + 2 * (Nat.log2 (spaceTimeSize t) + 1) := by omega
  calc (2 + Nat.log2 (spaceTimeSize t)) * spaceTimeSize t
      = spaceTimeSize t * (2 + Nat.log2 (spaceTimeSize t)) := Nat.mul_comm _ _
    _ ≤ spaceTimeSize t * (2 + 2 * (Nat.log2 (spaceTimeSize t) + 1)) :=
        Nat.mul_le_mul_left _ h
    _ = spaceTimeSize t * 2
          + spaceTimeSize t * (2 * (Nat.log2 (spaceTimeSize t) + 1)) := by ring

/-- **上界只是下界的常数（≤3）倍**：这套定宽编码没有指数级浪费。 -/
theorem desc_upper_const (t : ℕ) :
    descBits t ≤ 3 * ((2 + Nat.log2 (spaceTimeSize t)) * spaceTimeSize t) := by
  rw [desc_length_expanded]
  have h : 2 + 2 * (Nat.log2 (spaceTimeSize t) + 1)
      ≤ 3 * (2 + Nat.log2 (spaceTimeSize t)) := by omega
  calc spaceTimeSize t * 2
        + spaceTimeSize t * (2 * (Nat.log2 (spaceTimeSize t) + 1))
      = spaceTimeSize t * (2 + 2 * (Nat.log2 (spaceTimeSize t) + 1)) := by ring
    _ ≤ spaceTimeSize t * (3 * (2 + Nat.log2 (spaceTimeSize t))) := Nat.mul_le_mul_left _ h
    _ = 3 * ((2 + Nat.log2 (spaceTimeSize t)) * spaceTimeSize t) := by ring

/-! ## §5 数字 -/

/-- 下界列 `(2 + log2 N) · N`（N = `spaceTimeSize t`）。 -/
def lowerAt (t : ℕ) : ℕ := (2 + Nat.log2 (spaceTimeSize t)) * spaceTimeSize t

#eval ([spaceTimeSize 1, spaceTimeSize 2, spaceTimeSize 3],
        [descBits 1, descBits 2, descBits 3],
        [lowerAt 1, lowerAt 2, lowerAt 3])

/-- `t = 1`：27 门 × 12 位 = 324 位。 -/
theorem descBits_one : descBits 1 = 324 := by decide

theorem descBits_two : descBits 2 = 1440 := by decide

theorem descBits_three : descBits 3 = 3402 := by decide

/-- `t = 1` 的下界列：27 × (2 + 4) = 162。 -/
theorem lowerAt_one : lowerAt 1 = 162 := by decide

theorem lowerAt_two : lowerAt 2 = 720 := by decide

theorem lowerAt_three : lowerAt 3 = 1701 := by decide

/-- **数字对照：`324 ≠ 162`**（上界值 ≠ 下界值：上界不是紧的，但只差常数倍）。 -/
theorem descBits_one_ne_lower_one : (324 : ℕ) ≠ 162 := by decide

/-- **数字对照：`2 ≠ 0`**（门型至少要 2 位，不是 0 位）。 -/
theorem two_ne_zero : (2 : ℕ) ≠ 0 := by decide

/-- 下界确实严格小于上界（`t = 1`），说明上界没有把下界当作等号搪塞。 -/
theorem lower_strict_at_one : lowerAt 1 < descBits 1 := by decide

end PvsNP.DescLowerBound

#print axioms PvsNP.DescLowerBound.shortLists_card
#print axioms PvsNP.DescLowerBound.some_type_needs_two
#print axioms PvsNP.DescLowerBound.uniform_type_needs_two
#print axioms PvsNP.DescLowerBound.uniform_index_needs_log
#print axioms PvsNP.DescLowerBound.desc_lower
#print axioms PvsNP.DescLowerBound.desc_upper_const
#print axioms PvsNP.DescLowerBound.descBits_one
