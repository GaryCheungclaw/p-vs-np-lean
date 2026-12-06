/-
  PvsNP/NaturalBarrierUniverse.lean — 「四类成员齐备」判据是否随论域大小稳定？

  ## 问题
  `NaturalBarrierToy` / `NaturalBarrierFamilies` 在 `U := Fin 4 → Bool`（16 张真值表）上证明：
  族 `G` 上没有裸屏障见证 ⇔ `G` 同含 (a) `f 0 = true` 的成员、(b) `f 0 = false` 的成员、
  (c) 仿射成员、(d) 非常数成员。本文件把它换到 `Fin n → Bool`（`2^n` 个元素），
  在 `n = 3`（8 表）与 `n = 5`（32 表）重做，再给任意有限论域上的抽象一般化。

  ## 模型（与玩具一致，`16` 换成 `Fintype.card`）
  * `Vec n := Fin n → Bool`，`Fintype.card (Vec n) = 2^n`。
  * `LargeOn ε P :⇔ ε * |X| ≤ |{x // P x}|`；`UsefulOn P G :⇔ ∀ f ∈ G, ¬ P f`。
  * 七个构造性谓词：全真、全假、首坐标真、首坐标假、常、非常、**偶校验**
    `qEven t :⇔ |{i | t i}| % 2 = 0`。后者是玩具 `pAffine` 的 `n` 维推广，
    在 `n = 4` 上逐点等价（`qEven_four_eq_pAffine`）。
    **口径**：这不是「多项式时间」的推广，只是把七个显式谓词按字面搬到 `Fin n → Bool`。

  ## 机检结论（数字见 §8 的 `#eval`）
  | 七谓词基数（全/无/首真/首假/常/非常/偶） | n=3 | n=4（玩具） | n=5 |
  |---|---|---|---|
  | `card` | `8,0,4,4,2,6,4` | `16,0,8,8,2,14,8` | `32,0,16,16,2,30,16` |

  1. 四条件判据在 `n = 3` 与 `n = 5` 上仍成立（`bareBarrier_iff_V3/V5`），
     且与 `n = 4` 逐字同形：三者都是 `bareBarrier_iff_general` 的实例。转折点同一条线。
  2. 一般化成立：`bareBarrier_iff_general` 对任意有限类型 `X` 与显式枚举的七谓词族成立；
     只要求 `P₁` 恒真、`P₂/P₅` 不够大、`P₃/P₄/P₆/P₇` 够大，不需要 `X` 有结构。
  3. 最小见证自由族在 `n = 3, 5` 也都是 2 元（`bare_barrier_min_V3/V5`），
     单元族永远不够（`singleton_hasWitness_V3/V5`），与玩具 `{XOR, NAND}` 一致。
  4. 判据依赖 `ε`：`ε = 1/8` 时 `qConst` 也变「大」，四条件必要不充分，
     还需第五条件「含常函数成员」；反例 `four_conditions_not_enough_at_eighth`（`n = 4`）。

  ## 边界声明（必须读）
  全部是 `Fin n → Bool` 上的有限组合事实：无困难性、无伪随机性、无多项式时间、无电路。
  它只说「无假设玩具模型里，裸屏障与否由七个显式谓词谁『大』、谁被族排除决定」，
  且这条组合判据在 `n = 3, 4, 5` 上形状不变。
  **不能、也不应外推到真实 P vs NP 或自然证明屏障**：真实 RR 屏障靠伪随机假设
  （见 `NaturalBarrierToy.PseudoRandom`），不是族里有没有哪个具体真值表。
  本文件对真实世界零断言。零 sorry / 零新 axiom；基数全由内核 `decide` 算，无 `native_decide`。
-/
import PvsNP.NaturalBarrierFamilies

set_option linter.style.haveILetI false

namespace PvsNP.NaturalBarrierUniverse

/-! ## §1 参数化论域与三个谓词（任意有限类型 `X` 上） -/

/-- 参数化论域：`n` 位二进制串，共 `2^n` 个元素。`Vec 4` 与玩具的 `U` 是同一个类型。 -/
abbrev Vec (n : Nat) := Fin n → Bool

/-- **大性**（任意有限 `X` 上的精确整数版「密度 ≥ ε」）：`ε * |X| ≤ |{x // P x}|`。 -/
def LargeOn {X : Type} [Fintype X] (ε : ℚ) (P : X → Prop) : Prop :=
  ε * (Fintype.card X : ℚ) ≤ (Nat.card {x : X // P x} : ℚ)

/-- **有用性**：`P` 把族 `G` 整体排除在外。 -/
abbrev UsefulOn {X : Type} (P : X → Prop) (G : Finset X) : Prop := ∀ f ∈ G, ¬ P f

/-- **裸屏障见证**：存在同时 `C`（构造性）、`ε`-大、`Useful` 的性质。
    `C` 是「构造性」谓词的显式枚举族。 -/
def HasWitnessOn {X : Type} [Fintype X] (C : (X → Prop) → Prop) (ε : ℚ)
    (G : Finset X) : Prop :=
  ∃ P : X → Prop, C P ∧ LargeOn ε P ∧ UsefulOn P G

/-- 具体论域上的大性：`LargeV ε P` 就是 `X := Vec n` 的 `LargeOn`。 -/
abbrev LargeV {n : Nat} (ε : ℚ) (P : Vec n → Prop) : Prop := LargeOn (X := Vec n) ε P

/-! ## §2 七个构造性谓词，在任意 `n` 上 -/

/-- 全真。 -/
abbrev qAll {n : Nat} : Vec n → Prop := fun _ => True

/-- 全假。 -/
abbrev qNone {n : Nat} : Vec n → Prop := fun _ => False

/-- 首坐标（第 0 位）取真。 -/
abbrev qAt0 {n : Nat} [NeZero n] : Vec n → Prop := fun t => t 0 = true

/-- 首坐标取假。 -/
abbrev qNotAt0 {n : Nat} [NeZero n] : Vec n → Prop := fun t => t 0 = false

/-- 常函数（所有坐标相等）。 -/
abbrev qConst {n : Nat} [NeZero n] : Vec n → Prop := fun t => ∀ i, t i = t 0

/-- 非常函数（常函数的补）。 -/
abbrev qNonConst {n : Nat} [NeZero n] : Vec n → Prop := fun t => ¬ qConst t

/-- **偶校验**：真值个数为偶数。在 `n = 4` 上与玩具的 `pAffine` 逐点一致
    （`qEven_four_eq_pAffine`）。 -/
abbrev qEven {n : Nat} : Vec n → Prop :=
  fun t => (Finset.univ.filter (fun i => t i = true)).card % 2 = 0

/-- **构造性（显式枚举版，顺序与玩具 `Constructive` 一致）**：
    `P` 是上面七个谓词之一。 -/
abbrev ConstructiveIn {n : Nat} [NeZero n] (P : Vec n → Prop) : Prop :=
  P = qAll ∨ P = qNone ∨ P = qAt0 ∨ P = qNotAt0 ∨
    P = qConst ∨ P = qNonConst ∨ P = qEven

/-- 具体论域 `Vec n`、`ε = 1/2` 上的裸屏障见证。 -/
abbrev HasWitnessV {n : Nat} [NeZero n] (G : Finset (Vec n)) : Prop :=
  HasWitnessOn (ConstructiveIn (n := n)) (1/2) G

/-- 「四类成员齐备」的判据式（供 §6/§7 复用；`n` 与 `G` 固定后就是四个存在句）。 -/
abbrev FourCond {n : Nat} [NeZero n] (G : Finset (Vec n)) : Prop :=
  (∃ f ∈ G, qAt0 f) ∧ (∃ f ∈ G, qNotAt0 f) ∧
    (∃ f ∈ G, qEven f) ∧ (∃ f ∈ G, qNonConst f)

/-! ## §3 主定理：任意有限论域上的四条件判据 -/

/-- 枚举顺序重排：`ConstructiveIn` 的顺序（…常、非常、偶）与主定理里
    「`P₆`=偶、`P₇`=非常」的槽位顺序只差最后两项交换。 -/
theorem constructiveIn_enum {n : Nat} [NeZero n] (P : Vec n → Prop)
    (h : ConstructiveIn P) :
    P = qAll ∨ P = qNone ∨ P = qAt0 ∨ P = qNotAt0 ∨
      P = qConst ∨ P = qEven ∨ P = qNonConst := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · -- `P = qNonConst`：目标第 7 个槽
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · -- `P = qEven`：目标第 6 个槽
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-- **一般化主判定（任意有限论域 + 显式枚举族）**：

    设 `X` 是任意有限类型，`C` 恰好枚举七个谓词 `P₁,…,P₇`。
    若 `P₁` 恒真、`P₂` 与 `P₅` 不够大（`¬ LargeOn ε`）、
    而 `P₃, P₄, P₆, P₇` 都够大，则：

    `¬ HasWitnessOn C ε G` ⇔ `G` 中分别出现 `P₃`、`P₄`、`P₆`、`P₇` 的一个成员。

    证明只用到「`P₁` 恒真时非空族不可能 `Useful`」「`P₂/P₅` 不 `Large`」，
    以及四条「大谓词被族排除」的直接否定 —— 与 `X` 的具体结构无关。
    这正是玩具 `bareBarrier_iff` 的内容，也是它在 `n = 3, 5` 上形状不变的原因。 -/
theorem bareBarrier_iff_general {X : Type} [Fintype X]
    (ε : ℚ) (P₁ P₂ P₃ P₄ P₅ P₆ P₇ : X → Prop)
    (C : (X → Prop) → Prop) (G : Finset X)
    (hC₁ : C P₁) (hC₂ : C P₂) (hC₃ : C P₃) (hC₄ : C P₄)
    (hC₅ : C P₅) (hC₆ : C P₆) (hC₇ : C P₇)
    (hEnum : ∀ P, C P →
      P = P₁ ∨ P = P₂ ∨ P = P₃ ∨ P = P₄ ∨ P = P₅ ∨ P = P₆ ∨ P = P₇)
    (hP₁ : ∀ x, P₁ x)
    (hP₂ : ¬ LargeOn ε P₂) (hP₅ : ¬ LargeOn ε P₅)
    (hP₃ : LargeOn ε P₃) (hP₄ : LargeOn ε P₄)
    (hP₆ : LargeOn ε P₆) (hP₇ : LargeOn ε P₇) :
    ¬ HasWitnessOn C ε G ↔
      (∃ f ∈ G, P₃ f) ∧ (∃ f ∈ G, P₄ f) ∧
        (∃ f ∈ G, P₆ f) ∧ (∃ f ∈ G, P₇ f) := by
  constructor
  · -- 正向：没有见证 ⇒ 四个「大谓词」各自在 `G` 里有成员
    intro hno
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h
      exact hno ⟨P₃, hC₃, hP₃, fun f hf hf3 => h ⟨f, hf, hf3⟩⟩
    · by_contra h
      exact hno ⟨P₄, hC₄, hP₄, fun f hf hf4 => h ⟨f, hf, hf4⟩⟩
    · by_contra h
      exact hno ⟨P₆, hC₆, hP₆, fun f hf hf6 => h ⟨f, hf, hf6⟩⟩
    · by_contra h
      exact hno ⟨P₇, hC₇, hP₇, fun f hf hf7 => h ⟨f, hf, hf7⟩⟩
  · -- 反向：四条件成立 ⇒ 任何构造性见证都被逐一击破
    rintro ⟨⟨f₃, hf₃, hv₃⟩, ⟨f₄, hf₄, hv₄⟩, ⟨f₆, hf₆, hv₆⟩, ⟨f₇, hf₇, hv₇⟩⟩
    rintro ⟨P, hCP, hL, hU⟩
    rcases hEnum P hCP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hU f₃ hf₃ (hP₁ f₃)      -- `P₁` 恒真 ⇒ 被 `P₃`-成员当场击破
    · exact hP₂ hL                    -- `P₂` 不够大
    · exact hU f₃ hf₃ hv₃            -- `P₃` 被自己的成员击破
    · exact hU f₄ hf₄ hv₄            -- `P₄`
    · exact hP₅ hL                    -- `P₅` 不够大
    · exact hU f₆ hf₆ hv₆            -- `P₆`
    · exact hU f₇ hf₇ hv₇            -- `P₇`

/-! ## §4 `n = 4` 上与玩具逐项对齐（防「偷换论域」）

    六个谓词在 `n = 4` 上按定义与玩具的 `p*` 相同；第七个（偶校验）需要一条小引理
    说明它正是玩具的 `pAffine`。于是 `HasWitnessV` 在 `n = 4` 上就是
    玩具的 `HasBareWitness`，两边的判据是同一件事。 -/

theorem qAll_four : qAll (n := 4) = PvsNP.NaturalBarrierToy.pAll := rfl
theorem qNone_four : qNone (n := 4) = PvsNP.NaturalBarrierToy.pNone := rfl
theorem qAt0_four : qAt0 (n := 4) = PvsNP.NaturalBarrierToy.pAt0 := rfl
theorem qNotAt0_four : qNotAt0 (n := 4) = PvsNP.NaturalBarrierToy.pNotAt0 := rfl
theorem qConst_four : qConst (n := 4) = PvsNP.NaturalBarrierToy.pConst := rfl
theorem qNonConst_four : qNonConst (n := 4) = PvsNP.NaturalBarrierToy.pNonConst := rfl

/-- 偶校验在 `n = 4` 上等于玩具的仿射判据 `(t0⊕t1) = (t2⊕t3)`。 -/
theorem qEven_four_all : ∀ t : Vec 4, qEven t ↔ PvsNP.NaturalBarrierToy.pAffine t := by
  decide

theorem qEven_four_eq_pAffine : qEven (n := 4) = PvsNP.NaturalBarrierToy.pAffine := by
  funext t
  exact propext (qEven_four_all t)

/-- 七个谓词的构造性枚举在 `n = 4` 上等价于玩具的 `Constructive`。 -/
theorem constructiveIn_four_iff (P : Vec 4 → Prop) :
    ConstructiveIn (n := 4) P ↔ PvsNP.NaturalBarrierToy.Constructive P := by
  simp only [ConstructiveIn, PvsNP.NaturalBarrierToy.Constructive,
    qAll_four, qNone_four, qAt0_four, qNotAt0_four, qConst_four, qNonConst_four,
    qEven_four_eq_pAffine]

/-- 大性在 `n = 4` 上等价于玩具的 `Large`（`(1/2)*16` vs `(1/2)*|Vec 4|`）。 -/
theorem large_four_iff (P : Vec 4 → Prop) :
    LargeV (n := 4) (1/2) P ↔ PvsNP.NaturalBarrierToy.Large P (1/2) := by
  unfold LargeV LargeOn PvsNP.NaturalBarrierToy.Large PvsNP.NaturalBarrierToy.card
  rw [show Fintype.card (Vec 4) = 16 from by decide]
  norm_num

/-- **一致性**：`n = 4` 的 `HasWitnessV` 恰是玩具的 `HasBareWitness`。 -/
theorem hasWitness_four_iff (G : Finset (Vec 4)) :
    HasWitnessV (n := 4) G ↔ PvsNP.NaturalBarrierFamilies.HasBareWitness G := by
  constructor
  · rintro ⟨P, hC, hL, hU⟩
    exact ⟨P, (constructiveIn_four_iff P).mp hC, (large_four_iff P).mp hL, hU⟩
  · rintro ⟨P, hC, hL, hU⟩
    exact ⟨P, (constructiveIn_four_iff P).mpr hC, (large_four_iff P).mpr hL, hU⟩

/-- 直接推论：`n = 4` 上「无见证」与玩具 `bareBarrier_iff` 的左边是同一命题。 -/
theorem hasWitness_four_iff_not (G : Finset (Vec 4)) :
    ¬ HasWitnessV (n := 4) G ↔ ¬ PvsNP.NaturalBarrierFamilies.HasBareWitness G :=
  not_congr (hasWitness_four_iff G)

/-! ## §5 具体基数与大小（`n = 3, 5`；`n = 4` 只补边界例子要用的两条） -/

/-- 由「基数 + 论域大小」推出大性的通用助手。 -/
theorem large_of_cards {n : Nat} {P : Vec n → Prop} {N k : Nat} {ε : ℚ}
    (hN : Fintype.card (Vec n) = N) (hk : Nat.card {t : Vec n // P t} = k)
    (h : ε * (N : ℚ) ≤ (k : ℚ)) : LargeV (n := n) ε P := by
  unfold LargeV LargeOn
  rw [hN, hk]
  exact h

/-- 由「基数 + 论域大小」推出不大性的通用助手。 -/
theorem notLarge_of_cards {n : Nat} {P : Vec n → Prop} {N k : Nat} {ε : ℚ}
    (hN : Fintype.card (Vec n) = N) (hk : Nat.card {t : Vec n // P t} = k)
    (h : ¬ ε * (N : ℚ) ≤ (k : ℚ)) : ¬ LargeV (n := n) ε P := by
  unfold LargeV LargeOn
  rw [hN, hk]
  exact h

theorem cardV3_fintype : Fintype.card (Vec 3) = 8 := by decide
theorem cardV3_none : Nat.card {t : Vec 3 // qNone t} = 0 := by rw [Nat.card_eq_fintype_card]; decide
theorem cardV3_at0 : Nat.card {t : Vec 3 // qAt0 t} = 4 := by rw [Nat.card_eq_fintype_card]; decide
theorem cardV3_notAt0 : Nat.card {t : Vec 3 // qNotAt0 t} = 4 := by rw [Nat.card_eq_fintype_card]; decide
theorem cardV3_const : Nat.card {t : Vec 3 // qConst t} = 2 := by rw [Nat.card_eq_fintype_card]; decide
theorem cardV3_nonConst : Nat.card {t : Vec 3 // qNonConst t} = 6 := by rw [Nat.card_eq_fintype_card]; decide
theorem cardV3_even : Nat.card {t : Vec 3 // qEven t} = 4 := by rw [Nat.card_eq_fintype_card]; decide
theorem notLargeV3_none : ¬ LargeV (n := 3) (1/2) qNone := notLarge_of_cards cardV3_fintype cardV3_none (by norm_num)
theorem largeV3_at0 : LargeV (n := 3) (1/2) qAt0 := large_of_cards cardV3_fintype cardV3_at0 (by norm_num)
theorem largeV3_notAt0 : LargeV (n := 3) (1/2) qNotAt0 := large_of_cards cardV3_fintype cardV3_notAt0 (by norm_num)
theorem notLargeV3_const : ¬ LargeV (n := 3) (1/2) qConst := notLarge_of_cards cardV3_fintype cardV3_const (by norm_num)
theorem largeV3_nonConst : LargeV (n := 3) (1/2) qNonConst := large_of_cards cardV3_fintype cardV3_nonConst (by norm_num)
theorem largeV3_even : LargeV (n := 3) (1/2) qEven := large_of_cards cardV3_fintype cardV3_even (by norm_num)
theorem cardV5_fintype : Fintype.card (Vec 5) = 32 := by decide
theorem cardV5_none : Nat.card {t : Vec 5 // qNone t} = 0 := by rw [Nat.card_eq_fintype_card]; decide
theorem cardV5_at0 : Nat.card {t : Vec 5 // qAt0 t} = 16 := by rw [Nat.card_eq_fintype_card]; decide
theorem cardV5_notAt0 : Nat.card {t : Vec 5 // qNotAt0 t} = 16 := by rw [Nat.card_eq_fintype_card]; decide
theorem cardV5_const : Nat.card {t : Vec 5 // qConst t} = 2 := by rw [Nat.card_eq_fintype_card]; decide
theorem cardV5_nonConst : Nat.card {t : Vec 5 // qNonConst t} = 30 := by rw [Nat.card_eq_fintype_card]; decide
theorem cardV5_even : Nat.card {t : Vec 5 // qEven t} = 16 := by rw [Nat.card_eq_fintype_card]; decide
theorem notLargeV5_none : ¬ LargeV (n := 5) (1/2) qNone := notLarge_of_cards cardV5_fintype cardV5_none (by norm_num)
theorem largeV5_at0 : LargeV (n := 5) (1/2) qAt0 := large_of_cards cardV5_fintype cardV5_at0 (by norm_num)
theorem largeV5_notAt0 : LargeV (n := 5) (1/2) qNotAt0 := large_of_cards cardV5_fintype cardV5_notAt0 (by norm_num)
theorem notLargeV5_const : ¬ LargeV (n := 5) (1/2) qConst := notLarge_of_cards cardV5_fintype cardV5_const (by norm_num)
theorem largeV5_nonConst : LargeV (n := 5) (1/2) qNonConst := large_of_cards cardV5_fintype cardV5_nonConst (by norm_num)
theorem largeV5_even : LargeV (n := 5) (1/2) qEven := large_of_cards cardV5_fintype cardV5_even (by norm_num)
theorem cardV4_const : Nat.card {t : Vec 4 // qConst t} = 2 := by rw [Nat.card_eq_fintype_card]; decide

/-! ## §6 两个论域上的判据实例、最小族与单元族 -/

/-- `n = 3`（8 张表）上的四条件判据：与玩具 `bareBarrier_iff` 逐字同形。 -/
theorem bareBarrier_iff_V3 (G : Finset (Vec 3)) : ¬ HasWitnessV (n := 3) G ↔ FourCond G :=
  bareBarrier_iff_general (X := Vec 3) (1/2)
    (qAll (n := 3)) qNone qAt0 qNotAt0 qConst qEven qNonConst (ConstructiveIn (n := 3)) G
    (by simp [ConstructiveIn]) (by simp [ConstructiveIn]) (by simp [ConstructiveIn])
    (by simp [ConstructiveIn]) (by simp [ConstructiveIn]) (by simp [ConstructiveIn])
    (by simp [ConstructiveIn])
    (constructiveIn_enum (n := 3)) (fun _ => trivial)
    notLargeV3_none notLargeV3_const largeV3_at0 largeV3_notAt0 largeV3_even largeV3_nonConst

/-- `n = 5`（32 张表）上的四条件判据：同上，槽位与顺序完全一致。 -/
theorem bareBarrier_iff_V5 (G : Finset (Vec 5)) : ¬ HasWitnessV (n := 5) G ↔ FourCond G :=
  bareBarrier_iff_general (X := Vec 5) (1/2)
    (qAll (n := 5)) qNone qAt0 qNotAt0 qConst qEven qNonConst (ConstructiveIn (n := 5)) G
    (by simp [ConstructiveIn]) (by simp [ConstructiveIn]) (by simp [ConstructiveIn])
    (by simp [ConstructiveIn]) (by simp [ConstructiveIn]) (by simp [ConstructiveIn])
    (by simp [ConstructiveIn])
    (constructiveIn_enum (n := 5)) (fun _ => trivial)
    notLargeV5_none notLargeV5_const largeV5_at0 largeV5_notAt0 largeV5_even largeV5_nonConst

/-- 具体表：`n = 3` 的 `000, 101, 111` 与 `n = 5` 的 `00000, 10001, 11111`。 -/
def v3_000 : Vec 3 := ![false, false, false]
def v3_101 : Vec 3 := ![true, false, true]
def v3_111 : Vec 3 := ![true, true, true]
def v5_00000 : Vec 5 := ![false, false, false, false, false]
def v5_10001 : Vec 5 := ![true, false, false, false, true]
def v5_11111 : Vec 5 := ![true, true, true, true, true]

/-- **单元族永远不够**（任意 `n`，只要 `qAt0/qNotAt0` 够大）：总有一个首坐标谓词作见证。 -/
theorem singleton_hasWitness_of_large {n : Nat} [NeZero n] (f : Vec n)
    (hAt0 : LargeV (n := n) (1/2) (qAt0 (n := n)))
    (hNotAt0 : LargeV (n := n) (1/2) (qNotAt0 (n := n))) :
    HasWitnessV (n := n) ({f} : Finset (Vec n)) := by
  by_cases h : f 0 = true
  · refine ⟨qNotAt0, ?_, hNotAt0, ?_⟩
    · simp [ConstructiveIn]
    · intro g hg hg0
      rw [Finset.mem_singleton] at hg
      subst hg
      simp [qNotAt0, h] at hg0
  · refine ⟨qAt0, ?_, hAt0, ?_⟩
    · simp [ConstructiveIn]
    · intro g hg hg0
      rw [Finset.mem_singleton] at hg
      subst hg
      exact h hg0

theorem singleton_hasWitness_V3 (f : Vec 3) : HasWitnessV (n := 3) ({f} : Finset (Vec 3)) :=
  singleton_hasWitness_of_large f largeV3_at0 largeV3_notAt0

theorem singleton_hasWitness_V5 (f : Vec 5) : HasWitnessV (n := 5) ({f} : Finset (Vec 5)) :=
  singleton_hasWitness_of_large f largeV5_at0 largeV5_notAt0

/-- `n = 3` 的最小见证自由族：`{000, 101}`（2 元，四条件齐备）。 -/
theorem bare_barrier_min_V3 :
    ¬ HasWitnessV (n := 3) ({v3_000, v3_101} : Finset (Vec 3)) :=
  (bareBarrier_iff_V3 _).mpr (by decide)

/-- `n = 5` 的最小见证自由族：`{00000, 10001}`（2 元，四条件齐备）。 -/
theorem bare_barrier_min_V5 :
    ¬ HasWitnessV (n := 5) ({v5_00000, v5_10001} : Finset (Vec 5)) :=
  (bareBarrier_iff_V5 _).mpr (by decide)

/-- **转折点对照（两个论域）**：单元族有见证、双常函数族仍有见证、
    `{000,101}` / `{00000,10001}` 才收口 —— 最小见证自由族在 `n = 3, 5` 上都是 2 元。 -/
theorem turning_point_both :
    (HasWitnessV (n := 3) ({v3_000} : Finset (Vec 3)) ∧
      HasWitnessV (n := 3) ({v3_000, v3_111} : Finset (Vec 3)) ∧
      ¬ HasWitnessV (n := 3) ({v3_000, v3_101} : Finset (Vec 3))) ∧
    (HasWitnessV (n := 5) ({v5_00000} : Finset (Vec 5)) ∧
      HasWitnessV (n := 5) ({v5_00000, v5_11111} : Finset (Vec 5)) ∧
      ¬ HasWitnessV (n := 5) ({v5_00000, v5_10001} : Finset (Vec 5))) :=
  ⟨⟨singleton_hasWitness_V3 v3_000,
      ⟨qNonConst, by simp [ConstructiveIn], largeV3_nonConst, by decide⟩, bare_barrier_min_V3⟩,
   ⟨singleton_hasWitness_V5 v5_00000,
      ⟨qNonConst, by simp [ConstructiveIn], largeV5_nonConst, by decide⟩, bare_barrier_min_V5⟩⟩

/-! ## §7 判据依赖 `ε`：`ε = 1/8` 时四条件不充分（`n = 4` 反例） -/

def v4_xor : Vec 4 := ![false, true, true, false]
def v4_nand : Vec 4 := ![true, true, true, false]
def G4min : Finset (Vec 4) := {v4_xor, v4_nand}
theorem cardV4_fintype : Fintype.card (Vec 4) = 16 := by decide

/-- `ε = 1/8` 时 `qConst` 也够大：`(1/8)*16 = 2 ≤ 2`。 -/
theorem largeV4_const_eighth : LargeV (n := 4) (1/8) qConst :=
  large_of_cards cardV4_fintype cardV4_const (by norm_num)

/-- `G4min = {XOR, NAND}` 上 `qConst` 有用（两个成员都非常函数）⇒ `ε = 1/8` 有见证。 -/
theorem witnessV4_eighth : HasWitnessOn (ConstructiveIn (n := 4)) (1/8) G4min :=
  ⟨qConst, by simp [ConstructiveIn], largeV4_const_eighth, by decide⟩

/-- 四条件在 `G4min` 上全部成立（同一个族、同一个判据式）。 -/
theorem fourConditionsV4_G4min : FourCond G4min := by decide

/-- **判据对 `ε` 敏感**：同一族 `G4min`、同一四条件，在 `ε = 1/8` 下仍存在见证
    （`qConst` 从「不够大」变成「够大」），故四条件只是必要不充分——
    还需第五条件「含常函数成员」。这就是为何本文与玩具都固定 `ε = 1/2`。 -/
theorem four_conditions_not_enough_at_eighth :
    ¬ (¬ HasWitnessOn (ConstructiveIn (n := 4)) (1/8) G4min ↔ FourCond G4min) := by
  intro h
  exact (h.mpr fourConditionsV4_G4min) witnessV4_eighth

/-! ## §8 可计算读数（`#eval` 显示，`decide` 内核复核） -/

abbrev bAll {n : Nat} : Vec n → Bool := fun _ => true
abbrev bNone {n : Nat} : Vec n → Bool := fun _ => false
abbrev bAt0 {n : Nat} [NeZero n] : Vec n → Bool := fun t => t 0
abbrev bNotAt0 {n : Nat} [NeZero n] : Vec n → Bool := fun t => !(t 0)
abbrev bConst {n : Nat} [NeZero n] : Vec n → Bool :=
  fun t => (Finset.univ.filter (fun i => t i != t 0)).card == 0
abbrev bNonConst {n : Nat} [NeZero n] : Vec n → Bool := fun t => !(bConst t)
abbrev bEven {n : Nat} : Vec n → Bool :=
  fun t => (Finset.univ.filter (fun i => t i)).card % 2 == 0

def countB {n : Nat} (p : Vec n → Bool) : Nat := (Finset.univ.filter (fun t => p t = true)).card
def largeB {n : Nat} (p : Vec n → Bool) : Bool := decide (Fintype.card (Vec n) ≤ 2 * countB p)
def usefulB {n : Nat} (l : List (Vec n)) (p : Vec n → Bool) : Bool := l.all (fun f => !(p f))
def witnessB {n : Nat} [NeZero n] (l : List (Vec n)) : Bool :=
  [bAll, bNone, bAt0, bNotAt0, bConst, bNonConst, bEven].any (fun p => largeB p && usefulB l p)

-- 七谓词基数（全/无/首真/首假/常/非常/偶）：n=4 应与玩具 `16,0,8,8,2,14,8` 一致
#eval (([countB (bAll (n:=3)), countB (bNone (n:=3)), countB (bAt0 (n:=3)), countB (bNotAt0 (n:=3)), countB (bConst (n:=3)), countB (bNonConst (n:=3)), countB (bEven (n:=3))] : List Nat))
#eval (([countB (bAll (n:=4)), countB (bNone (n:=4)), countB (bAt0 (n:=4)), countB (bNotAt0 (n:=4)), countB (bConst (n:=4)), countB (bNonConst (n:=4)), countB (bEven (n:=4))] : List Nat))
#eval (([countB (bAll (n:=5)), countB (bNone (n:=5)), countB (bAt0 (n:=5)), countB (bNotAt0 (n:=5)), countB (bConst (n:=5)), countB (bNonConst (n:=5)), countB (bEven (n:=5))] : List Nat))
-- 见证读数：false = 裸屏障成立（四条件齐备），true = 存在见证
#eval (witnessB (n:=3) [v3_000, v3_101], witnessB (n:=3) [v3_000, v3_111])
#eval (witnessB (n:=5) [v5_00000, v5_10001], witnessB (n:=5) [v5_00000, v5_11111])

/-- 显示值与内核卡面一致（不依赖 `#eval` 的 VM，全部 `decide` 复核）。 -/
theorem evalTable_agrees :
    countB (bAt0 (n:=3)) = 4 ∧ countB (bEven (n:=3)) = 4 ∧
    countB (bNonConst (n:=5)) = 30 ∧
    witnessB (n:=3) [v3_000, v3_101] = false ∧
    witnessB (n:=5) [v5_00000, v5_10001] = false ∧
    witnessB (n:=3) [v3_000, v3_111] = true := by decide

end PvsNP.NaturalBarrierUniverse
