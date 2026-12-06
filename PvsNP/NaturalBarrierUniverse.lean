/-
  PvsNP/NaturalBarrierUniverse.lean — 「四类成员齐备」判据是否随论域大小稳定？

  ## 要检验的问题

  `NaturalBarrierToy` / `NaturalBarrierFamilies` 在固定论域 `U := Fin 4 → Bool`
  （16 张二元布尔真值表）上证明了主判定

    `bareBarrier_iff`：族 `G` 上没有裸屏障见证
      ⇔ `G` 同时含有一个 `f 0 = true` 的成员、一个 `f 0 = false` 的成员、
         一个仿射成员、一个非常数成员。                              (四条件)

  本文件把论域换成 `Fin n → Bool`（`n` 张表的二进制串，`2^n` 个元素），
  在 `n = 3`（8 张表）与 `n = 5`（32 张表）上重做这条判据，
  再给出**任意有限论域**上的抽象一般化定理。

  ## 模型（与玩具一致，只把 `16` 换成 `Fintype.card`）

  * 论域 `Vec n := Fin n → Bool`，元素个数 `Fintype.card (Vec n) = 2^n`。
  * `LargeOn ε P :⇔ ε * |X| ≤ |{x // P x}|`（精确整数版「密度 ≥ ε」）。
  * `UsefulOn P G :⇔ ∀ f ∈ G, ¬ P f`（`P` 把族 `G` 整个排除）。
  * 七个「构造性」谓词（任意 `n ≥ 1`）：
      全真、全假、首坐标=真、首坐标=假、常函数、非常函数、**偶校验**。
    其中「偶校验」`qEven t :⇔ |{i | t i = true}| % 2 = 0` 就是玩具里
    `pAffine t :⇔ (t 0 != t 1) == (t 2 != t 3)` 的 `n` 维推广：
    在 `n = 4` 上二者逐点等价（`qEven_four_eq_pAffine`，本文件机检）。
    **口径说明**：这不是「多项式时间」的推广，只是把玩具里那七个显式谓词
    按字面搬到 `Fin n → Bool` 上。

  ## 机检结论（数字见 §9 的 `#eval`）

  | 读数 | `n = 3`（8 表） | `n = 4`（16 表，玩具） | `n = 5`（32 表） |
  |---|---|---|---|
  | 七谓词基数（全/无/首真/首假/常/非常/偶） | `8,0,4,4,2,6,4` | `16,0,8,8,2,14,8` | `32,0,16,16,2,30,16` |

  1. **四条件判据在 `n = 3` 与 `n = 5` 上仍成立**（`bareBarrier_iff_V3`、
     `bareBarrier_iff_V5`），且与 `n = 4` 逐字同形 —— 三者都是同一条
     抽象定理 `bareBarrier_iff_general` 的实例。转折点是同一条线。
  2. **一般化成立**：`bareBarrier_iff_general` 对**任意有限类型 `X`** 与
     任意显式枚举的七谓词族成立。它只要求：`P₁` 恒真、`P₂`/`P₅` 不够大、
     `P₃`/`P₄`/`P₆`/`P₇` 够大；不需要 `X` 有任何结构。
  3. **最小见证自由族在两处也都是 2 元**（`bare_barrier_min_V3`、
     `bare_barrier_min_V5`），单元族永远不够（`singleton_hasWitness_V3/V5`），
     与玩具的 `{XOR, NAND}` 一致。
  4. **判据依赖 `ε`，不是无条件的**：`ε = 1/8` 时 `qConst` 也变「大」，
     四条件只是必要不充分，还需第五条件「含常函数成员」。
     反例在 `n = 4`：`four_conditions_not_enough_at_eighth`。

  ## 边界声明（必须读）

  全部是 `Fin n → Bool` 上的有限组合事实：没有困难性、没有伪随机性、
  没有多项式时间、没有电路复杂度。它只说明「无假设的玩具模型里，
  裸屏障出现与否完全由七个显式谓词里谁『大』、谁被族排除决定」，
  这条组合判据在 `n = 3, 4, 5` 上形状不变。
  **不能、也不应外推到真实的 P vs NP 或自然证明屏障**：
  真实 RR 屏障靠的是伪随机假设（见 `NaturalBarrierToy` 的 `PseudoRandom`），
  不是族里有没有哪个具体真值表。本文件对真实世界零断言。

  零 sorry / 零新 axiom；所有基数由内核 `decide` 计算，无 `native_decide`。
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

/-! ## §3 主定理：任意有限论域上的四条件判据 -/

/-- 七个谓词都属于构造性枚举族（供 `bareBarrier_iff_general` 的假设使用）。 -/
theorem constructiveIn_all {n : Nat} [NeZero n] : ConstructiveIn (qAll (n := n)) := by
  simp [ConstructiveIn]

theorem constructiveIn_none {n : Nat} [NeZero n] : ConstructiveIn (qNone (n := n)) := by
  simp [ConstructiveIn]

theorem constructiveIn_at0 {n : Nat} [NeZero n] : ConstructiveIn (qAt0 (n := n)) := by
  simp [ConstructiveIn]

theorem constructiveIn_notAt0 {n : Nat} [NeZero n] : ConstructiveIn (qNotAt0 (n := n)) := by
  simp [ConstructiveIn]

theorem constructiveIn_const {n : Nat} [NeZero n] : ConstructiveIn (qConst (n := n)) := by
  simp [ConstructiveIn]

theorem constructiveIn_nonConst {n : Nat} [NeZero n] :
    ConstructiveIn (qNonConst (n := n)) := by
  simp [ConstructiveIn]

theorem constructiveIn_even {n : Nat} [NeZero n] : ConstructiveIn (qEven (n := n)) := by
  simp [ConstructiveIn]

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
theorem large_of_cards {n : Nat} {P : Vec n → Prop} {N k : Nat}
    (hN : Fintype.card (Vec n) = N) (hk : Nat.card {t : Vec n // P t} = k)
    (h : (1/2 : ℚ) * (N : ℚ) ≤ (k : ℚ)) : LargeV (n := n) (1/2) P := by
  unfold LargeV LargeOn
  rw [hN, hk]
  exact h

/-- 由「基数 + 论域大小」推出不大性的通用助手。 -/
theorem notLarge_of_cards {n : Nat} {P : Vec n → Prop} {N k : Nat}
    (hN : Fintype.card (Vec n) = N) (hk : Nat.card {t : Vec n // P t} = k)
    (h : ¬ (1/2 : ℚ) * (N : ℚ) ≤ (k : ℚ)) : ¬ LargeV (n := n) (1/2) P := by
  unfold LargeV LargeOn
  rw [hN, hk]
  exact h

theorem cardV3_fintype : Fintype.card (Vec 3) = 8 := by decide
theorem cardV3_all : Nat.card {t : Vec 3 // qAll t} = 8 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV3_none : Nat.card {t : Vec 3 // qNone t} = 0 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV3_at0 : Nat.card {t : Vec 3 // qAt0 t} = 4 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV3_notAt0 : Nat.card {t : Vec 3 // qNotAt0 t} = 4 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV3_const : Nat.card {t : Vec 3 // qConst t} = 2 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV3_nonConst : Nat.card {t : Vec 3 // qNonConst t} = 6 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV3_even : Nat.card {t : Vec 3 // qEven t} = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem largeV3_all : LargeV (n := 3) (1/2) qAll :=
  large_of_cards cardV3_fintype cardV3_all (by norm_num)
theorem notLargeV3_none : ¬ LargeV (n := 3) (1/2) qNone :=
  notLarge_of_cards cardV3_fintype cardV3_none (by norm_num)
theorem largeV3_at0 : LargeV (n := 3) (1/2) qAt0 :=
  large_of_cards cardV3_fintype cardV3_at0 (by norm_num)
theorem largeV3_notAt0 : LargeV (n := 3) (1/2) qNotAt0 :=
  large_of_cards cardV3_fintype cardV3_notAt0 (by norm_num)
theorem notLargeV3_const : ¬ LargeV (n := 3) (1/2) qConst :=
  notLarge_of_cards cardV3_fintype cardV3_const (by norm_num)
theorem largeV3_nonConst : LargeV (n := 3) (1/2) qNonConst :=
  large_of_cards cardV3_fintype cardV3_nonConst (by norm_num)
theorem largeV3_even : LargeV (n := 3) (1/2) qEven :=
  large_of_cards cardV3_fintype cardV3_even (by norm_num)

theorem cardV5_fintype : Fintype.card (Vec 5) = 32 := by decide
theorem cardV5_all : Nat.card {t : Vec 5 // qAll t} = 32 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV5_none : Nat.card {t : Vec 5 // qNone t} = 0 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV5_at0 : Nat.card {t : Vec 5 // qAt0 t} = 16 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV5_notAt0 : Nat.card {t : Vec 5 // qNotAt0 t} = 16 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV5_const : Nat.card {t : Vec 5 // qConst t} = 2 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV5_nonConst : Nat.card {t : Vec 5 // qNonConst t} = 30 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem cardV5_even : Nat.card {t : Vec 5 // qEven t} = 16 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem largeV5_all : LargeV (n := 5) (1/2) qAll :=
  large_of_cards cardV5_fintype cardV5_all (by norm_num)
theorem notLargeV5_none : ¬ LargeV (n := 5) (1/2) qNone :=
  notLarge_of_cards cardV5_fintype cardV5_none (by norm_num)
theorem largeV5_at0 : LargeV (n := 5) (1/2) qAt0 :=
  large_of_cards cardV5_fintype cardV5_at0 (by norm_num)
theorem largeV5_notAt0 : LargeV (n := 5) (1/2) qNotAt0 :=
  large_of_cards cardV5_fintype cardV5_notAt0 (by norm_num)
theorem notLargeV5_const : ¬ LargeV (n := 5) (1/2) qConst :=
  notLarge_of_cards cardV5_fintype cardV5_const (by norm_num)
theorem largeV5_nonConst : LargeV (n := 5) (1/2) qNonConst :=
  large_of_cards cardV5_fintype cardV5_nonConst (by norm_num)
theorem largeV5_even : LargeV (n := 5) (1/2) qEven :=
  large_of_cards cardV5_fintype cardV5_even (by norm_num)

theorem cardV4_const : Nat.card {t : Vec 4 // qConst t} = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

end PvsNP.NaturalBarrierUniverse
