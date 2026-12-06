/-
  PvsNP/NaturalBarrierUniverse.lean — 「四类成员齐备」判据是否随论域大小稳定？

  ## 问题
  `NaturalBarrierToy` / `NaturalBarrierFamilies` 在 `U := Fin 4 → Bool`（16 表）上证明：
  族 `G` 无裸屏障见证 ⇔ `G` 同含 (a) `f 0 = true` 成员、(b) `f 0 = false` 成员、
  (c) 仿射成员、(d) 非常数成员。本文件换到 `Fin n → Bool`（`2^n` 元素），
  在 `n = 3, 4, 5, 6` 上逐点重做；`bareBarrier_iff_general` 对任意有限论域成立，
  其 `Fin n → Bool` 实例 `bareBarrier_iff_any` 把四个 `n` 收成同一条定理。

  ## 模型（与玩具一致，`16` 换成 `Fintype.card`）
  * `Vec n := Fin n → Bool`；`LargeOn ε P :⇔ ε * |X| ≤ |{x // P x}|`；`UsefulOn P G :⇔ ∀ f ∈ G, ¬ P f`。
  * 七个构造性谓词：全真/全假/首真/首假/常/非常/**偶校验** `qEven t :⇔ |{i | t i}| % 2 = 0`
    （玩具 `pAffine` 的 `n` 维推广，`n = 4` 上逐点等价）。不是「多项式时间」的推广。

  ## 机检结论（数字见 §8 `#eval`，同值由 `decide` 复核）
  | 七谓词基数（全/无/首真/首假/常/非常/偶） | n=3 | n=4 | n=5 | n=6 |
  |---|---|---|---|---|
  | `card` | `8,0,4,4,2,6,4` | `16,0,8,8,2,14,8` | `32,0,16,16,2,30,16` | `64,0,32,32,2,62,32` |

  1. 一般化成立：`bareBarrier_iff_general`（任意有限 `X`）及其 `Fin n → Bool` 实例
     `bareBarrier_iff_any`；`V3/V4/V5/V6` 都是它的实例，`n = 4` 另与玩具交叉核对。
  2. 最小见证自由族在四个 `n` 上都是 **2 元**；单元族永远不够，全常双族仍不够（`verdict_table`）。
  3. 判据依赖 `ε`：`ε = 1/8` 时 `qConst` 也「大」，四条件必要不充分，还需第五条件
     「含常函数成员」（`four_conditions_not_enough_at_eighth`，`n = 4`）。

  ## 边界声明（必须读）
  全部是 `Fin n → Bool` 上的有限组合事实：无困难性、无伪随机性、无多项式时间、无电路。
  它只说「无假设玩具模型里，裸屏障与否由七个显式谓词谁『大』、谁被族排除决定」。
  **不能、也不应外推到真实 P vs NP 或自然证明屏障**：真实 RR 屏障靠伪随机假设
  （见 `NaturalBarrierToy.PseudoRandom`），不是族里有没有哪个具体真值表。
  本文件对真实世界零断言。零 sorry / 零新 axiom；基数全由内核 `decide` 算。
-/
import PvsNP.NaturalBarrierFamilies

set_option linter.style.haveILetI false

namespace PvsNP.NaturalBarrierUniverse

/-! ## §1 参数化论域与三个谓词（任意有限类型 `X` 上） -/

/-- 参数化论域：`n` 位二进制串，共 `2^n` 个元素。`Vec 4` 与玩具的 `U` 是同一个类型。 -/
abbrev Vec (n : Nat) := Fin n → Bool

/-- **大性**：`ε * |X| ≤ |{x // P x}|`（精确整数版「密度 ≥ ε」）。 -/
def LargeOn {X : Type} [Fintype X] (ε : ℚ) (P : X → Prop) : Prop :=
  ε * (Fintype.card X : ℚ) ≤ (Nat.card {x : X // P x} : ℚ)

/-- **有用性**：`P` 把族 `G` 整体排除在外。 -/
abbrev UsefulOn {X : Type} (P : X → Prop) (G : Finset X) : Prop := ∀ f ∈ G, ¬ P f

/-- **裸屏障见证**：存在同时 `C`（构造性）、`ε`-大、`Useful` 的性质。 -/
def HasWitnessOn {X : Type} [Fintype X] (C : (X → Prop) → Prop) (ε : ℚ)
    (G : Finset X) : Prop :=
  ∃ P : X → Prop, C P ∧ LargeOn ε P ∧ UsefulOn P G

/-- 具体论域上的大性：`LargeV ε P` 就是 `X := Vec n` 的 `LargeOn`。 -/
abbrev LargeV {n : Nat} (ε : ℚ) (P : Vec n → Prop) : Prop := LargeOn (X := Vec n) ε P

/-! ## §2 七个构造性谓词（`abbrev` 保证实例可见、`decide` 能直算）
    全真 / 全假 / 首坐标真 / 首坐标假 / 常 / 非常 / **偶校验** `qEven t :⇔ |{i | t i}| % 2 = 0`。 -/

abbrev qAll {n : Nat} : Vec n → Prop := fun _ => True
abbrev qNone {n : Nat} : Vec n → Prop := fun _ => False
abbrev qAt0 {n : Nat} [NeZero n] : Vec n → Prop := fun t => t 0 = true
abbrev qNotAt0 {n : Nat} [NeZero n] : Vec n → Prop := fun t => t 0 = false
abbrev qConst {n : Nat} [NeZero n] : Vec n → Prop := fun t => ∀ i, t i = t 0
abbrev qNonConst {n : Nat} [NeZero n] : Vec n → Prop := fun t => ¬ qConst t
abbrev qEven {n : Nat} : Vec n → Prop :=
  fun t => (Finset.univ.filter (fun i => t i = true)).card % 2 = 0

/-- **构造性（显式枚举版，顺序与玩具 `Constructive` 一致）**：七个谓词之一。 -/
abbrev ConstructiveIn {n : Nat} [NeZero n] (P : Vec n → Prop) : Prop :=
  P = qAll ∨ P = qNone ∨ P = qAt0 ∨ P = qNotAt0 ∨
    P = qConst ∨ P = qNonConst ∨ P = qEven

/-- 具体论域 `Vec n`、`ε = 1/2` 上的裸屏障见证。 -/
abbrev HasWitnessV {n : Nat} [NeZero n] (G : Finset (Vec n)) : Prop :=
  HasWitnessOn (ConstructiveIn (n := n)) (1/2) G

/-- 「四类成员齐备」的判据式（`n`、`G` 固定后就是四个存在句）。 -/
abbrev FourCond {n : Nat} [NeZero n] (G : Finset (Vec n)) : Prop :=
  (∃ f ∈ G, qAt0 f) ∧ (∃ f ∈ G, qNotAt0 f) ∧
    (∃ f ∈ G, qEven f) ∧ (∃ f ∈ G, qNonConst f)

/-! ## §3 主定理：任意有限论域上的四条件判据 -/

/-- **一般化主判定（任意有限论域 + 显式枚举族）**：设 `X` 任意有限，`C` 恰好枚举
    `P₁,…,P₇`；若 `P₁` 恒真、`P₂/P₅` 不够大、`P₃/P₄/P₆/P₇` 够大，则
    `¬ HasWitnessOn C ε G ⇔ G` 中出现 `P₃`、`P₄`、`P₆`、`P₇` 各一个成员。
    证明只用「`P₁` 恒真 ⇒ 非空族不可能 `Useful`」「`P₂/P₅` 不 `Large`」
    与四条「大谓词被族排除」的直接否定 —— 与 `X` 的具体结构无关。 -/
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
  · intro hno
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h
      exact hno ⟨P₃, hC₃, hP₃, fun f hf hf3 => h ⟨f, hf, hf3⟩⟩
    · by_contra h
      exact hno ⟨P₄, hC₄, hP₄, fun f hf hf4 => h ⟨f, hf, hf4⟩⟩
    · by_contra h
      exact hno ⟨P₆, hC₆, hP₆, fun f hf hf6 => h ⟨f, hf, hf6⟩⟩
    · by_contra h
      exact hno ⟨P₇, hC₇, hP₇, fun f hf hf7 => h ⟨f, hf, hf7⟩⟩
  · rintro ⟨⟨f₃, hf₃, hv₃⟩, ⟨f₄, hf₄, hv₄⟩, ⟨f₆, hf₆, hv₆⟩, ⟨f₇, hf₇, hv₇⟩⟩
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

    六个谓词按定义与玩具的 `p*` 相同（`abbrev`，定义上相等）；第七个（偶校验）由
    `qEven_four_all` 说明它正是 `pAffine`。于是 `HasWitnessV` 在 `n = 4` 上就是玩具的
    `HasBareWitness`。 -/

/-- 偶校验在 `n = 4` 上等于玩具的仿射判据 `(t0⊕t1) = (t2⊕t3)`。 -/
theorem qEven_four_all : ∀ t : Vec 4, qEven t ↔ PvsNP.NaturalBarrierToy.pAffine t := by
  decide

theorem qEven_four_eq_pAffine : qEven (n := 4) = PvsNP.NaturalBarrierToy.pAffine :=
  funext fun t => propext (qEven_four_all t)

/-- 七个谓词的构造性枚举在 `n = 4` 上等价于玩具的 `Constructive`（只有偶校验/仿射要改写）。 -/
theorem constructiveIn_four_iff (P : Vec 4 → Prop) :
    ConstructiveIn (n := 4) P ↔ PvsNP.NaturalBarrierToy.Constructive P := by
  unfold ConstructiveIn PvsNP.NaturalBarrierToy.Constructive
  rw [qEven_four_eq_pAffine]

/-- 大性在 `n = 4` 上等价于玩具的 `Large`（`(1/2)*16` vs `(1/2)*|Vec 4|`）。 -/
theorem large_four_iff (P : Vec 4 → Prop) :
    LargeV (n := 4) (1/2) P ↔ PvsNP.NaturalBarrierToy.Large P (1/2) := by
  unfold LargeV LargeOn PvsNP.NaturalBarrierToy.Large PvsNP.NaturalBarrierToy.card
  rw [show Fintype.card (Vec 4) = 16 from by decide]
  norm_num
/-- **一致性**：`n = 4` 的 `HasWitnessV` 恰是玩具的 `HasBareWitness`（含 `¬` 形式）。 -/
theorem hasWitness_four_iff (G : Finset (Vec 4)) :
    HasWitnessV (n := 4) G ↔ PvsNP.NaturalBarrierFamilies.HasBareWitness G := by
  constructor
  · rintro ⟨P, hC, hL, hU⟩
    exact ⟨P, (constructiveIn_four_iff P).mp hC, (large_four_iff P).mp hL, hU⟩
  · rintro ⟨P, hC, hL, hU⟩
    exact ⟨P, (constructiveIn_four_iff P).mpr hC, (large_four_iff P).mpr hL, hU⟩


/-! ## §5 统一判据与四个具体 `n` 的大小性事实

    每个 `n` 只需六条「基数 + 论域大小」的算术，全部一行内联：
    `large_of_cards (N := 2^n) (k := 基数) (…decide…) (…decide…) (…norm_num…)`。 -/

/-- 由「基数 + 论域大小」推出大性 / 不大性。 -/
theorem large_of_cards {n : Nat} {P : Vec n → Prop} {N k : Nat} {ε : ℚ}
    (hN : Fintype.card (Vec n) = N) (hk : Nat.card {t : Vec n // P t} = k)
    (h : ε * (N : ℚ) ≤ (k : ℚ)) : LargeV (n := n) ε P := by
  unfold LargeV LargeOn
  rw [hN, hk]
  exact h

theorem notLarge_of_cards {n : Nat} {P : Vec n → Prop} {N k : Nat} {ε : ℚ}
    (hN : Fintype.card (Vec n) = N) (hk : Nat.card {t : Vec n // P t} = k)
    (h : ¬ ε * (N : ℚ) ≤ (k : ℚ)) : ¬ LargeV (n := n) ε P := by
  unfold LargeV LargeOn
  rw [hN, hk]
  exact h

/-- **统一判据（`n` 任意）**：六个大小性事实当前提，把 `bareBarrier_iff_general`
    用在七个显式谓词上（枚举假说就是 `ConstructiveIn` 本身），只在最后两项
    「非常/偶」交换位置后得到 `FourCond`；`V3/V4/V5/V6` 都是它的实例。 -/
theorem bareBarrier_iff_any {n : Nat} [NeZero n] (G : Finset (Vec n))
    (hNone : ¬ LargeV (n := n) (1/2) qNone)
    (hConst : ¬ LargeV (n := n) (1/2) qConst)
    (hAt0 : LargeV (n := n) (1/2) qAt0)
    (hNotAt0 : LargeV (n := n) (1/2) qNotAt0)
    (hEven : LargeV (n := n) (1/2) qEven)
    (hNonConst : LargeV (n := n) (1/2) qNonConst) :
    ¬ HasWitnessV (n := n) G ↔ FourCond G := by
  have h := bareBarrier_iff_general (X := Vec n) (1/2)
    qAll qNone qAt0 qNotAt0 qConst qNonConst qEven (ConstructiveIn (n := n)) G
    (by simp [ConstructiveIn]) (by simp [ConstructiveIn]) (by simp [ConstructiveIn])
    (by simp [ConstructiveIn]) (by simp [ConstructiveIn]) (by simp [ConstructiveIn])
    (by simp [ConstructiveIn]) (fun P hP => hP) (fun _ => trivial)
    hNone hConst hAt0 hNotAt0 hNonConst hEven
  exact h.trans ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, d, c⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, d, c⟩⟩

/-! ### `n = 3`（8 表）：首真/首假/偶 `4/8`、非常 `6/8` 大；全假 `0/8`、常 `2/8` 不大 -/
theorem largeV3_at0 : LargeV (n := 3) (1/2) qAt0 := large_of_cards (N := 8) (k := 4) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV3_notAt0 : LargeV (n := 3) (1/2) qNotAt0 := large_of_cards (N := 8) (k := 4) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV3_even : LargeV (n := 3) (1/2) qEven := large_of_cards (N := 8) (k := 4) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV3_nonConst : LargeV (n := 3) (1/2) qNonConst := large_of_cards (N := 8) (k := 6) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem notLargeV3_none : ¬ LargeV (n := 3) (1/2) qNone := notLarge_of_cards (N := 8) (k := 0) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem notLargeV3_const : ¬ LargeV (n := 3) (1/2) qConst := notLarge_of_cards (N := 8) (k := 2) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)

/-! ### `n = 4`（16 表）：`8/16`、`8/16`、`14/16` 大；`0/16`、`2/16` 不大 -/
theorem largeV4_at0 : LargeV (n := 4) (1/2) qAt0 := large_of_cards (N := 16) (k := 8) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV4_notAt0 : LargeV (n := 4) (1/2) qNotAt0 := large_of_cards (N := 16) (k := 8) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV4_even : LargeV (n := 4) (1/2) qEven := large_of_cards (N := 16) (k := 8) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV4_nonConst : LargeV (n := 4) (1/2) qNonConst := large_of_cards (N := 16) (k := 14) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem notLargeV4_none : ¬ LargeV (n := 4) (1/2) qNone := notLarge_of_cards (N := 16) (k := 0) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem notLargeV4_const : ¬ LargeV (n := 4) (1/2) qConst := notLarge_of_cards (N := 16) (k := 2) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)

/-! ### `n = 5`（32 表）：`16/32`、`16/32`、`30/32` 大；`0/32`、`2/32` 不大 -/
theorem largeV5_at0 : LargeV (n := 5) (1/2) qAt0 := large_of_cards (N := 32) (k := 16) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV5_notAt0 : LargeV (n := 5) (1/2) qNotAt0 := large_of_cards (N := 32) (k := 16) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV5_even : LargeV (n := 5) (1/2) qEven := large_of_cards (N := 32) (k := 16) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV5_nonConst : LargeV (n := 5) (1/2) qNonConst := large_of_cards (N := 32) (k := 30) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem notLargeV5_none : ¬ LargeV (n := 5) (1/2) qNone := notLarge_of_cards (N := 32) (k := 0) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem notLargeV5_const : ¬ LargeV (n := 5) (1/2) qConst := notLarge_of_cards (N := 32) (k := 2) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)

/-! ### `n = 6`（64 表，稳定性第三个点）：`32/64`、`32/64`、`62/64` 大；`0/64`、`2/64` 不大 -/
theorem largeV6_at0 : LargeV (n := 6) (1/2) qAt0 := large_of_cards (N := 64) (k := 32) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV6_notAt0 : LargeV (n := 6) (1/2) qNotAt0 := large_of_cards (N := 64) (k := 32) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV6_even : LargeV (n := 6) (1/2) qEven := large_of_cards (N := 64) (k := 32) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem largeV6_nonConst : LargeV (n := 6) (1/2) qNonConst := large_of_cards (N := 64) (k := 62) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem notLargeV6_none : ¬ LargeV (n := 6) (1/2) qNone := notLarge_of_cards (N := 64) (k := 0) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)
theorem notLargeV6_const : ¬ LargeV (n := 6) (1/2) qConst := notLarge_of_cards (N := 64) (k := 2) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)

/-! ## §6 四个论域上的判据实例、最小族与判定表 -/

/-- 四个具体论域上的四条件判据，全部是 `bareBarrier_iff_any` 的实例（槽位与顺序一致）。 -/
theorem bareBarrier_iff_V3 (G : Finset (Vec 3)) : ¬ HasWitnessV (n := 3) G ↔ FourCond G :=
  bareBarrier_iff_any G notLargeV3_none notLargeV3_const largeV3_at0 largeV3_notAt0 largeV3_even largeV3_nonConst
theorem bareBarrier_iff_V4 (G : Finset (Vec 4)) : ¬ HasWitnessV (n := 4) G ↔ FourCond G :=
  bareBarrier_iff_any G notLargeV4_none notLargeV4_const largeV4_at0 largeV4_notAt0 largeV4_even largeV4_nonConst
theorem bareBarrier_iff_V5 (G : Finset (Vec 5)) : ¬ HasWitnessV (n := 5) G ↔ FourCond G :=
  bareBarrier_iff_any G notLargeV5_none notLargeV5_const largeV5_at0 largeV5_notAt0 largeV5_even largeV5_nonConst
theorem bareBarrier_iff_V6 (G : Finset (Vec 6)) : ¬ HasWitnessV (n := 6) G ↔ FourCond G :=
  bareBarrier_iff_any G notLargeV6_none notLargeV6_const largeV6_at0 largeV6_notAt0 largeV6_even largeV6_nonConst

/-- `n = 4` 的判据与玩具 `bareBarrier_iff` 逐字核对：两边的四条件同一。 -/
theorem fourCond_four_iff_toy (G : Finset (Vec 4)) :
    FourCond G ↔
      (∃ f ∈ G, PvsNP.NaturalBarrierToy.pAt0 f) ∧
        (∃ f ∈ G, PvsNP.NaturalBarrierToy.pNotAt0 f) ∧
        (∃ f ∈ G, PvsNP.NaturalBarrierToy.pAffine f) ∧
        (∃ f ∈ G, PvsNP.NaturalBarrierToy.pNonConst f) := by
  unfold FourCond
  rw [qEven_four_eq_pAffine]

/-- 具体表：`n = 3` 的 `000, 101, 111`、`n = 4` 的 `XOR, NAND, 0000, 1111`、
    `n = 5` 的 `00000, 10001, 11111`、`n = 6` 的 `000000, 110000, 111111`。 -/
def v3_000 : Vec 3 := ![false, false, false]
def v3_101 : Vec 3 := ![true, false, true]
def v3_111 : Vec 3 := ![true, true, true]
def v4_xor : Vec 4 := ![false, true, true, false]
def v4_nand : Vec 4 := ![true, true, true, false]
def v4_0000 : Vec 4 := ![false, false, false, false]
def v4_1111 : Vec 4 := ![true, true, true, true]
def G4min : Finset (Vec 4) := {v4_xor, v4_nand}
def v5_00000 : Vec 5 := ![false, false, false, false, false]
def v5_10001 : Vec 5 := ![true, false, false, false, true]
def v5_11111 : Vec 5 := ![true, true, true, true, true]
def v6_000000 : Vec 6 := ![false, false, false, false, false, false]
def v6_110000 : Vec 6 := ![true, true, false, false, false, false]
def v6_111111 : Vec 6 := ![true, true, true, true, true, true]

/-- **单元族永远不够**（任意 `n`，只要 `qAt0/qNotAt0` 够大）：总有一个首坐标谓词作见证。 -/
theorem singleton_hasWitness_of_large {n : Nat} [NeZero n] (f : Vec n)
    (hAt0 : LargeV (n := n) (1/2) (qAt0 (n := n)))
    (hNotAt0 : LargeV (n := n) (1/2) (qNotAt0 (n := n))) :
    HasWitnessV (n := n) ({f} : Finset (Vec n)) := by
  by_cases h : f 0 = true
  · refine ⟨qNotAt0, by simp [ConstructiveIn], hNotAt0, ?_⟩
    intro g hg hg0
    rw [Finset.mem_singleton] at hg
    subst hg
    simp [qNotAt0, h] at hg0
  · refine ⟨qAt0, by simp [ConstructiveIn], hAt0, ?_⟩
    intro g hg hg0
    rw [Finset.mem_singleton] at hg
    subst hg
    exact h hg0

/-! ### 判定表（族 / 是否裸屏障 / 见证）

    | n | 论域 | 单元族（有见证） | 双常族（有见证） | 最小族（无见证，2 元） |
    |---|---|---|---|---|
    | 3 | 8  | `{000}` → `qAt0`   | `{000,111}` → `qNonConst` | `{000,101}` |
    | 4 | 16 | `{XOR}` → `qAt0`   | `{0000,1111}` → `qNonConst` | `G4min = {XOR,NAND}` |
    | 5 | 32 | `{00000}` → `qAt0` | `{00000,11111}` → `qNonConst` | `{00000,10001}` |
    | 6 | 64 | `{000000}` → `qAt0`| `{000000,111111}` → `qNonConst` | `{000000,110000}` |

    单元族用的是与 `f 0` 相反的首坐标谓词（表里取 `f 0 = false`，见证是 `qAt0`）；双常族里
    `qNonConst`（`62/64` 这类密度）排除两个常函数；最小族没有任何见证。 -/

/-- **判定表**：三个族 × 四个 `n`，外加最小族的势读数（全为 2）。 -/
theorem verdict_table :
    (HasWitnessV (n := 3) ({v3_000} : Finset (Vec 3)) ∧
      HasWitnessV (n := 4) ({v4_xor} : Finset (Vec 4)) ∧
      HasWitnessV (n := 5) ({v5_00000} : Finset (Vec 5)) ∧
      HasWitnessV (n := 6) ({v6_000000} : Finset (Vec 6))) ∧
    (HasWitnessV (n := 3) ({v3_000, v3_111} : Finset (Vec 3)) ∧
      HasWitnessV (n := 4) ({v4_0000, v4_1111} : Finset (Vec 4)) ∧
      HasWitnessV (n := 5) ({v5_00000, v5_11111} : Finset (Vec 5)) ∧
      HasWitnessV (n := 6) ({v6_000000, v6_111111} : Finset (Vec 6))) ∧
    ((¬ HasWitnessV (n := 3) ({v3_000, v3_101} : Finset (Vec 3))) ∧
      (¬ HasWitnessV (n := 4) G4min) ∧
      (¬ HasWitnessV (n := 5) ({v5_00000, v5_10001} : Finset (Vec 5))) ∧
      (¬ HasWitnessV (n := 6) ({v6_000000, v6_110000} : Finset (Vec 6)))) ∧
    ((({v3_000, v3_101} : Finset (Vec 3)).card, G4min.card,
      ({v5_00000, v5_10001} : Finset (Vec 5)).card,
      ({v6_000000, v6_110000} : Finset (Vec 6)).card) = (2, 2, 2, 2)) :=
  ⟨⟨singleton_hasWitness_of_large v3_000 largeV3_at0 largeV3_notAt0,
    singleton_hasWitness_of_large v4_xor largeV4_at0 largeV4_notAt0,
    singleton_hasWitness_of_large v5_00000 largeV5_at0 largeV5_notAt0,
    singleton_hasWitness_of_large v6_000000 largeV6_at0 largeV6_notAt0⟩,
   ⟨⟨qNonConst, by simp [ConstructiveIn], largeV3_nonConst, by decide⟩,
    ⟨qNonConst, by simp [ConstructiveIn], largeV4_nonConst, by decide⟩,
    ⟨qNonConst, by simp [ConstructiveIn], largeV5_nonConst, by decide⟩,
    ⟨qNonConst, by simp [ConstructiveIn], largeV6_nonConst, by decide⟩⟩,
   ⟨(bareBarrier_iff_V3 _).mpr (by decide), (bareBarrier_iff_V4 _).mpr (by decide),
    (bareBarrier_iff_V5 _).mpr (by decide), (bareBarrier_iff_V6 _).mpr (by decide)⟩,
   by decide⟩

/-! ## §7 判据依赖 `ε`：`ε = 1/8` 时四条件不充分（`n = 4` 反例） -/

/-- `ε = 1/8` 时 `qConst` 也够大：`(1/8)*16 = 2 ≤ 2`；`G4min` 的两个成员都非常函数，
    故同一族、同一四条件，此刻却有见证（`qConst`）。 -/
theorem largeV4_const_eighth : LargeV (n := 4) (1/8) qConst :=
  large_of_cards (N := 16) (k := 2) (by decide) (by rw [Nat.card_eq_fintype_card]; decide) (by norm_num)

theorem witnessV4_eighth : HasWitnessOn (ConstructiveIn (n := 4)) (1/8) G4min :=
  ⟨qConst, by simp [ConstructiveIn], largeV4_const_eighth, by decide⟩

theorem fourConditionsV4_G4min : FourCond G4min := by decide

/-- **判据对 `ε` 敏感**：同一族 `G4min`、同一四条件，在 `ε = 1/8` 下仍存在见证，
    故四条件只是必要不充分——还需第五条件「含常函数成员」。这就是为何本文与玩具
    都固定 `ε = 1/2`。 -/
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
def witnessB {n : Nat} [NeZero n] (l : List (Vec n)) : Bool :=
  [bAll, bNone, bAt0, bNotAt0, bConst, bNonConst, bEven].any
    (fun p => largeB p && l.all (fun f => !(p f)))

-- 七谓词基数（全/无/首真/首假/常/非常/偶）；n=4 应与玩具 `16,0,8,8,2,14,8` 一致
#eval ((([countB (bAll (n:=3)), countB (bNone (n:=3)), countB (bAt0 (n:=3)), countB (bNotAt0 (n:=3)), countB (bConst (n:=3)), countB (bNonConst (n:=3)), countB (bEven (n:=3))] : List Nat),
  ([countB (bAll (n:=4)), countB (bNone (n:=4)), countB (bAt0 (n:=4)), countB (bNotAt0 (n:=4)), countB (bConst (n:=4)), countB (bNonConst (n:=4)), countB (bEven (n:=4))] : List Nat),
  ([countB (bAll (n:=5)), countB (bNone (n:=5)), countB (bAt0 (n:=5)), countB (bNotAt0 (n:=5)), countB (bConst (n:=5)), countB (bNonConst (n:=5)), countB (bEven (n:=5))] : List Nat),
  ([countB (bAll (n:=6)), countB (bNone (n:=6)), countB (bAt0 (n:=6)), countB (bNotAt0 (n:=6)), countB (bConst (n:=6)), countB (bNonConst (n:=6)), countB (bEven (n:=6))] : List Nat)))
-- 见证读数：false = 裸屏障成立（四条件齐备），true = 存在见证
#eval ((witnessB (n:=3) [v3_000, v3_101], witnessB (n:=3) [v3_000, v3_111]),
  (witnessB (n:=4) [v4_xor, v4_nand], witnessB (n:=4) [v4_xor]),
  (witnessB (n:=5) [v5_00000, v5_10001], witnessB (n:=5) [v5_00000, v5_11111]),
  (witnessB (n:=6) [v6_000000, v6_110000], witnessB (n:=6) [v6_000000, v6_111111]))

/-- 显示值与内核卡面一致（不依赖 `#eval` 的 VM，全部 `decide` 复核）。 -/
theorem evalTable_agrees :
    countB (bAt0 (n:=3)) = 4 ∧ countB (bEven (n:=3)) = 4 ∧
    countB (bNonConst (n:=5)) = 30 ∧ countB (bEven (n:=6)) = 32 ∧
    countB (bNonConst (n:=6)) = 62 ∧
    witnessB (n:=3) [v3_000, v3_101] = false ∧
    witnessB (n:=5) [v5_00000, v5_10001] = false ∧
    witnessB (n:=6) [v6_000000, v6_110000] = false ∧
    witnessB (n:=3) [v3_000, v3_111] = true ∧
    witnessB (n:=6) [v6_000000, v6_111111] = true := by decide

end PvsNP.NaturalBarrierUniverse
