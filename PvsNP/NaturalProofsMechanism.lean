/-
  PvsNP/NaturalProofsMechanism.lean — §B1 自然证明屏障：机制的可机检形式

  ⚠️ 诚实条款：本文件**不证明**屏障，**也不攻破**它。它只 (1) 把 RR 三条件写成有限层的 Prop，
  (2) 证出「大性 + 超过补集的族」这一步计数矛盾（`proto_barrier`），(3) 指出哪个前提会垮。
  `proto_barrier` 结论是 `False`，前提当然不能同时成立 —— 这是定理。「非空真」靠拆开验：
  `boundary_n2` 里 `Large` 与补集恰 8 同时成立、第三前提**恰好取等**（8 < 8 为假）；
  `hG_witness_n2` 里 `hOut` 与 `hG`（8 < 15）成立而 `Large` 差 1 vs 8。前提不是靠 P 空/全集互斥的。

  两处偏离任务书原文（为了数学上站得住）：
  * `Useful` 必须是「成员都困难」`P f → ¬ Small f`，不是原文的「非成员都困难」——
    后者会让 `P` 包含所有容易函数，对 P/poly 毫无用处。
  * `Constructive` 只形式化**可判定性**，多项式代价没建模，经典逻辑下恒真（最弱的槽）。

  零 sorry / 零 admit / 零新 axiom；不用 native_decide（它会带 `Lean.ofReduceBool`）。
-/
import PvsNP.NaturalProofs
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option linter.style.haveILetI false

namespace PvsNP.NatMech

open Classical PvsNP.Natural

/-! ## 1. 定义（n 位布尔函数空间） -/

/-- `n` 位布尔函数。`Nat.card (Fn n) = 2^(2^n)`。 -/
abbrev Fn (n : ℕ) := (Fin n → Bool) → Bool

/-- `n` 位上的「组合性质」。 -/
abbrev Property (n : ℕ) := Fn n → Prop

/-- 全零输入处的输出位。 -/
def out0 {n : ℕ} (f : Fn n) : Bool := f (fun _ => false)

/-- `Nat.card` 版本（与 Fintype 实例无关，所有计数都用它）。 -/
theorem natCard_Fn (n : ℕ) : Nat.card (Fn n) = 2 ^ (2 ^ n) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun]
  simp

/-- **大性（有限、精确）**：`P` 在 `n` 位函数里至少占 `ε` 比例。
    `ε = 1/2` 即 RR 里「密度 ≥ 1/poly」的最简特例。 -/
noncomputable def Large {n : ℕ} (P : Property n) (ε : ℚ) : Prop :=
  ε * (Nat.card (Fn n) : ℚ) ≤ (Nat.card {f : Fn n // P f} : ℚ)

/-- 「小电路」：直接复用仓库已有的 `HasCircuitOfSize`，**不是抽象占位**。 -/
def SmallAt (s : ℕ → ℕ) (n : ℕ) (f : Fn n) : Prop := HasCircuitOfSize f (s n)

/-- **有用性（RR 口径）**：`P` 的每个成员都不是 size-`s n` 电路能算的（成员都困难）。 -/
def UsefulAt (s : ℕ → ℕ) (n : ℕ) (P : Property n) : Prop :=
  ∀ f, P f → ¬ SmallAt s n f

/-- 逐层版本。 -/
def Useful (s : ℕ → ℕ) (P : ∀ n, Property n) : Prop := ∀ n, UsefulAt s n (P n)

/-- **构造性（削弱版，⚠️ 只有可判定性）**：存在 Bool 值判定器且答案正确。
    多项式时间代价**没有建模** —— 本文件最弱的槽，别把它当真 constructivity。 -/
def Constructive (P : ∀ n, Property n) : Prop :=
  ∃ dec : ∀ n, Fn n → Bool, ∀ n (f : Fn n), (dec n f = true ↔ P n f)

/-- 削弱版 constructivity 在经典逻辑下恒真 —— 记下来，免得以后把它当成成果。 -/
theorem constructive_trivial (P : ∀ n, Property n) : Constructive P := by
  classical
  refine ⟨fun n f => if P n f then true else false, ?_⟩
  intro n f
  by_cases h : P n f <;> simp [h]

/-- 一个函数族全部落在 `P` 外面。 -/
def OutsideFamily {n : ℕ} (P : Property n) (G : Finset (Fn n)) : Prop :=
  ∀ f ∈ G, ¬ P f
/-! ## 2. 计数内核 -/

/-- 成员 + 非成员 = 全空间。`Nat.card` 版，不依赖 Fintype 实例。 -/
theorem natCard_add_compl {n : ℕ} (P : Property n) :
    Nat.card {f : Fn n // P f} + Nat.card {f : Fn n // ¬ P f} = 2 ^ (2 ^ n) := by
  classical
  have e := Equiv.sumCompl P
  have h1 : Nat.card ({f : Fn n // P f} ⊕ {f : Fn n // ¬ P f}) = Nat.card (Fn n) :=
    Nat.card_congr e
  rw [Nat.card_sum] at h1
  rw [h1, natCard_Fn]

/-- `G` 全在 `P` 外 ⇒ `|G| ≤ |¬P|`。 -/
theorem card_le_compl {n : ℕ} {P : Property n} {G : Finset (Fn n)}
    (hOut : OutsideFamily P G) : G.card ≤ Nat.card {f : Fn n // ¬ P f} := by
  classical
  have hsub : G ⊆ Finset.univ.filter (fun f : Fn n => ¬ P f) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hOut f hf
  have h1 : G.card ≤ (Finset.univ.filter (fun f : Fn n => ¬ P f)).card :=
    Finset.card_le_card hsub
  have h2 : (Finset.univ.filter (fun f : Fn n => ¬ P f)).card
      = Fintype.card {f : Fn n // ¬ P f} := (Fintype.card_subtype _).symm
  have h3 : Fintype.card {f : Fn n // ¬ P f} = Nat.card {f : Fn n // ¬ P f} :=
    Nat.card_eq_fintype_card.symm
  omega

/-- **`proto_barrier`（本卡核心）**：`P` 占 ≥ `ε` 比例、`G` 全在 `P` 外、且
    `|G| > (1-ε)·2^(2^n)` ⇒ 矛盾。证明只用 `|G| ≤ |¬P|`（由 `hOut`）与 `|P| + |¬P| = N`；
    `hL` 与 `hG` 都被真正用到（§3 的实例分别单独满足它们）。 -/
theorem proto_barrier {n : ℕ} {P : Property n} {G : Finset (Fn n)} {ε : ℚ}
    (hL : Large P ε) (hOut : OutsideFamily P G)
    (hG : (1 - ε) * ((2 ^ (2 ^ n) : ℕ) : ℚ) < (G.card : ℚ)) : False := by
  have hL' : ε * ((2 ^ (2 ^ n) : ℕ) : ℚ) ≤ (Nat.card {f : Fn n // P f} : ℚ) := by
    have h := hL
    rw [Large, natCard_Fn] at h
    exact h
  have hsum : (Nat.card {f : Fn n // P f} : ℚ) + (Nat.card {f : Fn n // ¬ P f} : ℚ)
      = ((2 ^ (2 ^ n) : ℕ) : ℚ) := by
    exact_mod_cast natCard_add_compl P
  have hGle : (G.card : ℚ) ≤ (Nat.card {f : Fn n // ¬ P f} : ℚ) := by
    exact_mod_cast card_le_compl hOut
  linarith

/-- 大性 + 有用性 ⇒ 至少 `ε` 比例的函数是**困难**的（都不是 size-`s n` 电路）。 -/
theorem large_useful_hard_count {n : ℕ} {P : Property n} {s : ℕ → ℕ} {ε : ℚ}
    (hL : Large P ε) (hUse : UsefulAt s n P) :
    ε * ((2 ^ (2 ^ n) : ℕ) : ℚ) ≤ (Nat.card {f : Fn n // ¬ SmallAt s n f} : ℚ) := by
  classical
  have hL' : ε * ((2 ^ (2 ^ n) : ℕ) : ℚ) ≤ (Nat.card {f : Fn n // P f} : ℚ) := by
    have h := hL
    rw [Large, natCard_Fn] at h
    exact h
  have hinj : Function.Injective
      (fun f : {f : Fn n // P f} => (⟨f.1, hUse f.1 f.2⟩ : {f : Fn n // ¬ SmallAt s n f})) := by
    intro a b hab
    exact Subtype.ext (by simpa using congrArg Subtype.val hab)
  have hcard : Fintype.card {f : Fn n // P f}
      ≤ Fintype.card {f : Fn n // ¬ SmallAt s n f} :=
    Fintype.card_le_of_injective _ hinj
  have hcard' : (Nat.card {f : Fn n // P f} : ℚ)
      ≤ (Nat.card {f : Fn n // ¬ SmallAt s n f} : ℚ) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact_mod_cast hcard
  linarith

/-- **RR 区分器骨架**：`P` 接受 ≥ `ε` 比例的全部函数，同时拒绝**每一个**小电路函数。
    代价是 `hL` 与 `hUse` 必须同时成立 —— 二者能否同时成立，本卡不知道（也不声称）。 -/
theorem rr_separation {n : ℕ} {P : Property n} {s : ℕ → ℕ} {ε : ℚ}
    (hL : Large P ε) (hUse : UsefulAt s n P) {G : Finset (Fn n)}
    (hEasy : ∀ g ∈ G, SmallAt s n g) :
    (∀ g ∈ G, ¬ P g) ∧
      ε * ((2 ^ (2 ^ n) : ℕ) : ℚ) ≤ (Nat.card {f : Fn n // P f} : ℚ) := by
  have hL' : ε * ((2 ^ (2 ^ n) : ℕ) : ℚ) ≤ (Nat.card {f : Fn n // P f} : ℚ) := by
    have h := hL
    rw [Large, natCard_Fn] at h
    exact h
  exact ⟨fun g hg hpg => hUse g hpg (hEasy g hg), hL'⟩
/-! ## 3. `where_is_the_gap`：具体数字指出哪个前提先垮

  * `hL`（大性）在真实自然性质里**常常成立**（统计量取某值，密度接近 1）。
  * `hOut` 是定义性事实（`G` 全在 `P` 外），不是障碍。
  * `hG`（`|G| > (1-ε)·2^(2^n)`）是**真正的门槛，真实 PRF 族永远过不了**：每层 PRF 只有
    一个函数（或多项式个），门槛却是**指数**个。`where_is_the_gap` 机检了这句：任何
    `|G| ≤ 2^n` 的族都严格低于半数门槛。所以 `proto_barrier` **不是** RR 的真实机制 ——
    RR 走「概率区分优势」，不是「集合基数过半」。这是本卡最重要的结论。

  n=2：`2^(2^2) = 16`，`{out0 = true}` 有 8 个；n=3：`2^(2^3) = 256`，有 128 个。
-/

/-- 在 `x` 处翻转取值：`toggle x f` 与 `f` 只在输入 `x` 处不同。 -/
def toggle {n : ℕ} (x : Fin n → Bool) (f : Fn n) : Fn n :=
  fun y => if y = x then !(f y) else f y

theorem toggle_self {n : ℕ} (x : Fin n → Bool) (f : Fn n) : toggle x f x = !(f x) := by
  simp [toggle]

theorem toggle_invol {n : ℕ} (x : Fin n → Bool) (f : Fn n) :
    toggle x (toggle x f) = f := by
  funext y
  by_cases h : y = x <;> simp [toggle, h]

/-- 翻转给出 `{f | f x = true} ≃ {f | f x = false}`。 -/
noncomputable def toggleEquiv {n : ℕ} (x : Fin n → Bool) :
    {f : Fn n // f x = true} ≃ {f : Fn n // f x = false} where
  toFun f := ⟨toggle x f.1, by rw [toggle_self, f.2]; rfl⟩
  invFun f := ⟨toggle x f.1, by rw [toggle_self, f.2]; rfl⟩
  left_inv f := Subtype.ext (toggle_invol x f.1)
  right_inv f := Subtype.ext (toggle_invol x f.1)

/-- **半空间计数**：`2 · |{f | f x = true}| = 2^(2^n)`。 -/
theorem card_half {n : ℕ} (x : Fin n → Bool) :
    2 * Nat.card {f : Fn n // f x = true} = 2 ^ (2 ^ n) := by
  classical
  have heq : Nat.card {f : Fn n // f x = true} = Nat.card {f : Fn n // f x = false} :=
    Nat.card_congr (toggleEquiv x)
  have hsplit := natCard_add_compl (fun f : Fn n => f x = true)
  have hcompl : Nat.card {f : Fn n // ¬ (f x = true)} = Nat.card {f : Fn n // f x = false} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun f => by cases f x <;> simp)
  omega

/-- **临界实例（n=2）**：`P = {out0 = true}` 占一半（8/16），补集也恰是 8 ⇒
    `Large P 1/2` 成立而第三前提**恰好取等**；门槛是严格真的。 -/
theorem boundary_n2 :
    Large (fun f : Fn 2 => out0 f = true) (1 / 2) ∧
    Nat.card {f : Fn 2 // ¬ (out0 f = true)} = 8 ∧
    ¬ ((1 - (1 / 2 : ℚ)) * ((2 ^ (2 ^ 2) : ℕ) : ℚ)
        < (Nat.card {f : Fn 2 // ¬ (out0 f = true)} : ℚ)) := by
  have hhalf : Nat.card {f : Fn 2 // f (fun _ => false) = true} = 8 := by
    have h := card_half (n := 2) (fun _ => false)
    norm_num at h ⊢
    omega
  have hcompl : Nat.card {f : Fn 2 // ¬ (out0 f = true)} = 8 := by
    have hP : Nat.card {f : Fn 2 // out0 f = true} = 8 := hhalf
    have h := natCard_add_compl (fun f : Fn 2 => out0 f = true)
    omega
  refine ⟨?_, hcompl, ?_⟩
  · unfold Large
    rw [natCard_Fn, show Nat.card {f : Fn 2 // out0 f = true} = 8 from hhalf]
    norm_num
  · rw [hcompl]; norm_num

/-- 常值 false / true。 -/
def constFalse (n : ℕ) : Fn n := fun _ => false
def constTrue (n : ℕ) : Fn n := fun _ => true

/-- 常值函数都有 size-1 电路。 -/
theorem constTrue_small {n : ℕ} {s : ℕ} (hs : 1 ≤ s) :
    SmallAt (fun _ => s) n (constTrue n) :=
  ⟨Circuit.const true, by simp [Circuit.size]; exact hs, rfl⟩

/-- **另一组实例（n=2）**：`P = {f | f = constFalse}`（1 个），补集 15 个：
    `hOut` 与 `hG`（`8 < 15`）同时成立而 `Large` 差得很远（1 vs 8）—— 不是 P 空/全集造成的互斥。 -/
theorem hG_witness_n2 :
    ¬ Large (fun f : Fn 2 => f = constFalse 2) (1 / 2) ∧
    (1 - (1 / 2 : ℚ)) * ((2 ^ (2 ^ 2) : ℕ) : ℚ)
      < (Nat.card {f : Fn 2 // ¬ (f = constFalse 2)} : ℚ) := by
  have hsing : Nat.card {f : Fn 2 // f = constFalse 2} = 1 := by
    haveI : Unique {f : Fn 2 // f = constFalse 2} :=
      ⟨⟨⟨constFalse 2, rfl⟩⟩, fun x => Subtype.ext x.2⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_unique]
  have hcompl : Nat.card {f : Fn 2 // ¬ (f = constFalse 2)} = 15 := by
    have h := natCard_add_compl (fun f : Fn 2 => f = constFalse 2)
    omega
  refine ⟨?_, ?_⟩
  · unfold Large
    rw [natCard_Fn, hsing]
    norm_num
  · rw [hcompl]; norm_num

/-- 对 `n ≥ 2` 有 `n + 1 < 2^n`。 -/
theorem succ_lt_two_pow (n : ℕ) (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _hk ih =>
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

/-- **`where_is_the_gap`**：任何每层至多 `2^n` 个函数的族（例如「每层一个 PRF」）都**严格低于**
    `proto_barrier` 所需的 `(1-1/2)·2^(2^n)` 门槛。所以那个第三前提出现在真实 PRF 上时**永远是假** ——
    这不是 bug，而是为什么 RR 必须用「概率区分优势」而不是「集合基数过半」。 -/
theorem where_is_the_gap {n : ℕ} (hn : 2 ≤ n) {G : Finset (Fn n)} (hcard : G.card ≤ 2 ^ n) :
    ¬ ((1 - (1 / 2 : ℚ)) * ((2 ^ (2 ^ n) : ℕ) : ℚ) < (G.card : ℚ)) := by
  have h1 : 2 * G.card ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hcard
  have h2 : 2 * 2 ^ n = 2 ^ (n + 1) := by ring
  have h3 : 2 ^ (n + 1) < 2 ^ (2 ^ n) :=
    Nat.pow_lt_pow_right (by norm_num) (succ_lt_two_pow n hn)
  have hnat : 2 * G.card < 2 ^ (2 ^ n) := by omega
  have hq : 2 * (G.card : ℚ) < ((2 ^ (2 ^ n) : ℕ) : ℚ) := by exact_mod_cast hnat
  intro hcon
  linarith
/-! ### 第三个实例：大而不有用（机检，含 PARITY）

  **有用性是先垮的那一条**：任何把某个容易函数留在成员里的性质都会垮。
  `large_not_useful_of_ne` 把它一般化：n=2 时只要 `g ≠ constTrue`，`P = {f | f ≠ g}` 就占
  15/16（大）但成员含 `constTrue`（size-1 电路）⇒ `UsefulAt` 假。取 `g := constFalse` 与
  `g := parity₂` 得到两个机检实例。PARITY 本身的三个条件逐个判断：
  * 大性 ✓（15/16）；有用性 ✗（`constTrue` 在成员里）；构造性 ✓（削弱口径下恒真，见文件头）。
-/

/-- n=2 的 PARITY。 -/
def parity2 : Fn 2 := fun x => x 0 != x 1

/-- **通用实例（n=2）**：任何 `g ≠ constTrue`，`P = {f | f ≠ g}` 占 15/16（大），
    但 `constTrue ∈ P` 且它的电路规模是 1 ⇒ 不 useful。 -/
theorem large_not_useful_of_ne {g : Fn 2} (hg : g ≠ constTrue 2) :
    Large (fun f : Fn 2 => ¬ (f = g)) (1 / 2) ∧
    ¬ UsefulAt (fun _ => 1) 2 (fun f : Fn 2 => ¬ (f = g)) := by
  have hsing : Nat.card {f : Fn 2 // f = g} = 1 := by
    haveI : Unique {f : Fn 2 // f = g} := ⟨⟨⟨g, rfl⟩⟩, fun x => Subtype.ext x.2⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_unique]
  have hcompl : Nat.card {f : Fn 2 // ¬ (f = g)} = 15 := by
    have h := natCard_add_compl (fun f : Fn 2 => f = g)
    omega
  refine ⟨?_, ?_⟩
  · unfold Large
    rw [natCard_Fn, hcompl]
    norm_num
  · intro h
    refine h (constTrue 2) ?_ (constTrue_small (n := 2) (s := 1) (le_refl 1))
    intro hc
    exact hg hc.symm

/-- `constFalse ≠ constTrue`（逐点取 `0…0`）。 -/
theorem constFalse_ne_constTrue : constFalse 2 ≠ constTrue 2 := by
  intro h; have := congrFun h (fun _ => false); simp [constFalse, constTrue] at this

/-- `parity₂ ≠ constTrue`（逐点取 `0…0`）。 -/
theorem parity2_ne_constTrue : parity2 ≠ constTrue 2 := by
  intro h; have := congrFun h (fun _ => false); simp [parity2, constTrue] at this

/-- **大而不有用（n=2，机检）**：`P = {f | f ≠ constFalse}` 占 15/16，却违反 `UsefulAt`。 -/
theorem large_but_not_useful :
    Large (fun f : Fn 2 => ¬ (f = constFalse 2)) (1 / 2) ∧
    ¬ UsefulAt (fun _ => 1) 2 (fun f : Fn 2 => ¬ (f = constFalse 2)) :=
  large_not_useful_of_ne constFalse_ne_constTrue

/-- **PARITY 实例（n=2，机检）**：`P = {f | f ≠ parity₂}` 大 ✓、不 useful ✗。 -/
theorem parity_large_not_useful :
    Large (fun f : Fn 2 => ¬ (f = parity2)) (1 / 2) ∧
    ¬ UsefulAt (fun _ => 1) 2 (fun f : Fn 2 => ¬ (f = parity2)) :=
  large_not_useful_of_ne parity2_ne_constTrue
end PvsNP.NatMech
