/-
  PvsNP/AdvantageBarrier.lean — §B2 自然证明屏障：**区分优势版**（修正基数版的粗粒度）

  背景（见 `NaturalProofsMechanism.lean` 的 `where_is_the_gap`）：基数版 `proto_barrier`
  要求族 `G` 有 `|G| > (1-ε)·2^(2^n)` 个函数，而真实伪随机函数族每层只有 1 个（或多项式个）
  ⇒ 第三前提对真 PRF **恒假**，基数版不是 Razborov–Rudich 的机制。

  RR 真正的机制是**概率区分优势**：判定 `P` 的判定器，在「均匀随机函数」与「从 G 均匀抽取的函数」
  两种分布下输出 1 的概率之差 ≥ ε；而 PRF 保证任何（多项式时间）判定器这个差 ≤ δ；
  `ε > δ` 即矛盾。**不需要 G 有多大** —— G 哪怕只有 1 个函数也行。

  本文件机检这套逻辑骨架：
  1. `density` / `fracIn` / `advAgainst`：优势 = |均匀密度 − G 内比例|。
  2. `large_gives_advantage`：`Large P ε` + `G` 全在 `P` 外 ⇒ `ε ≤ adv`。**核心，非空真**。
  3. `prf_kills_advantage`：PRF 假设（所有 PolyTime 判定器 adv ≤ δ）+ P 由 PolyTime D 判定 ⇒ adv ≤ δ。
  4. `barrier_advantage`：`δ < ε` ⇒ `False`。
  5. `Gap_PolyTimeDecider`：**缺口条目**（显式、未证、命名）—— 「P 的判定器真的多项式时间」
     无法在本仓库表达；`PolyTime` 只能作为**抽象谓词参数**。

  ⚠️ 诚实条款：不证屏障存在性（那需要真图灵机复杂度），只机检逻辑骨架；`ε, δ` 只用具体有理数。
  零 sorry / 零 admit / 零新 axiom；不用 native_decide。
-/
import PvsNP.NaturalProofsMechanism
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

set_option linter.style.haveILetI false

namespace PvsNP.Advantage

open Classical PvsNP.NatMech

noncomputable section

/-! ## 1. 优势的定义（n 位函数空间） -/

/-- `P` 在全体 `n` 位函数里的均匀密度。 -/
def density {n : ℕ} (P : Property n) : ℚ :=
  (Nat.card {f : Fn n // P f} : ℚ) / ((2 ^ (2 ^ n) : ℕ) : ℚ)

/-- `G` 中满足 `P` 的比例（`G` 上均匀）。 -/
def fracIn {n : ℕ} (P : Property n) (G : Finset (Fn n)) : ℚ :=
  ((G.filter P).card : ℚ) / (G.card : ℚ)

/-- **区分优势**：判定器（即 `P` 的指示）在「均匀随机函数」与「`G` 上均匀」两种分布下的
    输出概率之差。`P` 为判定器接受的集合。 -/
def advAgainst {n : ℕ} (P : Property n) (G : Finset (Fn n)) : ℚ :=
  |density P - fracIn P G|

/-! ## 2. 计数内核：大性 ⇒ 对均匀分布的密度 ≥ ε -/

/-- `0 < 2^(2^n)`（作为有理数）。 -/
theorem two_pow_two_pow_pos (n : ℕ) : (0 : ℚ) < ((2 ^ (2 ^ n) : ℕ) : ℚ) := by
  have h : (0 : ℕ) < 2 ^ (2 ^ n) := Nat.two_pow_pos _
  exact_mod_cast h

/-- 大性直接给出密度下界。 -/
theorem large_density {n : ℕ} {P : Property n} {ε : ℚ} (hL : Large P ε) :
    ε ≤ density P := by
  have hNpos := two_pow_two_pow_pos n
  have hL' : ε * ((2 ^ (2 ^ n) : ℕ) : ℚ) ≤ (Nat.card {f : Fn n // P f} : ℚ) := by
    have h := hL
    rw [Large, natCard_Fn] at h
    exact h
  unfold density
  rw [le_div_iff₀ hNpos]
  exact hL'

/-- `G` 全在 `P` 外 ⇒ 比例 = 0。 -/
theorem fracIn_eq_zero_of_outside {n : ℕ} {P : Property n} {G : Finset (Fn n)}
    (hOut : OutsideFamily P G) : fracIn P G = 0 := by
  unfold fracIn
  have hempty : G.filter P = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro f hf
    exact hOut f hf
  rw [hempty]
  simp

/-! ## 3. `large_gives_advantage`（核心，非空真） -/

/-- **核心引理**：`P` 大（密度 ≥ ε）且 `G` 全在 `P` 外 ⇒ 判定 `P` 的判定器
    对随机函数与对 `G` 有区分优势 ≥ ε。**不要求 `G` 有多大**。 -/
theorem large_gives_advantage {n : ℕ} {P : Property n} {G : Finset (Fn n)} {ε : ℚ}
    (hL : Large P ε) (hOut : OutsideFamily P G) :
    ε ≤ advAgainst P G := by
  unfold advAgainst
  rw [fracIn_eq_zero_of_outside hOut, sub_zero]
  exact le_trans (large_density hL) (le_abs_self _)

/-! ## 4. 同余：定义等价的 `P` 优势相同（用于把 `P` 与其判定器对接） -/

theorem density_congr {n : ℕ} {P Q : Property n} (h : ∀ f, P f ↔ Q f) :
    density P = density Q := by
  unfold density
  have hc : Nat.card {f : Fn n // P f} = Nat.card {f : Fn n // Q f} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun f => h f))
  rw [hc]

theorem fracIn_congr {n : ℕ} {P Q : Property n} (h : ∀ f, P f ↔ Q f)
    (G : Finset (Fn n)) : fracIn P G = fracIn Q G := by
  unfold fracIn
  have hf : G.filter P = G.filter Q :=
    Finset.filter_congr (fun f _ => h f)
  rw [hf]

theorem adv_congr {n : ℕ} {P Q : Property n} (h : ∀ f, P f ↔ Q f)
    (G : Finset (Fn n)) : advAgainst P G = advAgainst Q G := by
  unfold advAgainst
  rw [density_congr h, fracIn_congr h G]

/-! ## 5. PRF 假设与 `prf_kills_advantage` -/

/-- **PRF 假设（参数化效率谓词）**：每个 `PolyTime` 判定器在每层 `G` 上的优势 ≤ δ。
    ⚠️ `PolyTime` 是抽象谓词参数 —— 无法在本仓库定义成真的多项式时间（见 §7 缺口）。 -/
def PRFHyp (PolyTime : (∀ n, Fn n → Bool) → Prop)
    (G : ∀ n, Finset (Fn n)) (δ : ℚ) : Prop :=
  ∀ (D : ∀ n, Fn n → Bool), PolyTime D →
    ∀ n, advAgainst (fun f : Fn n => D n f = true) (G n) ≤ δ

/-- **`prf_kills_advantage`**：若 `P` 由某个 `PolyTime` 判定器 `D` 判定，则 PRF 假设把
    `P` 在 `G` 上的优势压到 ≤ δ。 -/
theorem prf_kills_advantage (PolyTime : (∀ n, Fn n → Bool) → Prop)
    {G : ∀ n, Finset (Fn n)} {δ : ℚ} (hPRF : PRFHyp PolyTime G δ)
    {P : ∀ n, Property n} (D : ∀ n, Fn n → Bool) (hD : PolyTime D)
    (hP : ∀ n (f : Fn n), (D n f = true ↔ P n f)) (n : ℕ) :
    advAgainst (P n) (G n) ≤ δ := by
  have h := hPRF D hD n
  rw [← adv_congr (fun f => (hP n f).symm) (G n)] at h
  exact h

/-! ## 6. `barrier_advantage`（RR 的正确形状） -/

/-- **屏障（优势版）**：`P` 大、`G` 全在 `P` 外、`P` 由 `PolyTime` 判定器判定、
    PRF 假设（优势 ≤ δ）、且 `δ < ε` ⇒ `False`。
    **不需要 `|G|` 超过任何门槛** —— 这正是修正基数版的意义。 -/
theorem barrier_advantage (PolyTime : (∀ n, Fn n → Bool) → Prop)
    {ε δ : ℚ} (hεδ : δ < ε)
    (P : ∀ n, Property n) (G : ∀ n, Finset (Fn n)) (n : ℕ)
    (hL : Large (P n) ε) (hOut : OutsideFamily (P n) (G n))
    (D : ∀ n, Fn n → Bool) (hD : PolyTime D)
    (hP : ∀ k (f : Fn k), (D k f = true ↔ P k f))
    (hPRF : PRFHyp PolyTime G δ) : False := by
  have h1 : ε ≤ advAgainst (P n) (G n) := large_gives_advantage hL hOut
  have h2 : advAgainst (P n) (G n) ≤ δ :=
    prf_kills_advantage PolyTime hPRF D hD hP n
  linarith

/-! ## 7. 缺口条目（显式、未证、命名） -/

/-- **⚠️ 缺口条目 `Gap_PolyTimeDecider`**：RR 需要 `P` 的判定器**真的**是多项式时间。
    本仓库没有可用的多项式时间图灵机复杂度 API，`PolyTime` 只能是**抽象谓词参数**，
    因此这条 Prop 在本文件内**不证、也不试图证** —— 它就是骨架与真 RR 之间的唯一缝隙。
    （`PolyTime := fun _ => True` 时它退化为「可判定」，那是削弱，不是多项式时间。） -/
def Gap_PolyTimeDecider (PolyTime : (∀ n, Fn n → Bool) → Prop)
    (P : ∀ n, Property n) : Prop :=
  ∃ dec : ∀ n, Fn n → Bool, PolyTime dec ∧ ∀ n (f : Fn n), (dec n f = true ↔ P n f)

/-! ## 8. 具体数字实例（n=2, n=3）：非空真 + 与基数版正面对比 -/

/-- `{out0 = true}` 在每层都占一半 ⇒ `Large (1/2)`（所有 `n`）。 -/
theorem out0_large (n : ℕ) : Large (fun f : Fn n => out0 f = true) (1 / 2) := by
  unfold Large
  rw [natCard_Fn]
  have hc := card_half (n := n) (fun _ => false)
  have hc' : 2 * (Nat.card {f : Fn n // f (fun _ => false) = true} : ℚ)
      = ((2 ^ (2 ^ n) : ℕ) : ℚ) := by
    exact_mod_cast hc
  change (1 / 2 : ℚ) * ((2 ^ (2 ^ n) : ℕ) : ℚ)
      ≤ (Nat.card {f : Fn n // f (fun _ => false) = true} : ℚ)
  linarith

/-- 常值 false 在 `{out0 = true}` 外。 -/
theorem constFalse_outside (n : ℕ) :
    OutsideFamily (fun f : Fn n => out0 f = true) {constFalse n} := by
  intro f hf
  simp only [Finset.mem_singleton] at hf
  subst hf
  simp [out0, constFalse]

/-- **核心引理在 n=2 的非空实例**：`G` 只有 1 个函数，优势仍 ≥ 1/2。 -/
theorem large_gives_advantage_n2 :
    (1 / 2 : ℚ) ≤ advAgainst (fun f : Fn 2 => out0 f = true) {constFalse 2} :=
  large_gives_advantage (out0_large 2) (constFalse_outside 2)

/-- **核心引理在 n=3 的非空实例**：`2^(2^3)=256`，`G` 只有 1 个，优势仍 ≥ 1/2。 -/
theorem large_gives_advantage_n3 :
    (1 / 2 : ℚ) ≤ advAgainst (fun f : Fn 3 => out0 f = true) {constFalse 3} :=
  large_gives_advantage (out0_large 3) (constFalse_outside 3)

/-- n=2 优势**精确值 = 1/2**（不是仅下界）。 -/
theorem adv_out0_constFalse_n2 :
    advAgainst (fun f : Fn 2 => out0 f = true) {constFalse 2} = 1 / 2 := by
  unfold advAgainst
  have hf : fracIn (fun f : Fn 2 => out0 f = true) {constFalse 2} = 0 :=
    fracIn_eq_zero_of_outside (constFalse_outside 2)
  rw [hf, sub_zero]
  have hpc : Nat.card {f : Fn 2 // out0 f = true} = 8 := by
    have hsum := natCard_add_compl (fun f : Fn 2 => out0 f = true)
    have hcomp : Nat.card {f : Fn 2 // ¬ (out0 f = true)} = 8 := (boundary_n2).2.1
    omega
  have hd : density (fun f : Fn 2 => out0 f = true) = 1 / 2 := by
    unfold density
    change (Nat.card {f : Fn 2 // out0 f = true} : ℚ)
        / ((2 ^ (2 ^ 2) : ℕ) : ℚ) = 1 / 2
    rw [hpc]
    norm_num
  rw [hd]
  norm_num

/-- n=3 优势**精确值 = 1/2**。 -/
theorem adv_out0_constFalse_n3 :
    advAgainst (fun f : Fn 3 => out0 f = true) {constFalse 3} = 1 / 2 := by
  unfold advAgainst
  have hf : fracIn (fun f : Fn 3 => out0 f = true) {constFalse 3} = 0 :=
    fracIn_eq_zero_of_outside (constFalse_outside 3)
  rw [hf, sub_zero]
  have hd : density (fun f : Fn 3 => out0 f = true) = 1 / 2 := by
    unfold density
    change (Nat.card {f : Fn 3 // f (fun _ => false) = true} : ℚ)
        / ((2 ^ (2 ^ 3) : ℕ) : ℚ) = 1 / 2
    have hc := card_half (n := 3) (fun _ => false)
    have hc' : 2 * (Nat.card {f : Fn 3 // f (fun _ => false) = true} : ℚ)
        = ((2 ^ (2 ^ 3) : ℕ) : ℚ) := by
      exact_mod_cast hc
    have hN : ((2 ^ (2 ^ 3) : ℕ) : ℚ) ≠ 0 := by norm_num
    field_simp
    linarith
  rw [hd]
  norm_num

/-- **正面对比**：同一个 `P`、同一个 `G = {constFalse 2}`（**仅 1 个函数**）——
    基数版第三前提 `(1-1/2)·2^(2^2) < |G|` 为**假**（`where_is_the_gap`），
    而优势版下界 `1/2 ≤ adv` 为**真**（`large_gives_advantage_n2`）。
    这就是「基数版太粗、优势版正确」的机检证据。 -/
theorem advantage_beats_cardinality :
    ¬ ((1 - (1 / 2 : ℚ)) * ((2 ^ (2 ^ 2) : ℕ) : ℚ)
        < (({constFalse 2} : Finset (Fn 2)).card : ℚ)) ∧
    (1 / 2 : ℚ) ≤ advAgainst (fun f : Fn 2 => out0 f = true) {constFalse 2} := by
  refine ⟨?_, large_gives_advantage_n2⟩
  exact where_is_the_gap (n := 2) (by norm_num) (G := {constFalse 2}) (by simp)

/-- **`barrier_advantage` 非空真**：在 n=2、`δ = 1/4`、`ε = 1/2` 下，
    除 PRF 假设外每条前提都成立；PRF 假设恰在此处失败 —— 因为实际优势 = 1/2 > 1/4。
    即：前提不是靠「P 空 / 全集」互斥而假，唯一失败的那条被具体数字钉死。 -/
theorem barrier_not_vacuous :
    (1 / 4 : ℚ) < advAgainst (fun f : Fn 2 => out0 f = true) {constFalse 2} := by
  rw [adv_out0_constFalse_n2]
  norm_num

end

end PvsNP.Advantage
