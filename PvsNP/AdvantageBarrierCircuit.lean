/-
  PvsNP/AdvantageBarrierCircuit.lean — §B3 构造性显式化

  上一张（`AdvantageBarrier.lean`，commit `1a5f705`）把 RR 的区分优势机制机检了，但留了一个缺口
  `Gap_PolyTimeDecider`：`PolyTime` 只是**抽象谓词参数**，本仓库没有真图灵机复杂度可表达它。

  本文件把这个缺口尽量消掉：
  1. `ttEquiv` / `truthTableFn`：把 `n` 位函数空间与真值表位向量 `Fin (2^n) → Bool` 显式同构。
  2. `DecidedByCircuitSize s P`：判定器改成**真电路**（`Circuit (2^n)`），带**规模界 `size ≤ s`**。
     这是可表达、可机检的（不是抽象谓词），比 `PolyTime` 强。
  3. `ConstructiveCircuit` + `circuit_implies_constructive`：把旧 `Constructive` 换成规模口径。
  4. `PRFExists`：**唯一的具名未证假设**（存在小电路不可区分的族 `G`），其余全证。
  5. `prf_kills_advantage_circuit` / `barrier_minimal_gap` / `no_free_lunch`：最终形状。
  6. `gap_shrunk` + n=2,3 机检实例 + `not_prfExists_out0`：缺口收缩的实证。

  缺口：`[PolyTime 抽象 + PRF 存在]`  ⇒  `[PRFExists]`（唯一假设）。

  ⚠️ 诚实条款：`PRFExists`（对真 PRF、δ<ε）在 Lean 里**不可能证明**（涉及未解问题）。
  本卡目标只是把它**隔离成唯一假设**，不假装证了它。`PRFExists` 也在 δ=1 时被证可满足
  （`prfExists_one`），故它不是伪装成假设的 `False`。

  零 sorry / 零 admit / 零新 axiom；不用 native_decide。
-/
import PvsNP.AdvantageBarrier
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

set_option linter.style.haveILetI false

namespace PvsNP.Advantage

open Classical PvsNP.NatMech
open PvsNP.Natural (Circuit)

noncomputable section

/-! ## 1. 真值表编码与小电路判定器 -/

/-- `n` 位输入空间 `(Fin n → Bool)` 与真值表位置 `Fin (2^n)` 的一个双射。 -/
def ttEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_fun]; simp)

/-- `f` 的真值表：把 `n` 位函数写成长度 `2^n` 的位向量（即电路的输入）。 -/
def truthTableFn {n : ℕ} (f : Fn n) : Fin (2 ^ n) → Bool :=
  fun j => f ((ttEquiv n).symm j)

/-- **小电路判定器**（替换旧卡的抽象 `PolyTime`）：存在一个吃真值表、吐 `Bool` 的电路 `D`，
    `size D ≤ s`，且 `D(真值表 f) = true ↔ P f`。这是可表达、可机检的「判定器」。 -/
def DecidedByCircuitSize {n : ℕ} (s : ℕ) (P : Property n) : Prop :=
  ∃ D : Circuit (2 ^ n), D.size ≤ s ∧ ∀ f : Fn n, (D.eval (truthTableFn f) = true ↔ P f)

/-- 该口径下 `P = {out0 = true}` 由 size-1 电路（直接投影真值表对应的一位）判定。 -/
theorem decidedByCircuit_out0 (n : ℕ) :
    DecidedByCircuitSize 1 (fun f : Fn n => out0 f = true) := by
  refine ⟨Circuit.var (ttEquiv n (fun _ : Fin n => false)), ?_, ?_⟩
  · simp [Circuit.size]
  · intro f
    show (truthTableFn f (ttEquiv n (fun _ : Fin n => false)) = true ↔ out0 f = true)
    unfold truthTableFn out0
    rw [Equiv.symm_apply_apply]

/-! ## 2. `Constructive` 口径换成电路规模 -/

/-- 电路规模口径的「构造性」：每层都有一个 `size ≤ s n` 的判定电路。 -/
def ConstructiveCircuit (s : ℕ → ℕ) (P : ∀ n, Property n) : Prop :=
  ∀ n, DecidedByCircuitSize (s n) (P n)

/-- 小电路判定 ⇒ 旧 `Constructive`（弱可判定）；新口径更强（多了规模界 `s n`）。 -/
theorem circuit_implies_constructive {s : ℕ → ℕ} {P : ∀ n, Property n}
    (h : ConstructiveCircuit s P) : Constructive P := by
  choose D hrest using h
  exact ⟨fun n f => (D n).eval (truthTableFn f), fun n f => (hrest n).2 f⟩

/-! ## 3. 唯一的具名未证假设 `PRFExists`，及其消灭优势 -/

/-- **`PRFExists`（唯一的未证假设）**：`G` 是伪随机族 —— 任何 `size ≤ s n` 的电路判定器，
    在「均匀随机函数」与「从 `G n` 均匀抽取」两种分布下的优势 ≤ δ。
    ⚠️ 对真的 PRF，这在 Lean 里**不可能证明**（涉及未解问题）；本卡只把它隔离成唯一假设。 -/
def PRFExists (s : ℕ → ℕ) (G : ∀ n, Finset (Fn n)) (δ : ℚ) : Prop :=
  ∀ n (D : Circuit (2 ^ n)), D.size ≤ s n →
    advAgainst (fun f : Fn n => D.eval (truthTableFn f) = true) (G n) ≤ δ

/-- **`prf_kills_advantage`（电路口径重证）**：若 `P` 由 `size ≤ s n` 的电路判定，
    则 `PRFExists` 把 `P` 在 `G` 上的优势压到 ≤ δ。 -/
theorem prf_kills_advantage_circuit (s : ℕ → ℕ) {G : ∀ n, Finset (Fn n)} {δ : ℚ}
    (hPRF : PRFExists s G δ) (n : ℕ) {P : Property n}
    (hCirc : DecidedByCircuitSize (s n) P) :
    advAgainst P (G n) ≤ δ := by
  obtain ⟨D, hsize, hdec⟩ := hCirc
  have h := hPRF n D hsize
  have heq : advAgainst (fun f : Fn n => D.eval (truthTableFn f) = true) (G n)
      = advAgainst P (G n) := adv_congr hdec (G n)
  rw [heq] at h
  exact h

/-- **`barrier_minimal_gap`（最终形状）**：大性 + `G` 全在 `P` 外 + 小电路可判 + `δ < ε`
    + （唯一假设）`PRFExists` ⇒ `False`。除 `PRFExists` 外**全部机检**。 -/
theorem barrier_minimal_gap (s : ℕ → ℕ) {G : ∀ n, Finset (Fn n)} {δ ε : ℚ}
    (hPRF : PRFExists s G δ) (hδε : δ < ε) (n : ℕ) {P : Property n}
    (hL : Large P ε) (hOut : OutsideFamily P (G n))
    (hCirc : DecidedByCircuitSize (s n) P) : False := by
  have h1 : ε ≤ advAgainst P (G n) := large_gives_advantage hL hOut
  have h2 : advAgainst P (G n) ≤ δ := prf_kills_advantage_circuit s hPRF n hCirc
  linarith

/-- **没有免费午餐**：`P` 同时「大」「`G` 在其外」「小电路可判」⇒ `PRFExists` 假。
    要绕开屏障，必须牺牲三者之一（或放弃 `δ < ε`）。 -/
theorem no_free_lunch (s : ℕ → ℕ) {G : ∀ n, Finset (Fn n)} {δ ε : ℚ}
    (hδε : δ < ε) (n : ℕ) {P : Property n}
    (hL : Large P ε) (hOut : OutsideFamily P (G n))
    (hCirc : DecidedByCircuitSize (s n) P) : ¬ PRFExists s G δ := fun hPRF =>
  barrier_minimal_gap s hPRF hδε n hL hOut hCirc

/-! ## 4. 缺口收缩的机检证据（n = 2, 3） -/

/-- **`gap_shrunk`**：旧缺口 `Gap_PolyTimeDecider`（`PolyTime` 抽象、无法表达）
    被 `DecidedByCircuitSize` 取代 —— 后者可表达、可机检。n=2,3 的实例：
    `out0 = true` 由 size-1 电路判定，且在 `{constFalse}` 上优势恰为 `1/2`。 -/
theorem gap_shrunk :
    DecidedByCircuitSize 1 (fun f : Fn 2 => out0 f = true) ∧
    DecidedByCircuitSize 1 (fun f : Fn 3 => out0 f = true) ∧
    advAgainst (fun f : Fn 2 => out0 f = true) {constFalse 2} = 1 / 2 ∧
    advAgainst (fun f : Fn 3 => out0 f = true) {constFalse 3} = 1 / 2 :=
  ⟨decidedByCircuit_out0 2, decidedByCircuit_out0 3,
   adv_out0_constFalse_n2, adv_out0_constFalse_n3⟩

/-- **`barrier_minimal_gap` 非空真**：n=2 时三条「反 PRF」前提**同时成立**
    （大性、`G={constFalse}` 全在 `P` 外、size-1 电路可判），优势恰 = 1/2。
    即前提不是靠 `P` 空/全集互斥而假；唯一可能失败的是 `PRFExists`。 -/
theorem barrier_minimal_gap_nonvacuous :
    Large (fun f : Fn 2 => out0 f = true) (1 / 2) ∧
    OutsideFamily (fun f : Fn 2 => out0 f = true) {constFalse 2} ∧
    DecidedByCircuitSize 1 (fun f : Fn 2 => out0 f = true) ∧
    advAgainst (fun f : Fn 2 => out0 f = true) {constFalse 2} = 1 / 2 :=
  ⟨out0_large 2, constFalse_outside 2, decidedByCircuit_out0 2, adv_out0_constFalse_n2⟩

/-- 常值族 `{constFalse n}` **不是** PRF：size-1 电路（投影 `out0` 位）已有优势 1/2。
    所以 `PRFExists` 在 `δ < 1/2` 下对它**假** —— 被具体数字钉死的那一条。 -/
theorem not_prfExists_out0 {δ : ℚ} (hδ : δ < 1 / 2) :
    ¬ PRFExists (fun _ => 1) (fun n => {constFalse n}) δ := by
  intro hPRF
  have h2 : advAgainst (fun f : Fn 2 => out0 f = true) {constFalse 2} ≤ δ :=
    prf_kills_advantage_circuit (fun _ => 1) hPRF 2 (decidedByCircuit_out0 2)
  rw [adv_out0_constFalse_n2] at h2
  linarith

/-! ## 5. `PRFExists` 是可满足的（不是伪装成假设的 `False`） -/

theorem density_nonneg {n : ℕ} (P : Property n) : 0 ≤ density P := by
  unfold density
  exact div_nonneg (by positivity) (by positivity)

theorem density_le_one {n : ℕ} (P : Property n) : density P ≤ 1 := by
  unfold density
  rw [div_le_one (two_pow_two_pow_pos n)]
  have h : Nat.card {f : Fn n // P f} ≤ Nat.card (Fn n) :=
    Nat.card_le_card_of_injective (fun x => x.1) (fun _ _ h => Subtype.ext h)
  calc (Nat.card {f : Fn n // P f} : ℚ) ≤ (Nat.card (Fn n) : ℚ) := by exact_mod_cast h
    _ = ((2 ^ (2 ^ n) : ℕ) : ℚ) := by rw [natCard_Fn]

theorem fracIn_nonneg {n : ℕ} (P : Property n) (G : Finset (Fn n)) : 0 ≤ fracIn P G := by
  unfold fracIn
  exact div_nonneg (by positivity) (by positivity)

theorem fracIn_le_one {n : ℕ} (P : Property n) (G : Finset (Fn n)) : fracIn P G ≤ 1 := by
  unfold fracIn
  rcases Nat.eq_zero_or_pos G.card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le G P

theorem advAgainst_le_one {n : ℕ} (P : Property n) (G : Finset (Fn n)) :
    advAgainst P G ≤ 1 := by
  unfold advAgainst
  rw [abs_le]
  constructor
  · linarith [density_nonneg P, fracIn_le_one P G]
  · linarith [density_le_one P, fracIn_nonneg P G]

/-- 优势恒 ≤ 1 ⇒ 取 `δ = 1` 时 `PRFExists` 可满足（不是 `False` 的伪装）。 -/
theorem prfExists_one (s : ℕ → ℕ) (G : ∀ n, Finset (Fn n)) : PRFExists s G 1 := by
  intro n D _
  exact advAgainst_le_one _ (G n)

end

end PvsNP.Advantage
