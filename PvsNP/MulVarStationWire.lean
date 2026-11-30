import PvsNP.MulVarBlockFin
import PvsNP.MulVarHorner
import PvsNP.MulStepsMono
import PvsNP.MulStepsClosed

/-!
# L179 · `mulVar` 收尾：`Station` 契约接线 + 步数多项式界

本文件只做**接线**与**代价账**，不改任何已存在 `.lean`。

## 交付

1. `station_blockSimFin_p`：`MulVarBlockFin.blockSimFin_station` 的「`p` 自由参数」形态
   （落地点钉死 `11*N n + 1`，只把 `p` 当外部参数暴露）。
2. `station_of_padded_in`：**入口带加宽**不改 `Station`（`PaddedTape` 搬运 `exit` 与 `safe`）——
   这是 `mulVar` 路线真正缺的那根线：`In = tap (bz (padCfg … N N))` 的 `Station`
   可以直接用在「只差远端空白」的入口格局上。
3. `mulVar_comp_station`：`blockSimFin` 段与任意后段 `N` 复合仍是 `Station`（`p n + 1 + q n`），
   且复合机在交接点**不停机**（`Sum.inl` vs `Sum.inr`）——「出口不停机，供上层续跑」。
4. `mvSteps` = `mulRound 0` 的一轮步数，闭式 `mulSteps a b + 4ab + 9`；
   上界 `mvSteps a b ≤ 39 * (a+1)² * (b+1)²`（**四次**，显式常数）；
   并且 **`κ(a+1)(b+1)²` 的三次界是假命题**（`cubic_bound_false`，反例 `a = 4κ+2, b = 1`）。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace MulVarStationWire

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.BlankNorm
open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape)
open PvsNP.SliceFamilyFront (Station pad_trans run_padded_safe)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-! ## 1. `Station` 契约接线 -/

/-- **`p` 自由参数形态**：落地点仍是 `11 * N n + 1`，但 `Station` 的第四参数由外部给定，
只要它逐点等于 `11 * N n + 1`。`mulVar` 路线在总装层常常需要把 `p` 当变量带下去。 -/
theorem station_blockSimFin_p (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g)
    (cIn : ℕ → Cfg Q Γ) (N : ℕ → ℕ) (Out : ℕ → Triple) (iF jF : ℕ → ℕ)
    (hN : ∀ n, 0 < N n)
    (hstart : ∀ n, (cIn n).state = M.start)
    (hhalt : ∀ n k, k < N n → ¬ M.halted (M.run k (cIn n)))
    (hacc : ∀ n, (M.run (N n) (cIn n)).state = M.accept)
    (hland : ∀ n, (blockSim M e dec).run (11 * N n)
        (bz M e (padCfg M (cIn n) (N n) (N n)))
        = bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n)))
    (hout : ∀ n, PaddedTape (Out n)
        ⟨(bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).left,
         (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).head,
         (bz M e (padCfg M (M.run (N n) (cIn n)) (iF n) (jF n))).right⟩)
    (p : ℕ → ℕ) (hp : ∀ n, p n = 11 * N n + 1) :
    Station (PvsNP.MulVarBlockFin.blockSimFin M e dec)
      (fun n => tap (bz M e (padCfg M (cIn n) (N n) (N n)))) Out p := by
  have hbase := PvsNP.MulVarBlockFin.blockSimFin_station M e dec hdec cIn N Out iF jF
    hN hstart hhalt hacc hland hout
  have hfun : (fun n => 11 * N n + 1) = p := funext fun n => (hp n).symm
  simpa [hfun] using hbase

/-- **入口带加宽不改 `Station`**：`In` 换成它的「远端空白加宽版」仍是同一条契约。
这是 `mulVar` 路线真正要的那根线（`In = tap (bz (padCfg … N N))` 的 `Station`
直接用在「只差远端空白」的入口格局上：`In'` 与 `In` 只差两头补的白格）。 -/
theorem station_of_padded_in {Q' : Type} [DecidableEq Q'] {M : TM Q' (Option Bool)}
    {In In' Out : ℕ → Triple} {p : ℕ → ℕ}
    (hpad : ∀ n, PaddedTape (In n) (In' n))
    (hM : Station M In Out p) : Station M In' Out p where
  blank_none := hM.blank_none
  exit := by
    intro n
    obtain ⟨L, a, R, hrun, hpadOut⟩ := hM.exit n
    obtain ⟨hpad', hst⟩ := PvsNP.EnumChainFull.run_padded M hM.blank_none (p n) M.start (hpad n)
    have hst' : (M.run (p n) (ofTap M.start (In' n))).state = M.accept := by
      rw [← hst, hrun]
    refine ⟨(M.run (p n) (ofTap M.start (In' n))).left,
      (M.run (p n) (ofTap M.start (In' n))).head,
      (M.run (p n) (ofTap M.start (In' n))).right, ?_, ?_⟩
    · -- 状态是 `accept`：三元组形式改写成 `⟨accept, …⟩`
      cases h : M.run (p n) (ofTap M.start (In' n)) with
      | mk s l hd r =>
          have hs : s = M.accept := by rw [h] at hst'; simpa using hst'
          subst hs
          rfl
    · -- `Out n` 的空白加宽版向「实际出口」传递：`Out n ≤ ⟨L,a,R⟩ ≤ tap 实际`
      refine PvsNP.SliceFamilyFront.pad_trans hpadOut ?_
      have h2 : tap (M.run (p n) (ofTap M.start (In n))) = ⟨L, a, R⟩ := by rw [hrun]; rfl
      rwa [h2] at hpad'
  safe := by
    intro n j hj
    exact PvsNP.SliceFamilyFront.run_padded_safe M hM.blank_none (hpad n) M.start
      (fun i hi => hM.safe n i hi) j hj

/-- **`mulVar` 段 ▸ 后段**：复合仍是 `Station`，步数 `p n + 1 + q n`。
交接点上第一段在 `Sum.inl` 半边、复合机的 accept/reject 在 `Sum.inr` 半边，
所以**出口不停机**（`Station.comp` 内部用 `comp_safe` 证的就是这件事）。 -/
theorem mulVar_comp_station {Q₂ : Type} [DecidableEq Q₂]
    {M : TM Q (Option Bool)} {N : TM Q₂ (Option Bool)}
    {In Mid Out : ℕ → Triple} {p q : ℕ → ℕ}
    (hM : Station M In Mid p) (hN : Station N Mid Out q) :
    Station (M.seq N) In Out (fun n => p n + 1 + q n) :=
  PvsNP.SliceFamilyFront.Station.comp hM hN

/-! ## 2. 步数界：`mvSteps` 与它的真实次数 -/

/-- **`mvSteps`**：`mulRound 0`（一轮 `acc := acc * b`）的精确步数。 -/
def mvSteps (a b : ℕ) : ℕ := PvsNP.MulVarRound.mulRoundSteps a b 0

/-- 闭式：`mulSteps a b + 4ab + 9`。 -/
theorem mvSteps_eq (a b : ℕ) :
    mvSteps a b = PvsNP.MulU.mulSteps a b + 4 * (a * b) + 9 := by
  simp [mvSteps, PvsNP.MulVarHorner.mulRoundSteps_eq]

/-- `mulSteps` 的四次上界（三个分支统一吃）：`≤ 26 (a+1)² (b+1)²`。 -/
theorem mulSteps_le (a b : ℕ) :
    PvsNP.MulU.mulSteps a b ≤ 26 * (a + 1) ^ 2 * (b + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos a with ha0 | ha
  · subst ha0
    rw [PvsNP.MulStepsMono.mulSteps_zero_b]
    nlinarith
  · rcases Nat.eq_zero_or_pos b with hb0 | hb
    · subst hb0
      rw [PvsNP.MulStepsMono.mulSteps_zero_a a ha]
      nlinarith
    · rw [PvsNP.MulU.mulSteps_eq a b ha hb]
      set P := (a + 1) ^ 2 * (b + 1) ^ 2 with hP
      have key : (a + 1) ^ 2 * (b + 1) ^ 2 = (a + 1) * (a + 1) * (b + 1) * (b + 1) := by ring
      have h1 : a * a * b * b ≤ P := by
        rw [hP, key, show a * a * b * b = (a * b) * (a * b) from by ring,
          show (a + 1) * (a + 1) * (b + 1) * (b + 1)
            = ((a + 1) * (b + 1)) * ((a + 1) * (b + 1)) from by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ b))
          (Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ b))
      have h2 : (a * a) * b ≤ P := by
        rw [hP, key]
        have hs : (a * a) * b ≤ (a + 1) * (a + 1) * (b + 1) := by
          have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ a))
            (Nat.le_succ b)
          calc (a * a) * b ≤ ((a + 1) * (a + 1)) * (b + 1) := h
            _ = (a + 1) * (a + 1) * (b + 1) := by ring
        have hb1 : 1 ≤ b + 1 := by omega
        calc (a * a) * b ≤ (a + 1) * (a + 1) * (b + 1) := hs
          _ = (a + 1) * (a + 1) * (b + 1) * 1 := by ring
          _ ≤ (a + 1) * (a + 1) * (b + 1) * (b + 1) := Nat.mul_le_mul_left _ hb1
      have h3 : a * (b * b) ≤ P := by
        rw [hP, key]
        have hs : a * (b * b) ≤ (a + 1) * ((b + 1) * (b + 1)) :=
          Nat.mul_le_mul (Nat.le_succ a) (Nat.mul_le_mul (Nat.le_succ b) (Nat.le_succ b))
        have ha1 : 1 ≤ a + 1 := by omega
        calc a * (b * b) ≤ (a + 1) * ((b + 1) * (b + 1)) := hs
          _ = (a + 1) * ((b + 1) * (b + 1)) * 1 := by ring
          _ ≤ (a + 1) * ((b + 1) * (b + 1)) * (a + 1) := Nat.mul_le_mul_left _ ha1
          _ = (a + 1) * (a + 1) * (b + 1) * (b + 1) := by ring
      have h4 : a * b ≤ P := by
        rw [hP, key]
        have hs : a * b ≤ (a + 1) * (b + 1) := Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ b)
        have ha1 : 1 ≤ a + 1 := by omega
        have hb1 : 1 ≤ b + 1 := by omega
        calc a * b ≤ (a + 1) * (b + 1) := hs
          _ = (a + 1) * (b + 1) * 1 := by ring
          _ ≤ (a + 1) * (b + 1) * ((a + 1) * (b + 1)) :=
              Nat.mul_le_mul_left _ (by nlinarith)
          _ = (a + 1) * (a + 1) * (b + 1) * (b + 1) := by ring
      have h5 : a ≤ P := by
        rw [hP]
        have hb1 : 1 ≤ (b + 1) ^ 2 := by nlinarith
        have ha1 : a ≤ (a + 1) ^ 2 := by nlinarith
        calc a ≤ (a + 1) ^ 2 := ha1
          _ = (a + 1) ^ 2 * 1 := by ring
          _ ≤ (a + 1) ^ 2 * (b + 1) ^ 2 := Nat.mul_le_mul_left _ hb1
      have h6 : b ≤ P := by
        rw [hP]
        have ha1 : 1 ≤ (a + 1) ^ 2 := by nlinarith
        have hb1 : b ≤ (b + 1) ^ 2 := by nlinarith
        calc b ≤ (b + 1) ^ 2 := hb1
          _ = 1 * (b + 1) ^ 2 := by ring
          _ ≤ (a + 1) ^ 2 * (b + 1) ^ 2 := Nat.mul_le_mul_right _ ha1
      have h7 : 1 ≤ P := by
        rw [hP]
        have ha1 : 1 ≤ (a + 1) ^ 2 := by nlinarith
        have hb1 : 1 ≤ (b + 1) ^ 2 := by nlinarith
        nlinarith
      linarith [h1, h2, h3, h4, h5, h6, h7]

/-- **`mvSteps` 的四次上界**（显式常数 `39`）：`≤ 39 (a+1)² (b+1)²`。 -/
theorem mvSteps_le (a b : ℕ) :
    mvSteps a b ≤ 39 * (a + 1) ^ 2 * (b + 1) ^ 2 := by
  rw [mvSteps_eq]
  have hm := mulSteps_le a b
  have h4 : 4 * (a * b) ≤ 4 * ((a + 1) ^ 2 * (b + 1) ^ 2) := by
    have : a * b ≤ (a + 1) ^ 2 * (b + 1) ^ 2 := by nlinarith
    omega
  have h9 : 9 ≤ 9 * ((a + 1) ^ 2 * (b + 1) ^ 2) := by
    have : (1:ℕ) ≤ (a + 1) ^ 2 * (b + 1) ^ 2 := by nlinarith
    omega
  nlinarith [hm, h4, h9]

/-- **三次界是假命题**：不存在常数 `κ` 使 `mvSteps a b ≤ κ (a+1)(b+1)²` 对所有 `a b` 成立。
反例族：`a = 4κ+2`、`b = 1`（`mvSteps (4κ+2) 1 = 48κ² + 116κ + 65 > 16κ² + 12κ`）。 -/
theorem cubic_bound_false :
    ¬ ∃ κ : ℕ, ∀ a b : ℕ, mvSteps a b ≤ κ * (a + 1) * (b + 1) ^ 2 := by
  rintro ⟨κ, hκ⟩
  have ha : 1 ≤ 4 * κ + 2 := by omega
  have h := hκ (4 * κ + 2) 1
  rw [mvSteps_eq, PvsNP.MulU.mulSteps_eq (4 * κ + 2) 1 ha (by norm_num)] at h
  nlinarith [h]

/-! ## 3. 摘要 -/

/-- 一次核对：`mvSteps 2 3 = mulSteps 2 3 + 24 + 9`（吃闭式）。 -/
theorem mvSteps_two_three :
    mvSteps 2 3 = PvsNP.MulU.mulSteps 2 3 + 4 * (2 * 3) + 9 :=
  mvSteps_eq 2 3

end MulVarStationWire
end PvsNP
