/-
# L10a · 空间口径修正：旧 `HSpace` 是假命题 + 修正版装配

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 口径错在哪（不是证明难）

`HSpace M n x := RunsInSpace M (spaceBudget n) x`，而 `RunsInSpace` 从 `i = 0`
（即 `M.init x` 本身）就开始要求 `space ≤ spaceBudget n`。可是 `init` 的带面就是
输入本身占的那一条：

* `Cfg.space (M.init x) = max 1 |x|`（§1 `init_space_eq`）；
* 而 `spaceBudget 1000 = 374`、`|x| = 1000` 时 `374 < 1000`，差 **626** 格。

⇒ **旧 `HSpace` 配 `NSize`（`n ≤ |x|`）在 `|x| = 1000` 时对任何机器都为假**
（§2「反例」是具体数，不是「存在」）。单带模型里输入占带面是物理事实；
Savitch 只该在输入之外多花 `O(log² n)` 的**工作空间**。

## 修正口径

`RunsInSpaceInp / HSpaceInp`：上界从 `spaceBudget n` 抬到 `|x| + spaceBudget n`
（输入 + 工作空间），这才是单带 TM 的正确口径。在此口径下：

* `hspaceInp_implies_slice_space`：`HSpaceInp + NSize ⇒ space ≤ |x|^16 + 16`（§4）；
* `space_le_init_add_rightMoves`：**无条件**（不用 `Legal`、不许左移前提）
  `(tapeRun t ms).space ≤ t.space + rightMoves ms`（§5：左移永不增空间）；
* `hspaceInp_of_layers`（主验收）：层数 ≤ `d`、每层右移 ≤ `frameWidth n`、
  `d ≤ log₂ n + 1`、起点 `space ≤ |x|` ⇒ 任意前缀的带面 ≤ `|x| + spaceBudget n`（§6）；
* 紧性：`n = 4, d = 1`、一层整帧 13 步右移 ⇒ 空间 `14 = 1 + frameWidth 4`，
  且 `14 ≠ 13`（常数 0，界可达）（§7）。
-/

import PvsNP.SavitchSpaceCount
import PvsNP.SavitchSliceGapFinal

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchHSpaceInput

open SavitchStackTM SavitchSpaceBridge SavitchGapBridge2
open SavitchSpaceCount SavitchSliceGapFinal

/-! ## §1 `init` 的带面就是 `max 1 |x|` -/

/-- `TM.run 0 c = c`（定义即 `rfl`，给反例取证用）。 -/
theorem run_zero {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 0 c = c := rfl

/-- **`init_space_eq`**：任意机器、任意输入，`Cfg.space (M.init x) = max 1 |x|`。
`init` 把整个输入摊在带上（`x = b :: bs` 时右带就是 `bs.map inp`），所以带面
至少是输入长度；空输入也占头格一格。 -/
theorem init_space_eq {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) :
    Cfg.space (M.init x) = max 1 x.length := by
  cases x with
  | nil => simp [TM.init, Cfg.space]
  | cons b bs =>
      have hmax : max 1 (bs.length + 1) = bs.length + 1 := Nat.max_eq_right (by omega)
      simp only [TM.init, Cfg.space, List.length_nil, List.length_map, List.length_cons]
      rw [hmax]
      omega

/-! ## §2 旧 `HSpace` 是假命题（具体数：374 / 1000 / 626） -/

/-- **`hspace_false_of_budget_lt`**：起点带面已经超过 `spaceBudget n`，
则 `HSpace` 必假 —— 取 `i = 0`，`run 0 = init`。 -/
theorem hspace_false_of_budget_lt {k m : ℕ} (M : TM (Fin k) (Fin m)) {n : ℕ}
    {x : List Bool} (h : spaceBudget n < Cfg.space (M.init x)) :
    ¬ HSpace M n x := by
  intro hsp
  have h0 : (M.run 0 (M.init x)).space ≤ spaceBudget n :=
    hsp 0 (Nat.zero_le _)
  rw [show M.run 0 (M.init x) = M.init x from rfl] at h0
  omega

/-- **具体反例（`|x| = 1000`）**：任意 `M : TM (Fin 1) (Fin 1)` 都不可能在
旧口径下满足 `HSpace M 1000 x`。

数：`spaceBudget 1000 = W 1000 · (3 W 1000 + 1) = 11 · 34 = 374`，
而 `Cfg.space (M.init x) = max 1 1000 = 1000`。差 **1000 − 374 = 626** 格。 -/
theorem hspace_false_len_1000 (M : TM (Fin 1) (Fin 1)) (x : List Bool)
    (hx : x.length = 1000) : ¬ HSpace M 1000 x := by
  have hsb : spaceBudget 1000 = 374 := by decide
  refine hspace_false_of_budget_lt M ?_
  rw [init_space_eq, hx, hsb]
  decide

/-- 数值自检：`374 < 1000`、差 `626`（与上面的反例同一组数）。 -/
example : spaceBudget 1000 = 374 ∧ (1000 : ℕ) - spaceBudget 1000 = 626 := by
  have hsb : spaceBudget 1000 = 374 := by decide
  rw [hsb]
  decide

/-! ## §3 修正口径：`RunsInSpaceInp` / `HSpaceInp` -/

/-- **修正口径 `RunsInSpaceInp`**：机器 `M` 从 `x` 起跑、`configCount k m (spaceBudget n)`
步内，全程带面 ≤ `|x| + spaceBudget n`（输入占的带面 + 工作空间）。 -/
def RunsInSpaceInp {k m : ℕ} (M : TM (Fin k) (Fin m)) (n : ℕ) (x : List Bool) : Prop :=
  ∀ i, i ≤ configCount k m (spaceBudget n) →
    (M.run i (M.init x)).space ≤ x.length + spaceBudget n

/-- **`HSpaceInp`**：`RunsInSpaceInp` 的同义名（只当口径用，不当证明跳板）。 -/
abbrev HSpaceInp {k m : ℕ} (M : TM (Fin k) (Fin m)) (n : ℕ) (x : List Bool) : Prop :=
  RunsInSpaceInp M n x

/-! ## §4 修正口径落进切片预算：`|x| + spaceBudget n ≤ |x|^16 + 16` -/

/-- `n ≤ 1` 时 `spaceBudget n ≤ 16`（`spaceBudget 0 = spaceBudget 1 = 14`）。 -/
theorem spaceBudget_le_16_of_le_one {n : ℕ} (hn : n ≤ 1) : spaceBudget n ≤ 16 := by
  interval_cases n <;> decide

/-- 算术核心（`L ≥ 2`）：`L + 4(L+2)² ≤ L^16 + 16`。
引擎：`L + 2 ≤ L²`（因 `(L−2)(L+1) ≥ 0`），故 `4(L+2)² ≤ 4L⁴`；
又 `4096 ≤ L^12`，故 `4L⁴ + L ≤ 4096·L⁴ ≤ L^12·L⁴ = L^16`。 -/
theorem len_add_four_sq_le_pow {L : ℕ} (hL : 2 ≤ L) :
    L + 4 * (L + 2) ^ 2 ≤ L ^ 16 + 16 := by
  have hLs : L + 2 ≤ L ^ 2 := by nlinarith
  have h1 : (L + 2) ^ 2 ≤ (L ^ 2) ^ 2 := Nat.pow_le_pow_left hLs 2
  have h2 : (L ^ 2) ^ 2 = L ^ 4 := by ring
  have hquad : 4 * (L + 2) ^ 2 ≤ 4 * L ^ 4 := by
    calc 4 * (L + 2) ^ 2 ≤ 4 * (L ^ 2) ^ 2 := Nat.mul_le_mul_left 4 h1
      _ = 4 * L ^ 4 := by rw [h2]
  have hL12 : 4096 ≤ L ^ 12 := by
    calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ L ^ 12 := Nat.pow_le_pow_left hL 12
  have hLself : L ≤ L ^ 4 := by
    have hpos : 0 < L ^ 3 := pow_pos (by omega) 3
    calc L = L * 1 := by ring
      _ ≤ L * L ^ 3 := Nat.mul_le_mul_left L hpos
      _ = L ^ 4 := by ring
  have hbig : 4 * L ^ 4 + L ≤ L ^ 16 := by
    have ha : L ≤ 4092 * L ^ 4 :=
      le_trans hLself (Nat.le_mul_of_pos_left (L ^ 4) (by norm_num))
    have hb : 4 * L ^ 4 ≤ 4096 * L ^ 4 :=
      Nat.mul_le_mul_right (L ^ 4) (by norm_num)
    calc 4 * L ^ 4 + L ≤ 4096 * L ^ 4 := by omega
      _ ≤ L ^ 12 * L ^ 4 := Nat.mul_le_mul_right (L ^ 4) hL12
      _ = L ^ 16 := by ring
  omega

/-- **`|x| + spaceBudget n ≤ |x|^16 + 16`**（前提 `n ≤ |x|`）。
`|x| ≤ 1` 直接算（`spaceBudget ≤ 16`）；`|x| ≥ 2` 用
`spaceBudget n ≤ 4 W n² ≤ 4(|x|+2)²`（`W n = log₂n + 2 ≤ n + 2 ≤ |x| + 2`）再收。 -/
theorem len_plus_spaceBudget_le_slice {n L : ℕ} (hn : n ≤ L) :
    L + spaceBudget n ≤ L ^ 16 + 16 := by
  rcases Nat.lt_or_ge L 2 with hL | hL
  · interval_cases L
    · have hn0 : n = 0 := by omega
      subst hn0
      have hsb : spaceBudget 0 = 14 := by decide
      omega
    · have hsb : spaceBudget n ≤ 16 := spaceBudget_le_16_of_le_one (by omega)
      omega
  · have hWn : W n ≤ L + 2 := by
      unfold W
      have := Nat.log2_le_self n
      omega
    have hsb : spaceBudget n ≤ 4 * (L + 2) ^ 2 := by
      have hW2 : 2 ≤ W n := by unfold W; omega
      calc spaceBudget n = W n * (3 * W n + 1) := rfl
        _ ≤ W n * (4 * W n) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * W n ^ 2 := by ring
        _ ≤ 4 * (L + 2) ^ 2 := by
            have hp := Nat.pow_le_pow_left hWn 2
            exact Nat.mul_le_mul_left 4 hp
    have harith := len_add_four_sq_le_pow hL
    omega

/-- **`hspaceInp_implies_slice_space`**：修正口径 + `NSize` ⇒ 判停预算内每步带面
不超过 `|x|^16 + 16`（`SliceGapFor` 要的预算形态）。 -/
theorem hspaceInp_implies_slice_space {k m : ℕ} (M : TM (Fin k) (Fin m)) {n : ℕ}
    {x : List Bool} (hsp : HSpaceInp M n x) (hns : NSize n x) {i : ℕ}
    (hi : i ≤ configCount k m (spaceBudget n)) :
    (M.run i (M.init x)).space ≤ x.length ^ 16 + 16 := by
  have h1 : (M.run i (M.init x)).space ≤ x.length + spaceBudget n := hsp i hi
  have h2 : x.length + spaceBudget n ≤ x.length ^ 16 + 16 :=
    len_plus_spaceBudget_le_slice hns
  omega

/-! ## §5 无条件空间账：`space ≤ 起始 + 右移数`（不用 `Legal`） -/

/-- **左移永不增空间**（无条件）：`t.left = []` 时左移是恒等，否则减一格。 -/
theorem space_tapeStep_left_le (t : Tape) : (tapeStep t .left).space ≤ t.space := by
  cases hl : t.left with
  | nil => simp [tapeStep, hl]
  | cons a rest => simp [tapeStep, hl, Tape.space]

/-- **`space_le_init_add_rightMoves`（无条件）**：`(tapeRun t ms).space ≤ t.space + rightMoves ms`。
**不加 `Legal`、不加无左移前提**：左移只会变少或不动，右移每步恰加一格，
写/停不动。 -/
theorem space_le_init_add_rightMoves (t : Tape) : ∀ ms : List Move,
    (tapeRun t ms).space ≤ t.space + rightMoves ms
  | [] => by simp [tapeRun, rightMoves]
  | m :: ms => by
      have hmain := space_le_init_add_rightMoves (tapeStep t m) ms
      cases m with
      | stay =>
          rw [space_tapeStep_stay] at hmain
          simpa [tapeRun, rightMoves] using hmain
      | write a =>
          rw [space_tapeStep_write] at hmain
          simpa [tapeRun, rightMoves] using hmain
      | right =>
          rw [space_tapeStep_right] at hmain
          simp only [tapeRun, rightMoves]
          omega
      | left =>
          have hs := space_tapeStep_left_le t
          simp only [tapeRun, rightMoves]
          omega

/-! ## §6 前缀的右移数 ≤ 全串右移数 -/

/-- 全右移串的右移数 = 长度。 -/
theorem rightMoves_replicate_right (k : ℕ) :
    rightMoves (List.replicate k Move.right) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ]
      simp [rightMoves, ih]

/-- **`rightMoves_take_le`**：前缀的右移数不超过整串的右移数。 -/
theorem rightMoves_take_le (ms : List Move) (j : ℕ) :
    rightMoves (ms.take j) ≤ rightMoves ms := by
  induction ms generalizing j with
  | nil => simp
  | cons m ms ih =>
      cases j with
      | zero => simp [rightMoves]
      | succ j =>
          cases m with
          | right =>
              simp only [List.take_succ_cons, rightMoves]
              have := ih j
              omega
          | stay => simpa [rightMoves] using ih j
          | write a => simpa [rightMoves] using ih j
          | left => simpa [rightMoves] using ih j

/-! ## §7 主验收：分层计数装配进修正口径 -/

/-- **`hspaceInp_of_layers`（主验收）**：

* `start.space ≤ |x|`（起点在输入预算内）；
* `layers.length ≤ d`（层数有界）；
* 每层右移 ≤ `frameWidth n = 3W n + 1`（一层至多整帧）；
* `d ≤ log₂ n + 1`（Savitch 深度）。

⇒ **任意前缀** `layers.flatten.take j` 执行后带面 ≤ `|x| + spaceBudget n`。
分子：`space ≤ start.space + rightMoves(take j)`（§5）`≤ |x| + rightMoves flatten`
（§6）`= |x| + Σ层右移 ≤ |x| + d·frameWidth ≤ |x| + spaceBudget n`。 -/
theorem hspaceInp_of_layers (n d : ℕ) (start : Tape) (layers : List (List Move))
    (x : List Bool)
    (hstart : start.space ≤ x.length)
    (hlen : layers.length ≤ d)
    (hframe : ∀ L ∈ layers, rightMoves L ≤ frameWidth n)
    (hd : d ≤ Nat.log2 n + 1) :
    ∀ j, j ≤ layers.flatten.length →
      (tapeRun start (layers.flatten.take j)).space ≤ x.length + spaceBudget n := by
  intro j _
  have h1 := space_le_init_add_rightMoves start (layers.flatten.take j)
  have h2 := rightMoves_take_le layers.flatten j
  have h3 : rightMoves layers.flatten = (layers.map rightMoves).sum :=
    rightMoves_flatten layers
  have h4 := sum_map_rightMoves_le layers (frameWidth n) hframe
  rw [show frameWidth n = 3 * W n + 1 from rfl] at h4
  have h5 : layers.length * (3 * W n + 1) ≤ d * (3 * W n + 1) :=
    Nat.mul_le_mul_right (3 * W n + 1) hlen
  have h6 : d * (3 * W n + 1) ≤ spaceBudget n := by
    have hb := budget_from_depth n d hd
    omega
  omega

/-! ## §8 紧性：`14 = 1 + frameWidth 4`，且 `14 ≠ 13` -/

/-- 数值：`frameWidth 4 = 3·W 4 + 1 = 3·4 + 1 = 13`。 -/
theorem frameWidth_four : frameWidth 4 = 13 := by decide

/-- **紧性证明（`≠` 证据）**：`n = 4, d = 1`、起点 `emptyTape`、一层整帧
`List.replicate 13 Move.right` ⇒ 空间恰 `14 = 1 + frameWidth 4`（常数 0 的界可达），
且 `14 ≠ 13`。 -/
theorem hspaceInp_tight_frame :
    (tapeRun emptyTape (List.flatten [List.replicate 13 Move.right])).space
        = 1 + frameWidth 4
      ∧ (14 : ℕ) ≠ 13 := by
  refine ⟨?_, by norm_num⟩
  have hflat : List.flatten [List.replicate 13 Move.right]
      = List.replicate 13 Move.right := rfl
  rw [hflat, tapeRun_replicate_right, emptyTape_space, frameWidth_four]

/-- 顺带机检：这个紧例没破主验收的界 —— `14 ≤ 4 + spaceBudget 4 = 56`。 -/
example : (tapeRun emptyTape (List.flatten [List.replicate 13 Move.right])).space
    ≤ 4 + spaceBudget 4 := by
  have h := hspaceInp_tight_frame.1
  have hsb : spaceBudget 4 = 52 := by decide
  have hfw : frameWidth 4 = 13 := frameWidth_four
  rw [h, hfw, hsb]
  norm_num

/-! ## §9 公理自检 -/

#print axioms run_zero
#print axioms init_space_eq
#print axioms hspace_false_of_budget_lt
#print axioms hspace_false_len_1000
#print axioms spaceBudget_le_16_of_le_one
#print axioms len_add_four_sq_le_pow
#print axioms len_plus_spaceBudget_le_slice
#print axioms hspaceInp_implies_slice_space
#print axioms space_tapeStep_left_le
#print axioms space_le_init_add_rightMoves
#print axioms rightMoves_take_le
#print axioms hspaceInp_of_layers
#print axioms frameWidth_four
#print axioms hspaceInp_tight_frame

end SavitchHSpaceInput
end PvsNP
