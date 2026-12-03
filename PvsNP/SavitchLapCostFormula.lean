/-
# L15b · 圈长闭式：`lapCostW = 12 + 2·(末尾连续 1)` + 14 点核对 + v₂ 关系

只新建本文件，不改任何已有文件。

## 结论（哪条是定理、哪条只是拟合，说清楚）

1. **闭式（真证，任意 `w`）**：`lapCostW (w+1) k = 12 + 2 * trailOnesW w (k/2)`
   （`lapCostW_succ`）；`w ≥ 1` 时等价地 `lapCostW w k = 12 + 2 * trailOnesW (w-1) (k/2)`
   （`lapCostW_eq`）。即「圈长 = `12` + `2`·判满扫描自环数」，自环数 = `k/2` 的末尾连续 `1`
   的个数。**注意不是卡面字面写的 `k+1` 那份**：卡面形态的反例见 §2
   （`card_formula_counter`，`w=4,k=0` 时字面式给 `16`，真圈长 `12`）。
2. **分奇偶精确形态**：`k` 偶 `lapCostW w k = 10 + 2·t(k+1)`；`k` 奇 `= 10 + 2·t(k)`。
3. **14 点核对**：L14y 记录的 14 个圈长逐个 `decide` 与公式相等
   （`measuredLaps_eq_formula`），并给两列 `#eval`；机器实测的 5 圈增量也逐点相等
   （`machine_deltas_eq`）。
4. **v₂ 关系（证了，不是拟合）**：自备 `v2`（2-adic valuation），证
   `trailOnesW w m = v2 (m+1)`（`m+1 ≤ 2^w`，`trailOnesW_eq_v2`），于是
   `lapCostW w k = 12 + 2·v2(k/2+1)`（`lapCostW_eq_v2`）——这正是 L14y 里
   「`12 + 2·v₂(⌊v/2⌋+1)`」的经验公式，现在成了定理
   （窗口条件 `k/2+1 ≤ 2^(w-1)`；越窗时 `trailOnesW` 按宽度截断，公式对截断值成立）。

数字：`(12:ℕ) ≠ 14`、`(18:ℕ) ≠ 16`。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchLapClosed

set_option linter.unusedVariables false
set_option maxRecDepth 20000

namespace PvsNP
namespace SavitchLapCostFormula

open SavitchLapGeneral SavitchCarryFold SavitchLapClosed

/-! ## §1 闭式：`lapCostW` 化成「末尾连续 `1` 的个数」 -/

/-- **闭式（任意 `w,k`，真证）**：宽 `w+1` 的圈长 = `12 + 2·t_w(k/2)`，
    `t_w` 是 `k/2` 在宽 `w` 窗口内的末尾连续 `1` 个数。 -/
theorem lapCostW_succ (w k : ℕ) :
    lapCostW (w + 1) k = 12 + 2 * trailOnesW w (k / 2) := by
  unfold lapCostW
  rw [trailOnesW_succ w k, trailOnesW_succ w (k + 1)]
  by_cases hk : k % 2 = 1
  · rw [ite_eq_left hk, ite_eq_right (by omega : ¬ (k + 1) % 2 = 1)]
    omega
  · rw [ite_eq_right hk, ite_eq_left (by omega : (k + 1) % 2 = 1)]
    have hd : (k + 1) / 2 = k / 2 := by omega
    rw [hd]
    omega

/-- **`w ≥ 1` 的闭式形态（任意 `w,k`）**。 -/
theorem lapCostW_eq (w k : ℕ) (hw : 1 ≤ w) :
    lapCostW w k = 12 + 2 * trailOnesW (w - 1) (k / 2) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  simpa using lapCostW_succ w' k

/-- **`k` 偶：只有 `k+1` 那项在动**（`t(k)=0`）。 -/
theorem lapCostW_even (w k : ℕ) (hk : k % 2 = 0) :
    lapCostW w k = 10 + 2 * trailOnesW w (k + 1) := by
  unfold lapCostW
  rw [trailOnesW_even w k hk]
  omega

/-- **`k` 奇：只有 `k` 那项在动**（`k+1` 偶，`t(k+1)=0`）。 -/
theorem lapCostW_odd (w k : ℕ) (hk : k % 2 = 1) :
    lapCostW w k = 10 + 2 * trailOnesW w k := by
  unfold lapCostW
  have hk' : (k + 1) % 2 = 0 := by omega
  rw [trailOnesW_even w (k + 1) hk']
  omega

/-! ## §2 14 个实测点逐点核对 -/

/-- L14y 记录的 14 个圈长（`v = 1..14`）。 -/
def measuredLaps : List ℕ :=
  [12, 14, 14, 12, 12, 16, 16, 12, 12, 14, 14, 12, 12, 18]

/-- **验收 2（14 点逐点相等，`decide` 全列表比）**：公式在 `v = 1..14` 上与记录逐点一致。 -/
theorem measuredLaps_eq_formula :
    (List.range 14).map (fun i => lapCostW 4 (i + 1)) = measuredLaps := by
  decide

/-- **机器实测的 5 圈增量**（`212→224→238→252→264` 的差：`12 12 14 14 12`），
    对应 `v = 0..4`，逐点相等（`decide` 真算，不拼 `lap_closed`）。 -/
theorem machine_deltas_eq :
    (List.range 5).map (fun v => lapCostW 4 v) = [12, 12, 14, 14, 12] := by
  decide

/-- 卡面字面形态 `12 + 2·(t(k+1)+1)` **不对**：`w=4,k=0` 右边 `16`，真圈长 `12`。 -/
theorem card_formula_counter :
    12 + 2 * (trailOnesW 4 (0 + 1) + 1) ≠ lapCostW 4 0 := by
  decide

-- 14 点两列：`(v, 公式, 实测记录)`
#eval (List.range 14).map (fun i => (i + 1, lapCostW 4 (i + 1), measuredLaps.getD i 0))
-- 机器 5 圈：`v = 0..4`
#eval (List.range 5).map (fun v => (v, lapCostW 4 v))

/-! ## §3 v₂ 闭式：`trailOnesW w m = v2 (m+1)` -/

/-- 2-adic valuation：`n` 能被 `2^s` 整除的最大 `s`。 -/
def v2 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 2 = 0 then v2 (n / 2) + 1 else 0
termination_by n
decreasing_by omega

theorem v2_zero : v2 0 = 0 := by
  rw [v2]
  simp

theorem v2_odd (n : ℕ) (h : n % 2 = 1) : v2 n = 0 := by
  rw [v2]
  rw [ite_eq_right (by omega : ¬ n = 0), ite_eq_right (by omega : ¬ n % 2 = 0)]

theorem v2_even (k : ℕ) (hk : 1 ≤ k) : v2 (2 * k) = v2 k + 1 := by
  have hdiv : (2 * k) / 2 = k := by
    rw [Nat.mul_comm 2 k, Nat.mul_div_cancel k (by norm_num : 0 < 2)]
  rw [v2]
  rw [ite_eq_right (by omega : ¬ 2 * k = 0), ite_eq_left (by omega : (2 * k) % 2 = 0), hdiv]

/-- **`trailOnesW` 就是 `v2`（窗口内不截断时）**：`m+1 ≤ 2^w`。 -/
theorem trailOnesW_eq_v2 (w m : ℕ) (h : m + 1 ≤ 2 ^ w) :
    trailOnesW w m = v2 (m + 1) := by
  induction w generalizing m with
  | zero =>
      have hm : m = 0 := by
        have : m + 1 ≤ 1 := by simpa using h
        omega
      subst hm
      simp [trailOnesW, v2]
  | succ w ih =>
      rw [trailOnesW_succ]
      by_cases hm : m % 2 = 1
      · rw [ite_eq_left hm]
        have hp : (2 : ℕ) ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
        have hhalf : m / 2 + 1 ≤ 2 ^ w := by omega
        rw [ih (m / 2) hhalf]
        have hm1 : m + 1 = 2 * (m / 2 + 1) := by omega
        rw [hm1, v2_even (m / 2 + 1) (by omega)]
      · rw [ite_eq_right hm]
        have hm1 : (m + 1) % 2 = 1 := by omega
        rw [v2_odd (m + 1) hm1]

/-- **验收 3（v₂ 闭式，真证）**：`lapCostW w k = 12 + 2·v2(k/2+1)`，
    条件 `k/2+1 ≤ 2^(w-1)`（窗口内不截断）。这正是 L14y 记录的
    `12 + 2·v₂(⌊v/2⌋+1)`，现在不是拟合而是定理。 -/
theorem lapCostW_eq_v2 (w k : ℕ) (hw : 1 ≤ w) (h : k / 2 + 1 ≤ 2 ^ (w - 1)) :
    lapCostW w k = 12 + 2 * v2 (k / 2 + 1) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  rw [lapCostW_succ]
  have h' : k / 2 + 1 ≤ 2 ^ w' := by simpa using h
  rw [trailOnesW_eq_v2 w' (k / 2) h']

-- 两列：`v = 0..15`，左 `lapCostW 4 v`，右 `12 + 2·v2(v/2+1)`
#eval (List.range 16).map (fun v => (lapCostW 4 v, 12 + 2 * v2 (v / 2 + 1)))
#eval (List.range 16).map (fun v => lapCostW 4 v == 12 + 2 * v2 (v / 2 + 1))

/-! ## §4 数字 -/

theorem twelve_ne_fourteen : (12 : ℕ) ≠ 14 := by norm_num

theorem eighteen_ne_sixteen : (18 : ℕ) ≠ 16 := by norm_num

/-! ## §5 公理表 -/

#print axioms lapCostW_succ
#print axioms lapCostW_eq
#print axioms lapCostW_even
#print axioms lapCostW_odd
#print axioms measuredLaps_eq_formula
#print axioms machine_deltas_eq
#print axioms card_formula_counter
#print axioms v2_zero
#print axioms v2_odd
#print axioms v2_even
#print axioms trailOnesW_eq_v2
#print axioms lapCostW_eq_v2
#print axioms twelve_ne_fourteen
#print axioms eighteen_ne_sixteen

end SavitchLapCostFormula
end PvsNP
