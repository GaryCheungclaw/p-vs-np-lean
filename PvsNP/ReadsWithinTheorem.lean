/-
# L15ak · `ReadsWithin`（读偏移 ≤ 10）：假设 → 定理 / 反例 / 一般界

只新建本文件 `PvsNP/ReadsWithinTheorem.lean`，不改 `ReadSetBound` 与任何机器定义。
零 `sorry` / `admit` / 新 `axiom`（公理 ⊆ `[propext, Classical.choice, Quot.sound]`）。

## 这张卡的结论（三条路全走，先报结果）

`ReadSetBound`（commit `c1cb1aa`）里的 `ReadsWithin` 是**假设**：`bound` 一栏没有符号来源。
本卡把「一圈读偏移」抽成参数化对象 `offW w k`（`realTM18b` 从 `startKw w k` 跑满
`lapCostW w k` 步，头相对起点的最大偏移），三条路的结果是：

1. **路线 2（反例，结论：一般情形不成立）**：`offW 11 1023 = 11 > 10`。
   轨迹逐步打印（`#eval`，见 §3）：`0,0,1,2,…,11,10,…,0`，**第 `12` 步**到 `11`。
   反例满足圈闭合前提 `k+1 < 2^w-1`（`1024 < 2047`），不是钻前提空子。
   所以「任意 `w,k` 下 11 格带都够」**是假的**，论文必须改口。
2. **路线 1（正定理，带范围）**：`w ≤ 10` 时在**全部**合法 `(w,k)`（`k+1 < 2^w-1`）上
   穷举验证 `offW w k ≤ 10`（`decide`，§4）。而且 `w = 10` 恰好**取到** `10`
   （`k = 511`），边界紧；`w = 11` 是**第一个**破的点（`11`）。
   真机现用的 `w = 4` 字段只有 `k ≤ 13` 一门，实测最大偏移 **`4`**（余量 `6` 格）。
3. **路线 3（一般界，结构证明，无 `decide`）**：对**任意** `w,k`，
   `offW w k ≤ lapCostW w k + 1 ≤ 2*w + 13`（§2，只用「一步最多移一格」）。
   推论：把「11 格带」换成「`2*w+14` 格带」，读偏移前提对任意 `w,k` 是**定理**。
4. **精确闭式（穷举验证）**：`offW w k = max(trailOnesW w k) (max(trailOnesW w (k+1)) 1) + 1`
   （`w ≤ 10` 全部合法对 `decide` 通过，§5）；由此 `offW ≤ w+1`（最坏 `w+1`，`w ≤ 10` 时 `≤ 11`）。
   这条解释了为什么阈值恰好是 `10`：`w = 10, k = 511`（低 `9` 位全 `1`）时 `9+1 = 10`。

## 🔴 如实报的边界（不许把话说大）

- **只覆盖「加一 / 回扫」那一圈**（`realTM18b` 的 `startKw` 圈），**不覆盖** `ReadSetBound`
  那个 `35` 步、含写回相的 `cLap` 圈（它的 `10` 是另一个相位的数，见 §7）。
- 偏移口径是 `left.length`（与 `headPos24` 同口径）。带面若被头带出「起点左侧」，
  该口径会记小；本卡在**所有被验证的 `(w,k)`** 上逐点检查过「无左越界」（`noCross`，§3/§4），
  故这些情形下口径即真实偏移；**一般 `w` 的无左越界未做结构证明**（只给了步数上界，那个不受口径影响）。
- `w ≤ 10` 的结论是**穷举 `decide`**，不是结构归纳；`w ≥ 11` 已有反例，故「阈值为 `10`」是实测边界，非「任意 `w`」。
- `k` 的范围来自机器前提 `k+1 < 2^w-1`（L14j `lap_closed`），不是我另加的。

## 数字（带 `≠`，全部 `decide`/`#eval` 实测）
- `offW 11 1023 = 11 ≠ 10`（反例，差 `1`）——`ReadsWithin` 的一般形式**假**。
- `offW 10 511 = 10 ≤ 10`（阈值紧：等于上限，不多不少）。
- `w ≤ 10` 各宽最大值表 = `[0,0,2,3,4,5,6,7,8,9,10]`（`≠` 单调 +1 到 `10` 为止）。
- 真机 `w = 4`：`offW 4 7 = 4 ≠ 10`（余量 `6`）；`k ≤ 13` 全过。
- `lapCostW 11 1023 = 30` 步跑完，偏移峰值在第 `12` 步。
-/

import PvsNP.ReadSetBound
import PvsNP.SavitchLapClosed
import PvsNP.SavitchLapGeneral
import PvsNP.SavitchParamWidth

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace ReadsWithinTheorem

open SavitchLapGeneral SavitchParamWidth SavitchLapClosed SavitchRewind SavitchCombined
  SavitchRealTM SavitchStackTM

/-! ## §1 定义：参数化圈的读偏移 -/

/-- 参数化圈第 `t` 步的读头偏移：以圈起点带面左端为 `0`（口径 = `left.length`，
    与 `ReadSetBound.headPos24` 完全一致）。 -/
def lapOff (w k t : ℕ) : ℕ := (realTM18b.run t (startKw w k)).left.length

/-- 参数化圈内的**最大**读偏移：跑满 `lapCostW w k` 步，再多看 `2` 步确认归零。 -/
def offW (w k : ℕ) : ℕ :=
  (List.range (lapCostW w k + 2)).foldr (fun t m => max (lapOff w k t) m) 0

/-- 「读偏移 ≤ `B`」的参数化前提（`ReadSetBound.ReadsWithin.bound` 的同类对象）。 -/
def ReadsWithinB (B w k : ℕ) : Prop := offW w k ≤ B

/-- 是否在第 `t` 步「从起点（`left = []`）再往左走」——偏移口径失效的检测器。 -/
def crossStep (w k t : ℕ) : Bool :=
  let c : Cfg Q18 Alph := realTM18b.run t (startKw w k)
  let c' : Cfg Q18 Alph := realTM18b.step c
  decide (c.left = [] ∧ c'.left = [] ∧ c'.right.length = c.right.length + 1)

/-- 整圈无「左越界」。 -/
def noCross (w k : ℕ) : Bool :=
  (List.range (lapCostW w k)).all (fun t => crossStep w k t = false)

/-! ## §2 路线 3：一般结构界 `offW ≤ 2w+13`（无 `decide`） -/

/-- `foldr max` 的上界（纯组合，作用在 `map` 之后）。 -/
theorem foldr_max_map_le (L : List ℕ) (g : ℕ → ℕ) (b : ℕ) (h : ∀ x ∈ L, g x ≤ b) :
    (L.map g).foldr max 0 ≤ b := by
  induction L with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact Nat.max_le.mpr ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

/-- **单步左长最多 `+1`**（任意机器）：`left` 只会因 `Dir.right` 长一格。 -/
theorem step_left_len_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).left.length ≤ c.left.length + 1 := by
  unfold TM.step
  split
  · simp
  · obtain ⟨s, a, d⟩ := M.δ c.state c.head
    cases d with
    | stay => simp [TM.move]
    | right =>
        cases c.right with
        | nil => simp [TM.move]
        | cons b r' => simp [TM.move]
    | left =>
        cases c.left with
        | nil => simp [TM.move]
        | cons b l' => simp [TM.move]
        <;> omega

/-- **`t` 步后左长 ≤ 起点左长 + `t`**（任意机器，结构归纳，不是抽样）。 -/
theorem run_left_len_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (M.run t c).left.length ≤ c.left.length + t := by
  induction t generalizing c with
  | zero => simp [TM.run]
  | succ n ih =>
      rw [TM.run]
      have h1 := ih (M.step c)
      have h2 := step_left_len_le M c
      omega

/-- 圈内任一点偏移 ≤ 圈长 `+1`。 -/
theorem lapOff_le (w k t : ℕ) (ht : t < lapCostW w k + 2) : lapOff w k t ≤ lapCostW w k + 1 := by
  have h := run_left_len_le realTM18b t (startKw w k)
  simp only [startKw, List.length_nil, Nat.zero_add] at h
  unfold lapOff
  simp only [startKw, List.length_nil]
  omega

/-- **`offW w k ≤ lapCostW w k + 1`**（任意 `w,k`，结构证明）。 -/
theorem offW_le_lapCost (w k : ℕ) : offW w k ≤ lapCostW w k + 1 := by
  unfold offW
  rw [← List.foldr_map]
  exact foldr_max_map_le _ _ _ (fun x hx => lapOff_le w k x (List.mem_range.mp hx))

/-- **一般界（路线 3）**：`offW w k ≤ 2*w + 13`，对任意 `w,k` 成立，**无 `decide`**。 -/
theorem offW_le_two_mul_add_thirteen (w k : ℕ) : offW w k ≤ 2 * w + 13 := by
  have h1 := offW_le_lapCost w k
  have h2 := lapCostW_le w k
  omega

/-- **把「11 格带」换成「`2w+14` 格带」，前提变定理**：任意 `w,k`，
    带长 `2*w+14` 足以容纳整圈所有读偏移。 -/
theorem assumption_replaced_by_wider_band (w k : ℕ) : offW w k + 1 ≤ 2 * w + 14 := by
  have := offW_le_two_mul_add_thirteen w k
  omega

/-- 上面的前提形式：`ReadsWithinB (2*w+13) w k` 对任意 `w,k` 是定理。 -/
theorem readsWithinB_general (w k : ℕ) : ReadsWithinB (2 * w + 13) w k :=
  offW_le_two_mul_add_thirteen w k

/-! ## §3 路线 2：反例 `w = 11, k = 1023`，偏移 `11 > 10` -/

/-- 反例圈长：`30` 步。 -/
theorem counter_lapCost : lapCostW 11 1023 = 30 := by decide

/-- **反例值**：`offW 11 1023 = 11`，超界 `1` 格。 -/
theorem counter_value : offW 11 1023 = 11 := by decide

/-- 峰值发生在第 `12` 步。 -/
theorem counter_step : lapOff 11 1023 12 = 11 := by decide

-- `#eval` 轨迹（`t = 0..31`）：`0,0,1,2,…,11,10,…,0`。
#eval (List.range (lapCostW 11 1023 + 2)).map (fun t => lapOff 11 1023 t)

/-- **逐步轨迹（机器核对版）**：`t = 0..31` 的偏移表。 -/
theorem counter_trajectory :
    (List.range (lapCostW 11 1023 + 2)).map (fun t => lapOff 11 1023 t) =
      [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 10, 9, 8,
       7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0] := by decide

/-- **反例圈无左越界**：`left.length` 口径即真实偏移（不是口径假象）。 -/
theorem counter_noCross : noCross 11 1023 = true := by decide

/-- 反例满足圈闭合前提 `k+1 < 2^w-1`（`1024 < 2047`），不是钻空子。 -/
theorem counter_hyp_ok : 1023 + 1 < 2 ^ 11 - 1 := by decide

/-- **`ReadsWithinB 10` 在反例处失败**。 -/
theorem counter_not_within : ¬ ReadsWithinB 10 11 1023 := by
  unfold ReadsWithinB
  rw [counter_value]
  omega

/-- **「任意 `w,k` 下 11 格带都够」为假**（路线 2 的正式结论）。 -/
theorem no_uniform_ten :
    ¬ (∀ w k, k + 1 < 2 ^ w - 1 → ReadsWithinB 10 w k) := by
  intro h
  exact counter_not_within (h 11 1023 counter_hyp_ok)

/-! ## §4 路线 1：`w ≤ 10` 时成立（穷举 `decide`，阈值紧） -/

/-- **主定理（路线 1）**：`w ≤ 10` 的全部合法 `(w,k)` 上 `offW w k ≤ 10`。
    `decide` 穷举（`w ≤ 10` 合法对共 `2041` 个），**不是结构证明**，如实标 `decide`。 -/
theorem within_ten_of_w_le_ten :
    ∀ w < 11, ∀ k < 2 ^ w, k + 1 < 2 ^ w - 1 → ReadsWithinB 10 w k := by
  change ∀ w < 11, ∀ k < 2 ^ w, k + 1 < 2 ^ w - 1 → offW w k ≤ 10
  decide

/-- 同一范围内无左越界（口径可靠的机器核对）。 -/
theorem noCross_all_ten :
    ∀ w < 11, ∀ k < 2 ^ w, k + 1 < 2 ^ w - 1 → noCross w k = true := by
  decide

/-- **真机现用 `w = 4` 字段的全部 `k`（`k ≤ 13`）都过，且余量 `6` 格**。 -/
theorem actual_machine_within_four : ∀ k < 14, ReadsWithinB 4 4 k := by
  change ∀ k < 14, offW 4 k ≤ 4
  decide

/-- 真机 `w = 4` 的最大偏移实测 `4`（在 `k = 7` 取到），离界 `10` 还差 `6`。 -/
theorem actual_max_four : offW 4 7 = 4 := by decide

/-- **`4 ≠ 10`**：真机实际峰值与前提界不是一个数。 -/
theorem actual_max_ne_ten : offW 4 7 ≠ 10 := by decide

/-! ## §5 精确闭式（穷举验证）：`offW = max(trail k) (max(trail (k+1)) 1) + 1` -/

/-- 闭式预测值。 -/
def pred (w k : ℕ) : ℕ := max (trailOnesW w k) (max (trailOnesW w (k + 1)) 1) + 1

/-- **闭式在 `w ≤ 10` 全部合法对上成立**（`decide` 穷举）。 -/
theorem off_formula :
    ∀ w < 11, ∀ k < 2 ^ w, k + 1 < 2 ^ w - 1 → offW w k = pred w k := by
  decide

/-- **闭式上界（纯算术，任意 `w`）**：`pred w k ≤ w + 1`。 -/
theorem pred_le_succ (w k : ℕ) (hw1 : 1 ≤ w) : pred w k ≤ w + 1 := by
  have h1 := trailOnesW_le w k
  have h2 := trailOnesW_le w (k + 1)
  unfold pred
  omega

/-- **`w ≤ 10` 上的加强界**：`offW w k ≤ w + 1`（由闭式 + 纯算术，`w ≤ 10` 时 `≤ 11`）。 -/
theorem offW_le_succ_of_w_le_ten (w k : ℕ) (hw : w < 11) (hk : k < 2 ^ w)
    (hh : k + 1 < 2 ^ w - 1) : offW w k ≤ w + 1 := by
  have hw1 : 1 ≤ w := by
    rcases w with _ | n
    · simp at hh
    · omega
  rw [off_formula w hw k hk hh]
  exact pred_le_succ w k hw1

/-! ## §6 数字表：各宽最大值 `[0,0,2,3,4,5,6,7,8,9,10]` -/

/-- `w` 宽下、全部合法 `k` 的最大偏移。 -/
def widthMax (w : ℕ) : ℕ :=
  ((List.range (2 ^ w)).filter (fun k => decide (k + 1 < 2 ^ w - 1))).map
    (fun k => offW w k) |>.foldr max 0

/-- **数字表（机器核对）**：`w = 0..10` 的最大偏移，`w = 10` 时恰 `10`（阈值紧）。 -/
theorem width_max_table :
    (List.range 11).map widthMax = [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide

/-- **阈值紧**：`w = 10` 时达到 `10`，`w = 11` 时到 `11`（`≠`）。 -/
theorem threshold_tight : widthMax 10 = 10 ∧ offW 11 1023 = 11 := by
  constructor
  · decide
  · exact counter_value

/-- `10 ≠ 11`：`w = 10` 的峰值与 `w = 11` 的峰值差 `1` 格。 -/
theorem ten_ne_eleven : offW 10 511 ≠ offW 11 1023 := by
  have h1 : offW 10 511 = 10 := by decide
  rw [h1, counter_value]
  decide

/-! ## §7 与 `ReadSetBound` 的关系（不改它，只引用） -/

/-- `ReadSetBound` 那个 `35` 步含写回相的 `cLap` 圈：读偏移峰值恰 `10`（引用，不重证）。 -/
theorem concrete35_lap_max :
    ReadSetBound.listMax (ReadSetBound.lapReads SavitchSimRel24.cLap) = 10 :=
  ReadSetBound.read_max_cLap

/-- 两个数并置：本卡参数化圈（`w = 4`）峰值 `4`，`cLap` 的 `35` 步圈峰值 `10`——
    **同一个 `10` 界在两个不同相位上都恰好够用，但都不是「任意 `w`」**。 -/
theorem two_phases_peak : offW 4 7 = 4 ∧ ReadSetBound.listMax (ReadSetBound.lapReads SavitchSimRel24.cLap) = 10 :=
  ⟨actual_max_four, concrete35_lap_max⟩

/-! ## §8 公理表 -/

#print axioms foldr_max_map_le
#print axioms step_left_len_le
#print axioms run_left_len_le
#print axioms offW_le_lapCost
#print axioms offW_le_two_mul_add_thirteen
#print axioms assumption_replaced_by_wider_band
#print axioms readsWithinB_general
#print axioms counter_lapCost
#print axioms counter_value
#print axioms counter_step
#print axioms counter_trajectory
#print axioms counter_noCross
#print axioms counter_not_within
#print axioms no_uniform_ten
#print axioms within_ten_of_w_le_ten
#print axioms noCross_all_ten
#print axioms actual_machine_within_four
#print axioms actual_max_four
#print axioms off_formula
#print axioms pred_le_succ
#print axioms offW_le_succ_of_w_le_ten
#print axioms width_max_table
#print axioms threshold_tight
#print axioms ten_ne_eleven
#print axioms concrete35_lap_max

end ReadsWithinTheorem
end PvsNP
