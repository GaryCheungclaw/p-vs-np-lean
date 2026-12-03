/-
# L15aa · 任意块宽 `w` 的天花板：`2^w − 1`，进位链到顶必丢最高位

只新建本文件 `PvsNP/BlockCeiling.lean`，不改任何已有文件
（`Round15Stuck.lean` / `BlockWrapMachine.lean` / `BlockWrap.lean` 一个字节都不动）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡做了什么

L15y 把「`w = 4` 卡在第 15 圈」查清了，但把「一般端圈失败」标成**显式假设**
（`stuck_if` 的 `hcap : ¬ LapCloseable w (2^w − 1)` 是参数，不是定理），只 `decide`
了 `w = 4 / 5`。本卡把那条假设换成**定理**，并且是机器级的：

1. **`ceiling_carry`（验收 1，纯算术）**：只要字段读数已经是满值 `2^w − 1`，
   `+1` 之后进位链走完整个 `w` 位、把最高位冲出字段——低位归零
   （`(k+1) % 2^w = 0`），进位输出恰好 `+1`（`(k+1) / 2^w = k / 2^w + 1`）。
   没有引任何机器，只用 `Nat` 的 `mod` / `div`。
2. **`field_ceiling`（验收 2，字段版）**：`k ≥ 2^w` 时，`w` 位字段读出的**永远不是**
   `k`，而是 `k % 2^w`（带面一遍扫清、任意尾巴）。与 L15n 的 `wrap` 版的对应写在
   `fieldVal_eq_wrap`（同一个函数，`rfl` 级相等），所以「字段版 ⇔ `wrap` 版」不是类比，
   是同一个命题的两个写法。
3. **`end_lap_fails_general`（验收 3，本卡核心）**：`w ≥ 1` 时
   `¬ LapCloseable w (2^w − 1)`——**对所有 `w` 真证，不是 `decide` 两个点**。
   机器级理由（`run_top_lap_rej`）：满值圈的字段全是 `1`，进位机 `129` 把 `w` 个 `1`
   逐位翻成 `0` 之后**撞空白**（没有 `z0` 收官），一步落进拒相 `132` 自环，
   `lapCostW` 步后状态还是 `132 ≠ 127`，所以常圈等式必然失败。
4. **`top_read_general` + 端点交账（验收 4）**：满值圈起点读回 `some (2^w − 1)`，
   `2^w` 的字段读回 `some 0`（不是 `2^w`）；并且一般 `w` 的端点交账
   （`handoff_general` / `top_handoff_read`）：从 `k = 2^w − 2` 出发 `w + 8` 步落到
   `116`、字段已经是 `2^w − 1`——`w = 5` 就是 L15y 的 `13` 步 / 读回 `31`。
5. **特化对账（验收 5）**：`w = 4 → 15`、`w = 5 → 31`、`w = 6 → 63`，
   `15 ≠ 31`、`31 ≠ 63`、`15 ≠ 63`；`w = 4 / 5` 的实例与 L15y 的 `cap_fails_w4` /
   `cap_fails_w5` 是同一句话的两个证（本卡走一般定理），`w = 6` 是新的（L15y 没有）。
6. **`#eval`（验收 6）**：`w = 6` 真跑 63 圈（`k = 0..62` 前缀账）再到端点交账，
   打印块读数与 `wrap 6 k` 逐项一致、交账读 `63`。

## 边界（如实，不糊）

- 第 3 条证的是**顶圈**（`k = 2^w − 1`，字段全 `1`）**不闭合**；端点圈
  （`k = 2^w − 2`）不闭合的**一般版**仍没证（本卡只证它**交账到 `116` 并读对**，
  没证「`lapCostW` 步后回不到 `127`」——那需要 `116 → 110` 之后主表的后续轨迹，
  库里没有一般 `w` 的）。L15y 的 `penultimate_laps_fail` 仍是 `w = 4/5` 的 `decide`。
- `realTM24`（L15y 的 4 位硬连线整机）没有 `w` 参数，本卡全部落在 `realTM18b`
  这条**有 `w` 参数**的机器上，不假装 `realTM24` 已参数化。
-/

import PvsNP.Round15Stuck

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace BlockCeiling

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchParamWidth
  SavitchLapGeneral SavitchCombined SavitchRewind SavitchLapClosed SavitchLapSymbolic
  SavitchCarryFold SavitchRewindFold SavitchFullLedger SavitchLapEdge
  SavitchCounterAudit Round15Stuck


/-! ## §1 进位链到顶：`k % 2^w = 2^w − 1` 时加一必溢出（验收 1，纯算术） -/

/-- **`ceiling_carry`（验收 1）**：字段满值时加一，进位链走完 `w` 位、最高位被冲出
    字段——低位归零、进位输出 `+1`。纯 `Nat` 算术，不引机器。 -/
theorem ceiling_carry (w k : ℕ) (hk : k % 2 ^ w = 2 ^ w - 1) :
    (k + 1) % 2 ^ w = 0 ∧ (k + 1) / 2 ^ w = k / 2 ^ w + 1 := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hdec : k = k % 2 ^ w + 2 ^ w * (k / 2 ^ w) := (Nat.mod_add_div k (2 ^ w)).symm
  have hA : k % 2 ^ w + 1 = 2 ^ w := by
    rw [hk]; exact Nat.sub_one_add_one (Nat.ne_of_gt hpos)
  have hk1 : k + 1 = 2 ^ w * (k / 2 ^ w) + 2 ^ w := by
    calc k + 1 = (k % 2 ^ w + 2 ^ w * (k / 2 ^ w)) + 1 := by
          conv_lhs => rw [hdec]
      _ = (k % 2 ^ w + 1) + 2 ^ w * (k / 2 ^ w) := by ring
      _ = 2 ^ w + 2 ^ w * (k / 2 ^ w) := by rw [hA]
      _ = 2 ^ w * (k / 2 ^ w) + 2 ^ w := by ring
  constructor
  · rw [hk1, Nat.mul_add_mod, Nat.mod_self]
  · rw [hk1, Nat.mul_add_div hpos, Nat.div_self hpos]

/-- **`wrap_carry_top`**：字段满值时加一，`wrap` 读数归零，且它**不是** `k + 1`
    （`k + 1 ≥ 2^w > 0`，信息已丢）。 -/
theorem wrap_carry_top (w k : ℕ) (hk : k % 2 ^ w = 2 ^ w - 1) :
    BlockWrap.wrap w (k + 1) = 0 ∧ BlockWrap.wrap w (k + 1) ≠ k + 1 := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hdec : k % 2 ^ w ≤ k := Nat.mod_le k (2 ^ w)
  obtain ⟨hmod, -⟩ := ceiling_carry w k hk
  refine ⟨hmod, ?_⟩
  unfold BlockWrap.wrap
  rw [hmod]
  have hk1 : 2 ^ w ≤ k + 1 := by
    rw [hk] at hdec; omega
  omega

/-- **`wrap_at_cap_general`**：第 `2^w` 圈写回 `w` 位字段读回 `0`，而 `2^w` 本身不是 `0`。 -/
theorem wrap_at_cap_general (w : ℕ) (hw : 0 < w) :
    BlockWrap.wrap w (2 ^ w) = 0 ∧ BlockWrap.wrap w (2 ^ w) ≠ 2 ^ w :=
  ⟨BlockWrap.wrap_at_cap w hw, by
    rw [BlockWrap.wrap_at_cap w hw]
    exact (Nat.two_pow_pos w).ne'.symm⟩

/-! ## §2 字段版天花板：`k ≥ 2^w` 时读出的不是 `k`（验收 2） -/

/-- 字段读数：`w` 位字段解码出来的值。与 `BlockWrap.wrap` 是**同一个函数**
    （下面的 `fieldVal_eq_wrap` 是 `rfl`），这里只为叙述方便另起名字。 -/
def fieldVal (w k : ℕ) : ℕ := k % 2 ^ w

/-- **与 `wrap` 的对应**：`fieldVal w k = BlockWrap.wrap w k`，逐字相等（`rfl`）。 -/
theorem fieldVal_eq_wrap (w k : ℕ) : fieldVal w k = BlockWrap.wrap w k := rfl

/-- **带面读数 = 字段读数**（解码即取模，任意 `k`、任意尾巴）。 -/
theorem field_read (w k : ℕ) (rest : List Alph) :
    readScratchW (scratchW w k ++ rest) w = some (fieldVal w k) :=
  BlockWrapMachine.readout_of_block w k rest

/-- **`field_ceiling`（验收 2）**：`k ≥ 2^w` 时，`w` 位字段的读数 = `k % 2^w`，
    且它 **≠ `k`**——字段装不下 `k`，这条对任意 `w` 成立（`fieldVal_eq_wrap`
    把它与 L15n 的 `wrap` 版接成同一句话）。 -/
theorem field_ceiling (w k : ℕ) (hk : 2 ^ w ≤ k) (rest : List Alph) :
    readScratchW (scratchW w k ++ rest) w = some (k % 2 ^ w) ∧ k % 2 ^ w ≠ k := by
  refine ⟨field_read w k rest, ?_⟩
  intro h
  have hlt : k % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  omega

/-- 满值在字段内：`2^w − 1 < 2^w`，所以满值读回自己（不丢）。 -/
theorem full_in_field (w : ℕ) : BlockWrap.wrap w (2 ^ w - 1) = 2 ^ w - 1 := by
  unfold BlockWrap.wrap
  exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; omega)

/-! ## §2b 满值字段的「全 `1`」算术：`(2^w − 1) / 2^i` 的第 `i` 位恒为 `1` -/

/-- 谓词在整个表上都真时，`takeWhile` 不截断。 -/
theorem takeWhile_all : ∀ (l : List ℕ) (p : ℕ → Bool),
    (∀ a ∈ l, p a = true) → l.takeWhile p = l
  | [], _, _ => rfl
  | a :: t, p, h => by
      rw [List.takeWhile_cons, h a (by simp)]
      simp [takeWhile_all t p (fun b hb => h b (by simp [hb]))]

/-- `(m * 2 - 1) / 2 = m - 1`（`m > 0`）：最低位是 `1` 时右移一格就少一位。 -/
theorem mul_two_sub_one_div_two (m : ℕ) (hm : 0 < m) : (m * 2 - 1) / 2 = m - 1 := by
  have h : m * 2 - 1 = 2 * (m - 1) + 1 := by omega
  rw [h, Nat.mul_add_div (by norm_num : (0 : ℕ) < 2),
    Nat.div_eq_of_lt (by norm_num : (1 : ℕ) < 2), Nat.add_zero]

/-- `(2^w − 1) / 2^i = 2^(w−i) − 1`（`i ≤ w`）。 -/
theorem div_two_pow_top (w : ℕ) : ∀ i ≤ w, (2 ^ w - 1) / 2 ^ i = 2 ^ (w - i) - 1
  | 0, _ => by simp
  | i + 1, h => by
      have hi : i ≤ w := by omega
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, div_two_pow_top w i hi]
      obtain ⟨m, hm⟩ : ∃ m, w - i = m + 1 := ⟨w - i - 1, by omega⟩
      rw [hm, Nat.pow_succ, mul_two_sub_one_div_two (2 ^ m) (Nat.two_pow_pos m),
        show w - (i + 1) = m from by omega]

/-- 满值的第 `i` 位（`i < w`）恒为 `1`。 -/
theorem top_bit_one (w i : ℕ) (hi : i < w) : (2 ^ w - 1) / 2 ^ i % 2 = 1 := by
  rw [div_two_pow_top w i (by omega)]
  obtain ⟨m, hm⟩ : ∃ m, w - i = m + 1 := ⟨w - i - 1, by omega⟩
  rw [hm, Nat.pow_succ]
  have h : 2 ^ m * 2 - 1 = 1 + 2 * (2 ^ m - 1) := by
    have := Nat.two_pow_pos m; omega
  rw [h, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by norm_num : (1 : ℕ) < 2)]

/-- **满值的连续 `1` 个数就是 `w`**（`w` 位全 `1`，一位不少）。 -/
theorem trailOnesW_top (w : ℕ) : trailOnesW w (2 ^ w - 1) = w := by
  unfold SavitchLapGeneral.trailOnesW
  have h : (List.range w).takeWhile
      (fun i => ((2 ^ w - 1) / 2 ^ i) % 2 == 1) = List.range w := by
    apply takeWhile_all
    intro i hi
    rw [List.mem_range] at hi
    simp [top_bit_one w i hi]
  rw [h, List.length_range]

/-! ## §3 满值字段全 `1`（为顶圈轨迹备料） -/

/-- **满值的 `w` 位编码每位都是 `1`**。 -/
theorem wField_top (w : ℕ) : wField w (2 ^ w - 1) = List.replicate w SG.z1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
      rw [SavitchWField.wField_succ]
      have hsplit : 2 ^ (w + 1) - 1 = 2 * (2 ^ w - 1) + 1 := by
        have hpos := Nat.two_pow_pos w
        rw [Nat.pow_succ]; omega
      have hbit : bitAt (2 ^ (w + 1) - 1) 0 = SG.z1 := by
        unfold bitAt
        rw [show (2 : ℕ) ^ 0 = 1 from rfl, Nat.div_one, hsplit, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by norm_num : (1 : ℕ) < 2)]
        simp
      have hdiv : (2 ^ (w + 1) - 1) / 2 = 2 ^ w - 1 := by
        rw [hsplit, Nat.mul_add_div (by norm_num : (0 : ℕ) < 2),
          Nat.div_eq_of_lt (by norm_num : (1 : ℕ) < 2), Nat.add_zero]
      rw [hbit, hdiv, ih, List.replicate_succ]

/-- 带面版本：满值字段就是 `w` 个 `z1`。 -/
theorem scratchW_top (w : ℕ) :
    scratchW w (2 ^ w - 1) = List.replicate w (symOf SG.z1) := by
  unfold scratchW
  rw [wField_top, List.map_replicate]

/-! ## §4 顶圈真迹：全 `1` 字段加一 → 进位走到底 → 落拒相 `132` -/

/-- `129` 撞空白：字段已被全部翻成 `0`、没有 `z0` 收官——一步落拒相 `132`。 -/
theorem step_cfg129_blank (l r : List Alph) :
    realTM18b.step ⟨z129, l, blankA, r⟩ = ⟨z132, l, blankA, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg129_not_halted l blankA r)]
  simp only [realTM18b]
  rw [show delta18b z129 blankA = (z132, blankA, Dir.stay) from by
    rw [delta18b_z129]
    simp [show (blankA = symOf SG.z1) = False from by decide,
      show (blankA = symOf SG.z0) = False from by decide]]
  simp [TM.move]

/-- 拒相 `132` 自环：一步之后逐字不动（停机与否都成立）。 -/
theorem step_cfg132 (l : List Alph) (a : Alph) (r : List Alph) :
    realTM18b.step ⟨z132, l, a, r⟩ = ⟨z132, l, a, r⟩ := by
  by_cases h : realTM18b.halted ⟨z132, l, a, r⟩
  · rw [TM.step_of_halted realTM18b h]
  · unfold TM.step
    rw [ite_eq_right h]
    simp only [realTM18b]
    rw [show delta18b z132 a = (z132, a, Dir.stay) from by
      rw [delta18b_below z132 (by decide) a]; exact delta18_z132 a]
    simp [TM.move]

/-- 拒相上跑任意多步都不动。 -/
theorem run_cfg132_stable : ∀ (m : ℕ) (l : List Alph) (a : Alph) (r : List Alph),
    realTM18b.run m ⟨z132, l, a, r⟩ = ⟨z132, l, a, r⟩
  | 0, _, _, _ => rfl
  | m + 1, l, a, r => by
      rw [TM.run_add realTM18b m 1, run_cfg132_stable m l a r]
      exact step_cfg132 l a r

/-- `129` 穿过 `j` 个 `z1` 而其后**没有** `z0`：恰 `j` 步后头落空白、右带清空。 -/
theorem carry_ones_blank (l : List Alph) (j : ℕ) :
    realTM18b.run j
        ⟨z129, l, (List.replicate j (symOf SG.z1)).headD blankA,
          (List.replicate j (symOf SG.z1)).tail⟩
      = ⟨z129, List.replicate j (symOf SG.z0) ++ l, blankA, []⟩ := by
  cases j with
  | zero => rfl
  | succ j =>
      have hcfg : (⟨z129, l, (List.replicate (j + 1) (symOf SG.z1)).headD blankA,
          (List.replicate (j + 1) (symOf SG.z1)).tail⟩ : Cfg Q18 Alph)
          = SavitchCarryFold.carryCfg l (j + 1) [] := by
        simp [SavitchCarryFold.carryCfg, List.replicate_succ]
      rw [hcfg, SavitchCarryFold.carry_fold l [] (j + 1)]
      simp

/-- **`run_top_lap_rej`（顶圈真迹，一般 `w`）**：从满值圈起点 `2^w − 1` 出发，
    `3 + w` 步后落进拒相 `132`（进位链走完整字段、无 `z0` 收官）。 -/
theorem run_top_lap_rej (w : ℕ) (hw : 0 < w) :
    realTM18b.run (3 + w) (startKw w (2 ^ w - 1))
      = ⟨z132, List.replicate w (symOf SG.z0) ++ [blankA], blankA, []⟩ := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  -- 段 1：入口 2 步（`127 → 128 → 129`），头落字段首格（`z1`）
  have h1 : realTM18b.run 2 (startKw (w' + 1) (2 ^ (w' + 1) - 1))
      = ⟨z129, [blankA], symOf SG.z1, List.replicate w' (symOf SG.z1)⟩ := by
    have hcons : scratchW (w' + 1) (2 ^ (w' + 1) - 1)
        = symOf SG.z1 :: List.replicate w' (symOf SG.z1) := by
      rw [scratchW_top, List.replicate_succ]
    exact SavitchLapSymbolic.run2_startKw_cons _ _ _ _ hcons
  -- 段 2：`129` 吃第一个 `z1`（1 步）
  have h2 : realTM18b.run 1 ⟨z129, [blankA], symOf SG.z1, List.replicate w' (symOf SG.z1)⟩
      = ⟨z129, symOf SG.z0 :: [blankA],
          (List.replicate w' (symOf SG.z1)).headD blankA,
          (List.replicate w' (symOf SG.z1)).tail⟩ := by
    show realTM18b.step ⟨z129, [blankA], symOf SG.z1, List.replicate w' (symOf SG.z1)⟩ = _
    exact SavitchCarryFold.step_cfg129 [blankA] (List.replicate w' (symOf SG.z1))
  -- 段 3：`129` 穿过剩下 `w'` 个 `z1`（`w'` 步），头落空白
  have h3 : realTM18b.run w'
      ⟨z129, symOf SG.z0 :: [blankA],
        (List.replicate w' (symOf SG.z1)).headD blankA,
        (List.replicate w' (symOf SG.z1)).tail⟩
      = ⟨z129, List.replicate w' (symOf SG.z0) ++ symOf SG.z0 :: [blankA], blankA, []⟩ :=
    carry_ones_blank (symOf SG.z0 :: [blankA]) w'
  -- 段 4：`129` 撞空白（1 步）→ 拒相 `132`
  have h4 : realTM18b.run 1
      ⟨z129, List.replicate w' (symOf SG.z0) ++ symOf SG.z0 :: [blankA], blankA, []⟩
      = ⟨z132, List.replicate w' (symOf SG.z0) ++ symOf SG.z0 :: [blankA], blankA, []⟩ := by
    show realTM18b.step ⟨z129, List.replicate w' (symOf SG.z0) ++ symOf SG.z0 :: [blankA],
        blankA, []⟩ = _
    exact step_cfg129_blank _ []
  -- 串起来：`2 + 1 + w' + 1 = 3 + (w' + 1)`
  have hchain : realTM18b.run (2 + 1 + w' + 1) (startKw (w' + 1) (2 ^ (w' + 1) - 1))
      = ⟨z132, List.replicate w' (symOf SG.z0) ++ symOf SG.z0 :: [blankA], blankA, []⟩ := by
    rw [TM.run_add realTM18b (2 + 1 + w') 1, TM.run_add realTM18b (2 + 1) w', TM.run_add realTM18b 2 1, h1, h2, h3, h4]
  have harith : 2 + 1 + w' + 1 = 3 + (w' + 1) := by omega
  have hlist : List.replicate w' (symOf SG.z0) ++ symOf SG.z0 :: [blankA]
      = List.replicate (w' + 1) (symOf SG.z0) ++ [blankA] := by
    rw [List.replicate_succ']
    simp [List.append_assoc]
  rw [← harith, hchain, hlist]

/-- **`end_lap_fails_general`（验收 3，核心）**：`w ≥ 1` 时第 `2^w − 1` 圈的常圈等式
    **必然失败**——顶圈落拒相 `132` 自环，`lapCostW` 步后状态是 `132`，不是 `127`。
    这就是 L15y 文件头那条显式假设，本卡把它证成定理。 -/
theorem end_lap_fails_general (w : ℕ) (hw : 0 < w) :
    ¬ LapCloseable w (2 ^ w - 1) := by
  intro h
  have hle : 3 + w ≤ lapCostW w (2 ^ w - 1) := by
    unfold SavitchLapGeneral.lapCostW
    rw [trailOnesW_top w]
    omega
  obtain ⟨m, hm⟩ : ∃ m, lapCostW w (2 ^ w - 1) = (3 + w) + m :=
    ⟨lapCostW w (2 ^ w - 1) - (3 + w), by omega⟩
  have hrun : realTM18b.run (lapCostW w (2 ^ w - 1)) (startKw w (2 ^ w - 1))
      = ⟨z132, List.replicate w (symOf SG.z0) ++ [blankA], blankA, []⟩ := by
    rw [hm, TM.run_add realTM18b (3 + w) m, run_top_lap_rej w hw, run_cfg132_stable m]
  rw [show LapCloseable w (2 ^ w - 1)
      = (realTM18b.run (lapCostW w (2 ^ w - 1)) (startKw w (2 ^ w - 1))
          = startKw w (2 ^ w - 1 + 1)) from rfl] at h
  rw [show 2 ^ w - 1 + 1 = 2 ^ w from by have := Nat.two_pow_pos w; omega] at h
  rw [hrun] at h
  have hstate := congrArg (fun c : Cfg Q18 Alph => c.state.val) h
  simp [startKw, z132, z127] at hstate

/-! ## §5 读数：满值读得对、`2^w` 读成 `0`（验收 4 的读数部分） -/

/-- **`top_read_general`（验收 4）**：满值圈起点读回 `some (2^w − 1)`；
    `2^w` 的字段读回 `some 0`（**不是** `2^w`）——读数本身没坏，坏的是下一圈装不下。 -/
theorem top_read_general (w : ℕ) (hw : 0 < w) :
    readScratchW ((PvsNP.tapeOf (startKw w (2 ^ w - 1))).drop 1) w = some (2 ^ w - 1)
      ∧ readScratchW ((PvsNP.tapeOf (startKw w (2 ^ w))).drop 1) w = some 0 := by
  have hsat := BlockWrapMachine.machine_not_saturating w hw []
  refine ⟨?_, ?_⟩
  · rw [startKw_tape]; simpa using hsat.1
  · rw [startKw_tape]; simpa using hsat.2

/-- `2^w − 1` 与 `2^w` 是两个不同的数（满值 ≠ 天花板外一格）。 -/
theorem cap_ne_cap_succ (w : ℕ) (hw : 0 < w) : 2 ^ w - 1 ≠ 2 ^ w := by
  have := Nat.two_pow_pos w; omega

/-! ## §6 端点交账（一般 `w`）：`w + 8` 步落到 `116`，字段已是 `2^w − 1` -/

/-- `2^w − 2` 的 `w` 位编码：低位 `0`，其余 `w − 1` 位全 `1`。 -/
theorem scratchW_penultimate (w : ℕ) :
    scratchW (w + 1) (2 ^ (w + 1) - 2) = symOf SG.z0 :: List.replicate w (symOf SG.z1) := by
  have hsplit : 2 ^ (w + 1) - 2 = 2 * (2 ^ w - 1) := by
    have hpos := Nat.two_pow_pos w
    rw [Nat.pow_succ]; omega
  have hbit : bitAt (2 ^ (w + 1) - 2) 0 = SG.z0 := by
    unfold bitAt
    rw [show (2 : ℕ) ^ 0 = 1 from rfl, Nat.div_one, hsplit, Nat.mul_mod_right]
    simp
  have hdiv : (2 ^ (w + 1) - 2) / 2 = 2 ^ w - 1 := by
    rw [hsplit, Nat.mul_div_right _ (by norm_num : (0 : ℕ) < 2)]
  unfold scratchW
  rw [SavitchWField.wField_succ, hbit, hdiv, wField_top, List.map_cons, List.map_replicate]

/-- **`handoff_general`（端点交账，一般 `w`）**：从 `k = 2^w − 2` 的圈起点出发，
    `w + 8` 步后落 `116`，左带 = `z1^w ++ [blankA]`——`w = 5` 就是 L15y 的
    `13` 步（`lap_edge_w5_run` / `w5_top_state`）。 -/
theorem handoff_general (w : ℕ) (hw : 0 < w) :
    realTM18b.run (w + 8) (startKw w (2 ^ w - 2))
      = ⟨z116, List.replicate w (symOf SG.z1) ++ [blankA], blankA, []⟩ := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hcons := scratchW_penultimate w'
  -- 入口 2 步
  have e1 : realTM18b.run 2 (startKw (w' + 1) (2 ^ (w' + 1) - 2))
      = ⟨z129, [blankA], symOf SG.z0, List.replicate w' (symOf SG.z1)⟩ :=
    SavitchLapSymbolic.run2_startKw_cons _ _ _ _ hcons
  -- `129` 撞 `z0`：写 `z1` 左移 → `130`（1 步）
  have e2 : realTM18b.run (2 + 1) (startKw (w' + 1) (2 ^ (w' + 1) - 2))
      = ⟨z130, [], blankA, symOf SG.z1 :: List.replicate w' (symOf SG.z1)⟩ := by
    rw [TM.run_add realTM18b 2 1, e1]
    show realTM18b.step ⟨z129, [blankA], symOf SG.z0, List.replicate w' (symOf SG.z1)⟩ = _
    rw [SavitchRewindFold.step_cfg129_zero]
    rfl
  -- `130` 撞空白 → `131`（1 步）
  have e3 : realTM18b.run (2 + 1 + 1) (startKw (w' + 1) (2 ^ (w' + 1) - 2))
      = ⟨z131, [], blankA, symOf SG.z1 :: List.replicate w' (symOf SG.z1)⟩ := by
    rw [TM.run_add realTM18b (2 + 1) 1, e2]
    show realTM18b.step ⟨z130, [], blankA, symOf SG.z1 :: List.replicate w' (symOf SG.z1)⟩ = _
    exact SavitchRewindFold.step_cfg130_blank [] _
  -- `131 → 133`（1 步）
  have e4 : realTM18b.run (2 + 1 + 1 + 1) (startKw (w' + 1) (2 ^ (w' + 1) - 2))
      = ⟨z133, [], blankA, symOf SG.z1 :: List.replicate w' (symOf SG.z1)⟩ := by
    rw [TM.run_add realTM18b (2 + 1 + 1) 1, e3]
    show realTM18b.step ⟨z131, [], blankA, symOf SG.z1 :: List.replicate w' (symOf SG.z1)⟩ = _
    exact SavitchLapClosed.step_cfg131 [] blankA _
  -- `133` 撞空白开扫 → `134`（1 步），头落第一个 `z1`
  have e5 : realTM18b.run (2 + 1 + 1 + 1 + 1) (startKw (w' + 1) (2 ^ (w' + 1) - 2))
      = ⟨z134, [blankA], symOf SG.z1, List.replicate w' (symOf SG.z1)⟩ := by
    rw [TM.run_add realTM18b (2 + 1 + 1 + 1) 1, e4]
    show realTM18b.step ⟨z133, [], blankA, symOf SG.z1 :: List.replicate w' (symOf SG.z1)⟩ = _
    rw [SavitchLapClosed.step_cfg133]
    rfl
  -- 判满扫描：穿过 `w' + 1` 个 `z1`（`w' + 1` 步）
  have e6 : realTM18b.run (2 + 1 + 1 + 1 + 1 + (w' + 1))
      (startKw (w' + 1) (2 ^ (w' + 1) - 2))
      = ⟨z134, List.replicate (w' + 1) (symOf SG.z1) ++ [blankA], blankA, []⟩ := by
    rw [TM.run_add realTM18b (2 + 1 + 1 + 1 + 1) (w' + 1), e5]
    have hscan := SavitchLapClosed.scan_fold [blankA] [] (w' + 1)
    simpa [SavitchLapClosed.scanCfg, List.replicate_succ] using hscan
  -- `134` 撞空白 → `135`（1 步）
  have e7 : realTM18b.run (2 + 1 + 1 + 1 + 1 + (w' + 1) + 1)
      (startKw (w' + 1) (2 ^ (w' + 1) - 2))
      = ⟨z135, List.replicate (w' + 1) (symOf SG.z1) ++ [blankA], blankA, []⟩ := by
    rw [TM.run_add realTM18b (2 + 1 + 1 + 1 + 1 + (w' + 1)) 1, e6]
    show realTM18b.step
      ⟨z134, List.replicate (w' + 1) (symOf SG.z1) ++ [blankA], blankA, []⟩ = _
    exact SavitchLapClosed.step_cfg134_blank _ []
  -- `135` 交账 → `116`（1 步）
  have e8 : realTM18b.run (2 + 1 + 1 + 1 + 1 + (w' + 1) + 1 + 1)
      (startKw (w' + 1) (2 ^ (w' + 1) - 2))
      = ⟨z116, List.replicate (w' + 1) (symOf SG.z1) ++ [blankA], blankA, []⟩ := by
    rw [TM.run_add realTM18b (2 + 1 + 1 + 1 + 1 + (w' + 1) + 1) 1, e7]
    show realTM18b.step
      ⟨z135, List.replicate (w' + 1) (symOf SG.z1) ++ [blankA], blankA, []⟩ = _
    exact SavitchLapEdge.step_cfg135_to116 _ _ _
  have harith : 2 + 1 + 1 + 1 + 1 + (w' + 1) + 1 + 1 = (w' + 1) + 8 := by omega
  rw [← harith]
  exact e8

/-- **`top_handoff_read`（一般 `w`，验收 4 的机器版）**：读到交账口时，字段读回
    `some (2^w − 1)`——把 L15y 的 `w5_top_read`（`417` 步读 `31`）一般化：
    这里 `prefixCost w (2^w − 2) + (w + 8)` 步，读 `2^w − 1`。 -/
theorem top_handoff_read (w : ℕ) (hw : 0 < w) :
    readScratchW
        ((PvsNP.tapeOf (realTM18b.run (prefixCost w (2 ^ w - 2) + (w + 8))
          (startKw w 0))).drop 1) w
      = some (2 ^ w - 1) := by
  rw [TM.run_add realTM18b (prefixCost w (2 ^ w - 2)) (w + 8),
    SavitchFullLedger.run_prefix w (2 ^ w - 2) le_rfl, handoff_general w hw]
  rw [show PvsNP.tapeOf (⟨z116, List.replicate w (symOf SG.z1) ++ [blankA], blankA, []⟩ :
        Cfg Q18 Alph)
      = blankA :: (List.replicate w (symOf SG.z1) ++ [blankA]) from by
    unfold PvsNP.tapeOf
    rw [List.reverse_append, List.reverse_replicate, List.reverse_singleton]
    rfl]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [← scratchW_top w]
  rw [BlockWrapMachine.readout_of_block, full_in_field]

/-! ## §7 特化对账 + 与 L15y 的数对上（验收 5） -/

theorem cap_four : 2 ^ 4 - 1 = 15 := by norm_num
theorem cap_five : 2 ^ 5 - 1 = 31 := by norm_num
theorem cap_six : 2 ^ 6 - 1 = 63 := by norm_num

/-- 天花板真随宽度抬：`15 ≠ 31`、`31 ≠ 63`、`15 ≠ 63`。 -/
theorem caps_pairwise : (15 : ℕ) ≠ 31 ∧ (31 : ℕ) ≠ 63 ∧ (15 : ℕ) ≠ 63 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- **`w = 4` 顶圈失败（与 L15y 的 `cap_fails_w4` 同一句，本卡走一般定理）**。 -/
theorem end_lap_fails_w4 : ¬ LapCloseable 4 15 := by
  have h := end_lap_fails_general 4 (by norm_num)
  rw [cap_four] at h
  exact h

/-- **`w = 5` 顶圈失败（与 L15y 的 `cap_fails_w5` 同一句）**。 -/
theorem end_lap_fails_w5 : ¬ LapCloseable 5 31 := by
  have h := end_lap_fails_general 5 (by norm_num)
  rw [cap_five] at h
  exact h

/-- **与 L15y 的数对上（步数）**：`w = 4` 端点交账 `w + 8 = 12` 步（L15y 的
    `w4_penultimate_handoff` 就是 `12` 步），`w = 5` 是 `13` 步。 -/
theorem handoff_steps_agree : (4 + 8 : ℕ) = 12 ∧ (5 + 8 : ℕ) = 13 :=
  ⟨by norm_num, by norm_num⟩

/-- **与 L15y 的 `w5_top_read` 逐字对上**：`w = 5` 交账口读回 `some 31`
    （`417` 步 = `prefixCost 5 30 + 13`；这里写成 `prefixCost 5 (2^5−2) + (5+8)`）。 -/
theorem top_handoff_read_w5 :
    readScratchW
        ((PvsNP.tapeOf (realTM18b.run (prefixCost 5 (2 ^ 5 - 2) + (5 + 8))
          (startKw 5 0))).drop 1) 5
      = some 31 := by
  have h := top_handoff_read 5 (by norm_num)
  rw [cap_five] at h
  exact h

/-- **`w = 6` 顶圈失败（新：L15y 没有 `w = 6` 的这一句）**。 -/
theorem end_lap_fails_w6 : ¬ LapCloseable 6 63 := by
  have h := end_lap_fails_general 6 (by norm_num)
  rw [cap_six] at h
  exact h

/-- **L15y 那条假设的替身（无前提版）**：`stuck_if` 的 `hcap` 不再从外面喂，
    直接由本卡的 `end_lap_fails_general` 供。 -/
theorem stuck_if_uncond (w k : ℕ) (hw : 0 < w) (hk : k % 2 ^ w = 2 ^ w - 1) :
    ¬ LapCloseable w k :=
  Round15Stuck.stuck_if w k hk (end_lap_fails_general w hw)

/-- `w = 6` 的推论：所有 `k ≡ 63 (mod 64)` 的圈都不闭合（`63`、`127`、`191`……）。 -/
theorem stuck_at_cap_w6 (k : ℕ) (hk : k % 2 ^ 6 = 63) : ¬ LapCloseable 6 k :=
  stuck_if_uncond 6 k (by norm_num) (by simpa using hk)

/-- `w = 4` / `w = 5` 的推论同款（`k ≡ 15 (mod 16)` / `k ≡ 31 (mod 32)`）——
    与 L15y 的 `stuck_at_cap_w4` / `stuck_at_cap_w5` 是同一句话。 -/
theorem stuck_at_cap_w4' (k : ℕ) (hk : k % 2 ^ 4 = 15) : ¬ LapCloseable 4 k :=
  stuck_if_uncond 4 k (by norm_num) (by simpa using hk)

theorem stuck_at_cap_w5' (k : ℕ) (hk : k % 2 ^ 5 = 31) : ¬ LapCloseable 5 k :=
  stuck_if_uncond 5 k (by norm_num) (by simpa using hk)

/-! ## §8 `w = 6`：跑到第 63 圈（验收 6） -/

/-- **`w = 6` 前 `63` 圈逐圈对 `wrap 6 k`**（`k = 0..62`，走 `run_prefix`，不是抽样）。 -/
theorem w6_all_laps : ∀ m : Fin 63,
    readScratchW ((PvsNP.tapeOf (realTM18b.run (prefixCost 6 m.1) (startKw 6 0))).drop 1) 6
      = some (BlockWrap.wrap 6 m.1) :=
  fun m => readout_after_laps 6 m.1 (by omega)

/-- `w = 6` 的满值圈起点块读数：`some 63`（`63 = 2^6 − 1`）。 -/
theorem w6_top_block_read :
    readScratchW ((PvsNP.tapeOf (startKw 6 63)).drop 1) 6 = some 63 := by
  have h := (top_read_general 6 (by norm_num)).1
  rw [cap_six] at h
  exact h

/-- `w = 6` 端点交账（`prefixCost 6 62 + 14` 步）读回 `63`——`2^6 − 1`。 -/
theorem w6_handoff_read :
    readScratchW
        ((PvsNP.tapeOf (realTM18b.run (prefixCost 6 (2 ^ 6 - 2) + (6 + 8)) (startKw 6 0))).drop 1) 6
      = some 63 := by
  have h := top_handoff_read 6 (by norm_num)
  rw [cap_six] at h
  exact h

/-! ## §9 `#eval` 实测 -/

-- 三个宽度的天花板：15 / 31 / 63
#eval (2 ^ 4 - 1, 2 ^ 5 - 1, 2 ^ 6 - 1)
-- 两两不等：true
#eval decide ((15 : ℕ) ≠ 31 ∧ (31 : ℕ) ≠ 63 ∧ (15 : ℕ) ≠ 63)

-- w = 6：64 个起点的块读数 == some (wrap 6 k)（全 true）
#eval (List.range 64).all (fun k =>
  readScratchW ((PvsNP.tapeOf (startKw 6 k)).drop 1) 6 == some (BlockWrap.wrap 6 k))

-- w = 6 真跑 63 圈（k = 0..62）逐圈落到 startKw 6 k（全 true）
#eval (List.range 63).all (fun k =>
  realTM18b.run (prefixCost 6 k) (startKw 6 0) == startKw 6 k)

-- w = 6 逐圈读数 == some (wrap 6 k)（真跑，k = 0..62）
#eval (List.range 63).all (fun k =>
  readScratchW ((PvsNP.tapeOf (realTM18b.run (prefixCost 6 k) (startKw 6 0))).drop 1) 6
    == some (BlockWrap.wrap 6 k))

-- w = 6 端点交账：prefixCost 6 62 + 14 步后状态 116，字段读回 63
#eval (realTM18b.run (prefixCost 6 62 + 14) (startKw 6 0)).state.val
#eval readScratchW ((PvsNP.tapeOf (realTM18b.run (prefixCost 6 62 + 14) (startKw 6 0))).drop 1) 6

-- 顶圈没闭合：整机 `run (lapCostW 6 63)` 落在 132 而不是 127
#eval (realTM18b.run (lapCostW 6 63) (startKw 6 63)).state.val
#eval (2 ^ 6 - 1, 2 ^ 6)
-- 顶圈死亡对三个宽度都成立：w = 4 / 5 / 6 都是 132（不是 127）
#eval [4, 5, 6].map (fun w =>
  (realTM18b.run (lapCostW w (2 ^ w - 1)) (startKw w (2 ^ w - 1))).state.val)
-- 与 L15y 对账：w = 4 端点交账 `w+8 = 12` 步到 116（`w4_penultimate_handoff`）
#eval (realTM18b.run 12 (startKw 4 14)).state.val
-- 与 L15y 对账：w = 5 端点交账 `w+8 = 13` 步到 116，417 步读回 31（`w5_top_read`）
#eval (realTM18b.run 13 (startKw 5 30)).state.val
#eval readScratchW ((PvsNP.tapeOf (realTM18b.run (prefixCost 5 30 + 13) (startKw 5 0))).drop 1) 5

/-! ## §10 公理表 -/

#print axioms ceiling_carry
#print axioms wrap_carry_top
#print axioms wrap_at_cap_general
#print axioms fieldVal_eq_wrap
#print axioms field_read
#print axioms field_ceiling
#print axioms full_in_field
#print axioms wField_top
#print axioms scratchW_top
#print axioms step_cfg129_blank
#print axioms step_cfg132
#print axioms run_cfg132_stable
#print axioms carry_ones_blank
#print axioms run_top_lap_rej
#print axioms end_lap_fails_general
#print axioms top_read_general
#print axioms cap_ne_cap_succ
#print axioms scratchW_penultimate
#print axioms handoff_general
#print axioms top_handoff_read
#print axioms cap_four
#print axioms cap_five
#print axioms cap_six
#print axioms caps_pairwise
#print axioms end_lap_fails_w4
#print axioms end_lap_fails_w5
#print axioms end_lap_fails_w6
#print axioms stuck_if_uncond
#print axioms stuck_at_cap_w6
#print axioms stuck_at_cap_w4'
#print axioms stuck_at_cap_w5'
#print axioms w6_all_laps
#print axioms w6_top_block_read
#print axioms w6_handoff_read
#print axioms handoff_steps_agree
#print axioms top_handoff_read_w5

end BlockCeiling
end PvsNP
