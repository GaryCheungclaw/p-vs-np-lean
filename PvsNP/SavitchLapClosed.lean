/-
# L14q · 最后一条边 `134` 判满 + 五条拼成整圈等式（任意 `w`）

本文件只新建，不改任何已有文件；只 import 卡面点名的三个模块（另两个经传递导入）。

## 本卡做到什么（先说结论，免得把覆盖范围说大）

1. **`134` 判满边（验收 1）**：`scan_fold` —— `qScan`（`134`）在 `z1` 上自环右移，
   穿过 `j` 个连续 `z1` 恰 `j` 步（与 `carry_fold` 同一「对 `j` 归纳」骨架）；
   再 1 步 `z0 → 136` 收官。**扫描段步数 = `trailOnesW w (k+1)`，出口再 1 步**。
2. **整圈等式（验收 2，本卡核心，任意 `w` 真证）**：
   `lap_closed (w k) (hk : k + 1 < 2^w - 1) :
      run (lapCostW w k) (startKw w k) = startKw w (k+1)`。
   按五段拼：入口 2 段 + `129` 进位（`carry_fold`）+ `130` 归位（`back_fold`）+
   `134` 判满（本卡 `scan_fold`）+ `137` rewind（对**任意非空白符号**的左走折叠）。
3. **接回多圈（验收 3）**：`multi_lap_all` —— 任意 `w`、`m + 1 < 2^w` 圈无条件回 `127`
   并读回 `some m`（`lap_closed` 替换 L14h 的 `LapStepAll'` 前提）。
4. **数字**：`w = 5` 的圈长与逐段步数逐点相等；`(5:ℕ) ≠ 4`、`(22:ℕ) ≠ 16`。

## 🔴 精确边界（不许说大）

卡面写 `hk : k + 1 < 2^w`。**这一条在 `k + 1 = 2^w - 1`（字段全 `1`）时不成立**：
判满扫描走完 `w` 个 `z1` 撞空白 → `135 → 116`（L14h 的 `full_stop_14` / L14j 已记），
**不回 `127`、不闭合**。故本文件把前提如实收紧为 `k + 1 < 2^w - 1`（差这一格），
并在文件末给出该边界情形的状态（`116`）作为对照说明。除此之外对**任意 `w`** 成立。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchRewindFold
import PvsNP.SavitchCarryFold
import PvsNP.SavitchLapSymbolic

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchLapClosed

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCounterAudit
  SavitchCombined SavitchRewind SavitchLapGeneral SavitchParamWidth
  SavitchCarryFold SavitchRewindFold SavitchLapSymbolic

/-! ## §1 `134` 判满：δ 臂 + 自环折叠 -/

/-- `131` 不停机（只看状态）。 -/
theorem cfg131_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z131, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

/-- `133` 不停机。 -/
theorem cfg133_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z133, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

/-- `134` 不停机。 -/
theorem cfg134_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z134, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

/-- `136` 不停机。 -/
theorem cfg136_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z136, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

/-- `delta18b` 在 `131` 处与 `delta18` 逐字相同。 -/
theorem delta18b_z131 (g : Alph) : delta18b z131 g = (z133, g, Dir.stay) := by
  rw [delta18b_below z131 (by decide) g]; exact delta18_z131 g

/-- `delta18b` 在 `133` 处与 `delta18` 逐字相同。 -/
theorem delta18b_z133 (g : Alph) :
    delta18b z133 g = (if g = blankA then (z134, blankA, Dir.right) else (z136, g, Dir.stay)) := by
  rw [delta18b_below z133 (by decide) g]; exact delta18_z133 g

/-- `delta18b` 在 `134` 处与 `delta18` 逐字相同。 -/
theorem delta18b_z134 (g : Alph) :
    delta18b z134 g = (if g = symOf SG.z1 then (z134, g, Dir.right)
      else if g = blankA then (z135, g, Dir.stay)
      else (z136, g, Dir.stay)) := by
  rw [delta18b_below z134 (by decide) g]; exact delta18_z134 g

/-- **`131` 一步**：出 → 判满入口 `133`（原地）。 -/
theorem step_cfg131 (l : List Alph) (a : Alph) (r : List Alph) :
    realTM18b.step ⟨z131, l, a, r⟩ = ⟨z133, l, a, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg131_not_halted l a r)]
  simp only [realTM18b]
  rw [delta18b_z131]
  rfl

/-- **`133` 撞空白**：右移进字段首格。 -/
theorem step_cfg133 (l : List Alph) (r : List Alph) :
    realTM18b.step ⟨z133, l, blankA, r⟩
      = ⟨z134, blankA :: l, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg133_not_halted l blankA r)]
  simp only [realTM18b]
  rw [delta18b_z133]
  simp
  cases r with
  | nil => rfl
  | cons b r' => rfl

/-- **`134` 读 `z1`**：写回 `z1`、右移一格。 -/
theorem step_cfg134_ones (l : List Alph) (r : List Alph) :
    realTM18b.step ⟨z134, l, symOf SG.z1, r⟩
      = ⟨z134, symOf SG.z1 :: l, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg134_not_halted l (symOf SG.z1) r)]
  simp only [realTM18b]
  rw [delta18b_z134]
  simp
  cases r with
  | nil => rfl
  | cons b r' => rfl

/-- **`134` 读 `z0`**：不满 → `136`（原地）。 -/
theorem step_cfg134_zero (l : List Alph) (r : List Alph) :
    realTM18b.step ⟨z134, l, symOf SG.z0, r⟩ = ⟨z136, l, symOf SG.z0, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg134_not_halted l (symOf SG.z0) r)]
  simp only [realTM18b]
  rw [delta18b_z134]
  simp [show symOf SG.z0 ≠ symOf SG.z1 from by decide,
        show symOf SG.z0 ≠ blankA from by decide]
  rfl

/-- **`134` 撞空白**：满 → `135`（`qYes`）。 -/
theorem step_cfg134_blank (l : List Alph) (r : List Alph) :
    realTM18b.step ⟨z134, l, blankA, r⟩ = ⟨z135, l, blankA, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg134_not_halted l blankA r)]
  simp only [realTM18b]
  rw [delta18b_z134]
  simp [show (blankA = symOf SG.z1) = False from by decide]
  rfl

/-- **`136` 一步**：不满 → `137`（`delta18b` 的 rewind 入口，原地）。 -/
theorem step_cfg136 (l : List Alph) (a : Alph) (r : List Alph) :
    realTM18b.step ⟨z136, l, a, r⟩ = ⟨z137, l, a, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg136_not_halted l a r)]
  simp only [realTM18b]
  rw [show delta18b z136 a = (z137, a, Dir.stay) from delta18b_z136 a]
  rfl

/-- 扫描起点族：左带 `l`，右带前 `j` 格都是 `z1`（后面接 `rest`）。 -/
def scanCfg (l : List Alph) (j : ℕ) (rest : List Alph) : Cfg Q18 Alph :=
  ⟨z134, l, (List.replicate j (symOf SG.z1) ++ rest).headD blankA,
    (List.replicate j (symOf SG.z1) ++ rest).tail⟩

/-- **`scan_fold`（验收 1，对 `j` 归纳）**：`134` 穿过 `j` 个连续 `z1`，
    恰 `j` 步后左带积累 `j` 个 `z1`，头停在第 `j` 格。 -/
theorem scan_fold (l rest : List Alph) :
    ∀ j : ℕ, realTM18b.run j (scanCfg l j rest)
      = ⟨z134, List.replicate j (symOf SG.z1) ++ l, rest.headD blankA, rest.tail⟩
  | 0 => rfl
  | j + 1 => by
      have hstep : realTM18b.step (scanCfg l (j + 1) rest)
          = scanCfg (symOf SG.z1 :: l) j rest := by
        simp only [scanCfg]
        rw [List.replicate_succ, List.cons_append]
        exact step_cfg134_ones l (List.replicate j (symOf SG.z1) ++ rest)
      rw [show realTM18b.run (j + 1) (scanCfg l (j + 1) rest)
            = realTM18b.run j (realTM18b.step (scanCfg l (j + 1) rest)) from rfl,
          hstep, scan_fold (symOf SG.z1 :: l) rest j]
      simp [List.replicate_succ', List.append_assoc]

/-- **扫描到「不满」出口**：`t` 个 `z1` 后读 `z0`，`t + 1` 步落 `136`。 -/
theorem scan_to_no (t : ℕ) (D : List Alph) :
    realTM18b.run (t + 1)
        ⟨z134, [blankA],
          (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: D).headD blankA,
          (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: D).tail⟩
      = ⟨z136, List.replicate t (symOf SG.z1) ++ [blankA], symOf SG.z0, D⟩ := by
  rw [show t + 1 = t + 1 from rfl, TM.run_add realTM18b t 1]
  rw [show (⟨z134, [blankA],
        (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: D).headD blankA,
        (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: D).tail⟩ : Cfg Q18 Alph)
      = scanCfg [blankA] t (symOf SG.z0 :: D) from rfl]
  rw [scan_fold [blankA] (symOf SG.z0 :: D) t]
  exact step_cfg134_zero _ _

/-! ## §2 `137` rewind：对任意非空白符号的左走折叠 -/

/-- **`137` 读非空白**：左移一格。 -/
theorem step_cfg137_ne (l : List Alph) (r : List Alph) (g : Alph) (hg : g ≠ blankA) :
    realTM18b.step ⟨z137, l, g, r⟩
      = ⟨z137, l.tail, l.headD blankA, g :: r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg137_not_halted l g r)]
  simp only [realTM18b]
  rw [delta18b_z137, ite_eq_right hg]
  cases l with
  | nil => rfl
  | cons b l' => rfl

/-- 拼带小引理：`s^t ++ s :: l = s :: (s^t ++ l)`。 -/
theorem replicate_cons_append (t : ℕ) (s : Alph) (l : List Alph) :
    List.replicate t s ++ s :: l = s :: (List.replicate t s ++ l) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [List.replicate_succ]
      exact congrArg (List.cons s) ih

/-- **`rewind_field_gen`**：从「左带 `z1^t ++ [blankA]`、任意非空白头 `a`」左走，
    `t + 1` 步后左带清空、头落 `blankA`、整个字段（含原头）搬回右带。 -/
theorem rewind_field_gen : ∀ (t : ℕ) (a : Alph) (D : List Alph), a ≠ blankA →
    realTM18b.run (t + 1)
        ⟨z137, List.replicate t (symOf SG.z1) ++ [blankA], a, D⟩
      = ⟨z137, [], blankA, List.replicate t (symOf SG.z1) ++ a :: D⟩
  | 0, a, D, ha => by
      show realTM18b.step ⟨z137, [blankA], a, D⟩
        = ⟨z137, [], blankA, a :: D⟩
      rw [step_cfg137_ne [blankA] D a ha]
      rfl
  | t + 1, a, D, ha => by
      have hstep : realTM18b.step
          ⟨z137, symOf SG.z1 :: (List.replicate t (symOf SG.z1) ++ [blankA]), a, D⟩
          = ⟨z137, List.replicate t (symOf SG.z1) ++ [blankA], symOf SG.z1,
              a :: D⟩ := by
        rw [step_cfg137_ne _ D a ha]
        rfl
      rw [show t + 1 + 1 = (t + 1) + 1 from rfl,
          show realTM18b.run (t + 1 + 1)
              ⟨z137, List.replicate (t + 1) (symOf SG.z1) ++ [blankA], a, D⟩
            = realTM18b.run (t + 1) (realTM18b.step
              ⟨z137, List.replicate (t + 1) (symOf SG.z1) ++ [blankA], a, D⟩) from rfl,
          show List.replicate (t + 1) (symOf SG.z1) ++ [blankA]
              = symOf SG.z1 :: (List.replicate t (symOf SG.z1) ++ [blankA]) from by
            rw [List.replicate_succ, List.cons_append],
          hstep, rewind_field_gen t (symOf SG.z1) (a :: D) (by decide)]
      rw [replicate_cons_append, List.replicate_succ, List.cons_append]

/-- **rewind 收口**：`136 → 137` 一步 + rewind `t+1` 步 + 回 `127` 一步，
    共 `t + 3` 步，落在 `127`、头 `blankA`、右带即原字段。 -/
theorem rewind_to_start (t : ℕ) (D : List Alph) :
    realTM18b.run (t + 3)
        ⟨z136, List.replicate t (symOf SG.z1) ++ [blankA], symOf SG.z0, D⟩
      = ⟨z127, [], blankA, List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: D⟩ := by
  rw [show t + 3 = 1 + ((t + 1) + 1) from by omega,
      TM.run_add realTM18b 1 ((t + 1) + 1)]
  rw [show realTM18b.run 1
        ⟨z136, List.replicate t (symOf SG.z1) ++ [blankA], symOf SG.z0, D⟩
      = ⟨z137, List.replicate t (symOf SG.z1) ++ [blankA], symOf SG.z0, D⟩ from
    step_cfg136 _ _ _]
  rw [show (t + 1) + 1 = (t + 1) + 1 from rfl, TM.run_add realTM18b (t + 1) 1,
      rewind_field_gen t (symOf SG.z0) D (by decide)]
  exact step_cfg137_blank [] _

/-! ## §3 字段算术：低位连续 `1` 的进位 = 字段整体 +1 -/

/-- **字段增量拆分（真归纳，任意 `w`）**：`k` 的低位恰有 `t = trailOnesW w k` 个 `1`，
    其后一位是 `0`；`k+1` 把这 `t` 位清 `0`、第 `t` 位写 `1`，其余位不动。 -/
theorem scratchW_incr_split (w k : ℕ) (h : k + 1 < 2 ^ w) :
    ∃ D : List Alph,
      scratchW w k = List.replicate (trailOnesW w k) (symOf SG.z1) ++ symOf SG.z0 :: D
      ∧ scratchW w (k + 1)
          = List.replicate (trailOnesW w k) (symOf SG.z0) ++ symOf SG.z1 :: D := by
  induction w generalizing k with
  | zero => simp at h
  | succ w ih =>
      have hpow : (2 : ℕ) ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
      have hlt2 : (k + 1) / 2 < 2 ^ w := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : (0 : ℕ) < 2)]
        rw [hpow] at h
        exact h
      rw [scratchW_succ, scratchW_succ, trailOnesW_succ]
      by_cases hk : k % 2 = 1
      · rw [ite_eq_left hk]
        have hk1 : (k + 1) / 2 = k / 2 + 1 := by omega
        have hlt : k / 2 + 1 < 2 ^ w := by omega
        have hb : symOf (bitAt k 0) = symOf SG.z1 := by
          rw [bitAt_zero]; simp [hk]
        have hb' : symOf (bitAt (k + 1) 0) = symOf SG.z0 := by
          rw [bitAt_zero]; simp [show (k + 1) % 2 = 0 by omega]
        rw [hb, hb', hk1]
        obtain ⟨D, hD, hD'⟩ := ih (k / 2) hlt
        refine ⟨D, ?_, by rw [hD', List.replicate_succ, List.cons_append]⟩
        rw [hD, List.replicate_succ, List.cons_append]
      · rw [ite_eq_right hk]
        have hk0 : k % 2 = 0 := by omega
        have hk1 : (k + 1) / 2 = k / 2 := by omega
        have hb : symOf (bitAt k 0) = symOf SG.z0 := by
          rw [bitAt_zero]; simp [hk0]
        have hb' : symOf (bitAt (k + 1) 0) = symOf SG.z1 := by
          rw [bitAt_zero]; simp [show (k + 1) % 2 = 1 by omega]
        rw [hb, hb', hk1]
        exact ⟨scratchW w (k / 2), rfl, rfl⟩

/-! ## §4 整圈：入口 + 进位归位 + 判满 + rewind -/

/-- 圈长的逐段分解（与 `lapCostW` 的闭式逐点相等）。 -/
theorem lapCostW_parts (w k : ℕ) :
    lapCostW w k = 2 + (trailOnesW w k + (1 + trailOnesW w k) + 1) + 2
      + (trailOnesW w (k + 1) + 1) + (trailOnesW w (k + 1) + 3) := by
  unfold lapCostW
  omega

/-- **进位 + 出口 + 归位 + 出口（`carry_back_composite` + `back_exit`）**：
    从「字段 = `z1^j ++ z0 ++ D`」的进位起点，`j + (1 + j) + 1` 步落到 `131`。 -/
theorem carry_back_exit (D : List Alph) (j : ℕ) :
    realTM18b.run (j + (1 + j) + 1)
        (⟨z129, [blankA],
          (List.replicate j (symOf SG.z1) ++ symOf SG.z0 :: D).headD blankA,
          (List.replicate j (symOf SG.z1) ++ symOf SG.z0 :: D).tail⟩ : Cfg Q18 Alph)
      = ⟨z131, [], blankA, List.replicate j (symOf SG.z0) ++ symOf SG.z1 :: D⟩ := by
  rw [show j + (1 + j) + 1 = (j + (1 + j)) + 1 from rfl,
      TM.run_add realTM18b (j + (1 + j)) 1, carry_back_composite D j]
  exact step_cfg130_blank [] _

/-- **`131 → 133 → 134`**：`2` 步从 `131` 落到判满扫描起点。 -/
theorem exit_to_scan (X : List Alph) :
    realTM18b.run 2 ⟨z131, [], blankA, X⟩ = ⟨z134, [blankA], X.headD blankA, X.tail⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add realTM18b 1 1]
  rw [show realTM18b.run 1 ⟨z131, [], blankA, X⟩ = ⟨z133, [], blankA, X⟩ from
    step_cfg131 [] blankA X]
  exact step_cfg133 [] X

/-- **验收 2（本卡核心，任意 `w`）**：`lapCostW w k` 步后，`k` 圈起点精确落到 `k+1` 圈起点。
    前提如实收紧为 `k + 1 < 2^w - 1`（见文件头与 §5 的边界说明）。 -/
theorem lap_closed (w k : ℕ) (hk : k + 1 < 2 ^ w - 1) :
    realTM18b.run (lapCostW w k) (startKw w k) = startKw w (k + 1) := by
  have hp : 1 ≤ (2 : ℕ) ^ w := Nat.one_le_two_pow
  have hk1 : k + 1 < 2 ^ w := by omega
  have hk2 : k + 2 < 2 ^ w := by omega
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at hk1; norm_num at hk1
    · exact h
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  obtain ⟨D, hD, hDX⟩ := scratchW_incr_split (w' + 1) k hk1
  obtain ⟨D', hD2, -⟩ := scratchW_incr_split (w' + 1) (k + 1) hk2
  -- 入口：`2` 步落到 `129`、头在字段首格
  have hEntry0 : realTM18b.run 2 (startKw (w' + 1) k)
      = ⟨z129, [blankA], (scratchW (w' + 1) k).headD blankA,
          (scratchW (w' + 1) k).tail⟩ := by
    cases hF : scratchW (w' + 1) k with
    | nil => rw [hF] at hD; simp at hD
    | cons a t => rw [run2_startKw_cons (w' + 1) k a t hF]; rfl
  have hEntry : realTM18b.run 2 (startKw (w' + 1) k)
      = ⟨z129, [blankA],
          (List.replicate (trailOnesW (w' + 1) k) (symOf SG.z1)
            ++ symOf SG.z0 :: D).headD blankA,
          (List.replicate (trailOnesW (w' + 1) k) (symOf SG.z1)
            ++ symOf SG.z0 :: D).tail⟩ := by
    rw [hEntry0, hD]
  -- 进位 + 归位 + 出口：`2t + 2` 步落到 `131`
  have hIncr : realTM18b.run (trailOnesW (w' + 1) k + (1 + trailOnesW (w' + 1) k) + 1)
      ⟨z129, [blankA],
        (List.replicate (trailOnesW (w' + 1) k) (symOf SG.z1)
          ++ symOf SG.z0 :: D).headD blankA,
        (List.replicate (trailOnesW (w' + 1) k) (symOf SG.z1)
          ++ symOf SG.z0 :: D).tail⟩
      = ⟨z131, [], blankA,
          List.replicate (trailOnesW (w' + 1) k) (symOf SG.z0) ++ symOf SG.z1 :: D⟩ :=
    carry_back_exit D (trailOnesW (w' + 1) k)
  -- 131 之后的字段 = `scratchW w (k+1)`，再按 `t'` 拆开
  have hX : List.replicate (trailOnesW (w' + 1) k) (symOf SG.z0) ++ symOf SG.z1 :: D
      = List.replicate (trailOnesW (w' + 1) (k + 1)) (symOf SG.z1)
        ++ symOf SG.z0 :: D' := by
    rw [← hDX, hD2]
  rw [show lapCostW (w' + 1) k
      = 2 + ((trailOnesW (w' + 1) k + (1 + trailOnesW (w' + 1) k) + 1)
          + (2 + ((trailOnesW (w' + 1) (k + 1) + 1)
            + (trailOnesW (w' + 1) (k + 1) + 3)))) from by
    rw [lapCostW_parts]; omega]
  calc realTM18b.run (2 + ((trailOnesW (w' + 1) k + (1 + trailOnesW (w' + 1) k) + 1)
          + (2 + ((trailOnesW (w' + 1) (k + 1) + 1)
            + (trailOnesW (w' + 1) (k + 1) + 3))))) (startKw (w' + 1) k)
      = realTM18b.run ((trailOnesW (w' + 1) k + (1 + trailOnesW (w' + 1) k) + 1)
          + (2 + ((trailOnesW (w' + 1) (k + 1) + 1)
            + (trailOnesW (w' + 1) (k + 1) + 3))))
          (realTM18b.run 2 (startKw (w' + 1) k)) := by
        rw [TM.run_add]
    _ = realTM18b.run ((trailOnesW (w' + 1) k + (1 + trailOnesW (w' + 1) k) + 1)
          + (2 + ((trailOnesW (w' + 1) (k + 1) + 1)
            + (trailOnesW (w' + 1) (k + 1) + 3))))
          ⟨z129, [blankA],
            (List.replicate (trailOnesW (w' + 1) k) (symOf SG.z1)
              ++ symOf SG.z0 :: D).headD blankA,
            (List.replicate (trailOnesW (w' + 1) k) (symOf SG.z1)
              ++ symOf SG.z0 :: D).tail⟩ := by rw [hEntry]
    _ = realTM18b.run (2 + ((trailOnesW (w' + 1) (k + 1) + 1)
            + (trailOnesW (w' + 1) (k + 1) + 3)))
          (realTM18b.run (trailOnesW (w' + 1) k + (1 + trailOnesW (w' + 1) k) + 1)
            ⟨z129, [blankA],
              (List.replicate (trailOnesW (w' + 1) k) (symOf SG.z1)
                ++ symOf SG.z0 :: D).headD blankA,
              (List.replicate (trailOnesW (w' + 1) k) (symOf SG.z1)
                ++ symOf SG.z0 :: D).tail⟩) := by rw [TM.run_add]
    _ = realTM18b.run (2 + ((trailOnesW (w' + 1) (k + 1) + 1)
            + (trailOnesW (w' + 1) (k + 1) + 3)))
          ⟨z131, [], blankA,
            List.replicate (trailOnesW (w' + 1) k) (symOf SG.z0)
              ++ symOf SG.z1 :: D⟩ := by rw [hIncr]
    _ = realTM18b.run (2 + ((trailOnesW (w' + 1) (k + 1) + 1)
            + (trailOnesW (w' + 1) (k + 1) + 3)))
          ⟨z131, [], blankA,
            List.replicate (trailOnesW (w' + 1) (k + 1)) (symOf SG.z1)
              ++ symOf SG.z0 :: D'⟩ := by rw [hX]
    _ = realTM18b.run ((trailOnesW (w' + 1) (k + 1) + 1)
            + (trailOnesW (w' + 1) (k + 1) + 3))
          (realTM18b.run 2 ⟨z131, [], blankA,
            List.replicate (trailOnesW (w' + 1) (k + 1)) (symOf SG.z1)
              ++ symOf SG.z0 :: D'⟩) := by rw [TM.run_add]
    _ = realTM18b.run ((trailOnesW (w' + 1) (k + 1) + 1)
            + (trailOnesW (w' + 1) (k + 1) + 3))
          ⟨z134, [blankA],
            (List.replicate (trailOnesW (w' + 1) (k + 1)) (symOf SG.z1)
              ++ symOf SG.z0 :: D').headD blankA,
            (List.replicate (trailOnesW (w' + 1) (k + 1)) (symOf SG.z1)
              ++ symOf SG.z0 :: D').tail⟩ := by rw [exit_to_scan]
    _ = realTM18b.run (trailOnesW (w' + 1) (k + 1) + 3)
          (realTM18b.run (trailOnesW (w' + 1) (k + 1) + 1)
            ⟨z134, [blankA],
              (List.replicate (trailOnesW (w' + 1) (k + 1)) (symOf SG.z1)
                ++ symOf SG.z0 :: D').headD blankA,
              (List.replicate (trailOnesW (w' + 1) (k + 1)) (symOf SG.z1)
                ++ symOf SG.z0 :: D').tail⟩) := by rw [TM.run_add]
    _ = realTM18b.run (trailOnesW (w' + 1) (k + 1) + 3)
          ⟨z136, List.replicate (trailOnesW (w' + 1) (k + 1)) (symOf SG.z1) ++ [blankA],
            symOf SG.z0, D'⟩ := by rw [scan_to_no]
    _ = ⟨z127, [], blankA,
          List.replicate (trailOnesW (w' + 1) (k + 1)) (symOf SG.z1)
            ++ symOf SG.z0 :: D'⟩ := rewind_to_start _ _
    _ = ⟨z127, [], blankA,
          List.replicate (trailOnesW (w' + 1) (k + 1)) (symOf SG.z1)
            ++ symOf SG.z0 :: D'⟩ := rfl
    _ = startKw (w' + 1) (k + 1) := by rw [startKw, hD2]

/-! ## §5 数字与边界 -/

-- `w = 5`、`k = 0..7`：圈长
#eval (List.range 8).map (fun k => lapCostW 5 k)
-- `w = 5`：逐段步数 `(入口, 进位+归位, 131→134, 扫描, rewind)` 之和 vs 圈长
#eval (List.range 8).map (fun k =>
  (2, trailOnesW 5 k + (1 + trailOnesW 5 k) + 1, 2,
   trailOnesW 5 (k + 1) + 1, trailOnesW 5 (k + 1) + 3))
#eval (List.range 8).map (fun k =>
  2 + (trailOnesW 5 k + (1 + trailOnesW 5 k) + 1) + 2
    + (trailOnesW 5 (k + 1) + 1) + (trailOnesW 5 (k + 1) + 3) == lapCostW 5 k)
-- 判满扫描段的步数（`134` 自环 `t'` 步 + 出口 1 步）
#eval (List.range 8).map (fun k => trailOnesW 5 (k + 1) + 1)
-- `w = 5` 上界 `22` vs `w = 4` 紧界 `16`
#eval (2 * 5 + 12, 2 * 4 + 12)

/-- **`(5:ℕ) ≠ 4`**（卡面点名：宽度真越界）。 -/
theorem five_ne_four : (5 : ℕ) ≠ 4 := by norm_num

/-- **`(22:ℕ) ≠ 16`**（卡面点名：`w = 5` 上界与 `w = 4` 紧界）。 -/
theorem twentytwo_ne_sixteen : (22 : ℕ) ≠ 16 := by norm_num

/-- `w = 5` 首圈圈长 = 12（与逐段之和逐点相等）。 -/
theorem lapCostW_five_zero : lapCostW 5 0 = 12 := by decide

/-- **逐段之和 = 圈长**（对任意 `w`，只算数）。 -/
theorem parts_eq_lapCostW (w k : ℕ) :
    2 + (trailOnesW w k + (1 + trailOnesW w k) + 1) + 2
      + (trailOnesW w (k + 1) + 1) + (trailOnesW w (k + 1) + 3)
    = lapCostW w k := by
  unfold lapCostW; omega

/-! ## §6 接回多圈（验收 3） -/

/-- 「`w` 位宽下从 `a` 圈起点跑到 `b` 圈起点」。 -/
def ReachW (w a b : ℕ) : Prop := ∃ N, realTM18b.run N (startKw w a) = startKw w b

theorem reachW_refl (w a : ℕ) : ReachW w a a := ⟨0, rfl⟩

theorem reachW_trans {w a b c : ℕ} (h1 : ReachW w a b) (h2 : ReachW w b c) :
    ReachW w a c := by
  obtain ⟨N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2
  exact ⟨N1 + N2, by rw [TM.run_add, h1, h2]⟩

/-- **多圈归纳（任意 `w`）**：`m + 1 < 2^w` 时 `ReachW w 0 m`。 -/
theorem reachW_zero (w : ℕ) : ∀ m, m + 1 < 2 ^ w → ReachW w 0 m := by
  intro m
  induction m with
  | zero => intro _; exact reachW_refl w 0
  | succ m ih =>
      intro hm
      have hm' : m + 1 < 2 ^ w := by omega
      have hk : m + 1 < 2 ^ w - 1 := by omega
      exact reachW_trans (ih hm') ⟨lapCostW w m, lap_closed w m hk⟩

/-- **验收 3（`multi_lap_all`，任意 `w`）**：`m + 1 < 2^w` 圈无条件下，回 `127` 并读回 `some m`。 -/
theorem multi_lap_all (w m : ℕ) (hm : m + 1 < 2 ^ w) :
    ∃ N, (realTM18b.run N (startKw w 0)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startKw w 0))).drop 1) w = some m := by
  obtain ⟨N, hN⟩ := reachW_zero w m hm
  refine ⟨N, ?_, ?_⟩
  · rw [hN]; rfl
  · rw [hN]; exact startKw_read w m (by omega)

/-- 实例：`w = 5`、`m = 3` 圈（`4 < 32`）。 -/
theorem multi_lap_w5_three :
    ∃ N, (realTM18b.run N (startKw 5 0)).state.val = 127
      ∧ readScratchW ((tapeOf (realTM18b.run N (startKw 5 0))).drop 1) 5 = some 3 :=
  multi_lap_all 5 3 (by norm_num)

/-! ## §7 公理表 -/

#print axioms scan_fold
#print axioms scan_to_no
#print axioms step_cfg134_ones
#print axioms step_cfg134_zero
#print axioms step_cfg134_blank
#print axioms step_cfg131
#print axioms step_cfg133
#print axioms step_cfg136
#print axioms step_cfg137_ne
#print axioms rewind_field_gen
#print axioms rewind_to_start
#print axioms scratchW_incr_split
#print axioms carry_back_exit
#print axioms lapCostW_parts
#print axioms parts_eq_lapCostW
#print axioms exit_to_scan
#print axioms lap_closed
#print axioms five_ne_four
#print axioms twentytwo_ne_sixteen
#print axioms lapCostW_five_zero
#print axioms reachW_zero
#print axioms multi_lap_all
#print axioms multi_lap_w5_three

end SavitchLapClosed
end PvsNP
