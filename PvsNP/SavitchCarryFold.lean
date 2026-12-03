/-
# L14n · 进位链折叠引理：`129` 自环跨 `j` 位的符号化

本文件只新建，不改任何已有文件（只 import 卡面点名的三个模块）。

## 本卡只做 `129` 这一条边（L14k 依赖表第 1 行）

`129`（`qAdd`）在 `w` 位字段上逐位进位：每步把一位 `z1` 写回 `z0` 并右移；
遇 `z0` 写 `z1` 左移收官（转 `130`）。本卡把「穿过 `j` 个连续 `1`」折成一个
引理对：`carry_step`（一位）+ `carry_fold`（`j` 位，对 `j` 归纳）。

## 结果

1. **`carry_step`（一位）**：头格是 `z1` 时，一步后左带多一个 `z0`、头落到下一格。
2. **`carry_fold`（`j` 位，真归纳）**：从「字段前导 `j` 个 `z1`」的进位起点出发，
   恰 `j` 步后左带是 `j` 个 `z0` + `blankA`，头停在字段第 `j` 格（或空白）。
3. **与 `trailOnesW` 对上（验收 3）**：
   - `scratchW_take_ones`：`scratchW w k` 的前 `trailOnesW w k` 格恰是 `z1`；
   - `scratchW_split`：`scratchW w k = z1^t ++ drop t`（`t = trailOnesW w k`）；
   - `carry_len`：把 `carry_fold` 喂进真实字段，步数 = `trailOnesW w k`（不是凑出来的公式）。
4. **数字**：`w = 5`、`k = 0..5` 的进位位数 `[0,1,0,2,0,1]`，机器实测步数 = 位数 + 1
   （`#eval` 打印）；证 `(5:ℕ) ≠ 4`。

🔴 范围：本卡只做 `129`；`130` 归位 / `134` 判满 / `137` rewind 明确留给后续卡。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchLapSymbolic
import PvsNP.SavitchIncrW
import PvsNP.SavitchParamWidth

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchCarryFold

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCounterAudit
  SavitchCombined SavitchRewind SavitchLapGeneral SavitchParamWidth

/-! ## §1 `129` 一位一步：`z1 → z0` 右移 -/

/-- `129` 不停机（只看状态）。 -/
theorem cfg129_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z129, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

/-- `129` 的 δ（`delta18b` 在 `129` 处与 `delta18` 逐字相同）。 -/
theorem delta18b_z129 (g : Alph) :
    delta18b z129 g =
      (if g = symOf SG.z1 then (z129, symOf SG.z0, Dir.right)
       else if g = symOf SG.z0 then (z130, symOf SG.z1, Dir.left)
       else (z132, g, Dir.stay)) := by
  rw [delta18b_below z129 (by decide) g]
  exact delta18_z129 g

/-- **`carry_step`（一位）**：头格 `z1` → 写 `z0`、右移一格，左带多一个 `z0`。 -/
theorem step_cfg129 (l r : List Alph) :
    realTM18b.step ⟨z129, l, symOf SG.z1, r⟩
      = ⟨z129, symOf SG.z0 :: l, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg129_not_halted l (symOf SG.z1) r)]
  simp only [realTM18b]
  rw [show delta18b z129 (symOf SG.z1) = (z129, symOf SG.z0, Dir.right) from by
    rw [delta18b_z129]; simp]
  cases r with
  | nil => rfl
  | cons b r' => rfl

/-! ## §2 折叠：`j` 位进位（对 `j` 归纳） -/

/-- 进位起点族：左带 `l`，右带前 `j` 格都是 `z1`（后面接 `rest`）。 -/
def carryCfg (l : List Alph) (j : ℕ) (rest : List Alph) : Cfg Q18 Alph :=
  ⟨z129, l, (List.replicate j (symOf SG.z1) ++ rest).headD blankA,
    (List.replicate j (symOf SG.z1) ++ rest).tail⟩

/-- **`carry_fold`（验收 1+2，对 `j` 归纳）**：穿过 `j` 个连续 `z1`，
    恰 `j` 步后左带是 `j` 个 `z0`（外加原本的 `l`），头停在字段第 `j` 格。 -/
theorem carry_fold (l rest : List Alph) :
    ∀ j : ℕ, realTM18b.run j (carryCfg l j rest)
      = ⟨z129, List.replicate j (symOf SG.z0) ++ l, rest.headD blankA, rest.tail⟩
  | 0 => rfl
  | j + 1 => by
      have hstep : realTM18b.step (carryCfg l (j + 1) rest)
          = carryCfg (symOf SG.z0 :: l) j rest := by
        simp only [carryCfg]
        rw [List.replicate_succ, List.cons_append]
        exact step_cfg129 l (List.replicate j (symOf SG.z1) ++ rest)
      rw [show realTM18b.run (j + 1) (carryCfg l (j + 1) rest)
            = realTM18b.run j (realTM18b.step (carryCfg l (j + 1) rest)) from rfl,
          hstep, carry_fold (symOf SG.z0 :: l) rest j]
      simp [List.replicate_succ', List.append_assoc]

/-! ## §3 与 `trailOnesW` 对上（验收 3） -/

/-- 字段逐格展开：首格 `bitAt k 0`，其余是 `k/2` 的字段。 -/
theorem scratchW_succ (w k : ℕ) :
    scratchW (w + 1) k = symOf (bitAt k 0) :: scratchW w (k / 2) := by
  unfold scratchW
  rw [wField_succ, List.map_cons]

/-- **`trailOnesW` 的逐位递归**：`t(w+1,k) = if k 奇 then t(w,k/2)+1 else 0`。 -/
theorem trailOnesW_succ (w k : ℕ) :
    trailOnesW (w + 1) k =
      (if k % 2 = 1 then trailOnesW w (k / 2) + 1 else 0) := by
  unfold trailOnesW
  rw [List.range_succ_eq_map, List.takeWhile_cons]
  have hp : ((k / 2 ^ 0) % 2 == 1) = (k % 2 == 1) := by simp
  rw [hp, List.takeWhile_map]
  simp only [Function.comp_def, Nat.succ_eq_add_one]
  have hpred : (fun i => ((k / 2 ^ (i + 1)) % 2 == 1))
      = (fun i => (((k / 2) / 2 ^ i) % 2 == 1)) := by
    funext i
    rw [← div_two_pow_succ]
  by_cases h : k % 2 = 1
  · rw [hpred]
    simp [h]
  · simp [h]

/-- **`takeWhile` 长度对逐点相等的谓词不变**（只对本卡要用的长度形式）。 -/
theorem takeWhile_length_congr :
    ∀ (l : List ℕ) (p q : ℕ → Bool), (∀ a ∈ l, p a = q a) →
      (l.takeWhile p).length = (l.takeWhile q).length
  | [], _, _, _ => rfl
  | a :: t, p, q, h => by
      have hq : p a = q a := h a (by simp)
      rw [List.takeWhile_cons, List.takeWhile_cons, hq]
      by_cases hqa : q a = true
      · simp only [hqa, ite_true, List.length_cons]
        rw [takeWhile_length_congr t p q (fun b hb => h b (by simp [hb]))]
      · simp [hqa]

/-- **字段前 `t` 格全是 `z1`**（`t = trailOnesW w k`，对 `w` 归纳）。 -/
theorem scratchW_take_ones (w k : ℕ) :
    (scratchW w k).take (trailOnesW w k) =
      List.replicate (trailOnesW w k) (symOf SG.z1) := by
  induction w generalizing k with
  | zero => simp [trailOnesW, scratchW, wField]
  | succ w ih =>
      rw [scratchW_succ, trailOnesW_succ]
      by_cases h : k % 2 = 1
      · have hif : (if k % 2 = 1 then trailOnesW w (k / 2) + 1 else 0)
            = trailOnesW w (k / 2) + 1 := by simp [h]
        rw [hif]
        have hb : symOf (bitAt k 0) = symOf SG.z1 := by
          rw [bitAt_zero]; simp [h]
        rw [hb, List.take_succ_cons, ih, List.replicate_succ]
      · have hif : (if k % 2 = 1 then trailOnesW w (k / 2) + 1 else 0) = 0 := by simp [h]
        rw [hif]
        rfl

/-- **字段拆分**：`scratchW w k = z1^t ++ drop t`（`t = trailOnesW w k`）。 -/
theorem scratchW_split (w k : ℕ) :
    scratchW w k = List.replicate (trailOnesW w k) (symOf SG.z1)
      ++ (scratchW w k).drop (trailOnesW w k) := by
  conv_lhs => rw [← List.take_append_drop (trailOnesW w k) (scratchW w k)]
  rw [scratchW_take_ones]

/-- **`carry_len`（验收 3）**：喂真实字段，走 `trailOnesW w k` 步恰好把前 `t` 格
    从 `z1` 翻成 `z0`——**步数就是 `trailOnesW w k`**，不是另凑的公式。 -/
theorem carry_len (w k : ℕ) :
    realTM18b.run (trailOnesW w k)
        ⟨z129, [blankA], (scratchW w k).headD blankA, (scratchW w k).tail⟩
      = ⟨z129, List.replicate (trailOnesW w k) (symOf SG.z0) ++ [blankA],
          (scratchW w k).drop (trailOnesW w k) |>.headD blankA,
          (scratchW w k).drop (trailOnesW w k) |>.tail⟩ := by
  have hhead := congrArg (fun l => l.headD blankA) (scratchW_split w k)
  have htail := congrArg (fun l => l.tail) (scratchW_split w k)
  rw [hhead, htail]
  exact carry_fold [blankA] ((scratchW w k).drop (trailOnesW w k)) (trailOnesW w k)

/-! ## §4 数字 -/

-- `w = 5`、`k = 0..5`：进位位数（公式）与机器实测（第一次离开 `129` 的步号）
#eval (List.range 6).map (fun k => trailOnesW 5 k)
#eval (List.range 6).map (fun k =>
  (List.range 40).find? (fun n =>
    (realTM18b.run n (realTM18b.run 2 (startKw 5 k))).state.val == 130))
-- 对照：`carry_len` 的等式在 `k = 0..5` 上逐点成立（`decide`）
#eval (List.range 6).map (fun k =>
  decide (realTM18b.run (trailOnesW 5 k)
      ⟨z129, [blankA], (scratchW 5 k).headD blankA, (scratchW 5 k).tail⟩
    = ⟨z129, List.replicate (trailOnesW 5 k) (symOf SG.z0) ++ [blankA],
        (scratchW 5 k).drop (trailOnesW 5 k) |>.headD blankA,
        (scratchW 5 k).drop (trailOnesW 5 k) |>.tail⟩))
-- 宽度 5 与 4 不是一回事
#eval ((5 : ℕ), (4 : ℕ))

/-- **`(5:ℕ) ≠ 4`**（卡面点名）。 -/
theorem five_ne_four : (5 : ℕ) ≠ 4 := by norm_num

/-- `w = 5` 时 `trailOnesW` 的三组值：`0, 1, 2`（对应 `k = 0,1,3`）。 -/
theorem trailOnesW_five_val :
    (trailOnesW 5 0, trailOnesW 5 1, trailOnesW 5 3) = (0, 1, 2) := by decide

/-- `w = 5` 的进位位数上界：`≤ 5`（`trailOnesW_le` 的实例）。 -/
theorem trailOnesW_five_le (k : ℕ) : trailOnesW 5 k ≤ 5 := trailOnesW_le 5 k

/-! ## §5 公理表 -/

#print axioms cfg129_not_halted
#print axioms delta18b_z129
#print axioms step_cfg129
#print axioms carry_fold
#print axioms scratchW_succ
#print axioms trailOnesW_succ
#print axioms takeWhile_length_congr
#print axioms scratchW_take_ones
#print axioms scratchW_split
#print axioms carry_len
#print axioms five_ne_four
#print axioms trailOnesW_five_val
#print axioms trailOnesW_five_le

end SavitchCarryFold
end PvsNP
