/-
# L14p · 剩下两条边：`130` 归位 + `137` rewind（共用「左走 `j` 格」）

本文件只新建，不改任何已有文件；只 import 卡面点名的三个模块。

## 做了什么

1. **`130` 归位（验收 1）**：`back_fold` —— `130` 态头格 `z0` 时左走 `j` 步，
   恰把左带 `j` 个 `z0` 走完、头落 `blankA`。步数 = 进位链长度
   （`trailOnesW w k`，与 `carry_fold` 同一套「对 `j` 归纳」）。
2. **`137` rewind（验收 2）**：`rewind_fold` —— `137` 态左走 **恰 `w` 步**
   穿完 `w` 格字段，头落 `blankA`（A14/L14k 钉死的那条）；再 1 步回 `127`。
   终点必须是 `blankA`（L14e 的教训：停在字段首格会被 `128` 入口守卫打回）。
3. **两条合起来（验收 3）**：`carry_back_composite` —— 「进位 `j` 步 + 出口 `1` 步 +
   归位 `j` 步」真跑成一个等式；`chainCost w t = t + (1 + t) + (1 + w)`
   `= (t + t + w) + 2`：比卡面的 `t + t + w` **多 2**，多的正是 `129→130`、`130→131`
   两个出口步（逐项列在报告里）。
4. **数字**：`w = 5` 时逐 `k` 打 `trailOnesW` / `chainCost`；证 `(5:ℕ) ≠ 4`、`(10:ℕ) ≠ 8`。

🔴 `134`（判满）明确不碰。零 `sorry` / `admit` / 新 `axiom`；
公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchCarryFold
import PvsNP.SavitchRewind
import PvsNP.SavitchParamWidth

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchRewindFold

open SavitchStackTM SavitchRealTM SavitchScratchW SavitchWField SavitchCounterAudit
  SavitchCombined SavitchRewind SavitchLapGeneral SavitchParamWidth SavitchCarryFold

/-! ## §1 共用骨架：「左走 `j` 格」族

`130` 与 `137` 都是「头在字段里、一路左移、撞 `blankA` 收」。
把形状固定成：左带 `j` 个 `z0` + `blankA`、头格 `z0`；走 `j` 步后头落 `blankA`。
（`137` 实际穿过的可能是 `z1`，但两条臂对任意非空白都左移，占位 `z0` 不改步数。）
-/

/-- 左走起点族：`0` 格时头已在 `blankA`；`j+1` 格时左带 `j` 个 `z0` + `blankA`、头格 `z0`。 -/
def walkCfg : ℕ → Q18 → List Alph → Cfg Q18 Alph
  | 0, q, rest => ⟨q, [], blankA, rest⟩
  | j + 1, q, rest => ⟨q, List.replicate j (symOf SG.z0) ++ [blankA], symOf SG.z0, rest⟩

/-! ## §2 `130` 归位（验收 1） -/

/-- `130` 不停机（只看状态）。 -/
theorem cfg130_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z130, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

/-- `130` 的 δ（`130 < 136`，与 `delta18` 逐字相同）。 -/
theorem delta18b_z130 (g : Alph) :
    delta18b z130 g =
      (if g = symOf SG.z0 then (z130, symOf SG.z0, Dir.left)
       else (z131, g, Dir.stay)) := by
  rw [delta18b_below z130 (by decide) g]
  exact delta18_z130 g

/-- **`130` 一步**：头格 `z0` → 原位写回 `z0`、左移一格。 -/
theorem step_cfg130 (l r : List Alph) :
    realTM18b.step ⟨z130, l, symOf SG.z0, r⟩
      = ⟨z130, l.tail, l.headD blankA, symOf SG.z0 :: r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg130_not_halted l (symOf SG.z0) r)]
  simp only [realTM18b]
  rw [show delta18b z130 (symOf SG.z0) = (z130, symOf SG.z0, Dir.left) from by
    rw [delta18b_z130]; simp]
  cases l with
  | nil => rfl
  | cons b l' => rfl

/-- **`130` 撞空白**：一步落 `131`（归位结束）。 -/
theorem step_cfg130_blank (l r : List Alph) :
    realTM18b.step ⟨z130, l, blankA, r⟩ = ⟨z131, l, blankA, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg130_not_halted l blankA r)]
  simp only [realTM18b]
  rw [show delta18b z130 blankA = (z131, blankA, Dir.stay) from by
    rw [delta18b_z130]
    simp [show (blankA = symOf SG.z0) = False from by decide]]
  simp [TM.move]

/-- 走一格：`j+1` 格起点 → `j` 格起点（`z0` 挪到右带）。 -/
theorem step_walk130 (j : ℕ) (rest : List Alph) :
    realTM18b.step (walkCfg (j + 1) z130 rest) = walkCfg j z130 (symOf SG.z0 :: rest) := by
  cases j with
  | zero => simp [walkCfg, step_cfg130]
  | succ j' => simp [walkCfg, step_cfg130, List.replicate_succ]

/-- **`back_fold`（验收 1）**：左走 `j` 步，头落 `blankA`，左带清空。 -/
theorem back_fold (rest : List Alph) : ∀ j : ℕ,
    realTM18b.run j (walkCfg j z130 rest)
      = ⟨z130, [], blankA, List.replicate j (symOf SG.z0) ++ rest⟩
  | 0 => rfl
  | j + 1 => by
      rw [show realTM18b.run (j + 1) (walkCfg (j + 1) z130 rest)
            = realTM18b.run j (realTM18b.step (walkCfg (j + 1) z130 rest)) from rfl,
          step_walk130 j rest, back_fold (symOf SG.z0 :: rest) j]
      simp [List.replicate_succ', List.append_assoc]

/-- 归位收口：再 1 步出 `131`。 -/
theorem back_exit (rest : List Alph) (j : ℕ) :
    realTM18b.run (j + 1) (walkCfg j z130 rest)
      = ⟨z131, [], blankA, List.replicate j (symOf SG.z0) ++ rest⟩ := by
  rw [TM.run_add realTM18b j 1, back_fold rest j]
  change realTM18b.step ⟨z130, [], blankA, List.replicate j (symOf SG.z0) ++ rest⟩
    = ⟨z131, [], blankA, List.replicate j (symOf SG.z0) ++ rest⟩
  exact step_cfg130_blank [] _

/-! ## §3 `137` rewind（验收 2）：恰 `w` 步 -/

/-- `137` 不停机（只看状态）。 -/
theorem cfg137_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z137, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

/-- **`137` 一步**：头格非空白 → 左移一格。 -/
theorem step_cfg137 (l r : List Alph) :
    realTM18b.step ⟨z137, l, symOf SG.z0, r⟩
      = ⟨z137, l.tail, l.headD blankA, symOf SG.z0 :: r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg137_not_halted l (symOf SG.z0) r)]
  simp only [realTM18b]
  rw [show delta18b z137 (symOf SG.z0) = (z137, symOf SG.z0, Dir.left) from by
    rw [delta18b_z137]
    simp [show symOf SG.z0 ≠ blankA from by decide]]
  cases l with
  | nil => rfl
  | cons b l' => rfl

/-- **`137` 撞空白**：一步回入口 `127`（rewind 结束，头必须停在 `blankA`）。 -/
theorem step_cfg137_blank (l r : List Alph) :
    realTM18b.step ⟨z137, l, blankA, r⟩ = ⟨z127, l, blankA, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg137_not_halted l blankA r)]
  simp only [realTM18b]
  rw [show delta18b z137 blankA = (z127, blankA, Dir.stay) from by
    rw [delta18b_z137]; simp]
  simp [TM.move]

/-- 走一格：`j+1` 格起点 → `j` 格起点。 -/
theorem step_walk137 (j : ℕ) (rest : List Alph) :
    realTM18b.step (walkCfg (j + 1) z137 rest) = walkCfg j z137 (symOf SG.z0 :: rest) := by
  cases j with
  | zero => simp [walkCfg, step_cfg137]
  | succ j' => simp [walkCfg, step_cfg137, List.replicate_succ]

/-- **`rewind_fold`（验收 2）**：左走 **恰 `w` 步**，头落 `blankA`。 -/
theorem rewind_fold (rest : List Alph) : ∀ w : ℕ,
    realTM18b.run w (walkCfg w z137 rest)
      = ⟨z137, [], blankA, List.replicate w (symOf SG.z0) ++ rest⟩
  | 0 => rfl
  | w + 1 => by
      rw [show realTM18b.run (w + 1) (walkCfg (w + 1) z137 rest)
            = realTM18b.run w (realTM18b.step (walkCfg (w + 1) z137 rest)) from rfl,
          step_walk137 w rest, rewind_fold (symOf SG.z0 :: rest) w]
      simp [List.replicate_succ', List.append_assoc]

/-- **`w` 步后头 = `blankA`**（收口点，不是字段首格）。 -/
theorem rewind_head_blank (rest : List Alph) (w : ℕ) :
    (realTM18b.run w (walkCfg w z137 rest)).head = blankA := by
  rw [rewind_fold rest w]

/-- rewind 收口：再 1 步回 `127`（头仍在 `blankA`）。 -/
theorem rewind_exit (rest : List Alph) (w : ℕ) :
    realTM18b.run (w + 1) (walkCfg w z137 rest)
      = ⟨z127, [], blankA, List.replicate w (symOf SG.z0) ++ rest⟩ := by
  rw [TM.run_add realTM18b w 1, rewind_fold rest w]
  change realTM18b.step ⟨z137, [], blankA, List.replicate w (symOf SG.z0) ++ rest⟩
    = ⟨z127, [], blankA, List.replicate w (symOf SG.z0) ++ rest⟩
  exact step_cfg137_blank [] _

/-! ## §4 复合：进位 + 出口 + 归位（验收 3） -/

/-- `129` 撞 `z0`：写 `z1`、左移转 `130`（进位收官边）。 -/
theorem step_cfg129_zero (l r : List Alph) :
    realTM18b.step ⟨z129, l, symOf SG.z0, r⟩
      = ⟨z130, l.tail, l.headD blankA, symOf SG.z1 :: r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg129_not_halted l (symOf SG.z0) r)]
  simp only [realTM18b]
  rw [show delta18b z129 (symOf SG.z0) = (z130, symOf SG.z1, Dir.left) from by
    rw [delta18b_z129]
    simp [show symOf SG.z0 ≠ symOf SG.z1 from by decide]]
  cases l with
  | nil => rfl
  | cons b l' => rfl

/-- **`carry_back_composite`（验收 3）**：从「字段 = `z1^j ++ z0 ++ rest`」的进位起点，
    `j` 步进位 + `1` 步出口 + `j` 步归位 = `j + (1 + j)` 步，落到 `130` 且头在 `blankA`。 -/
theorem carry_back_composite (rest : List Alph) (j : ℕ) :
    realTM18b.run (j + (1 + j))
      (⟨z129, [blankA],
        (List.replicate j (symOf SG.z1) ++ symOf SG.z0 :: rest).headD blankA,
        (List.replicate j (symOf SG.z1) ++ symOf SG.z0 :: rest).tail⟩ : Cfg Q18 Alph)
      = ⟨z130, [], blankA, List.replicate j (symOf SG.z0) ++ (symOf SG.z1 :: rest)⟩ := by
  have hc : realTM18b.run j
      (⟨z129, [blankA],
        (List.replicate j (symOf SG.z1) ++ symOf SG.z0 :: rest).headD blankA,
        (List.replicate j (symOf SG.z1) ++ symOf SG.z0 :: rest).tail⟩ : Cfg Q18 Alph)
      = ⟨z129, List.replicate j (symOf SG.z0) ++ [blankA], symOf SG.z0, rest⟩ :=
    carry_fold [blankA] (symOf SG.z0 :: rest) j
  have hs : realTM18b.step
      (⟨z129, List.replicate j (symOf SG.z0) ++ [blankA], symOf SG.z0, rest⟩ : Cfg Q18 Alph)
      = walkCfg j z130 (symOf SG.z1 :: rest) := by
    cases j with
    | zero => simp [walkCfg, step_cfg129_zero]
    | succ j' => simp [walkCfg, step_cfg129_zero, List.replicate_succ]
  calc realTM18b.run (j + (1 + j))
        (⟨z129, [blankA],
          (List.replicate j (symOf SG.z1) ++ symOf SG.z0 :: rest).headD blankA,
          (List.replicate j (symOf SG.z1) ++ symOf SG.z0 :: rest).tail⟩ : Cfg Q18 Alph)
      = realTM18b.run (1 + j)
          (⟨z129, List.replicate j (symOf SG.z0) ++ [blankA], symOf SG.z0, rest⟩
            : Cfg Q18 Alph) := by
        rw [TM.run_add realTM18b j (1 + j)]; exact congrArg _ hc
    _ = realTM18b.run j (walkCfg j z130 (symOf SG.z1 :: rest)) := by
        rw [show 1 + j = j + 1 from by omega,
            show realTM18b.run (j + 1)
                (⟨z129, List.replicate j (symOf SG.z0) ++ [blankA],
                  symOf SG.z0, rest⟩ : Cfg Q18 Alph)
              = realTM18b.run j (realTM18b.step
                ⟨z129, List.replicate j (symOf SG.z0) ++ [blankA],
                 symOf SG.z0, rest⟩) from rfl,
            hs]
    _ = ⟨z130, [], blankA, List.replicate j (symOf SG.z0) ++ (symOf SG.z1 :: rest)⟩ :=
        back_fold (symOf SG.z1 :: rest) j

/-! ## §5 复合步数式：与卡面 `t + t + w` 差多少 -/

/-- 进位 `t` + 出口 `1` + 归位 `t` + 出口 `1` + rewind `w` 的名义合成代价。 -/
def chainCost (w t : ℕ) : ℕ := t + (1 + t) + (1 + w)

/-- **复合步数式**：`chainCost w t = (t + t + w) + 2`——
    比卡面的 `t + t + w` 多 **2**，多的就是 `129→130`、`130→131` 两个出口步。 -/
theorem chainCost_eq (w t : ℕ) : chainCost w t = (t + t + w) + 2 := by
  unfold chainCost; omega

/-- 也就等于 `2*t + w + 2`。 -/
theorem chainCost_eq_two (w t : ℕ) : chainCost w t = 2 * t + w + 2 := by
  unfold chainCost; omega

/-- **`(5:ℕ) ≠ 4`**（卡面点名）。 -/
theorem five_ne_four : (5 : ℕ) ≠ 4 := by norm_num

/-- **`(10:ℕ) ≠ 8`**（卡面点名）。 -/
theorem ten_ne_eight : (10 : ℕ) ≠ 8 := by norm_num

/-- 真实例：`w = 5` 的 rewind 恰 5 步停在 `blankA`（不是 4——宽度不是 4）。 -/
theorem rewind_five_head :
    (realTM18b.run 5 (walkCfg 5 z137 ([] : List Alph))).head = blankA :=
  rewind_head_blank [] 5

/-- 同上，`4` 步时头还没到 `blankA`（`5 ≠ 4` 在机器上的影子）。 -/
theorem rewind_four_head_ne :
    (realTM18b.run 4 (walkCfg 5 z137 ([] : List Alph))).head ≠ blankA := by
  decide

/-! ## §6 数字 -/

-- `w = 5`、`k = 0..5` 的进位链长 `trailOnesW`
#eval (List.range 6).map (fun k => trailOnesW 5 k)
-- 复合代价 `chainCost 5 (trailOnesW 5 k)`：`carry + 1 + back + 1 + rewind`
#eval (List.range 6).map (fun k => chainCost 5 (trailOnesW 5 k))
-- 卡面式 `t + t + w` 与 `chainCost` 的差（恒为 2）
#eval (List.range 6).map (fun k => chainCost 5 (trailOnesW 5 k) - (trailOnesW 5 k + trailOnesW 5 k + 5))
-- rewind 5 步的终点
#eval (realTM18b.run 5 (walkCfg 5 z137 ([] : List Alph))).head == blankA
#eval (realTM18b.run 4 (walkCfg 5 z137 ([] : List Alph))).head == blankA

/-! ## §7 公理表 -/

#print axioms cfg130_not_halted
#print axioms delta18b_z130
#print axioms step_cfg130
#print axioms step_cfg130_blank
#print axioms step_walk130
#print axioms back_fold
#print axioms back_exit
#print axioms cfg137_not_halted
#print axioms step_cfg137
#print axioms step_cfg137_blank
#print axioms step_walk137
#print axioms rewind_fold
#print axioms rewind_head_blank
#print axioms rewind_exit
#print axioms step_cfg129_zero
#print axioms carry_back_composite
#print axioms chainCost_eq
#print axioms chainCost_eq_two
#print axioms five_ne_four
#print axioms ten_ne_eight
#print axioms rewind_five_head
#print axioms rewind_four_head_ne

end SavitchRewindFold
end PvsNP
