/-
# L15l · 5 格玩具模型上「带短一步」的断点：相对偏移救不了，断的是控制流不是坐标系

只新建本文件 `PvsNP/SavitchBandShort.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 判决（先说不夸大）

1. **`R24p'`（头位置换成「相对块起点偏移」`head − 6`）在 11 格前缀 `sPad` 上整圈
   `0..34` 共 `35` 个点全过**（与 L15k 的 `R24p` 逐点一致）。
2. **在 5 格玩具 `sLap` 上只过 `0..11`（`12` 个点），断在第 `12` 点**：头位置 `9 ≠ 10`，
   相对偏移 `3 ≠ 4`，状态码 `2014 ≠ 2015`。→ **相对化没有修好玩具模型。**
3. **根因不是坐标系，是回扫的终止条件（撞空白）**：`t = 11` 时真机面偏移 `10` 是
   `some 2`（非空白，回扫继续，共 `11` 步），玩具面偏移 `10` 正是 `blankA = 4`
   （回扫立刻停，只 `1` 步）。回扫长度 `11 ≠ 1`，两边**步数**都不同。
4. **所以到 `t = 13` 状态码直接分叉**（`2014` vs `128`，玩具已进圈链、真机还在回扫），
   而且 `∀ ph, ¬ R24p' ph`——**任何相位、任何头坐标系都救不了**。带长改变的是控制流，
   不是标签位置；只有把带补到「偏移 10 仍非空白」（L15k 的 `sPad` 前缀）才成立。
5. 数字：`9 ≠ 10`，`34 ≠ 7`，`11 ≠ 1`，`35 ≠ 12`；前缀 `35/35`，玩具 `12/35`。
-/

import PvsNP.SavitchSimR24Phase

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchBandShort

open TM SavitchRealTM SavitchStackTM SavitchCombined SavitchScratchW
  SavitchWriteBack SavitchSimRel24 SavitchSimR24Phase SavitchBlockReset

/-! ## §1 相对偏移与 `R24p'` -/

/-- 头位置相对写回块起点（偏移 `6`）的偏移。块的绝对起点两边都是 `6`（写回相硬编码扫描 `6` 格）。 -/
def headOff (c : Cfg Q24 Alph) : ℕ := headPos24 c - 6

/-- **`R24p'`**：与 `R24p` 逐字相同，**唯一区别**是把头位置那一项换成 `headOff`
    （相对块起点的偏移），用于检验「带长不同只差一个平移」这个假设。 -/
def R24p' (ph : Phase) (cM cT : Cfg Q24 Alph) : Prop :=
  match ph with
  | .scan =>
      codeOf cT = codeOf cM ∧ headOff cT = headOff cM ∧ blkReal24 cT = blkM24 cM
  | .inBlock =>
      6 ≤ codeOf cT - 2000 ∧ codeOf cT - 2000 ≤ 13 ∧
      6 ≤ codeOf cM - 2000 ∧ codeOf cM - 2000 ≤ 13 ∧ headOff cT = headOff cM
  | .rescan =>
      codeOf cT = codeOf cM ∧ headOff cT = headOff cM ∧ blkLagging cM cT
  | .lapChain =>
      codeOf cT = codeOf cM ∧ headOff cT = headOff cM ∧ blkLagging cM cT
  | .done => R24 cT cM (modelK cM)

instance (ph : Phase) (cM cT : Cfg Q24 Alph) : Decidable (R24p' ph cM cT) := by
  cases ph <;> simp only [R24p', blkLagging] <;> infer_instance

/-! ## §2 定位（验收 1）：第 `12` 个点，头 `9 ≠ 10`、相对偏移 `3 ≠ 4` -/

/-- **第 `12` 个点分叉**：真机头 `9`、模型要 `10`；换成相对偏移仍是 `3 ≠ 4`。
    这就是「带短一步」在头位置上的落点。 -/
theorem toy_head_diverges :
    headPos24 (realTM24.run 12 cLap) = 9 ∧ headPos24 (realTM24.run 12 sLap) = 10 ∧
      headOff (realTM24.run 12 cLap) = 3 ∧ headOff (realTM24.run 12 sLap) = 4 := by
  decide

/-! ## §3 根因：回扫撞空白，两边步数就不同（`11` vs `1`） -/

/-- `t = 11`：真机面偏移 `10` 不是空白（读数 `some 2`），回扫还得往左走。 -/
theorem real_cell10_nonblank :
    (SavitchSimRel24.band24 (realTM24.run 11 cLap))[10]? ≠ some blankA := by decide

/-- `t = 11`：玩具面偏移 `10` **就是空白**（`blankA = 4`，`some 4`），回扫当场停。 -/
theorem toy_cell10_blank :
    (SavitchSimRel24.band24 (realTM24.run 11 sLap))[10]? = some blankA := by decide

/-- 真机在回扫态（码 `2014`）待 `11` 步（`t = 11..21`）。 -/
theorem rewind_len_real :
    ((List.range 35).filter (fun i =>
      decide (codeOf (realTM24.run i cLap) = 2014))).length = 11 := by decide

/-- 玩具只待 `1` 步（`t = 11`）就被空白弹出去。 -/
theorem rewind_len_toy :
    ((List.range 35).filter (fun i =>
      decide (codeOf (realTM24.run i sLap) = 2014))).length = 1 := by decide

/-- **`11 ≠ 1`**（回扫步数差 `10` 步，不是一格）。 -/
theorem num_eleven_ne_one : (11 : ℕ) ≠ 1 := by decide

/-! ## §4 相对化不够：`t = 12` 断，`t = 13` 连相位都救不了 -/

/-- 玩具上 `R24p'` 在第 `12` 点就断。 -/
theorem toy_breaks_12 :
    ¬ R24p' (phaseOf (realTM24.run 12 cLap)) (realTM24.run 12 sLap)
      (realTM24.run 12 cLap) := by decide

/-- `t = 13` 状态码分叉：真机 `2014`（回扫中），玩具 `128`（已进圈链）。 -/
theorem toy_code_fork_13 :
    codeOf (realTM24.run 13 cLap) = 2014 ∧ codeOf (realTM24.run 13 sLap) = 128 := by decide

/-- **任何相位都过不了第 `13` 点**（不只是 `rescan`）：相位关系五种口径全 `false`。 -/
theorem toy_breaks_all_phases_13 :
    ∀ ph : Phase, ¬ R24p' ph (realTM24.run 13 sLap) (realTM24.run 13 cLap) := by
  intro ph
  cases ph <;> decide

/-- 玩具上 `0..11`（`12` 个点）仍过（与 L15k 的 `R24p` 一致，只差头坐标系）。 -/
theorem toy_holds_12 :
    ∀ i : Fin 12, R24p' (phaseOf (realTM24.run i.1 cLap)) (realTM24.run i.1 sLap)
      (realTM24.run i.1 cLap) := by decide

/-! ## §5 前缀 `sPad` 上整圈全过（验收 2，真过的那条带长） -/

/-- **`R24p'` 在 11 格前缀上 `0..34` 共 `35` 个点全过**。 -/
theorem R24p'_holds_prefix :
    ∀ i : Fin 35, R24p' (phaseOf (realTM24.run i.1 cLap)) (realTM24.run i.1 sPad)
      (realTM24.run i.1 cLap) := by decide

/-- 前缀计数 `35`。 -/
theorem count_prefix :
    ((List.range 35).filter (fun i =>
      decide (R24p' (phaseOf (realTM24.run i cLap)) (realTM24.run i sPad)
        (realTM24.run i cLap)))).length = 35 := by decide

/-- 玩具计数 `12`（如实：不到 `35`）。 -/
theorem count_toy :
    ((List.range 35).filter (fun i =>
      decide (R24p' (phaseOf (realTM24.run i cLap)) (realTM24.run i sLap)
        (realTM24.run i cLap)))).length = 12 := by decide

/-! ## §6 等价性（验收 3）：头在块右侧时相对偏移 ⇔ 绝对位置，没有偷偷放松 -/

/-- 两侧头都在块起点右侧（`≥ 6`，正常相位恒成立）时，`R24p'` 与 `R24p` 逐相位等价。 -/
theorem R24p'_iff_R24p (ph : Phase) (cM cT : Cfg Q24 Alph)
    (hM : 6 ≤ headPos24 cM) (hT : 6 ≤ headPos24 cT) :
    (R24p' ph cM cT ↔ R24p ph cM cT) := by
  cases ph with
  | scan =>
      simp only [R24p', R24p, headOff]
      constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, by omega, c⟩
  | inBlock =>
      simp only [R24p', R24p, headOff]
      constructor <;> rintro ⟨a, b, c, d, e⟩ <;> exact ⟨a, b, c, d, by omega⟩
  | rescan =>
      simp only [R24p', R24p, headOff]
      constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, by omega, c⟩
  | lapChain =>
      simp only [R24p', R24p, headOff]
      constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, by omega, c⟩
  | done => exact Iff.rfl

/-- 等带长（前缀）上两条关系的 `35` 点向量逐点等价——相对化没放松任何一点。 -/
theorem R24p'_eq_R24p_prefix :
    (∀ i : Fin 35, R24p (phaseOf (realTM24.run i.1 cLap)) (realTM24.run i.1 sPad)
        (realTM24.run i.1 cLap))
      ↔ (∀ i : Fin 35, R24p' (phaseOf (realTM24.run i.1 cLap)) (realTM24.run i.1 sPad)
        (realTM24.run i.1 cLap)) := by decide

/-! ## §7 数字 -/

/-- **`9 ≠ 10`**（第 `12` 点的两个头位置）。 -/
theorem num_nine_ne_ten : (9 : ℕ) ≠ 10 := by decide

/-- **`34 ≠ 7`**（整圈 `34` 步 vs L15j 直接保持的 `7` 步）。 -/
theorem num_34_ne_seven : (34 : ℕ) ≠ 7 := by decide

/-- **`35 ≠ 12`**（前缀 `35` 个点全过，玩具只有 `12` 个点）。 -/
theorem num_35_ne_12 : (35 : ℕ) ≠ 12 := by decide

#eval ((List.range 35).filter (fun i =>
  decide (R24p' (phaseOf (realTM24.run i cLap)) (realTM24.run i sPad)
    (realTM24.run i cLap)))).length
#eval ((List.range 35).filter (fun i =>
  decide (R24p' (phaseOf (realTM24.run i cLap)) (realTM24.run i sLap)
    (realTM24.run i cLap)))).length
#eval (headPos24 (realTM24.run 12 cLap), headPos24 (realTM24.run 12 sLap),
  headOff (realTM24.run 12 cLap), headOff (realTM24.run 12 sLap))
#eval (codeOf (realTM24.run 13 cLap), codeOf (realTM24.run 13 sLap))
#eval ((SavitchSimRel24.band24 (realTM24.run 11 cLap))[10]?,
  (SavitchSimRel24.band24 (realTM24.run 11 sLap))[10]?, blankA)

/-! ## §8 公理表 -/

#print axioms toy_head_diverges
#print axioms real_cell10_nonblank
#print axioms toy_cell10_blank
#print axioms rewind_len_real
#print axioms rewind_len_toy
#print axioms num_eleven_ne_one
#print axioms toy_breaks_12
#print axioms toy_code_fork_13
#print axioms toy_breaks_all_phases_13
#print axioms toy_holds_12
#print axioms R24p'_holds_prefix
#print axioms count_prefix
#print axioms count_toy
#print axioms R24p'_iff_R24p
#print axioms R24p'_eq_R24p_prefix
#print axioms num_nine_ne_ten
#print axioms num_34_ne_seven
#print axioms num_35_ne_12

end SavitchBandShort
end PvsNP
