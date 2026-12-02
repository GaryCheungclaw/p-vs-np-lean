/-
# L7ej · 递归主体：`descend` 之后回上一层并合并结果（`popMerge` / `twoLevel`）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 交付

1. **`popMerge`**：子问题算完后弹掉子帧（`popNoPend`，`frameWidth n` 微步），
   再合并一步：存在型 `orr`（∨）、全称型 `acc`（∧，直接复用 `realTM5` 的累积相与）。
   步数闭式 `frameWidth n + 1`；出口构型（`stack`/`scratch`/`carry`/`ph`）逐字
   → `popMerge_run`。
2. **`childRound`**：压子帧（`2·frameWidth n` 微步）→ 弹帧合并（`frameWidth n + 1`），
   整轮栈面回原样，累积值 = `m p b` → `childRound_run`。
3. **`twoLevel`（验收）**：父 → 左子 → 回父 → 右子 → 回父，一整轮，
   出口 = 原栈、`scratch = []`、`carry = mo (ma p b₁) b₂`、`ph = .pushRd`
   → `twoLevel_run`；步数 `6·frameWidth n + 2` → `twoLevelSteps_closed`。
4. **状态数**：本文件复用 `SavitchNoPend.K`（8 相位 × 4 进位 = **32**，不随 `n` 变）。
   若真机加一个 `merge` 相位，则字面 `9 × 4 = 36`，仍不随 `n` 变（`stateCountMerge_*`）。
5. **判完整交替量词还差什么**：见 §6（量词类型入帧、父累加值读回、base 出口改写、
   深度控制）。

## 诚实标注

合并动作 `mergeStepK` 与 `SavitchNoPend.backStep` 同口径：是一个设计层命名步
（进位符 `:= m p b`，`ph := .pushRd`），不是 `copyStep` 自动机里的相位分支。
`p`（父层累加值）按参数传入；真机要从父帧 `c` 字段读回（`W n` 格），本文件没写那条
读帧前缀机——这是「完整递归」的缺口之一，见 §6。
-/

import PvsNP.SavitchNoPend
import PvsNP.SavitchPairRead
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchRecurse

open SavitchStackTM SavitchNoPend SavitchPairRead

/-! ## §1 合并语义：存在型 ∨ / 全称型 ∧ -/

/-- **累积析取**：`.bl` 是「未读」中性元；`z1` 吸收一切；其余按 `z0 ∨ z0 = z0`。 -/
def orr : SG → SG → SG
  | .bl, s => s
  | s, .bl => s
  | .z1, _ => .z1
  | _, .z1 => .z1
  | _, _ => .z0

theorem orr_bl_left (s : SG) : orr SG.bl s = s := by cases s <;> rfl
theorem orr_bl_right (s : SG) : orr s SG.bl = s := by cases s <;> rfl
theorem orr_00 : orr SG.z0 SG.z0 = SG.z0 := rfl
theorem orr_01 : orr SG.z0 SG.z1 = SG.z1 := rfl
theorem orr_10 : orr SG.z1 SG.z0 = SG.z1 := rfl
theorem orr_11 : orr SG.z1 SG.z1 = SG.z1 := rfl

/-- 存在型合并 = `orr`。 -/
def mergeOr (p b : SG) : SG := orr p b

/-- 全称型合并 = `acc`（`realTM5` 的累积相与，`L7ei` 已证真合取表）。 -/
def mergeAnd (p b : SG) : SG := acc p b

theorem mergeAnd_11 : mergeAnd SG.z1 SG.z1 = SG.z1 := acc_tt
theorem mergeAnd_10 : mergeAnd SG.z1 SG.z0 = SG.z0 := acc_tf
theorem mergeAnd_01 : mergeAnd SG.z0 SG.z1 = SG.z0 := acc_ft
theorem mergeAnd_00 : mergeAnd SG.z0 SG.z0 = SG.z0 := acc_ff

/-! ## §2 设计层压帧（任意帧表，`2·|f|` 微步，无队列） -/

/-- 把 `f` 倒序放上源段，`|f|` 个 `copyOne` 周期（每周期 = 2 微步）压到栈顶。 -/
def pushFrameK (f : List SG) (s : K) : K :=
  copyOne^[f.length] ⟨s.carry, .pushRd, s.stack, f.reverse⟩

/-- **`pushFrameK_run`**：压完后栈顶 = `f ++ 原栈`、源段清空、相位回 `pushRd`。 -/
theorem pushFrameK_run (f : List SG) (s : K) :
    (pushFrameK f s).stack = f ++ s.stack ∧
    (pushFrameK f s).scratch = [] ∧
    (pushFrameK f s).ph = .pushRd := by
  unfold pushFrameK
  obtain ⟨h1, h2, h3⟩ := copyN_spec f.length s.carry f.reverse s.stack (by simp)
  refine ⟨?_, ?_, h3⟩
  · rw [h1, List.take_of_length_le (by simp), List.reverse_reverse]
  · rw [h2]
    exact List.drop_eq_nil_of_le (by simp)

/-- 一步 `copyOne` 恰是两微步（定义即 `copyStep ∘ copyStep`）。 -/
theorem copyOne_two (s : K) : copyOne s = copyStep (copyStep s) := rfl

/-- `k` 个周期 = `2k` 微步。 -/
theorem copyStep_iterate_two (k : ℕ) (s : K) :
    copyStep^[2 * k] s = copyOne^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      have h : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [h, Function.iterate_add_apply]
      show copyStep^[2 * k] (copyOne s) = copyOne^[k + 1] s
      rw [ih (copyOne s)]
      simp [Function.iterate_add_apply]

/-- **压帧步数闭式**：`pushFrameK` 就是 `2·|f|` 个 `copyStep`。 -/
theorem pushFrameK_cost (f : List SG) (s : K) :
    pushFrameK f s
      = copyStep^[2 * f.length] ⟨s.carry, .pushRd, s.stack, f.reverse⟩ := by
  unfold pushFrameK
  rw [copyStep_iterate_two]

/-! ## §3 `popMerge`：弹子帧 + 合并进位 -/

/-- 合并单步（设计层命名步，同 `backStep` 口径）：进位符 `:= m p b`，转 `pushRd`。 -/
def mergeStepK (m : SG → SG → SG) (p b : SG) (s : K) : K :=
  { s with carry := m p b, ph := .pushRd }

/-- **`popMerge`**：`frameWidth n` 微步弹掉栈顶子帧，再 1 步把子结果 `b` 与父值 `p`
合并进进位符（存在型 `mergeOr` / 全称型 `mergeAnd`）。 -/
def popMerge (m : SG → SG → SG) (p b : SG) (n : ℕ) (s : K) : K :=
  mergeStepK m p b (popNoPend n s)

/-- 合并步数（闭式）：`frameWidth n + 1`。 -/
def popMergeSteps (n : ℕ) : ℕ := frameWidth n + 1

theorem popMergeSteps_eq (n : ℕ) : popMergeSteps n = frameWidth n + 1 := rfl

/-- **`popMerge_run`（验收 1）**：出口构型四字段逐字——
栈面恰少一帧、草稿段不动、进位符 = `m p b`、相位 `pushRd`。 -/
theorem popMerge_run (m : SG → SG → SG) (p b : SG) (n : ℕ) (s : K) :
    (popMerge m p b n s).stack = s.stack.drop (frameWidth n) ∧
    (popMerge m p b n s).scratch = s.scratch ∧
    (popMerge m p b n s).carry = m p b ∧
    (popMerge m p b n s).ph = .pushRd := by
  obtain ⟨h1, h2⟩ := popNoPend_run n s
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact h1
  · exact h2

/-- 步数的字面展开：`eraseStep^[frameWidth n]` + 1 个合并步。 -/
theorem popMerge_cost (m : SG → SG → SG) (p b : SG) (n : ℕ) (s : K) :
    popMerge m p b n s
      = { eraseStep^[frameWidth n] s with carry := m p b, ph := .pushRd } := by
  unfold popMerge mergeStepK popNoPend
  rfl

/-! ## §4 `childRound`：压 → 弹 → 合并，一整层 -/

/-- 一层子问题：压父帧的副本（同 `n`/`l`/`r`/`c` 的整帧）→ 弹掉 → 合并子结果。 -/
def childRound (m : SG → SG → SG) (n l r c : ℕ) (p b : SG) (s : K) : K :=
  popMerge m p b n (pushFrameK (frame n l r c) s)

/-- 一层步数（闭式）：压 `2·fw` + 弹合并 `fw+1`。 -/
def childRoundSteps (n : ℕ) : ℕ := 2 * frameWidth n + (frameWidth n + 1)

theorem childRoundSteps_closed (n : ℕ) : childRoundSteps n = 3 * frameWidth n + 1 := by
  unfold childRoundSteps
  ring

/-- **`childRound_run`**：栈面回原样（帧数是 `frameWidth n`，弹满）、草稿段回 `[]`、
进位符 = `m p b`、相位 `pushRd`。 -/
theorem childRound_run (m : SG → SG → SG) (n l r c : ℕ) (p b : SG) (s : K)
    (hs : s.scratch = []) :
    (childRound m n l r c p b s).stack = s.stack ∧
    (childRound m n l r c p b s).scratch = [] ∧
    (childRound m n l r c p b s).carry = m p b ∧
    (childRound m n l r c p b s).ph = .pushRd := by
  unfold childRound
  obtain ⟨h1, h2, h3, h4⟩ :=
    popMerge_run m p b n (pushFrameK (frame n l r c) s)
  obtain ⟨g1, g2, g3⟩ := pushFrameK_run (frame n l r c) s
  rw [h2, g2]
  refine ⟨?_, rfl, h3, h4⟩
  rw [h1, g1, ← frame_length n l r c, List.drop_left]

/-! ## §5 `twoLevel`：父 → 左子 → 回父 → 右子 → 回父（验收 3） -/

/-- 一整轮：左子（全称 `ma`）→ 右子（存在 `mo`），两轮都把栈面带回父层。 -/
def twoLevel (mo ma : SG → SG → SG) (n : ℕ)
    (l₁ r₁ c₁ l₂ r₂ c₂ : ℕ) (p b₁ b₂ : SG) (s : K) : K :=
  childRound mo n l₂ r₂ c₂
    (childRound ma n l₁ r₁ c₁ p b₁ s).carry b₂
    (childRound ma n l₁ r₁ c₁ p b₁ s)

/-- 一整轮步数（闭式）：两条腿各 `3·fw+1`。 -/
def twoLevelSteps (n : ℕ) : ℕ := 2 * childRoundSteps n

theorem twoLevelSteps_closed (n : ℕ) : twoLevelSteps n = 6 * frameWidth n + 2 := by
  unfold twoLevelSteps childRoundSteps
  ring

/-- **`twoLevel_run`（验收）**：一整轮跑完，构型逐字——
原栈、`scratch = []`、`carry = mo (ma p b₁) b₂`、`ph = .pushRd`。 -/
theorem twoLevel_run (mo ma : SG → SG → SG) (n : ℕ)
    (l₁ r₁ c₁ l₂ r₂ c₂ : ℕ) (p b₁ b₂ : SG) (s : K) (hs : s.scratch = []) :
    (twoLevel mo ma n l₁ r₁ c₁ l₂ r₂ c₂ p b₁ b₂ s).stack = s.stack ∧
    (twoLevel mo ma n l₁ r₁ c₁ l₂ r₂ c₂ p b₁ b₂ s).scratch = [] ∧
    (twoLevel mo ma n l₁ r₁ c₁ l₂ r₂ c₂ p b₁ b₂ s).carry = mo (ma p b₁) b₂ ∧
    (twoLevel mo ma n l₁ r₁ c₁ l₂ r₂ c₂ p b₁ b₂ s).ph = .pushRd := by
  unfold twoLevel
  obtain ⟨h1, h2, h3, h4⟩ := childRound_run ma n l₁ r₁ c₁ p b₁ s hs
  obtain ⟨g1, g2, g3, g4⟩ :=
    childRound_run mo n l₂ r₂ c₂ (childRound ma n l₁ r₁ c₁ p b₁ s).carry b₂
      (childRound ma n l₁ r₁ c₁ p b₁ s) h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g1, h1]
  · rw [g2]
  · rw [g3, h3]
  · rw [g4]

/-- 存在型一整轮：`orr` 两次 —— 父 `z0`、左 `z0`、右 `z1` ⇒ 右子见证即真。 -/
theorem twoLevel_or_witness (n : ℕ) (l₁ r₁ c₁ l₂ r₂ c₂ : ℕ) (s : K)
    (hs : s.scratch = []) :
    (twoLevel mergeOr mergeOr n l₁ r₁ c₁ l₂ r₂ c₂ SG.z0 SG.z0 SG.z1 s).carry
      = SG.z1 := by
  obtain ⟨_, _, hc, _⟩ := twoLevel_run mergeOr mergeOr n l₁ r₁ c₁ l₂ r₂ c₂
    SG.z0 SG.z0 SG.z1 s hs
  rw [hc]
  rfl

/-- 全称型一整轮：`acc` 两次 —— 父 `z1`、左 `z1`、右 `z0` ⇒ 右子反例即假。 -/
theorem twoLevel_and_counterexample (n : ℕ) (l₁ r₁ c₁ l₂ r₂ c₂ : ℕ) (s : K)
    (hs : s.scratch = []) :
    (twoLevel mergeAnd mergeAnd n l₁ r₁ c₁ l₂ r₂ c₂ SG.z1 SG.z1 SG.z0 s).carry
      = SG.z0 := by
  obtain ⟨_, _, hc, _⟩ := twoLevel_run mergeAnd mergeAnd n l₁ r₁ c₁ l₂ r₂ c₂
    SG.z1 SG.z1 SG.z0 s hs
  rw [hc]
  rfl

/-! ## §6 状态数与「完整交替量词还差什么」 -/

/-- 本文件复用 `K`/`Ph`：状态数仍 32（8 相位 × 4 进位），不随 `n` 变。 -/
theorem recurse_state_count (n : ℕ) : stateCountFor n = 32 := stateCountFor_eq n
theorem recurse_state_indep (n m : ℕ) : stateCountFor n = stateCountFor m :=
  stateCountFor_indep n m

/-- 若真机加 `merge` 相位：9 相位 × 4 进位 = 字面 36（仍不随 `n` 变）。 -/
def stateCountMerge (_n : ℕ) : ℕ := 9 * 4
theorem stateCountMerge_eq (n : ℕ) : stateCountMerge n = 36 := rfl
theorem stateCountMerge_indep (n m : ℕ) : stateCountMerge n = stateCountMerge m := rfl

/-- 判完整「∀∃ 交替」还差的四件（逐条对应正文）。 -/
def missingForAlternation : List String :=
  ["量词类型随帧存（frame 目前只有 l/r/c 三个 W 位字段，无类型位）",
   "父层累加值 p 从父帧 c 字段读回（W n 格读帧前缀机，本文件按参数传入）",
   "base 出口改写：test 现在直接 halt，递归主体要写结果位进栈顶并进 back",
   "深度控制：递归到深度 d 停止下潜的深度计数器（本文件按固定两层脚本）"]

theorem missingForAlternation_length : missingForAlternation.length = 4 := rfl

/-! ## §7 数值自检（真跑一整轮，构型逐字） -/

def demoStart : K := ⟨SG.bl, .pushRd, [], []⟩

#eval frameWidth 4
#eval twoLevelSteps 4
#eval (twoLevel mergeOr mergeAnd 4 0 1 0 1 2 0 SG.z0 SG.z1 SG.z0 demoStart).stack
#eval (twoLevel mergeOr mergeAnd 4 0 1 0 1 2 0 SG.z0 SG.z1 SG.z0 demoStart).carry
#eval (twoLevel mergeOr mergeAnd 4 0 1 0 1 2 0 SG.z0 SG.z1 SG.z0 demoStart).scratch
#eval (twoLevel mergeOr mergeAnd 4 0 1 0 1 2 0 SG.z0 SG.z1 SG.z0 demoStart).ph
#eval (twoLevel mergeAnd mergeAnd 4 0 1 0 1 2 0 SG.z1 SG.z1 SG.z0 demoStart).carry
#eval stateCountMerge 100

example : twoLevelSteps 4 = 6 * frameWidth 4 + 2 := twoLevelSteps_closed 4
example : popMergeSteps 4 = 14 := rfl
example : stateCountFor 7 = 32 := rfl

/-! ## §8 公理自检 -/

#print axioms orr_01
#print axioms mergeAnd_10
#print axioms pushFrameK_run
#print axioms copyStep_iterate_two
#print axioms pushFrameK_cost
#print axioms popMerge_run
#print axioms childRound_run
#print axioms childRoundSteps_closed
#print axioms twoLevel_run
#print axioms twoLevelSteps_closed
#print axioms twoLevel_or_witness
#print axioms twoLevel_and_counterexample

end SavitchRecurse
end PvsNP
