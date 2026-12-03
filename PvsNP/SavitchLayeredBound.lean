/-
# L10k · 层化接口：`IsLayered` ⇒ 空间界

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 这个接口做什么

把 L10h 的**动作序列**（`actionsOfRun M t c`，真机逐步的动作表）与 L10a 的
**层迹**（把动作切成若干「层」，每层右移 ≤ 一帧 `frameWidth n`）接到一起，
**纯列表算术，不碰真机 δ**：

* `IsLayered d fw acts`：`acts` 能切成 ≤ `d` 层、每层右移 ≤ `fw`；
* `rightMoves_flatten_le`：每层 ≤ `fw` ⇒ 展平右移数 ≤ 层数 × `fw`；
* `rightMoves_le_of_layered`：`IsLayered d fw acts ⇒ rightMoves acts ≤ d * fw`；
* `space_run_le_layered`：真机 `t` 步带面 ≤ 起始 + `d * frameWidth n`
  （= L10h 的 `space_run_le` ＋ 上式 ＋ `omega`；仍需 L10h 的无左移前提，
  见 `space_run_le` 的注释）；
* `spaceBudget_eq` / `space_run_le_budget`：`W n * frameWidth n = spaceBudget n`，
  于是深度 `d = log₂ n + 1` 时界落进 `spaceBudget n`；
* 非空转具体数：`d = 2, fw = 13`、两层各 13 右移 ⇒ `rightMoves = 26 = 2*13`、
  `26 ≠ 13`（界可达，且真的调用了一次 `rightMoves_le_of_layered`）。

## 口径修正（卡上的一处笔误）

卡上第 5 条写 `(Nat.log2 n + 1) * frameWidth n = spaceBudget n`，这**不成立**：
按定义 `spaceBudget n = W n * (3 W n + 1)`、`frameWidth n = 3 W n + 1`、而
`W n = Nat.log2 n + 2`，故逐字相等的是 **`W n * frameWidth n = spaceBudget n`**
（即 `(Nat.log2 n + 2) * frameWidth n = spaceBudget n`）。用 `log₂ n + 1` 只
得到**不等式** `≤`（本文件 `spaceBudget_from_depth_le` 给出），这也正是第 6 条
推论里 `d = log₂ n + 1` 仍能收进预算的原因。

## 🔴 仍是缺口

这是「**层迹 ⇒ 空间**」的接口。反向的「**真机轨迹 ⇒ 层迹**」（把 `realTM11`
的真实 δ 轨迹切成每层右移 ≤ `frameWidth n`、层数 ≤ `log₂ n + 1`）**仍是缺口**：
本文件及 `IsLayered` 只是把「若给了这样的层迹」和「空间界」接上，并未构造出
Savitch 递归所需的层迹本身。
-/

import PvsNP.SavitchRunActions

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchLayeredBound

open SavitchStackTM SavitchSpaceCount SavitchHSpaceInput SavitchGapBridge2

/-! ## §1 层化谓词 -/

/-- **`IsLayered d fw acts`**：动作序列 `acts` 可切成至多 `d` 层，每层右移数
≤ `fw`，且 `acts` 恰是各层顺序拼接（`layers.flatten`）。纯列表性质，不涉真机。 -/
def IsLayered (d fw : ℕ) (acts : List Move) : Prop :=
  ∃ layers : List (List Move),
    layers.length ≤ d ∧ (∀ L ∈ layers, rightMoves L ≤ fw) ∧ acts = layers.flatten

/-- 层化的直接消包：拿到层表、层数界、每层界、展平等式。 -/
theorem IsLayered.exists_layers {d fw : ℕ} {acts : List Move} (h : IsLayered d fw acts) :
    ∃ layers : List (List Move), layers.length ≤ d
      ∧ (∀ L ∈ layers, rightMoves L ≤ fw) ∧ acts = layers.flatten := h

/-! ## §2 展平右移数 ≤ 层数 × 帧宽 -/

/-- **`rightMoves_flatten_le`**：每层右移 ≤ `fw` ⇒ 展平右移 ≤ 层数 × `fw`。
对 `layers` 归纳走 `rightMoves_append`，或直接接 L10a 的
`rightMoves_flatten` + `sum_map_rightMoves_le`（本文件用后者，更短且不重复）。 -/
theorem rightMoves_flatten_le (layers : List (List Move)) (fw : ℕ)
    (h : ∀ L ∈ layers, rightMoves L ≤ fw) :
    rightMoves layers.flatten ≤ layers.length * fw := by
  rw [rightMoves_flatten]
  exact sum_map_rightMoves_le layers fw h

/-! ## §3 验收 1：`IsLayered` ⇒ `rightMoves ≤ d * fw` -/

/-- **`rightMoves_le_of_layered`（验收 1）**：层数 ≤ `d`、每层 ≤ `fw` ⇒
整串右移数 ≤ `d * fw`。 -/
theorem rightMoves_le_of_layered {d fw : ℕ} {acts : List Move}
    (h : IsLayered d fw acts) : rightMoves acts ≤ d * fw := by
  obtain ⟨layers, hlen, hframe, rfl⟩ := h
  have h1 := rightMoves_flatten_le layers fw hframe
  have h2 : layers.length * fw ≤ d * fw := Nat.mul_le_mul_right fw hlen
  omega

/-! ## §4 验收 2：接 L10h 的空间账 -/

/-- **`space_run_le_layered`（验收 2）**：真机 `M` 从 `c` 跑 `t` 步，若其动作序列
可层化为 ≤ `d` 层、每层右移 ≤ `frameWidth n`，则带面 ≤ 起始 + `d * frameWidth n`。
分子：`space_run_le`（L10h）给 `≤ c.space + rightMoves acts`，再用第 3 条替换
`rightMoves acts ≤ d * frameWidth n`。`hno` 是 L10h 的无左移前提（不可省）。 -/
theorem space_run_le_layered {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ)
    (t n d : ℕ) (hno : ∀ i < t, actionAt M (M.run i c) ≠ Move.left)
    (h : IsLayered d (frameWidth n) (actionsOfRun M t c)) :
    (M.run t c).space ≤ c.space + d * frameWidth n := by
  have h1 := space_run_le M c t hno
  have h2 := rightMoves_le_of_layered h
  omega

/-! ## §5 落进预算：`W n * frameWidth n = spaceBudget n` -/

/-- **`spaceBudget_eq`**：`W n * frameWidth n = spaceBudget n`（按定义展开，
`spaceBudget n = W n * (3 W n + 1)`、`frameWidth n = 3 W n + 1`，`rfl` 级）。
注意：卡上写的 `(Nat.log2 n + 1) * frameWidth n` **不等**（差一帧），
正确的逐字等式是 `W n`（`= Nat.log2 n + 2`）这版。 -/
theorem spaceBudget_eq (n : ℕ) : W n * frameWidth n = spaceBudget n := rfl

/-- 同一条等式的「深度」写法：`(Nat.log2 n + 2) * frameWidth n = spaceBudget n`。 -/
theorem spaceBudget_eq_depth (n : ℕ) :
    (Nat.log2 n + 2) * frameWidth n = spaceBudget n := rfl

/-- **`spaceBudget_from_depth_le`**：用深度上界 `d = log₂ n + 1` 时只有不等式
`(log₂ n + 1) * frameWidth n ≤ spaceBudget n`（比 `spaceBudget_eq` 少一帧，
但同侧，故够用）。 -/
theorem spaceBudget_from_depth_le (n : ℕ) :
    (Nat.log2 n + 1) * frameWidth n ≤ spaceBudget n := by
  rw [← spaceBudget_eq_depth]
  exact Nat.mul_le_mul_right (frameWidth n) (by omega)

/-! ## §6 推论：深度 `log₂ n + 1` 的层化 ⇒ `space ≤ 起始 + spaceBudget n` -/

/-- **`space_run_le_budget`**：层数 ≤ `log₂ n + 1`、每层右移 ≤ `frameWidth n` 时，
真机 `t` 步带面 ≤ 起始 + `spaceBudget n`（Savitch 工作空间预算）。 -/
theorem space_run_le_budget {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ)
    (t n : ℕ) (hno : ∀ i < t, actionAt M (M.run i c) ≠ Move.left)
    (h : IsLayered (Nat.log2 n + 1) (frameWidth n) (actionsOfRun M t c)) :
    (M.run t c).space ≤ c.space + spaceBudget n := by
  have h1 := space_run_le_layered M c t n (Nat.log2 n + 1) hno h
  have h2 := spaceBudget_from_depth_le n
  omega

/-! ## §7 非空转具体数：`d = 2, fw = 13`，两层各 13 右移，`26 ≠ 13` -/

/-- 两层 `replicate 13 .right` 确实构成 `IsLayered 2 13`：层数 `2 ≤ 2`、
每层 `rightMoves = 13 ≤ 13`、展平恰是 `++`。 -/
theorem isLayered_two_frames :
    IsLayered 2 13 (List.replicate 13 Move.right ++ List.replicate 13 Move.right) := by
  refine ⟨[List.replicate 13 Move.right, List.replicate 13 Move.right],
    by simp, ?_, ?_⟩
  · intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl <;> rw [rightMoves_replicate_right]
  · simp [List.flatten_cons]

/-- **`layered_two_frames_le`**：真调用一次第 3 条（验收 1 非空转），得
`rightMoves ≤ 2 * 13`。 -/
theorem layered_two_frames_le :
    rightMoves (List.replicate 13 Move.right ++ List.replicate 13 Move.right) ≤ 2 * 13 :=
  rightMoves_le_of_layered isLayered_two_frames

/-- **`rightMoves_two_frames`**：具体数 `rightMoves = 26`（`13 + 13`）。 -/
theorem rightMoves_two_frames :
    rightMoves (List.replicate 13 Move.right ++ List.replicate 13 Move.right) = 26 := by
  decide

/-- **`bound_attained_two_frames`**：界 `2 * 13 = 26` **取到**（不是松的），
且 `26 ≠ 13`（两层 ≠ 一层，界随 `d` 真增长）。 -/
theorem bound_attained_two_frames :
    rightMoves (List.replicate 13 Move.right ++ List.replicate 13 Move.right) = 2 * 13
      ∧ 2 * 13 = 26 ∧ (26 : ℕ) ≠ 13 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [rightMoves_two_frames]

/-- `d = 1` 的对照：单层 13 右移 ⇒ `rightMoves = 13`，`13 ≤ 1 * 13`（凑满一帧，仍不破界）。 -/
theorem one_frame_le :
    rightMoves (List.replicate 13 Move.right) ≤ 1 * 13
      ∧ rightMoves (List.replicate 13 Move.right) = 13 := by
  refine ⟨?_, by rw [rightMoves_replicate_right]⟩
  decide

/-- `d = 1` 也真调用一次第 3 条（`IsLayered 1 13` 的层表就是 `[[13 个 right]]`）。 -/
theorem isLayered_one_frame : IsLayered 1 13 (List.replicate 13 Move.right) := by
  refine ⟨[List.replicate 13 Move.right], by simp, ?_, ?_⟩
  · intro L hL
    simp only [List.mem_singleton] at hL
    subst hL
    rw [rightMoves_replicate_right]
  · simp

/-! ## §8 公理自检 -/

#print axioms IsLayered.exists_layers
#print axioms rightMoves_flatten_le
#print axioms rightMoves_le_of_layered
#print axioms space_run_le_layered
#print axioms spaceBudget_eq
#print axioms spaceBudget_eq_depth
#print axioms spaceBudget_from_depth_le
#print axioms space_run_le_budget
#print axioms isLayered_two_frames
#print axioms layered_two_frames_le
#print axioms rightMoves_two_frames
#print axioms bound_attained_two_frames
#print axioms one_frame_le
#print axioms isLayered_one_frame

end SavitchLayeredBound
end PvsNP
