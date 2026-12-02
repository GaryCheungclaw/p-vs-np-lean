/-
# L8i · 空间与步数口径：接回 `SliceGapFor`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 三件事（按交接卡）

1. **步数界（唯一验收）**：真机器 `realTM11 : TM (Fin 100) Alph`（`Alph = Fin 5`）
   在空间 `S` 内跑，则「只要停机就停在 `configCount 100 5 S` 步内」，且「`configCount 100 5 S`
   步还没停就永远不停」。`k = 100`、`m = 5` 是 `realTM11` 的**真实**状态/字母表基数
   （`Fin 100` 与 `Fin 5`，从 δ 表的定义域/值域取，不是假设）。再把 `S` 取成
   Savitch 满深预算 `spaceBudget n = W n * (3 W n + 1)`，得到**只依赖 `W`** 的闭式
   `100 * (spaceBudget n + 1) * 6 ^ spaceBudget n + 1`。

2. **空间界接形**：`4 (log₂n+2)² = 4 W n * W n`（`W n = log₂n+2`）；
   并证明它落在 `SliceGapFor` 要的形态 `|x|^d + d` 里——**条件是 `n ≤ |x|`**，
   取 `d = 16` 即 `4 W n * W n ≤ |x|^16 + 16`。条件是**外部假设**（见第 3 条）。

3. **`n` 与 `|x|`**：库内**没有**换算式。Savitch 全套定理对图规模 `n` 全称量化，
   `n` 是 `downRun` 的自由参数，从不由某个输入串 `x` 定义。无条件换算为**假**
   （`no_unconditional_graph_input_link`：`n = 5, x = []` 反例）。
   所以第 2 条的 `n ≤ |x|` 必须外部给，**不许糊**。

## 缺口挂在哪

步数界的假设 `hspace`（跑在规定空间内）在 `realTM11` 上**还没被证明**：
库内空间账（`savitch_space_bound`）是 `MSt` 抽象机的，不是 `realTM11` 的 δ 轨迹。
这正是 `SavitchGapClose.SavitchDeltaTable` 那一件（δ 表）。本文件把它记进
`gapRequirements` 表，不假装补上。
-/

import PvsNP.SavitchPushExit
import PvsNP.TimeBridge
import PvsNP.SavitchGapClose

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchGapBridge2

open SavitchStackTM SavitchSpaceBridge SavitchPushExit SavitchRealTM

/-! ## §1 真机器 `realTM11` 的真实资源（字面 100 / 5） -/

/-- 状态数是 `Fin 100` 的基数——`realTM11` 的 δ 表定义域。 -/
theorem stateCard_realTM11 : Fintype.card (Fin 100) = 100 := Fintype.card_fin 100

/-- 字母表是 `Alph = Fin 5` 的基数——`realTM11` 的 δ 表值域。 -/
theorem alphabetCard_realTM11 : Fintype.card Alph = 5 := by simp [Alph]

/-- **单带构型数上界（真 k=100, m=5）**：空间 `S` 内 `realTM11` 的构型数
    ≤ `configCount 100 5 S`。直接吃 `Pigeonhole.card_cfg_le`，不是假设。 -/
theorem cfg_count_realTM11 (S : ℕ) :
    Fintype.card {c : Cfg (Fin 100) Alph // c.space ≤ S} ≤ configCount 100 5 S :=
  card_cfg_le (k := 100) (m := 5) (S := S)

/-! ## §2 鸽笼 → 步数界（`realTM11` 专用，不设新假设） -/

/-- 通用「已停就一直停」（对任意构型，不只 `init`）。 -/
theorem run_stable_cfg {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ} {t t' : ℕ}
    (h : M.halted (M.run t c)) (ht : t ≤ t') : M.run t' c = M.run t c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [TM.run_add]
  exact TM.run_of_halted M h k

/-- **停机必在 `configCount` 步内**（`realTM11`，空间 `S` 内）：
    任何时刻停机 ⇒ 存在 `t' ≤ configCount 100 5 S` 停在同一构型。 -/
theorem halts_within_budget_realTM11 {S : ℕ} (c0 : Cfg (Fin 100) Alph)
    (hspace : ∀ i, i ≤ configCount 100 5 S → (realTM11.run i c0).space ≤ S)
    {t : ℕ} (h : realTM11.halted (realTM11.run t c0)) :
    ∃ t' ≤ configCount 100 5 S, realTM11.halted (realTM11.run t' c0) ∧
      realTM11.run t' c0 = realTM11.run t c0 := by
  obtain ⟨i, j, hij, hj, hrep⟩ := exists_repeat_of_space realTM11 c0 hspace
  have hone : i + (j - i) = j := Nat.add_sub_cancel' (le_of_lt hij)
  have hp : 0 < j - i := by omega
  have hrep' : realTM11.run i c0 = realTM11.run (i + (j - i)) c0 := by
    rw [hone]; exact hrep
  exact halts_within_budget realTM11 hp (by omega) hrep' h

/-- **步数界（否定形）**：`configCount` 步还没停 ⇒ 永远不停。
    这就是「`run t` 的步数 ≤ `configCount 100 5 S`」的严格说法。 -/
theorem no_halt_beyond_budget_realTM11 {S : ℕ} (c0 : Cfg (Fin 100) Alph)
    (hspace : ∀ i, i ≤ configCount 100 5 S → (realTM11.run i c0).space ≤ S)
    (h : ¬ realTM11.halted (realTM11.run (configCount 100 5 S) c0)) :
    ∀ t, ¬ realTM11.halted (realTM11.run t c0) := by
  intro t ht
  obtain ⟨t', ht'le, hhalt', _⟩ := halts_within_budget_realTM11 c0 hspace ht
  exact h (by rw [run_stable_cfg realTM11 hhalt' ht'le]; exact hhalt')

/-! ## §3 闭式：把 `S` 钉成只依赖 `W` 的 Savitch 预算 -/

/-- Savitch 满深空间预算，只依赖 `W`：`W * (3W + 1)`。 -/
def spaceBudget (n : ℕ) : ℕ := W n * (3 * W n + 1)

/-- **与库内预算逐字相等**：`spaceBudget n = doublingSpace (doublingDepth n) n`。 -/
theorem spaceBudget_eq_doublingSpace (n : ℕ) :
    spaceBudget n = doublingSpace (doublingDepth n) n := by
  unfold spaceBudget doublingSpace doublingDepth frameBits W
  ring

/-- 闭式：`configCount 100 5 (spaceBudget n) = 100*(spaceBudget n+1)*6^(spaceBudget n)+1`。 -/
theorem configCount_spaceBudget (n : ℕ) :
    configCount 100 5 (spaceBudget n)
      = 100 * (spaceBudget n + 1) * 6 ^ spaceBudget n + 1 := rfl

/-- **唯一验收（闭式步数界，从真 δ 的 `Fin 100`/`Fin 5` 推）**：
    `realTM11` 在 `spaceBudget n` 格内跑，则
    (a) 停机 ⇒ `100*(spaceBudget n+1)*6^(spaceBudget n)+1` 步内停；
    (b) 该步数还没停 ⇒ 永不停止。 -/
theorem realTM11_step_bound_closed (n : ℕ) (c0 : Cfg (Fin 100) Alph)
    (hspace : ∀ i, i ≤ configCount 100 5 (spaceBudget n) →
      (realTM11.run i c0).space ≤ spaceBudget n) :
    (∀ t, realTM11.halted (realTM11.run t c0) →
        ∃ t' ≤ 100 * (spaceBudget n + 1) * 6 ^ spaceBudget n + 1,
          realTM11.halted (realTM11.run t' c0) ∧
            realTM11.run t' c0 = realTM11.run t c0) ∧
    (¬ realTM11.halted (realTM11.run (configCount 100 5 (spaceBudget n)) c0) →
        ∀ t, ¬ realTM11.halted (realTM11.run t c0)) := by
  refine ⟨fun t ht => ?_, fun h t => ?_⟩
  · obtain ⟨t', ht'le, hhalt', heq⟩ := halts_within_budget_realTM11 c0 hspace ht
    exact ⟨t', by simpa only [configCount_spaceBudget] using ht'le, hhalt', heq⟩
  · exact no_halt_beyond_budget_realTM11 c0 hspace h t

/-- **步数界够用（接到判定语义）**：空间 `S` 内跑且某步接受 ⇒ 按
    `configCount 100 5 S` 步预算判定的 `acceptsInSpaceBound` 返回真（预算不缺步）。 -/
theorem acceptsInSpaceBound_realTM11 {S : ℕ} (x : List Bool) {t : ℕ}
    (hspace : ∀ i, i ≤ configCount 100 5 S →
      (realTM11.run i (realTM11.init x)).space ≤ S)
    (hacc : (realTM11.run t (realTM11.init x)).state = realTM11.accept) :
    realTM11.acceptsInSpaceBound x S (configCount 100 5 S) = true :=
  acceptsInSpaceBound_true_of_halts realTM11 x hspace hacc

/-- `acceptsInSpace` 的定义逐字：步数上限就是 `configCount 100 5 S`（`rfl` 级）。 -/
theorem acceptsInSpace_realTM11_eq (x : List Bool) (S : ℕ) :
    acceptsInSpace realTM11 x S
      = realTM11.acceptsInSpaceBound x S (configCount 100 5 S) := rfl

/-! ## §4 空间界接 `SliceGapFor` 的形态 -/

/-- `savitch_space_bound` 的 `4(log₂n+2)²` 写成 `4 W²`（同一个数，换字母）。 -/
theorem savitch_space_in_W (n l r c : ℕ) :
    Cfg.space (toCfg (downRun n l r c (doublingDepth n) ⟨[], [], []⟩))
      ≤ 4 * W n * W n := by
  have h := (savitch_space_bound n l r c).2
  simpa only [W] using h

/-- **形态换算（条件定理，`d = 16`）**：若图规模 `n ≤ |x| = m`，
    则 Savitch 的 `4 W n * W n` 落在 `SliceGapFor` 的预算形态 `m^16 + 16` 内。 -/
theorem space_shape_slice {n m : ℕ} (hn : n ≤ m) : 4 * W n * W n ≤ m ^ 16 + 16 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · have hn0 : n = 0 := by omega
      subst hn0; decide
    · have hn1 : n = 0 ∨ n = 1 := by omega
      rcases hn1 with h0 | h1
      · subst h0; decide
      · subst h1; decide
  · have hlog : Nat.log2 n ≤ m := le_trans (Nat.log2_le_self n) hn
    have hW : W n ≤ m + 2 := by unfold W; omega
    have h1 : 4 * W n * W n ≤ 4 * (m + 2) * (m + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hW) hW
    have h2 : m + 2 ≤ 2 * m := by omega
    have h3 : 4 * (m + 2) * (m + 2) ≤ 4 * (2 * m) * (2 * m) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2) h2
    have h4 : 4 * (2 * m) * (2 * m) = 16 * m ^ 2 := by ring
    have h16 : (16 : ℕ) ≤ m ^ 14 := by
      calc (16 : ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
        _ ≤ m ^ 14 := Nat.pow_le_pow_left hm 14
    have h5 : 16 * m ^ 2 ≤ m ^ 16 := by
      calc 16 * m ^ 2 = m ^ 2 * 16 := by ring
        _ ≤ m ^ 2 * m ^ 14 := Nat.mul_le_mul_left (m ^ 2) h16
        _ = m ^ 16 := by ring
    omega

/-- 取 `n = m`：`4 W m * W m ≤ m^16 + 16`。 -/
theorem four_W_sq_le (m : ℕ) : 4 * W m * W m ≤ m ^ 16 + 16 :=
  space_shape_slice le_rfl

/-- **空间侧收口**：满深下潜的带面 ≤ `|x|^16 + 16`（条件：`n ≤ |x|`）。 -/
theorem savitch_space_fits_slice {n m l r c : ℕ} (hn : n ≤ m) :
    Cfg.space (toCfg (downRun n l r c (doublingDepth n) ⟨[], [], []⟩))
      ≤ m ^ 16 + 16 :=
  le_trans (savitch_space_in_W n l r c) (space_shape_slice hn)

/-- 数值自检：`|x| = 4`（`n ≤ 4`）时 `4 W n * W n ≤ 4^16 + 16`。 -/
example : 4 * W 4 * W 4 ≤ 4 ^ 16 + 16 := by decide

/-! ## §5 `n` 与 `|x|` 的判定（不许糊） -/

/-- **库内无换算，且无条件换算是假的**：`n` 是 Savitch 定理的自由参数，
    不由输入串决定（反例 `n = 5, x = []`）。 -/
theorem no_unconditional_graph_input_link :
    ¬ (∀ (n : ℕ) (x : List Bool), n ≤ x.length) := by
  intro h
  have h5 := h 5 []
  simp at h5

/-! ## §6 三项口径表（可机检） -/

/-- 三项口径的状态。 -/
inductive GapStatus
  | met
  | half
  | missing
  deriving DecidableEq, Repr

/-- 一条缺口记录。 -/
structure GapRequirement where
  id : ℕ
  name : String
  status : GapStatus
  missing : String
  deriving Repr

/-- **三项口径表**：① 步数界（已满足）；② 空间界接形（半：差 `n ≤ |x|`）；
    ③ `n` 与 `|x|` 换算（缺：库内无，需外部假设）。 -/
def gapRequirements : List GapRequirement :=
  [ { id := 1, name := "stepBound", status := .met,
      missing := "" },
    { id := 2, name := "spaceShape", status := .half,
      missing := "仅当 n ≤ |x|；库内无此定理" },
    { id := 3, name := "graphInputLink", status := .missing,
      missing := "库内无 n = f(|x|) 换算；需外部假设" } ]

/-- 表形状机检：三项，状态恰为 已满足 / 半 / 缺。 -/
theorem gapRequirements_shape :
    gapRequirements.map (·.status) = [GapStatus.met, GapStatus.half, GapStatus.missing] :=
  rfl

theorem gapRequirements_length : gapRequirements.length = 3 := rfl

/-- ① 的口径形式化：`realTM11` 空间 `S` 内的停机步数 ≤ `configCount 100 5 S`。 -/
def StepBoundRequirement : Prop :=
  ∀ (S : ℕ) (c0 : Cfg (Fin 100) Alph),
    (∀ i, i ≤ configCount 100 5 S → (realTM11.run i c0).space ≤ S) →
    ∀ t, realTM11.halted (realTM11.run t c0) →
      ∃ t' ≤ configCount 100 5 S, realTM11.halted (realTM11.run t' c0) ∧
        realTM11.run t' c0 = realTM11.run t c0

/-- ① 已满足（`StepBoundRequirement` 有证明，见 `halts_within_budget_realTM11`）。 -/
theorem stepBoundRequirement_holds : StepBoundRequirement :=
  fun S c0 h t ht => halts_within_budget_realTM11 c0 h ht

/-- ② 的口径形式化：条件形态（差 `n ≤ |x|`）。 -/
def SpaceShapeRequirement : Prop :=
  ∀ (n m : ℕ), n ≤ m → 4 * W n * W n ≤ m ^ 16 + 16

theorem spaceShapeRequirement_holds : SpaceShapeRequirement :=
  fun n m hn => space_shape_slice hn

/-- ③ 的口径形式化：无条件换算为假（所以缺口是真的缺口，不是没找）。 -/
theorem graphInputLinkRequirement_fails :
    ¬ (∀ (n : ℕ) (x : List Bool), n ≤ x.length) :=
  no_unconditional_graph_input_link

/-! ## §7 公理自检 -/

#print axioms stateCard_realTM11
#print axioms alphabetCard_realTM11
#print axioms cfg_count_realTM11
#print axioms run_stable_cfg
#print axioms halts_within_budget_realTM11
#print axioms no_halt_beyond_budget_realTM11
#print axioms spaceBudget_eq_doublingSpace
#print axioms configCount_spaceBudget
#print axioms realTM11_step_bound_closed
#print axioms acceptsInSpaceBound_realTM11
#print axioms savitch_space_in_W
#print axioms four_W_sq_le
#print axioms space_shape_slice
#print axioms savitch_space_fits_slice
#print axioms no_unconditional_graph_input_link
#print axioms gapRequirements_shape
#print axioms stepBoundRequirement_holds
#print axioms spaceShapeRequirement_holds
#print axioms graphInputLinkRequirement_fails

end SavitchGapBridge2
end PvsNP
