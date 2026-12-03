/-
# L10f · 修正版缺口 `GapHSpaceInpReal`：旧 ⇒ 新 + 旧版反例接入

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 口径（先把话说清楚）

* 旧口径 `GapHSpaceReal x := ∃ n, NSize n x ∧ HSpace realTM11 n x`
  （`SavitchSliceGapFinal`）是**假命题**：`HSpace` 的界 `spaceBudget n` **不含输入本身**，
  而任何机器从 `x` 起步时初始格局就把整条输入摊在带上
  （`Cfg.space (M.init x) = max 1 |x|`）。`|x| = 1000` 时起点占 1000 格，
  而 `n ≤ |x| ⇒ spaceBudget n ≤ 374`（`spaceBudget 1000 = 374 = 11 * 34`），
  `1000 > 374` ⇒ 任意长度 1000 的输入上 `GapHSpaceReal` 恒假
  （反例真名：`SavitchSpaceBudgetMono.gapHSpaceReal_false_len1000`）。
* **修正版 `GapHSpaceInpReal` 是唯一正确口径**：界取「输入 + 工作空间」=
  `|x| + spaceBudget n`（`HSpaceInp`，见 `SavitchHSpaceInput`）。

## 本文件证什么、不证什么

* 证：`HSpace M n x → HSpaceInp M n x`（界放宽，单调），以及
  `GapHSpaceReal x → GapHSpaceInpReal x`（旧 ⇒ 新，验收）。
* **不证**：新口径对 `realTM11` 成立（即 `∀ x, GapHSpaceInpReal x`）。
  那需要真机 δ 轨迹的空间界（真机器实际走多少格），**仍是缺口**，
  本文件不碰、也不把它写成假设。
-/

import PvsNP.SavitchHSpaceInput
import PvsNP.SavitchSpaceBudgetMono

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchGapHSpaceInpReal

open SavitchStackTM SavitchSpaceBridge SavitchGapBridge2 SavitchSliceGapFinal
open SavitchHSpaceInput SavitchSpaceBudgetMono SavitchPushExit

/-! ## §1 旧口径 ⇒ 新口径（同一台机器、同一个 `n`、同一条输入，只放宽上界） -/

/-- **`HSpace.toInp`**：`HSpace M n x → HSpaceInp M n x`。

两边都是 `∀ i ≤ configCount k m (spaceBudget n)`，逐点只差上界：
旧 `spaceBudget n`，新 `|x| + spaceBudget n`。`spaceBudget n ≤ |x| + spaceBudget n`
是 `Nat.le_add_left` 挡住的纯算术，`omega` 收尾。 -/
theorem HSpace.toInp {k m : ℕ} {M : TM (Fin k) (Fin m)} {n : ℕ} {x : List Bool}
    (h : HSpace M n x) : HSpaceInp M n x := by
  intro i hi
  have hb : (M.run i (M.init x)).space ≤ spaceBudget n := h i hi
  omega

/-- 数值自检：放宽的那一格真存在 —— `spaceBudget 1000 = 374 ≤ 1000 + 374`，
且当场 `374 ≠ 1000 + 374`（新界比旧界宽 1000 格，不是同一个数）。 -/
example : spaceBudget 1000 ≤ (1000 : ℕ) + spaceBudget 1000 ∧
    spaceBudget 1000 ≠ 1000 + spaceBudget 1000 := by
  have hsb : spaceBudget 1000 = 374 := spaceBudget_1000
  rw [hsb]
  constructor <;> omega

/-! ## §2 修正版缺口 `GapHSpaceInpReal` -/

/-- **`GapHSpaceInpReal`**：修正口径的真机空间缺口 ——
存在 admissible 图规模 `n`（`NSize n x`）使 `realTM11` 在 `|x| + spaceBudget n`
格内跑完判停预算。这就是 `what_is_missing` 第 3 条该用的口径。 -/
def GapHSpaceInpReal (x : List Bool) : Prop :=
  ∃ n : ℕ, NSize n x ∧ HSpaceInp realTM11 n x

/-- 展开自检（逐字相等，不是「等价」）：`GapHSpaceInpReal` 的定义就是上面那行。 -/
example (x : List Bool) :
    (GapHSpaceInpReal x) = (∃ n : ℕ, NSize n x ∧ HSpaceInp realTM11 n x) := rfl

/-! ## §3 验收：旧 ⇒ 新 -/

/-- **`GapHSpaceReal.toInp`（唯一验收）**：`GapHSpaceReal x → GapHSpaceInpReal x`。

解构 `⟨n, hns, hsp⟩`，`n` / `hns` 原样保留，`hsp : HSpace realTM11 n x`
经 §1 的 `HSpace.toInp` 放宽成 `HSpaceInp realTM11 n x`。 -/
theorem GapHSpaceReal.toInp {x : List Bool} (h : GapHSpaceReal x) :
    GapHSpaceInpReal x := by
  obtain ⟨n, hns, hsp⟩ := h
  exact ⟨n, hns, HSpace.toInp hsp⟩

/-- 旧 ⇒ 新，逐字机检：`GapHSpaceReal` 的每个见证都给出 `GapHSpaceInpReal` 的见证。 -/
example {x : List Bool} (h : GapHSpaceReal x) :
    ∃ n : ℕ, NSize n x ∧ HSpaceInp realTM11 n x :=
  GapHSpaceReal.toInp h

/-! ## §4 旧版反例接入（真名：`SavitchSpaceBudgetMono.gapHSpaceReal_false_len1000`） -/

/-- **旧口径在 `|x| = 1000` 上假** —— 直接引用 `SavitchSpaceBudgetMono` 的唯一验收，
    不在本文件重证。数：`spaceBudget 1000 = 374`，起点 `max 1 1000 = 1000`，差 626。 -/
example (x : List Bool) (hx : x.length = 1000) : ¬ GapHSpaceReal x :=
  gapHSpaceReal_false_len1000 x hx

/-- **旧假新真（同一台 `M`、同一个 `n`、同一条 `x`）**：`trivialTM`（立即停机、原地不动）
    在 `n = 1000`、`|x| = 1000` 上：旧口径 `HSpace` 假（起点 1000 > 374），
    新口径 `HSpaceInp` 真（1000 ≤ 1000 + 374）。
    这证明修正不是换名字，而是**严格放宽**：两者在此实例上真值不同。 -/
theorem trivialTM_old_false_new_true (x : List Bool) (hx : x.length = 1000) :
    ¬ HSpace trivialTM 1000 x ∧ HSpaceInp trivialTM 1000 x := by
  refine ⟨hspace_false_len_1000 trivialTM x hx, ?_⟩
  intro i _
  rw [trivialTM_run_eq i x, SavitchSpaceBudgetMono.init_space_eq trivialTM x, hx]
  have hsb : spaceBudget 1000 = 374 := spaceBudget_1000
  rw [hsb]
  omega

/-- 同上，点明「旧 ⇒ 新」在这条反例上仍成立的方向性：
    旧假的前提没法启动，所以 `GapHSpaceReal.toInp` 在这条输入上**不空转地**被绕过
    （前件假），而修正版仍有真实内容（`trivialTM` 的 `HSpaceInp` 为真）。 -/
example (x : List Bool) (hx : x.length = 1000) :
    (¬ GapHSpaceReal x) ∧ HSpaceInp trivialTM 1000 x :=
  ⟨gapHSpaceReal_false_len1000 x hx, (trivialTM_old_false_new_true x hx).2⟩

/-! ## §5 非空转：修正口径在 `n = 0, x = []` 上与旧口径同时成立 -/

/-- **小规模不空转**：`n = 0`、`x = []` 上旧 `HSpace trivialTM 0 []` 与新
    `HSpaceInp trivialTM 0 []` 同时为真（带面 1 ≤ `spaceBudget 0 = 14` ≤ `0 + 14`），
    所以 §1 的放宽在小规模上不是靠「旧版恒假」蒙过去的。 -/
theorem gapHSpaceInpReal_nil_not_vacuous :
    HSpace trivialTM 0 ([] : List Bool) ∧ HSpaceInp trivialTM 0 ([] : List Bool) :=
  ⟨(conditional_is_not_vacuous).2, HSpace.toInp conditional_is_not_vacuous.2⟩

/-! ## §6 公理自检 -/

#print axioms HSpace.toInp
#print axioms GapHSpaceInpReal
#print axioms GapHSpaceReal.toInp
#print axioms gapHSpaceReal_false_len1000
#print axioms trivialTM_old_false_new_true
#print axioms gapHSpaceInpReal_nil_not_vacuous

end SavitchGapHSpaceInpReal
end PvsNP
