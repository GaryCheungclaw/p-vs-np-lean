/-
# L10c · `spaceBudget` 单调 + 旧 `GapHSpaceReal` 是**假命题**

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 口径修正（先说清楚，别把这条当「还缺的第三项」）

`SavitchSliceGapFinal.what_is_missing` 的第 3 条写的是

```
GapHSpaceReal x := ∃ n, NSize n x ∧ HSpace realTM11 n x
```

而 `HSpace M n x` 只允许 `spaceBudget n` 格——**不含输入本身**。
但任何机器从 `x` 起步时，初始格局就已经把整条输入摊在带上：

`Cfg.space (M.init x) = max 1 |x|`（本文件 §4，对任意 `M : TM (Fin k) (Fin m)`）。

于是 `|x| = 1000` 时起点就占 **1000** 格，而 `n ≤ |x| = 1000 ⇒ spaceBudget n ≤ 374`
（本文件 §2–§3：`spaceBudget 1000 = 374 = 11 * 34`，`W 1000 = 11`）。
**1000 > 374**，所以旧 `GapHSpaceReal` 在长度 1000 的输入上恒假，**不能**当缺口第三项。

修正口径（L10a，`SavitchHSpaceInput.lean`）必须是「输入 + 工作空间」：

```
GapHSpaceInpReal x := ∃ n, NSize n x ∧ HSpaceInp realTM11 n x
```

其中 `HSpaceInp` 的界是 `|x| + spaceBudget n`。**本文件不证修正版**
（那需要真机轨迹界，属于另一条线），这里只做一件事：
把旧版 `GapHSpaceReal` 用具体数 **1000 / 374** 打掉，防止再被当成缺口。
-/

import PvsNP.SavitchSliceGapFinal

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchSpaceBudgetMono

open SavitchStackTM SavitchSpaceBridge SavitchGapBridge2 SavitchSliceGapFinal
open SavitchPushExit

/-! ## §1 `Nat.log2` 单调（`W` 单调的地基） -/

/-- **`log2_mono`**：`n ≤ m → Nat.log2 n ≤ Nat.log2 m`。
    走 `Nat.le_log2`：`k ≤ log2 m ↔ 2^k ≤ m`，取 `k = log2 n`，
    自反用法给出 `2^(log2 n) ≤ n`（`n = 0` 时左端为 1，单独看出来）。 -/
theorem log2_mono {n m : ℕ} (h : n ≤ m) : Nat.log2 n ≤ Nat.log2 m := by
  rcases n with _ | n
  · -- `n = 0`：`log2 0 = 0`，任何数都 ≥ 0
    simp
  · -- `n = n + 1 ≠ 0`，于是 `m ≠ 0`（`n + 1 ≤ m`）
    have hm : m ≠ 0 := by omega
    rw [Nat.le_log2 hm]
    calc 2 ^ Nat.log2 (n + 1) ≤ n + 1 := (Nat.le_log2 (Nat.succ_ne_zero n)).mp le_rfl
      _ ≤ m := h

/-! ## §2 `W` 与 `spaceBudget` 的单调 -/

/-- **`W_mono`**：`W n = log2 n + 2`，随 `n` 单调。 -/
theorem W_mono {n m : ℕ} (h : n ≤ m) : W n ≤ W m := by
  unfold W
  have := log2_mono h
  omega

/-- **`spaceBudget_mono`**：`spaceBudget n = W n * (3 W n + 1)`，两因子都单调。 -/
theorem spaceBudget_mono {n m : ℕ} (h : n ≤ m) : spaceBudget n ≤ spaceBudget m := by
  unfold spaceBudget
  have hW : W n ≤ W m := W_mono h
  exact Nat.mul_le_mul hW (by omega)

/-! ## §3 具体数：`spaceBudget 1000 = 374` -/

/-- **数值自检**：`W 1000 = 11`（`log2 1000 = 9`）。 -/
theorem W_1000 : W 1000 = 11 := by decide

/-- **数值自检**：`spaceBudget 1000 = 374 = 11 * 34`。 -/
theorem spaceBudget_1000 : spaceBudget 1000 = 374 := by decide

/-- **`n ≤ 1000 ⇒ spaceBudget n ≤ 374`**：单调 + 上一条，不用再算。 -/
theorem spaceBudget_le_374_of_le_1000 {n : ℕ} (h : n ≤ 1000) : spaceBudget n ≤ 374 := by
  have hle : spaceBudget n ≤ spaceBudget 1000 := spaceBudget_mono h
  rwa [spaceBudget_1000] at hle

/-! ## §4 初始格局的空间（本文件自带一份，泛型） -/

/-- **`init_space_eq`**：任意机器、任意输入，`Cfg.space (M.init x) = max 1 |x|`。
    `x = []` 时起点只有头格（1）；`x = b :: bs` 时右带摊开 `|bs|` 格，
    左带空、头格 1，共 `1 + |bs| = |x|`。 -/
theorem init_space_eq {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) :
    Cfg.space (M.init x) = max 1 x.length := by
  cases x with
  | nil => simp [TM.init, Cfg.space]
  | cons b bs =>
    simp [TM.init, Cfg.space, List.length_map]
    omega

/-! ## §5 唯一验收：长度 1000 的输入上旧 `GapHSpaceReal` 为假 -/

/-- **`gapHSpaceReal_false_len1000`（唯一验收）**：
    对任意 `x : List Bool`，`|x| = 1000 ⇒ ¬ GapHSpaceReal x`。

    反证：设 `GapHSpaceReal x`，取出 `n`，`n ≤ |x| = 1000`；
    预算 `spaceBudget n ≤ 374`。但 `HSpace` 要求第 0 步（即初始格局）
    就 ≤ `spaceBudget n`，而初始格局占 `max 1 1000 = 1000` 格。
    `1000 ≤ spaceBudget n ≤ 374` 与 `1000 > 374` 矛盾。具体数是 1000 / 374。 -/
theorem gapHSpaceReal_false_len1000 (x : List Bool) (hx : x.length = 1000) :
    ¬ GapHSpaceReal x := by
  rintro ⟨n, hns, hsp⟩
  -- 规模前提 `n ≤ |x| = 1000`
  have hn : n ≤ 1000 := by
    simpa [NSize, hx] using hns
  -- 第 0 步就必须落在预算内：起点空间 ≤ spaceBudget n
  have h0 : Cfg.space (realTM11.init x) ≤ spaceBudget n := by
    have hi : 0 ≤ configCount 100 5 (spaceBudget n) := Nat.zero_le _
    have hr : realTM11.run 0 (realTM11.init x) = realTM11.init x := rfl
    simpa [HSpace, RunsInSpace, hr] using hsp 0 hi
  -- 起点空间 = max 1 1000 = 1000
  have hinit : Cfg.space (realTM11.init x) = 1000 := by
    rw [init_space_eq, hx]
    rfl
  -- 预算上界 374
  have hbud : spaceBudget n ≤ 374 := spaceBudget_le_374_of_le_1000 hn
  -- 1000 ≤ 374：矛盾
  omega

/-! ## §6 公理自检 -/

#print axioms log2_mono
#print axioms W_mono
#print axioms spaceBudget_mono
#print axioms W_1000
#print axioms spaceBudget_1000
#print axioms spaceBudget_le_374_of_le_1000
#print axioms init_space_eq
#print axioms gapHSpaceReal_false_len1000

end SavitchSpaceBudgetMono
end PvsNP
