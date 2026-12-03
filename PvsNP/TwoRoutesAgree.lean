/-
A37 · 两条路线交叉验证（DAG 求值 = 截断机输出）

## 本卡做了什么（只拼接，不新证语义）
1. **逐格相等**（验收 1）：`routes_agree`：`rowOut t j`（路线二：`fullDag t` 整图求值后
   第 `t` 层第 `j` 格的输出门投影 = `evalList (inpAt t) [] (fullDag t).gates` 的读数）
   `= some (compactValue demo demoCfg t (-t+j))`（路线一：A20 截断机在 `truncCfg` 上跑 `t` 步）。
   两边各自 `rw` 到**同一个** `cellAt demo demoCfg t (-t+j)`：左边引用 A33 `row_general`，
   右边引用 A20 `compact_agrees`，然后用 `rfl` 收口。**没有一行新语义证明。**
2. **整行相等**（验收 2）：`routes_agree_row`：`2t+1` 个 `Fin` 上两条路线的整行列表相等
   （`List.ofFn_inj` + `funext` + 逐格 `routes_agree`）。
3. **数字**（验收 3）：`#eval` 并列打印 `t=1,2` 两条路线的行值（逐项相同）；证 `27 ≠ 9`。

## 口径（照实报，没调 `cellAt` 去凑）
- 坐标：两边都是 `posAt t j = -(t:ℤ) + (j:ℤ)`（A20/A33 同一个 `posAt`），**没有差一位**。
- 时间：两边都在时刻/层 `t`（A20 跑 `t` 步；A33 读第 `t` 层），同口径。
- 🔴 **诚实的差**：路线二 `row_general` 的签名里机器是**写死的 `demo`**（A24 的 9 门子图是
  对 `demo` 造死的，签名不带 `M`/`c`），所以交叉验证只能在 `demo, demoCfg` 上做；
  任意 `M,c` 的那一半目前只有 `compact_agrees` 自己到 `cellAt`，没有第二条独立路线可比。
- 另：路线二要求 `1 ≤ t`（`row_general` 的前提），路线一 `compact_agrees` 对 `t=0` 也成立。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeLayerInv
import PvsNP.SpaceTimeCompact

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.TwoRoutesAgree

open PvsNP
open PvsNP.SpaceTime
open PvsNP.SpaceTimeCompact
open PvsNP.SpaceTimeDagFull
open PvsNP.SpaceTimeLayerInv

/-! ## §1 口径：`-t+j` 落在半径 `t` 的窗口里 -/

/-- `j < 2t+1 ⇒ |−t+j| ≤ t`。纯算术，只给 `compact_agrees` 的窗口前提用。 -/
lemma natAbs_neg_t_add (t j : ℕ) (hj : j < 2 * t + 1) :
    (-(t : ℤ) + (j : ℤ)).natAbs ≤ t := by
  have hj2 : j ≤ 2 * t := by omega
  have hlo : -(t : ℤ) ≤ -(t : ℤ) + (j : ℤ) := by
    have h0 : (0 : ℤ) ≤ (j : ℤ) := by exact_mod_cast Nat.zero_le j
    linarith
  have hhi : -(t : ℤ) + (j : ℤ) ≤ (t : ℤ) := by
    have h2 : (j : ℤ) ≤ 2 * (t : ℤ) := by exact_mod_cast hj2
    linarith
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (-(t : ℤ) + (j : ℤ))
  · rw [hk, Int.natAbs_natCast]
    have : (k : ℤ) ≤ (t : ℤ) := by linarith
    exact_mod_cast this
  · rw [hk, Int.natAbs_neg, Int.natAbs_natCast]
    have : (k : ℤ) ≤ (t : ℤ) := by linarith
    exact_mod_cast this

/-! ## §2 逐格相等（验收 1，核心）

左边 = 路线二（A33 `row_general`，`fullDag` 第 `t` 层第 `j` 格输出门）；
右边 = 路线一（A20 `compact_agrees`，截断机 `t` 步）；两边同一个 `cellAt` 收口。 -/

/-- **验收 1（核心）**：两条路线在 `(t, -t+j)` 的读数相等。 -/
theorem routes_agree (t j : ℕ) (ht : 1 ≤ t) (hj : j < 2 * t + 1) :
    rowOut t j = some (compactValue demo demoCfg t (-(t : ℤ) + (j : ℤ))) := by
  rw [row_general t j ht hj]
  rw [compact_agrees demo demoCfg t (-(t : ℤ) + (j : ℤ)) (natAbs_neg_t_add t j hj)]

/-! ## §3 整行相等（验收 2） -/

/-- **验收 2**：`2t+1` 格整行，两条路线逐项相等。 -/
theorem routes_agree_row (t : ℕ) (ht : 1 ≤ t) :
    List.ofFn (fun j : Fin (2 * t + 1) => rowOut t j) =
      List.ofFn (fun j : Fin (2 * t + 1) =>
        some (compactValue demo demoCfg t (-(t : ℤ) + ((j : ℕ) : ℤ)))) := by
  rw [List.ofFn_inj]
  funext j
  exact routes_agree t j.1 ht j.2

/-! ## §4 数字（验收 3）

路线二（`rowOut`）与路线一（`compactValue`）并列打印，`t = 1` 三格、`t = 2` 五格。 -/

-- 路线二：fullDag 整图求值的整行投影
#eval [rowOut 1 0, rowOut 1 1, rowOut 1 2]
-- 路线一：截断机在窗口内跑 t 步
#eval [some (compactValue demo demoCfg 1 (-1)), some (compactValue demo demoCfg 1 0),
       some (compactValue demo demoCfg 1 1)]
-- 路线二：t = 2 五格
#eval [rowOut 2 0, rowOut 2 1, rowOut 2 2, rowOut 2 3, rowOut 2 4]
-- 路线一：t = 2 五格
#eval [some (compactValue demo demoCfg 2 (-2)), some (compactValue demo demoCfg 2 (-1)),
       some (compactValue demo demoCfg 2 0), some (compactValue demo demoCfg 2 1),
       some (compactValue demo demoCfg 2 2)]

/-- 数字版整行：`t = 1` 两条路线逐项相同（三格）。 -/
theorem routes_values_one :
    [rowOut 1 0, rowOut 1 1, rowOut 1 2] =
      [some (compactValue demo demoCfg 1 (-1)),
       some (compactValue demo demoCfg 1 0),
       some (compactValue demo demoCfg 1 1)] := by
  rw [routes_agree 1 0 (by decide) (by decide),
      routes_agree 1 1 (by decide) (by decide),
      routes_agree 1 2 (by decide) (by decide)]
  norm_num

/-- 数字版整行：`t = 2` 两条路线逐项相同（五格）。 -/
theorem routes_values_two :
    [rowOut 2 0, rowOut 2 1, rowOut 2 2, rowOut 2 3, rowOut 2 4] =
      [some (compactValue demo demoCfg 2 (-2)),
       some (compactValue demo demoCfg 2 (-1)),
       some (compactValue demo demoCfg 2 0),
       some (compactValue demo demoCfg 2 1),
       some (compactValue demo demoCfg 2 2)] := by
  rw [routes_agree 2 0 (by decide) (by decide),
      routes_agree 2 1 (by decide) (by decide),
      routes_agree 2 2 (by decide) (by decide),
      routes_agree 2 3 (by decide) (by decide),
      routes_agree 2 4 (by decide) (by decide)]
  norm_num

theorem twentyseven_ne_nine : (27 : ℕ) ≠ 9 := by decide

end PvsNP.TwoRoutesAgree

#print axioms PvsNP.TwoRoutesAgree.natAbs_neg_t_add
#print axioms PvsNP.TwoRoutesAgree.routes_agree
#print axioms PvsNP.TwoRoutesAgree.routes_agree_row
#print axioms PvsNP.TwoRoutesAgree.routes_values_one
#print axioms PvsNP.TwoRoutesAgree.routes_values_two
#print axioms PvsNP.TwoRoutesAgree.twentyseven_ne_nine
