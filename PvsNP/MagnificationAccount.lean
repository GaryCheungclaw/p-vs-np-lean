/-
  §Q1c 放大（magnification）的规模账：短描述 → 展开电路 → 真值表。

  这条线只记"位数账"，不涉及任何计算复杂性假设：
  * succinct 描述 `m` 位（`SuccCirc.desc : (Fin m → Bool) → GateCode`）
  * 描述所索引的门数恰为 `2^m`（`expand_size` 已证）
  * 展开电路若有 `2^m` 个输入，则其真值表长 `2^(2^m)`

  与 `PvsNP/Magnification.lean` 的接口：
  * `expand_size (S : SuccCirc) : (expand S).size = 2 ^ S.m`
  本文件的 `expand_size_descBits` 只是把右端改写成 `descBits S.m`。
-/
import PvsNP.Magnification
import Mathlib.Tactic

set_option autoImplicit false

namespace PvsNP.MagnificationAccount

open PvsNP
open PvsNP.Magnification

/-! ## §1 三个基本量 -/

/-- **描述位数 `m` 所索引的门数**：`2^m`。
    与 `SuccCirc` 的约定一致（`desc : (Fin m → Bool) → GateCode` 有 `2^m` 个可能索引）。 -/
def descBits (m : ℕ) : ℕ := 2 ^ m

/-- **succinct 电路的输入变量数**：`m`。
    （这是描述侧的接口宽度；放大一步后接口变宽，见 `expandedVars`。） -/
def numVars (m : ℕ) : ℕ := m

/-- **放大后的接口宽度**：把 `2^m` 个门整体当作一个函数，输入是 `2^m` 位。 -/
def expandedVars (m : ℕ) : ℕ := 2 ^ m

/-- **放大后的真值表长度**：`2^(2^m)` 行（每行一位输出）。 -/
def ttLen (m : ℕ) : ℕ := 2 ^ (2 ^ m)

/-! ## §2 精确等式 -/

theorem descBits_eq (m : ℕ) : descBits m = 2 ^ m := rfl

theorem numVars_eq (m : ℕ) : numVars m = m := rfl

theorem expandedVars_eq (m : ℕ) : expandedVars m = 2 ^ m := rfl

theorem ttLen_eq (m : ℕ) : ttLen m = 2 ^ (2 ^ m) := rfl

/-- 真值表长 = `2^(放大后接口宽度)`：这正是"每个输入赋值一行"。 -/
theorem ttLen_eq_two_pow_expandedVars (m : ℕ) : ttLen m = 2 ^ expandedVars m := rfl

/-- 真值表长也用门数写成 `2^descBits m`。 -/
theorem ttLen_eq_two_pow_descBits (m : ℕ) : ttLen m = 2 ^ descBits m := rfl

theorem descBits_pos (m : ℕ) : 0 < descBits m := by
  unfold descBits
  exact pow_pos (by norm_num) m

theorem ttLen_pos (m : ℕ) : 0 < ttLen m := by
  unfold ttLen
  exact pow_pos (by norm_num) _

/-- 门的个数严格小于真值表的行数：`2^m < 2^(2^m)`（对每个 `m` 都成立）。 -/
theorem descBits_lt_ttLen (m : ℕ) : descBits m < ttLen m := by
  unfold descBits ttLen
  exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_two_pow_self (n := m))

/-- 与 `Magnification.expand_size` 对接：展开后的门数 = `descBits S.m`。 -/
theorem expand_size_descBits (S : SuccCirc) : (expand S).size = descBits S.m :=
  expand_size S

/-- 放大的"指数差"定位：描述规模 `m`，展开门数 `2^m`，真值表 `2^(2^m)`。 -/
theorem account_chain (m : ℕ) :
    numVars m = m ∧ descBits m = 2 ^ m ∧ ttLen m = 2 ^ expandedVars m :=
  ⟨rfl, rfl, rfl⟩

/-! ## §3 具体数值（与 `#eval` 交叉核对） -/

theorem descBits_two : descBits 2 = 4 := by norm_num [descBits]

theorem ttLen_two : ttLen 2 = 16 := by norm_num [ttLen]

theorem descBits_three : descBits 3 = 8 := by norm_num [descBits]

theorem ttLen_three : ttLen 3 = 256 := by norm_num [ttLen]

theorem descBits_four : descBits 4 = 16 := by norm_num [descBits]

theorem ttLen_four : ttLen 4 = 65536 := by norm_num [ttLen]

/-! ## §4 数值证据 -/

-- m = 2: 门数 4，真值表 16
#eval (descBits 2, expandedVars 2, ttLen 2)
-- m = 3: 门数 8，真值表 256
#eval (descBits 3, expandedVars 3, ttLen 3)
-- m = 4: 门数 16，真值表 65536
#eval (descBits 4, expandedVars 4, ttLen 4)
-- 指数差一览：(m, 门数, 真值表长)
#eval (List.range 6).map fun m => (m, descBits m, ttLen m)

#check @descBits_lt_ttLen
#print axioms PvsNP.MagnificationAccount.expand_size_descBits
#print axioms PvsNP.MagnificationAccount.descBits_lt_ttLen

end PvsNP.MagnificationAccount
