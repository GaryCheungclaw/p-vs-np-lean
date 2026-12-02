import PvsNP.TableOnTape

/-!
# L7aa · 空间账 v3：一条模拟步的带面长度上界

交接卡：`CARD_L7aa_空间账.md`。

今天各机器都证了「格数不变」（`*_cells_eq`），但没人把**总数**算成
`k`（块宽）、`m`（表项数）、`n`（配置数据格数）的公式。本文件只做算术，不造机器。

## 布局

一条模拟步开始时的带面 = 表区 + 配置区 + 工作区：

```
[ m 项表带面 ] ++ [ start | 左带格 | hd | 头格 | 右带格 | endCfg | 状态格 | endSt ]
   表区                       配置格区 (n+2 格)              工作区 (4 枚固定桩)
```

* 表区：`TableOnTape.tableTape`，一项 5 格，每格 `k+1` ⇒ `m * 5(k+1)`；
* 配置格区：`left` / 头 / `right` / 状态 = `n + 2` 格 ⇒ `(n+2)(k+1)`，
  其中 `n = left.length + right.length`（数据格数，无读头格）；
* 工作区：`start` / `hd` / `endCfg` / `endSt` 四枚固定桩，恒 4。

## 闭式（对外数字）

`tapeLen k m n = 5·m·k + n·k + 2k + 5m + n + 6`，

即对 `(m, n)` 是仿射、对 `(k)` 是一次：联合起来是 `m·k` 与 `n·k` 的**双线性**多项式。

上界取 `C = 10`：`tapeLen k m n ≤ 10·(m·k + n·k + k + 1)`（`1 ≤ k`）。
`C = 10` 已渐近最紧：`k = n = 1` 时 `tapeLen 1 m 1 = 10m + 10`，
而 `m·k + n·k + k + 1 = m + 3`，比值随 `m → ∞` 趋于 10（见 `tapeLen_sharp_k1`：
差恰 `20`）。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace SpaceLedgerV3

open PvsNP.SimStepExact PvsNP.TableLookup PvsNP.TableOnTape PvsNP.TapeV3

/-! ## 1. 三块长度与 `tapeLen` -/

/-- 表区长度：`m` 项 × 一项 5 格 × 一格 `k+1`。 -/
def tableLen (k m : ℕ) : ℕ := m * (5 * (k + 1))

/-- 配置**格区**长度：`left / 头 / right / 状态` 共 `n+2` 格，每格 `k+1`。 -/
def cfgLen (k n : ℕ) : ℕ := (n + 2) * (k + 1)

/-- 工作区：四枚固定桩（`start` / `hd` / `endCfg` / `endSt`）。 -/
def workLen : ℕ := 4

/-- 配置区（格区 + 工作区）：`encodeV3` 尾巴那一段的长度。 -/
def cfgAll (k n : ℕ) : ℕ := cfgLen k n + workLen

/-- **一条模拟步开始时的整带长度**：表区 + 配置区（格区 + 工作区）。 -/
def tapeLen (k m n : ℕ) : ℕ := tableLen k m + cfgAll k n

/-! ## 2. 与真定义对齐（表区 / 配置区） -/

/-- 表区：`tableTape` 的长度正是 `tableLen`。 -/
theorem tableLen_eq_tableTape_length (k : ℕ) (T : List TableEntry) :
    (tableTape k T).length = tableLen k T.length :=
  tableTape_length k T

/-- 配置区：`encodeV3` 的长度正是 `cfgAll`（`n` = 数据格数）。 -/
theorem cfgAll_eq_encodeV3_length (k n : ℕ) (c : XCfg)
    (hn : c.left.length + c.right.length = n) :
    (encodeV3 k c).length = cfgAll k n := by
  rw [encodeV3_length, hn]
  simp [cfgAll, cfgLen, workLen]
  ring

/-- 整带：表带面 ++ 配置编码，长度恰是 `tapeLen`。 -/
theorem tapeLen_eq_append_length (k : ℕ) (T : List TableEntry) (c : XCfg) :
    (tableTape k T ++ encodeV3 k c).length
      = tapeLen k T.length (c.left.length + c.right.length) := by
  rw [List.length_append, tableLen_eq_tableTape_length,
    cfgAll_eq_encodeV3_length k _ c rfl, tapeLen]

/-! ## 3. 闭式 -/

/-- 表区闭式。 -/
theorem tableLen_closed (k m : ℕ) : tableLen k m = 5 * (m * k) + 5 * m := by
  simp [tableLen]
  ring

/-- 配置区闭式。 -/
theorem cfgAll_closed (k n : ℕ) : cfgAll k n = n * k + n + 2 * k + 6 := by
  simp [cfgAll, cfgLen, workLen]
  ring

/-- **`tapeLen_closed`**：`5·m·k + n·k + 2k + 5m + n + 6`，无套娃加法。 -/
theorem tapeLen_closed (k m n : ℕ) :
    tapeLen k m n = 5 * (m * k) + n * k + 2 * k + 5 * m + n + 6 := by
  rw [tapeLen, tableLen_closed, cfgAll_closed]
  ring

/-- 仿射形（对 `m`、`n` 分别一次）：`(5(k+1))·m + (k+1)·n + (2k+6)`。 -/
theorem tapeLen_affine (k m n : ℕ) :
    tapeLen k m n = (5 * (k + 1)) * m + (k + 1) * n + (2 * k + 6) := by
  rw [tapeLen_closed]
  ring

/-- `k = 1` 的具体数字：`10m + 2n + 8`。 -/
theorem tapeLen_k1 (m n : ℕ) : tapeLen 1 m n = 10 * m + 2 * n + 8 := by
  rw [tapeLen_closed]
  ring

/-- 具体小账：`k = m = n = 1` ⇒ 20 格。 -/
theorem tapeLen_111 : tapeLen 1 1 1 = 20 := by
  rw [tapeLen_k1]

/-! ## 4. 配置区只依赖 `n` 与 `k`（与表规模无关） -/

theorem cfgAll_mono {k n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : cfgAll k n₁ ≤ cfgAll k n₂ := by
  simp only [cfgAll, cfgLen]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

/-- 配置区长度不随表规模变：减掉表区后只剩 `n`、`k` 的函数。 -/
theorem tapeLen_config_only (k m n₁ n₂ : ℕ) :
    tapeLen k m n₂ - tapeLen k m n₁ = cfgAll k n₂ - cfgAll k n₁ :=
  Nat.add_sub_add_left ..

/-- **`tapeLen_mono_config`**：`n` 单调 ⇒ 整带长单调（表区不动）。 -/
theorem tapeLen_mono_config (k m : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    tapeLen k m n₁ ≤ tapeLen k m n₂ :=
  Nat.add_le_add_left (cfgAll_mono h) _

/-- 表规模也不亏：同 `n`、`k` 下表区更长 ⇒ 整带更长。 -/
theorem tapeLen_mono_table (k n : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    tapeLen k m₁ n ≤ tapeLen k m₂ n := by
  simp only [tapeLen, tableLen]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

/-! ## 5. 上界 `C = 10` -/

/-- 表区界：`1 ≤ k` ⇒ `tableLen ≤ 10·m·k`。 -/
theorem tableLen_le (k m : ℕ) (hk : 1 ≤ k) : tableLen k m ≤ 10 * (m * k) := by
  rw [tableLen_closed]
  have hm : m ≤ m * k := by simpa using Nat.mul_le_mul_left m hk
  have h5 : 5 * m ≤ 5 * (m * k) := Nat.mul_le_mul_left 5 hm
  omega

/-- 配置区界：`1 ≤ k` ⇒ `cfgAll ≤ 5·(n·k + k + 1)`。 -/
theorem cfgAll_le (k n : ℕ) (hk : 1 ≤ k) : cfgAll k n ≤ 5 * (n * k + k + 1) := by
  rw [cfgAll_closed]
  have hn : n ≤ n * k := by simpa using Nat.mul_le_mul_left n hk
  have h6 : 6 ≤ 6 * k := by simpa using Nat.mul_le_mul_left 6 hk
  omega

/-- **`tapeLen_bound`**：`1 ≤ k` ⇒ `tapeLen k m n ≤ 10·(m·k + n·k + k + 1)`。 -/
theorem tapeLen_bound (k m n : ℕ) (hk : 1 ≤ k) :
    tapeLen k m n ≤ 10 * (m * k + n * k + k + 1) := by
  have h₁ := tableLen_le k m hk
  have h₂ := cfgAll_le k n hk
  rw [tapeLen]
  omega

/-- 紧度见证：`k = n = 1` 时上界的松弛恰为 20（比值随 `m → ∞` 趋于 10）。 -/
theorem tapeLen_sharp_k1 (m : ℕ) :
    tapeLen 1 m 1 + 20 = 10 * (m * 1 + 1 * 1 + 1 + 1) := by
  rw [tapeLen_k1]
  ring

/-! ## 6. 总账：步后长度不变（引用已机检的 `*_cells_eq`） -/

/-- **步后不变（抽象版）**：只要一步之后数据格数 `|left|+|right|` 不变，
整带（表区 ++ 配置区）长度逐字相等。 -/
theorem tapeLen_step_eq (k : ℕ) (T : List TableEntry) {c c' : XCfg}
    (h : c'.left.length + c'.right.length = c.left.length + c.right.length) :
    (tableTape k T ++ encodeV3 k c').length
      = (tableTape k T ++ encodeV3 k c).length := by
  rw [tapeLen_eq_append_length, tapeLen_eq_append_length, h]

/-- 同一条总账，`tapeLen` 口径。 -/
theorem tapeLen_step_eq' (k n : ℕ) {c c' : XCfg}
    (hc : c.left.length + c.right.length = n)
    (hc' : c'.left.length + c'.right.length = n) :
    (encodeV3 k c').length = (encodeV3 k c).length := by
  rw [cfgAll_eq_encodeV3_length k n c' hc', cfgAll_eq_encodeV3_length k n c hc]

/-
接入点（均在仓内已机检，逐字提供「跑完后 `SeqTM.cells` 相等」，
本文件的 `tapeLen_step_eq` 就是它们的算术归纳）：

* `PvsNP.ShiftLeftV3TM.shiftLeftV3TM_cells_eq`
* `PvsNP.ShiftRightV3TM.shiftRightV3TM_cells_eq`
* `PvsNP.WriteRewindShift.writeRewindShift_cells_eq`
* `PvsNP.WriteRewindShiftL.writeRewindShiftL_cells_eq`

即：单步模拟器的每条原语跑完后，`tapeLen k |T| n` 不变；整段 `Chain` 的账
只需累加步数，不需要再算长度。
-/

end SpaceLedgerV3
end PvsNP

#print axioms PvsNP.SpaceLedgerV3.tapeLen_closed
#print axioms PvsNP.SpaceLedgerV3.tapeLen_affine
#print axioms PvsNP.SpaceLedgerV3.tapeLen_eq_append_length
#print axioms PvsNP.SpaceLedgerV3.tapeLen_config_only
#print axioms PvsNP.SpaceLedgerV3.tapeLen_mono_config
#print axioms PvsNP.SpaceLedgerV3.tapeLen_bound
#print axioms PvsNP.SpaceLedgerV3.tapeLen_sharp_k1
#print axioms PvsNP.SpaceLedgerV3.tapeLen_step_eq
