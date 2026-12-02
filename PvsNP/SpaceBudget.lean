import PvsNP.MachineLayout
import PvsNP.XCfgSize

/-!
# L5v · 整机空间预算：表区 + 配置区的长度账

交接卡：`CARD_L5v_空间预算.md`。

模拟一台 TM 一步要「读表、读配置、写状态」。本文件把整条带子的占用
（`encodeUniv` 的长度）算成**闭式上界**，并把「表长 ≤ `card Q * card Γ`」
（L5h 的 `encTM_length_le`）代进去，得到只依赖机器规模与配置格数的预算。

## 1. 长度公式回顾

* `encodeUniv_length`（L5p，非空表）：
  `(encodeUniv T c).length = 2 * T.length + c.left.length + c.right.length + 8`
* `encodeUniv_length_nil`（L5p，空表）：
  `(encodeUniv [] c).length = c.left.length + c.right.length + 9`
* `XCfg.cells c = c.left.length + 1 + c.right.length`（L5h）

所以非空表时 `univTapeLen T c = 2 * T.length + c.cells + 7`，空表时
`= c.cells + 8`。统一写成一个宽松但干净的界：

`univTapeLen T c ≤ 2 * cardQ * cardΓ + c.cells + 8`（只需 `T.length ≤ cardQ * cardΓ`）。

## 2. 预算

`budget cardQ cardΓ cells steps = 2 * cardQ * cardΓ + (cells + steps) + 8`

表区是只依赖机器的常量 `2 * cardQ * cardΓ`，配置区从 `cells` 起步；每步最多
+1 格（L5h `xstep_cells_le` / `xrun_cells_le`），所以 `t` 步后 `cells + t`。

## 3. 本文件内容

| 定义 / 定理 | 内容 |
|---|---|
| `univTapeLen` | `(encodeUniv T c).length` |
| `budget` | `2 * cardQ * cardΓ + (tapeCells + steps) + 8` |
| `spaceBound` | `budget` 的零步特例 `2 * q * g + cells + 8` |
| `univTapeLen_explicit` / `_nil` | 非空 / 空表的精确闭式 |
| `univTapeLen_le` | `≤ 2 * q * g + c.cells + 8`（`q*g` 界表长） |
| `univTapeLen_encTM_le` | 代入 `encTM_length_le`，常量 = `2 * card Q * card Γ + 8` |
| `budget_le_of` | `cardQ ≤ q`、`cardΓ ≤ g`、`cells ≤ n`、`steps ≤ k` ⇒ 预算单调 |
| `univTapeLen_xrun_le` | `t` 步后带长 ≤ `budget q g c.cells t`（空间线性性） |
| `univTapeLen_xrun_encTM_le` | 同上，机器取 `encTM M` |

判据：零 `sorry` / `admit` / 新 `axiom` / `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace SpaceBudget

open PvsNP.TableLookup
open PvsNP.TableLayout
open PvsNP.TapeL5g
open PvsNP.MachineLayout
open PvsNP.SimStepCorrect
open PvsNP.SimStepExact

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## 1. 定义 -/

/-- 整机带长：表区 + 配置区编码后的总格数。 -/
def univTapeLen (T : List TableEntry) (c : XCfg) : ℕ := (encodeUniv T c).length

/-- 空间预算：表区常量 `2 * cardQ * cardΓ`，配置区 `tapeCells`，再给 `steps` 步
各留一格，外加固定开销 `8`（两个界桩 / 左右端 / 读头 / 状态区）。 -/
def budget (cardQ cardΓ tapeCells steps : ℕ) : ℕ :=
  2 * cardQ * cardΓ + (tapeCells + steps) + 8

/-- `budget` 的零步特例：`2 * q * g + cells + 8`。 -/
def spaceBound (q g cells : ℕ) : ℕ := 2 * q * g + cells + 8

/-! ## 2. 展开与闭式 -/

@[simp] theorem univTapeLen_def (T : List TableEntry) (c : XCfg) :
    univTapeLen T c = (encodeUniv T c).length := rfl

@[simp] theorem budget_def (cardQ cardΓ tapeCells steps : ℕ) :
    budget cardQ cardΓ tapeCells steps
      = 2 * cardQ * cardΓ + (tapeCells + steps) + 8 := rfl

@[simp] theorem spaceBound_def (q g cells : ℕ) :
    spaceBound q g cells = 2 * q * g + cells + 8 := rfl

/-- **非空表的精确闭式**：`2 * |T| + cells + 7`。 -/
theorem univTapeLen_explicit (T : List TableEntry) (hT : T ≠ []) (c : XCfg) :
    univTapeLen T c = 2 * T.length + c.cells + 7 := by
  unfold univTapeLen
  rw [encodeUniv_length T hT c]
  simp only [XCfg.cells]
  omega

/-- **空表的精确闭式**：`cells + 8`。 -/
theorem univTapeLen_nil (c : XCfg) :
    univTapeLen ([] : List TableEntry) c = c.cells + 8 := by
  unfold univTapeLen
  rw [encodeUniv_length_nil]
  simp only [XCfg.cells]
  omega

/-- 空表长也不超过「表区常量 + 配置 + 8」（表区项数为 0）。 -/
theorem univTapeLen_nil_le (c : XCfg) {q g : ℕ} :
    univTapeLen ([] : List TableEntry) c ≤ 2 * q * g + c.cells + 8 := by
  rw [univTapeLen_nil]
  omega

/-! ## 3. 预算的纯算术 -/

/-- 零步预算就是 `spaceBound`。 -/
theorem budget_zero_steps (q g cells : ℕ) :
    budget q g cells 0 = spaceBound q g cells := by
  simp [spaceBound]

/-- 每多一步，预算恰多 1。 -/
theorem budget_succ_steps (q g cells steps : ℕ) :
    budget q g cells (steps + 1) = budget q g cells steps + 1 := by
  simp only [budget]
  omega

/-- 配置格数单调：`cells` 变大，预算不变小。 -/
theorem budget_mono_cells {q g a b steps : ℕ} (h : a ≤ b) :
    budget q g a steps ≤ budget q g b steps := by
  simp only [budget]
  omega

/-- 步数单调：`steps` 变大，预算不变小。 -/
theorem budget_mono_steps {q g cells s t : ℕ} (h : s ≤ t) :
    budget q g cells s ≤ budget q g cells t := by
  simp only [budget]
  omega

/-- **`budget_le_of`**：规模、格数、步数都在上界内，则预算也在上界内。 -/
theorem budget_le_of {cardQ cardΓ q g tapeCells n steps k : ℕ}
    (hQ : cardQ ≤ q) (hΓ : cardΓ ≤ g) (hn : tapeCells ≤ n) (hk : steps ≤ k) :
    budget cardQ cardΓ tapeCells steps ≤ budget q g n k := by
  have hprod : cardQ * cardΓ ≤ q * g := Nat.mul_le_mul hQ hΓ
  have h2 : 2 * cardQ * cardΓ ≤ 2 * q * g := by
    calc 2 * cardQ * cardΓ = 2 * (cardQ * cardΓ) := by ring
      _ ≤ 2 * (q * g) := Nat.mul_le_mul_left 2 hprod
      _ = 2 * q * g := by ring
  simp only [budget]
  omega

/-- 只有表长界时的预算写法。 -/
theorem budget_of_table_le {cardQ cardΓ q g cells : ℕ}
    (hQ : cardQ ≤ q) (hΓ : cardΓ ≤ g) :
    budget cardQ cardΓ cells 0 ≤ budget q g cells 0 :=
  budget_le_of hQ hΓ (le_refl _) (le_refl _)

/-! ## 4. 带长上界 -/

/-- **`univTapeLen_le`**：只要表项的项数不超过 `q * g`，
整机带长 ≤ `2 * q * g + c.cells + 8`。 -/
theorem univTapeLen_le (T : List TableEntry) (c : XCfg) {q g : ℕ}
    (hT : T.length ≤ q * g) :
    univTapeLen T c ≤ 2 * q * g + c.cells + 8 := by
  rcases T with _ | ⟨x, xs⟩
  · exact univTapeLen_nil_le c
  · rw [univTapeLen_explicit (x :: xs) (by simp)]
    have hlen : xs.length + 1 ≤ q * g := by simpa using hT
    have h1 : 2 * (xs.length + 1) ≤ 2 * (q * g) := Nat.mul_le_mul_left 2 hlen
    have h2 : 2 * q * g = 2 * (q * g) := by ring
    rw [h2]
    simp only [List.length_cons]
    omega

/-- 写成 `spaceBound` 的版本。 -/
theorem univTapeLen_le_spaceBound (T : List TableEntry) (c : XCfg) {q g : ℕ}
    (hT : T.length ≤ q * g) :
    univTapeLen T c ≤ spaceBound q g c.cells := by
  rw [spaceBound_def]
  exact univTapeLen_le T c hT

/-- **代入真机器的表长界**：`encTM M` 的项数 ≤ `card Q * card Γ`，
于是带长 ≤ `2 * card Q * card Γ + cells + 8`。 -/
theorem univTapeLen_encTM_le {Q Γ : Type} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ) (c : XCfg) :
    univTapeLen (encTM M) c
      ≤ 2 * Fintype.card Q * Fintype.card Γ + c.cells + 8 :=
  univTapeLen_le (encTM M) c (encTM_length_le M)

/-- 同上的 `spaceBound` 形式。 -/
theorem univTapeLen_encTM_le_spaceBound {Q Γ : Type} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ) (c : XCfg) :
    univTapeLen (encTM M) c
      ≤ spaceBound (Fintype.card Q) (Fintype.card Γ) c.cells :=
  univTapeLen_le_spaceBound (encTM M) c (encTM_length_le M)

/-! ## 5. 空间线性性：跑 `t` 步，带长 ≤ 起点 + `t` -/

/-- **`univTapeLen_xrun_le`**：`t` 步后带长不超过预算 `budget q g c.cells t`。 -/
theorem univTapeLen_xrun_le (T : List TableEntry) (blank : ℕ) {q g : ℕ}
    (hT : T.length ≤ q * g) (t : ℕ) {c c' : XCfg}
    (h : xrun ⟨T, blank⟩ t c = some c') :
    univTapeLen T c' ≤ budget q g c.cells t := by
  have h1 : univTapeLen T c' ≤ 2 * q * g + c'.cells + 8 := univTapeLen_le T c' hT
  have h2 : c'.cells ≤ c.cells + t := xrun_cells_le ⟨T, blank⟩ t c c' h
  simp only [budget]
  omega

/-- **真机器版**：`encTM M` 的表长换成 `card Q * card Γ`。 -/
theorem univTapeLen_xrun_encTM_le {Q Γ : Type} [Fintype Q] [Fintype Γ]
    [DecidableEq Q] [DecidableEq Γ] (M : TM Q Γ) (t : ℕ) {c c' : XCfg}
    (h : xrun ⟨encTM M, encSym M.blank⟩ t c = some c') :
    univTapeLen (encTM M) c'
      ≤ budget (Fintype.card Q) (Fintype.card Γ) c.cells t :=
  univTapeLen_xrun_le (encTM M) (encSym M.blank) (encTM_length_le M) t h

/-- 步数可以放大：`t ≤ k` 时预算也放大（终点不变）。 -/
theorem univTapeLen_xrun_le_of_steps {T : List TableEntry} {blank : ℕ} {q g : ℕ}
    (hT : T.length ≤ q * g) {t k : ℕ} (htk : t ≤ k) {c c' : XCfg}
    (h : xrun ⟨T, blank⟩ t c = some c') :
    univTapeLen T c' ≤ budget q g c.cells k := by
  have h1 := univTapeLen_xrun_le T blank hT t h
  exact le_trans h1 (budget_mono_steps htk)

/-! ## 6. 小测（纯算术，`decide`） -/

example : budget 1 2 0 0 = 12 := by decide
example : budget 0 0 0 0 = 8 := by decide
example : budget 3 4 5 6 = 24 + 11 + 8 := by decide
example : spaceBound 3 4 5 = 37 := by decide
example : budget 2 2 3 4 = budget 2 2 3 4 := by decide

/-! ## 7. 公理检查 -/

end SpaceBudget
end PvsNP

#print axioms PvsNP.SpaceBudget.univTapeLen_explicit
#print axioms PvsNP.SpaceBudget.univTapeLen_nil
#print axioms PvsNP.SpaceBudget.budget_le_of
#print axioms PvsNP.SpaceBudget.univTapeLen_le
#print axioms PvsNP.SpaceBudget.univTapeLen_encTM_le
#print axioms PvsNP.SpaceBudget.univTapeLen_xrun_le
#print axioms PvsNP.SpaceBudget.univTapeLen_xrun_encTM_le
#print axioms PvsNP.SpaceBudget.univTapeLen_xrun_le_of_steps
