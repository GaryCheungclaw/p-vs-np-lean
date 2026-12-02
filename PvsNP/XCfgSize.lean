import PvsNP.SimStepExact

/-!
# L5h · 模拟器配置的规模界

交接卡：`CARD_L5h_规模界.md`。

`PvsNP/SimStepExact.lean` 给出了编码层配置 `XCfg{left, head, right, st}` 与执行器
`xstep` / `xrun`，并已机检「一步恰好对上真 `TM`」。本文件**只做规模**：把带子的
「格数」量出来，并证明单步最多 +1 格、`t` 步最多 +`t` 格，且永不缩。

## 量的定义

* `XCfg.cells c = c.left.length + 1 + c.right.length` —— **总格数**（含读头那一格）。
* `XCfg.size  c = c.left.length + c.right.length`     —— **数据格数**（不含读头那一格）。

两者的关系是纯算术：`cells = size + 1`。

## 为什么单步最多 +1

`xmove` 的六个分支（`stay` / 左移 `left` 空或非空 / 右移 `right` 空或非空）里：

* `stay`、左移非空、右移非空 —— 三条带子长度**完全不变**；
* 左移但 `left = []` —— 真 TM 插一格 `blank` 到 `right` 头，`cells` 恰 **+1**；
* 右移但 `right = []` —— 真 TM 插一格 `blank` 到 `left` 头，`cells` 恰 **+1**。

所以每个分支都满足 `cells ≤ cells + 1`（前四支取等，后两支取等号「+1」），
同时满足「不缩」。逐分支证，不用一条暴力 `omega` 糊整体。

## 列表长度不变量（§1.3 对齐）

* `encCfgX_cells`：编码后格数 = 原 `Cfg` 的 `left.length + 1 + right.length`；
* `encTM_length` / `encTM_length_le`：转移表长度是**只依赖机器 `M` 的常量**，
  上界 `Fintype.card Q * Fintype.card Γ` —— 与配置无关，供后续时间/空间界使用。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace SimStepExact

open PvsNP.TableLookup PvsNP.SimStep PvsNP.SimStepCorrect

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ]

/-! ## 1. 两个规模量 -/

/-- 总格数：左带 + 读头那一格 + 右带。 -/
def XCfg.cells (c : XCfg) : ℕ := c.left.length + 1 + c.right.length

/-- 数据格数：不含读头那一格。 -/
def XCfg.size (c : XCfg) : ℕ := c.left.length + c.right.length

@[simp] theorem XCfg.cells_mk (l : List ℕ) (hd st : ℕ) (r : List ℕ) :
    (XCfg.mk l hd r st).cells = l.length + 1 + r.length := rfl

@[simp] theorem XCfg.size_mk (l : List ℕ) (hd st : ℕ) (r : List ℕ) :
    (XCfg.mk l hd r st).size = l.length + r.length := rfl

/-- 总格数与数据格数的关系：`cells = size + 1`。 -/
theorem XCfg.cells_eq_size_add_one (c : XCfg) : c.cells = c.size + 1 := by
  rcases c with ⟨l, hd, r, st⟩
  simp [XCfg.cells, XCfg.size]
  omega

/-- 数据格数不超过总格数。 -/
theorem XCfg.size_le_cells (c : XCfg) : c.size ≤ c.cells := by
  rw [XCfg.cells_eq_size_add_one]
  omega

/-! ## 2. 读头/写入符号不影响 `size`（`xstep_stable` 的两个零件）

这两个引理说明：改读头符号（`head`）或改写进格子的符号（`a'`）都**不动** `size`。
这也解释了为什么下面单步界只取决于方向与带子形状。 -/

/-- 改读头符号：`size` 不变。 -/
theorem size_head_irrel (c : XCfg) (h : ℕ) :
    ({ c with head := h } : XCfg).size = c.size := rfl

/-- 改写入符号：`xmove` 之后 `size` 不变（同一方向、同一带子）。 -/
theorem size_xmove_sym_irrel (b st' a' a'' : ℕ) (c : XCfg) (d : Dir) :
    (xmove b st' a' c d).size = (xmove b st' a'' c d).size := by
  rcases c with ⟨l, hd, r, st⟩
  cases d with
  | stay => rfl
  | left =>
    cases l with
    | nil => rfl
    | cons x l' => rfl
  | right =>
    cases r with
    | nil => rfl
    | cons x r' => rfl

/-! ## 3. `xmove` 的逐分支规模界 -/

/-- `stay`：格数完全不变。 -/
theorem cells_xmove_stay (b st' a' : ℕ) (c : XCfg) :
    (xmove b st' a' c .stay).cells = c.cells := by
  rcases c with ⟨l, hd, r, st⟩
  rfl

/-- 左移且左带非空：格数不变。 -/
theorem cells_xmove_left_cons (b st' a' hd st x : ℕ) (l' r : List ℕ) :
    (xmove b st' a' ⟨x :: l', hd, r, st⟩ .left).cells
      = (⟨x :: l', hd, r, st⟩ : XCfg).cells := by
  simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
  all_goals omega

/-- 左移且左带为空：插一格 `blank`，格数恰 +1。 -/
theorem cells_xmove_left_nil (b st' a' hd st : ℕ) (r : List ℕ) :
    (xmove b st' a' ⟨[], hd, r, st⟩ .left).cells
      = (⟨[], hd, r, st⟩ : XCfg).cells + 1 := by
  simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
  all_goals omega

/-- 右移且右带非空：格数不变。 -/
theorem cells_xmove_right_cons (b st' a' hd st x : ℕ) (l r' : List ℕ) :
    (xmove b st' a' ⟨l, hd, x :: r', st⟩ .right).cells
      = (⟨l, hd, x :: r', st⟩ : XCfg).cells := by
  simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
  all_goals omega

/-- 右移且右带为空：插一格 `blank`，格数恰 +1。 -/
theorem cells_xmove_right_nil (b st' a' hd st : ℕ) (l : List ℕ) :
    (xmove b st' a' ⟨l, hd, [], st⟩ .right).cells
      = (⟨l, hd, [], st⟩ : XCfg).cells + 1 := by
  simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]

/-- **单步上界**：`xmove` 至多让格数 +1。逐分支。 -/
theorem cells_xmove_le (b st' a' : ℕ) (c : XCfg) (d : Dir) :
    (xmove b st' a' c d).cells ≤ c.cells + 1 := by
  rcases c with ⟨l, hd, r, st⟩
  cases d with
  | stay =>
    simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
    all_goals omega
  | left =>
    cases l with
    | nil =>
      simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
      all_goals omega
    | cons x l' =>
      simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
      all_goals omega
  | right =>
    cases r with
    | nil =>
      simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
      all_goals omega
    | cons x r' =>
      simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
      all_goals omega

/-- **单步不缩**：`xmove` 之后格数不小于原来。 -/
theorem cells_xmove_ge (b st' a' : ℕ) (c : XCfg) (d : Dir) :
    c.cells ≤ (xmove b st' a' c d).cells := by
  rcases c with ⟨l, hd, r, st⟩
  cases d with
  | stay =>
    simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
    all_goals omega
  | left =>
    cases l with
    | nil =>
      simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
      all_goals omega
    | cons x l' =>
      simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
      all_goals omega
  | right =>
    cases r with
    | nil =>
      simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
      all_goals omega
    | cons x r' =>
      simp only [xmove, XCfg.cells, List.length_cons, List.length_nil]
      all_goals omega

/-! ## 4. `xstep` 的规模界 -/

/-- 单步（查表命中时）就是一次 `xmove`。 -/
theorem xstep_some_eq (T : XTM) (c : XCfg) {p : ℕ × ℕ × ℕ}
    (h : lookup T.table c.st c.head = some p) :
    xstep T c = some (xmove T.blank p.1 p.2.1 c (dirOf p.2.2)) := by
  simp [xstep, h]

/-- **`xstep_cells_le`**：单步至多 +1 格。 -/
theorem xstep_cells_le (T : XTM) (c c' : XCfg) (h : xstep T c = some c') :
    c'.cells ≤ c.cells + 1 := by
  unfold xstep at h
  cases hl : lookup T.table c.st c.head with
  | none => rw [hl] at h; simp at h
  | some p =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact cells_xmove_le T.blank p.1 p.2.1 c (dirOf p.2.2)

/-- **`xstep_cells_ge`**：单步不缩。 -/
theorem xstep_cells_ge (T : XTM) (c c' : XCfg) (h : xstep T c = some c') :
    c.cells ≤ c'.cells := by
  unfold xstep at h
  cases hl : lookup T.table c.st c.head with
  | none => rw [hl] at h; simp at h
  | some p =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact cells_xmove_ge T.blank p.1 p.2.1 c (dirOf p.2.2)

/-- 单步对**数据格数**也至多 +1。 -/
theorem xstep_size_le (T : XTM) (c c' : XCfg) (h : xstep T c = some c') :
    c'.size ≤ c.size + 1 := by
  have h1 := xstep_cells_le T c c' h
  have h2 := XCfg.cells_eq_size_add_one c'
  have h3 := XCfg.cells_eq_size_add_one c
  omega

/-! ## 5. `xrun`：`t` 步累计界 -/

/-- **`xrun_cells_le`**：`t` 步至多 +`t` 格。 -/
theorem xrun_cells_le (T : XTM) (t : ℕ) :
    ∀ c c' : XCfg, xrun T t c = some c' → c'.cells ≤ c.cells + t := by
  induction t with
  | zero =>
    intro c c' h
    rw [xrun_zero] at h
    obtain rfl := Option.some.inj h
    omega
  | succ n ih =>
    intro c c' h
    rw [xrun_succ] at h
    cases hx : xstep T c with
    | none => rw [hx] at h; simp at h
    | some c1 =>
      rw [hx] at h
      simp only [Option.bind_some] at h
      have h1 := ih c1 c' h
      have h2 := xstep_cells_le T c c1 hx
      omega

/-- **`xrun_cells_ge`**：`t` 步不缩。 -/
theorem xrun_cells_ge (T : XTM) (t : ℕ) :
    ∀ c c' : XCfg, xrun T t c = some c' → c.cells ≤ c'.cells := by
  induction t with
  | zero =>
    intro c c' h
    rw [xrun_zero] at h
    obtain rfl := Option.some.inj h
    omega
  | succ n ih =>
    intro c c' h
    rw [xrun_succ] at h
    cases hx : xstep T c with
    | none => rw [hx] at h; simp at h
    | some c1 =>
      rw [hx] at h
      simp only [Option.bind_some] at h
      have h1 := ih c1 c' h
      have h2 := xstep_cells_ge T c c1 hx
      omega

/-- `t` 步对数据格数也至多 +`t`。 -/
theorem xrun_size_le (T : XTM) (t : ℕ) :
    ∀ c c' : XCfg, xrun T t c = some c' → c'.size ≤ c.size + t := by
  induction t with
  | zero =>
    intro c c' h
    rw [xrun_zero] at h
    obtain rfl := Option.some.inj h
    omega
  | succ n ih =>
    intro c c' h
    rw [xrun_succ] at h
    cases hx : xstep T c with
    | none => rw [hx] at h; simp at h
    | some c1 =>
      rw [hx] at h
      simp only [Option.bind_some] at h
      have h1 := ih c1 c' h
      have h2 := xstep_size_le T c c1 hx
      omega

/-! ## 6. 与编码对齐 -/

/-- **`encCfgX_cells`**：编码后总格数 = 原配置的带子长度 + 1。 -/
theorem encCfgX_cells (c : Cfg Q Γ) :
    (encCfgX c).cells = c.left.length + 1 + c.right.length := by
  simp [XCfg.cells, encCfgX]

/-- 编码后数据格数 = 原配置左右带长度之和。 -/
theorem encCfgX_size (c : Cfg Q Γ) :
    (encCfgX c).size = c.left.length + c.right.length := by
  simp [XCfg.size, encCfgX]

/-- **`encCfgX_size_le_cells`**：编码后数据格数 ≤ 总格数。 -/
theorem encCfgX_size_le_cells (c : Cfg Q Γ) :
    (encCfgX c).size ≤ (encCfgX c).cells :=
  XCfg.size_le_cells (encCfgX c)

/-- 编码后总格数恰为数据格数 + 1。 -/
theorem encCfgX_cells_eq_size_add_one (c : Cfg Q Γ) :
    (encCfgX c).cells = (encCfgX c).size + 1 :=
  XCfg.cells_eq_size_add_one (encCfgX c)

/-! ## 7. 转移表长度是机器常量（与配置无关）

`encTM M` 只依赖 `M`，其长度上界为状态数 × 符号数。任何 `xstep` / `xrun` 都
不改变表长（表在 `XTM` 里固定），所以后续空间/时间界可以把表长当常数提出来。 -/

/-- 表长 = 非停机对数。 -/
theorem encTM_length (M : TM Q Γ) :
    (encTM M).length = (livePairs M).length := by
  unfold encTM
  rw [List.length_map]

/-- 表长不超过固定枚举的长度（过滤只会变短）。 -/
theorem encTM_length_le_allPairs (M : TM Q Γ) :
    (encTM M).length ≤ (allPairs (Q := Q) (Γ := Γ)).length := by
  rw [encTM_length]
  exact List.length_filter_le _ _

/-- `allPairs` 的长度恰为 `card Q * card Γ`。 -/
theorem allPairs_length :
    (allPairs (Q := Q) (Γ := Γ)).length = Fintype.card Q * Fintype.card Γ := by
  simp [allPairs, Fintype.card_prod]

/-- **`encTM_length_le`**：表长上界 `card Q * card Γ`，是只依赖机器的常量。 -/
theorem encTM_length_le (M : TM Q Γ) :
    (encTM M).length ≤ Fintype.card Q * Fintype.card Γ := by
  have h := encTM_length_le_allPairs (Q := Q) (Γ := Γ) M
  rw [allPairs_length] at h
  exact h

/-- 编码机器的表长同样满足该界。 -/
theorem encXTM_table_length_le (M : TM Q Γ) :
    (encXTM M).table.length ≤ Fintype.card Q * Fintype.card Γ := by
  rw [encXTM_table]
  exact encTM_length_le M

/-! ## 8. 公理检查 -/

end SimStepExact
end PvsNP

#print axioms PvsNP.SimStepExact.XCfg.cells_eq_size_add_one
#print axioms PvsNP.SimStepExact.size_xmove_sym_irrel
#print axioms PvsNP.SimStepExact.cells_xmove_le
#print axioms PvsNP.SimStepExact.cells_xmove_ge
#print axioms PvsNP.SimStepExact.xstep_cells_le
#print axioms PvsNP.SimStepExact.xstep_cells_ge
#print axioms PvsNP.SimStepExact.xstep_size_le
#print axioms PvsNP.SimStepExact.xrun_cells_le
#print axioms PvsNP.SimStepExact.xrun_cells_ge
#print axioms PvsNP.SimStepExact.xrun_size_le
#print axioms PvsNP.SimStepExact.encCfgX_cells
#print axioms PvsNP.SimStepExact.encCfgX_size_le_cells
#print axioms PvsNP.SimStepExact.encTM_length_le
