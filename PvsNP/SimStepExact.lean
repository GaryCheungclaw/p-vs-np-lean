import PvsNP.SimStepCorrect

/-!
# L5f · 统一带子表示：把 `Safe` 前提消掉

交接卡：`CARD_L5f_统一带子.md`。

`PvsNP/SimStepCorrect.lean` 把表驱动执行器 `simStep` 接到真 `TM` 上，但主定理带前提
`Safe M c`。它不是凑数：`SimStep.SimCfg` 是**单向右无限**的带（`tape : List ℕ` + 下标
`head : ℕ`），左移撞墙只置 `bump`，**不造格**；而 `TuringMachine.Cfg` 是**拉链**
（`left : List Γ` 近→远 + `head : Γ` + `right : List Γ`），左带为空时左移会**插一格
blank**、右端显式留一格 blank。两套形状在边界上真的不同，所以旧证明只能要求
「不撞左墙 / 不在右端右移」。

本文件给出**与真 TM 拉链逐字段同构**的编码层配置 `XCfg`（`left / head / right / st`，
`left`、`right` 都是近→远，与 `Cfg` 一一对应），带子操作逐分支对齐 `TM.move`，
越界时补 `blankCode` 而不是置标记。于是主定理

* `xstep_encodes`：非停机时 `xstep` 恰好执行真 `TM` 的一步 —— **没有任何左/右墙前提**；
* `xstep_halted`：停机态查表落空，`xstep = none`；
* `xstep_encodes_or`：把两条合成**零前提**的二选一形式；
* `xrun_encodes` / `xrun_encodes_or`：`t` 步版本。

## 关于唯一剩下的前提 `¬ M.halted c`

`TM.step` 在停机配置上是**恒等**，而本文件的 `xstep`（和旧 `simStep` 一样）在停机时
返回 `none`。所以 `xstep ... = some (encCfgX (M.step c))` 在停机配置上**必然为假**——
这不是表示差异，是停机语义本身。故干净形式写成「非停机 ⇒ 一步对上」，并用
`xstep_encodes_or` 给出无前提形式；`Safe` 里那两条**边界条件一条都不需要**。

## 空白码为什么随表一起传

`TableEntry` 是纯 `ℕ` 五元组，不含空白符号信息；越界补格必须补 `encSym M.blank`。
因此把「转移表 + 空白码」打成一包 `XTM`（`encXTM M = ⟨encTM M, encSym M.blank⟩`），
`xstep (encXTM M)` 的形式与卡上的 `xstep (encTM M)` 同构。

## §2.4 两种表示同构（本文件 §8）

`sToX : SimCfg → XCfg`（按读头下标 take/drop 拆带）与 `xToS : XCfg → SimCfg`（拼回一条
带）互为逆的片段，并证明

* `sToX_encCfg : sToX (encCfg c) = encCfgX c` —— 旧编码拆带后**无条件**等于新编码；
* `xToS_encCfgX : xToS (encCfgX c) = encCfg c` —— 新编码拼带后无条件等于旧编码。

即：两套表示是同一条带子的两种切法，旧 `Safe` 只是「切点不落在两端」的边缘情形，而
`XCfg` 把这条带子**原样保留两端**，所以不需要它。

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

noncomputable section

/-! ## 1. 编码层配置与机器头 -/

/-- 编码层配置：与 `Cfg` 的拉链逐字段同构（`left` / `right` 都是近→远），
只是符号换成固定编号。`head` 是读头**符号**的编号。 -/
structure XCfg where
  left : List ℕ
  head : ℕ
  right : List ℕ
  st : ℕ
deriving DecidableEq, Repr

/-- 编码层机器头：转移表 + 空白码（`TableEntry` 本身不带空白信息）。 -/
structure XTM where
  table : List TableEntry
  blank : ℕ
deriving Repr

/-- 真 `TM` 的编码：固定的转移表 + 固定编号的空白码。 -/
def encXTM (M : TM Q Γ) : XTM :=
  { table := encTM M, blank := encSym M.blank }

@[simp] theorem encXTM_table (M : TM Q Γ) : (encXTM M).table = encTM M := rfl

@[simp] theorem encXTM_blank (M : TM Q Γ) : (encXTM M).blank = encSym M.blank := rfl

/-- 配置编码：逐字段映射到编号（列表保持近→远的顺序，不做反转）。 -/
def encCfgX (c : Cfg Q Γ) : XCfg :=
  { left := c.left.map encSym
    head := encSym c.head
    right := c.right.map encSym
    st := encState c.state }

@[simp] theorem encCfgX_left (c : Cfg Q Γ) : (encCfgX c).left = c.left.map encSym := rfl

@[simp] theorem encCfgX_head (c : Cfg Q Γ) : (encCfgX c).head = encSym c.head := rfl

@[simp] theorem encCfgX_right (c : Cfg Q Γ) : (encCfgX c).right = c.right.map encSym := rfl

@[simp] theorem encCfgX_st (c : Cfg Q Γ) : (encCfgX c).st = encState c.state := rfl

/-! ## 2. 带子操作：逐分支对齐 `TM.move`

方向码沿用 `dirCode`（`0` 左、`2` 右、其它原地）。与 `stepWith` 的区别只有一处：
左移而左带为空时**补一格 `b`**（真 TM 插 blank），右移同理；不再有 `bump`。 -/

/-- 写格 + 移动：`(b st' a' c d)`，`a'` 是写进读头格的符号编号。逐分支对齐 `TM.move`。 -/
def xmove (b st' a' : ℕ) (c : XCfg) : Dir → XCfg
  | .left =>
    match c.left with
    | [] => { left := [], head := b, right := a' :: c.right, st := st' }
    | x :: l' => { left := l', head := x, right := a' :: c.right, st := st' }
  | .right =>
    match c.right with
    | [] => { left := a' :: c.left, head := b, right := [], st := st' }
    | x :: r' => { left := a' :: c.left, head := x, right := r', st := st' }
  | .stay => { left := c.left, head := a', right := c.right, st := st' }

/-- 方向码解码：`0` 左、`2` 右、其它原地（与 `SimStep.stepWith` 的约定一致）。 -/
def dirOf : ℕ → Dir
  | 0 => .left
  | 2 => .right
  | _ => .stay

/-- `dirOf` 与 `SimStepCorrect.dirCode` 互逆。 -/
theorem dirOf_dirCode (d : Dir) : dirOf (SimStepCorrect.dirCode d) = d := by
  cases d <;> rfl

/-- `xmove` 的四个分支（供重写用，全部 `rfl`）。 -/
theorem xmove_stay (b st' a' : ℕ) (c : XCfg) :
    xmove b st' a' c .stay = { left := c.left, head := a', right := c.right, st := st' } := rfl

theorem xmove_left_nil (b st' a' hd st : ℕ) (r : List ℕ) :
    xmove b st' a' ⟨[], hd, r, st⟩ .left = ⟨[], b, a' :: r, st'⟩ := rfl

theorem xmove_left_cons (b st' a' hd st x : ℕ) (l' r : List ℕ) :
    xmove b st' a' ⟨x :: l', hd, r, st⟩ .left = ⟨l', x, a' :: r, st'⟩ := rfl

theorem xmove_right_nil (b st' a' hd st : ℕ) (l : List ℕ) :
    xmove b st' a' ⟨l, hd, [], st⟩ .right = ⟨a' :: l, b, [], st'⟩ := rfl

theorem xmove_right_cons (b st' a' hd st x : ℕ) (l r' : List ℕ) :
    xmove b st' a' ⟨l, hd, x :: r', st⟩ .right = ⟨a' :: l, x, r', st'⟩ := rfl

/-- **核心引理**：`xmove` 在编码配置上执行 `TM.move`，**没有任何边界前提**。
越界的那两支由 `b = encSym M.blank` 精确对上真 TM 插 blank 的行为。 -/
theorem xmove_move (M : TM Q Γ) (c : Cfg Q Γ) (s' : Q) (a' : Γ) (d : Dir) :
    xmove (encSym M.blank) (encState s') (encSym a') (encCfgX c) d =
      encCfgX (M.move s' c.left a' c.right d) := by
  obtain ⟨q, l, hd, r⟩ := c
  cases d with
  | stay => simp [xmove, encCfgX, move_stay]
  | left =>
    cases l with
    | nil => simp [xmove, encCfgX, move_left_nil]
    | cons b l' => simp [xmove, encCfgX, move_left_cons]
  | right =>
    cases r with
    | nil => simp [xmove, encCfgX, move_right_nil]
    | cons b r' => simp [xmove, encCfgX, move_right_cons]

/-! ## 3. 单步：查表 + 移动 -/

/-- 单步：查表；`none` ⇒ 停机，`some` ⇒ 写格 + 移动 + 更新状态。 -/
def xstep (T : XTM) (c : XCfg) : Option XCfg :=
  (lookup T.table c.st c.head).map (fun p => xmove T.blank p.1 p.2.1 c (dirOf p.2.2))

/-- `n` 步迭代；任何一步停机即整体停机（`Option` 短路）。 -/
def xrun (T : XTM) : ℕ → XCfg → Option XCfg
  | 0, c => some c
  | n + 1, c => (xstep T c).bind (xrun T n)

theorem xrun_zero (T : XTM) (c : XCfg) : xrun T 0 c = some c := rfl

theorem xrun_succ (T : XTM) (n : ℕ) (c : XCfg) :
    xrun T (n + 1) c = (xstep T c).bind (xrun T n) := rfl

/-- 单步的显式形式（查表命中时）。 -/
theorem xstep_eq_some (T : XTM) (c : XCfg) {st' sym' dir : ℕ}
    (h : lookup T.table c.st c.head = some (st', sym', dir)) :
    xstep T c = some (xmove T.blank st' sym' c (dirOf dir)) := by
  simp [xstep, h]

/-! ## 4. 停机侧：查表落空 -/

/-- **停机 ⇒ `xstep = none`**：停机态不在 `encTM` 的键里。 -/
theorem xstep_halted (M : TM Q Γ) (c : Cfg Q Γ) (h : M.halted c) :
    xstep (encXTM M) (encCfgX c) = none := by
  have hlook : lookup (encTM M) (encState c.state) (encSym c.head) = none := by
    rw [lookup_none_iff]
    intro e he hhit
    unfold encTM at he
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp he
    subst hpe
    have hl : p.1 ≠ M.accept ∧ p.1 ≠ M.reject := by
      unfold livePairs allPairs at hp
      rw [List.mem_filter] at hp
      exact of_decide_eq_true hp.2
    have hq : p.1 = c.state := encState_injective hhit.1
    rcases h with hc | hc
    · exact hl.1 (by rw [hq, hc])
    · exact hl.2 (by rw [hq, hc])
  simp [xstep, hlook]

/-! ## 5. 主定理：一步对上真 `TM` -/

/-- **主定理（无墙前提）**：不停机时，`xstep` 在编码上就是真 `TM` 的一步。
与旧的 `simStep_encodes` 相比，`Safe` 里那两条边界条件全部消失。 -/
theorem xstep_encodes (M : TM Q Γ) (c : Cfg Q Γ) (h : ¬ M.halted c) :
    xstep (encXTM M) (encCfgX c) = some (encCfgX (M.step c)) := by
  have hacc : c.state ≠ M.accept := fun hc => h (Or.inl hc)
  have hrej : c.state ≠ M.reject := fun hc => h (Or.inr hc)
  have hlook := lookup_encTM M c hacc hrej
  have hstep := SimStepCorrect.step_eq_move M c h
  unfold xstep
  rw [encXTM_table]
  rw [show (encCfgX c).st = encState c.state from rfl,
      show (encCfgX c).head = encSym c.head from rfl, hlook, target_entry]
  rw [Option.map_some, encXTM_blank, dirOf_dirCode, hstep]
  exact congrArg some (xmove_move M c _ _ _)

/-- **零前提形式**：要么一步对上，要么本来就已经停机。 -/
theorem xstep_encodes_or (M : TM Q Γ) (c : Cfg Q Γ) :
    xstep (encXTM M) (encCfgX c) = some (encCfgX (M.step c)) ∨ M.halted c := by
  by_cases h : M.halted c
  · exact Or.inr h
  · exact Or.inl (xstep_encodes M c h)

/-! ## 6. 多步 -/

/-- **多步（无墙前提）**：沿途不停机时，`xrun` 编码真 `TM` 的 `t` 步。
前提只剩「沿途不停机」——停机后 `xrun` 短路为 `none` 而 `M.run` 停住不动，这是语义
本身，不是表示差异。 -/
theorem xrun_encodes (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ)
    (h : ∀ i < t, ¬ M.halted (M.run i c)) :
    xrun (encXTM M) t (encCfgX c) = some (encCfgX (M.run t c)) := by
  induction t generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [xrun_succ, xstep_encodes M c (h 0 (Nat.zero_lt_succ n)), Option.bind_some]
    exact ih (M.step c) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

/-- **多步的零前提形式**：要么对上，要么途中某步停过机。 -/
theorem xrun_encodes_or (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    xrun (encXTM M) t (encCfgX c) = some (encCfgX (M.run t c)) ∨
      ∃ i, i < t ∧ M.halted (M.run i c) := by
  by_cases h : ∃ i, i < t ∧ M.halted (M.run i c)
  · exact Or.inr h
  · refine Or.inl (xrun_encodes M t c ?_)
    intro i hi hh
    exact h ⟨i, hi, hh⟩

/-! ## 7. 编码保真：`encCfgX` 单射 -/

/-- 列表上的符号编码单射。 -/
theorem map_encSym_inj {l l' : List Γ} (h : l.map encSym = l'.map encSym) : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases l' with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [encSym_injective h.1, ih h.2]

/-- **配置编码单射**：编码不丢信息。 -/
theorem encCfgX_injective : Function.Injective (encCfgX (Q := Q) (Γ := Γ)) := by
  intro c c' h
  obtain ⟨q, l, hd, r⟩ := c
  obtain ⟨q', l', hd', r'⟩ := c'
  simp only [encCfgX, XCfg.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [encState_injective h4, map_encSym_inj h1, encSym_injective h2, map_encSym_inj h3]

/-! ## 8. 与旧表示同构：`SimCfg` ↔ `XCfg`

`sToX` 按读头下标把一条带子拆成拉链；`xToS` 把拉链拼回一条带子。二者作用在各自的
编码上时**无条件**互相对应，故旧 `Safe` 只是「切点不落在两端」的边缘情形。 -/

/-- 单带 → 拉链：读头左侧反转成近→远，右侧从 `head + 1` 起。 -/
def sToX (c : SimCfg) : XCfg :=
  { left := (c.tape.take c.head).reverse
    head := c.tape.getD c.head 0
    right := c.tape.drop (c.head + 1)
    st := c.st }

/-- 拉链 → 单带：左带反转拼回，读头下标 = 左带长。 -/
def xToS (c : XCfg) : SimCfg :=
  { tape := c.left.reverse ++ c.head :: c.right
    head := c.left.length
    st := c.st
    bump := false }

/-- 拼接列表的前缀：`l₁.length` 处切分，左段恰为 `l₁`。 -/
theorem take_mid (l₁ : List ℕ) (x : ℕ) (l₂ : List ℕ) :
    (l₁ ++ x :: l₂).take l₁.length = l₁ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih]

/-- 拼接列表的后缀：从 `l₁.length + 1` 起恰好是 `l₂`。 -/
theorem drop_mid (l₁ : List ℕ) (x : ℕ) (l₂ : List ℕ) :
    (l₁ ++ x :: l₂).drop (l₁.length + 1) = l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih]

/-- `(l.map f).reverse = l.reverse.map f`。 -/
theorem map_reverse (l : List Γ) (f : Γ → ℕ) :
    (l.map f).reverse = l.reverse.map f := List.map_reverse.symm

/-- `(l.reverse.map f).reverse = l.map f`（上一引理作用在 `l.reverse` 上）。 -/
theorem reverse_map_reverse (l : List Γ) (f : Γ → ℕ) :
    (l.reverse.map f).reverse = l.map f :=
  (List.map_reverse (l := l.reverse)).symm.trans
    (congrArg (List.map f) (List.reverse_reverse l))

/-- `XCfg` 的外延引理。 -/
@[ext] theorem XCfg.ext {a b : XCfg} (hl : a.left = b.left) (hh : a.head = b.head)
    (hr : a.right = b.right) (hs : a.st = b.st) : a = b := by
  obtain ⟨al, ah, ar, ast⟩ := a
  obtain ⟨bl, bh, br, bst⟩ := b
  simp_all

/-- `SimCfg` 的外延引理（本地补一份，不动 `SimStep`）。 -/
theorem simCfg_ext {a b : SimCfg} (ht : a.tape = b.tape) (hh : a.head = b.head)
    (hs : a.st = b.st) (hb : a.bump = b.bump) : a = b := by
  obtain ⟨atape, ah, ast, ab⟩ := a
  obtain ⟨btape, bh, bst, bb⟩ := b
  simp_all

/-- **旧编码拆带 = 新编码**（无条件）：`encCfg` 的带子按读头下标 take/drop 回来，
逐字段等于 `encCfgX`。 -/
theorem sToX_encCfg (c : Cfg Q Γ) : sToX (encCfg c) = encCfgX c := by
  refine XCfg.ext ?_ ?_ ?_ ?_
  · simp only [sToX, encCfg, encCfgX]
    have hlen : (c.left.reverse.map encSym).length = c.left.length := by simp
    rw [← hlen, take_mid, reverse_map_reverse]
  · simp only [sToX, encCfg, encCfgX]
    have hlen : (c.left.reverse.map encSym).length = c.left.length := by simp
    rw [← hlen]; exact getD_mid _ _ _ _
  · simp only [sToX, encCfg, encCfgX]
    have hlen : (c.left.reverse.map encSym).length = c.left.length := by simp
    rw [← hlen]; exact drop_mid _ _ _
  · simp only [sToX, encCfg, encCfgX]

/-- **新编码拼带 = 旧编码**（无条件）。 -/
theorem xToS_encCfgX (c : Cfg Q Γ) : xToS (encCfgX c) = encCfg c := by
  refine simCfg_ext ?_ ?_ ?_ ?_
  · simp only [xToS, encCfgX, encCfg]
    rw [map_reverse]
  · simp only [xToS, encCfgX, encCfg, List.length_map]
  · simp only [xToS, encCfgX, encCfg]
  · simp only [xToS, encCfgX, encCfg]

/-- 两个方向合起来：在编码配置上拆带再拼带回到原点。 -/
theorem xToS_sToX_encCfg (c : Cfg Q Γ) : xToS (sToX (encCfg c)) = encCfg c := by
  rw [sToX_encCfg, xToS_encCfgX]

/-! ## 9. 公理检查 -/

end

end SimStepExact
end PvsNP

#print axioms PvsNP.SimStepExact.xmove_move
#print axioms PvsNP.SimStepExact.xstep_halted
#print axioms PvsNP.SimStepExact.xstep_encodes
#print axioms PvsNP.SimStepExact.xstep_encodes_or
#print axioms PvsNP.SimStepExact.xrun_encodes
#print axioms PvsNP.SimStepExact.xrun_encodes_or
#print axioms PvsNP.SimStepExact.encCfgX_injective
#print axioms PvsNP.SimStepExact.sToX_encCfg
#print axioms PvsNP.SimStepExact.xToS_encCfgX
