import PvsNP.FixedStateBlock

/-!
# S2-N97 · 解释器剩下两台真机器：定点改写状态块 + 按方向挪一格

前置 `PvsNP/FixedStateBlock.lean`（`0c03e55`）。卡 `CARD_S2-N97_搬状态与移位机.md`。

`FixedStateBlock.setState_local` 与 `TapeLayout.step_local` 都只是**数据层算术**：
前者说「两个等长块只差那 `width` 格」，后者说「`[标记, 当前]` 换序后头标位置 +1」。
它们没有给出**机器**，所以 `interpAll` 的出口还接不成完整的 `simStep`。本文件把这两件
做成真机器（`TM Q Sym` 的算例），每台都配三样东西：精确运行等式、中途不停机、格数不涨。

| 段 | 机器 | 承重形状 |
|---|---|---|
| §1 | `moveM (d : Dir) : TM Qmv Sym` | 出口 = `tapeFwd` 说好的形状（`step_local` 的机器版） |
| §2 | `setStateM (width k' : ℕ) : TM (Qst width) Sym` | 出口带子 = `stateBlock width k' ++ sep :: 其余`（`setState_local` 的机器版，**精确等式**） |

## 两条诚实边界（**没有一条在正文里形式化**，只有设计论证）

1. **§1 的 `Qmv` 带一个字母表槽位**（`back c`）。这不是偷懒：交换相邻两格的**内容**要求
   「离开一格后仍记得那格的符号」，故 `|Q| ≥ |Γ|` —— 这一步**只有 NOTES 里的非形式论证**
   （`NOTES_L206_SHIFT.md` §4，自己标了「非形式论证，本卡未形式化」），四文件里没有定理。
   `Qmv` 的形状是「4 个固定状态 + 每个符号一个 `back c`」；`|Qmv| = 4 + |Sym|` 这句话
   **无法陈述**，因为 `Sym` 是无限类型、没有 `Fintype`（`#synth Fintype Sym` 失败）。
   能说的只是「与输入长度、与机器编码 `c` 都无关」。
2. **§1 只做「纯移位」，不写新符号**。`tapeFwd_stepLeft_local` 里那个 `a'`（左移时要写的
   符号）由 `carryM` 的 `toCell a'` 相负责（`carrySymbol_run` 已证），本文件不让 `moveM`
   兼任，因为兼任就得让 `Qmv` 再带一个符号槽位、并把两相的步数混在一起——分开更诚实。

零 `sorry` / `admit` / 新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`
（文末 `#print axioms`）。
-/

namespace PvsNP
namespace StateMoveTM

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout
open PvsNP.InterpStep
open PvsNP.FixedStateBlock

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! ## §1 移位机 `moveM`

路径（右移，`pre` = 头标左边的整段，`c` = 当前符，`suf` = 右边剩余）：

```
⟨idle,  pre^R,        mark, c::suf⟩
 --(右移，零写)-->       ⟨read,   mark::pre^R, c,    suf⟩
 --(存 c，左移)-->       ⟨back c, pre^R,      mark, c::suf⟩
 --(把 c 写到原标记格，右移)--> ⟨finish, c::pre^R, c, suf⟩
 --(把 mark 写到当前格，停)--> ⟨fin,    c::pre^R, mark, suf⟩
```

出口带子（摊平）恰是 `pre ++ [c, mark] ++ suf` —— 正是 `tapeFwd_stepRight_local` 说的
「除 2 格相邻交换外逐字不动」。左移同构，`4` 步。 -/

/-- 方向翻转（`left ↔ right`，`stay` 不动）。 -/
def dflip : Dir → Dir
  | Dir.left => Dir.right
  | Dir.right => Dir.left
  | Dir.stay => Dir.stay

/-- 移位机的控制：`idle` 起点（头在 `mark` 上）、`read`（已读 `mark`）、
`back c`（带着读到的符号 `c` 往回走）、`finish`（补 `mark`）、`fin`（停机态）。

`back c` 的 `c : Sym` 就是正文边界 1 说的那**一个**字母表槽位。 -/
inductive Qmv where
  | idle : Qmv
  | read : Qmv
  | back (c : Sym) : Qmv
  | finish : Qmv
  | fin : Qmv
  deriving DecidableEq, Repr

/-- 移位机：头从 `mark` 出发，把相邻两格 `[mark, 当前]` 换成 `[当前, mark]`（右移）
或 `[左邻, mark]` 换成 `[mark, 左邻]`（左移）。 -/
def moveM (d : Dir) : TM Qmv Sym where
  start := Qmv.idle
  accept := Qmv.fin
  reject := Qmv.fin
  blank := Sym.data 0
  inp b := Sym.data (if b then 1 else 0)
  δ s a :=
    match s with
    | Qmv.idle => (Qmv.read, a, d)
    | Qmv.read => (Qmv.back a, a, dflip d)
    | Qmv.back c => (Qmv.finish, c, d)
    | Qmv.finish => (Qmv.fin, Sym.mark, Dir.stay)
    | Qmv.fin => (Qmv.fin, a, Dir.stay)

/-! ### §1a 右移：精确 `4` 步 -/

/-- **右移承重：精确运行等式。** `pre`、`suf`、`c` 任意，无附加前提。 -/
theorem moveM_right_run (pre suf : List Sym) (c : Sym) :
    (moveM Dir.right).run 4 ⟨Qmv.idle, pre.reverse, Sym.mark, c :: suf⟩
      = ⟨Qmv.fin, c :: pre.reverse, Sym.mark, suf⟩ := by
  simp [TM.run, TM.step, TM.halted, moveM, TM.move, dflip]

/-! ### §1b 左移：精确 `4` 步 -/

/-- **左移承重：精确运行等式。** -/
theorem moveM_left_run (pre suf : List Sym) (d : Sym) :
    (moveM Dir.left).run 4 ⟨Qmv.idle, d :: pre.reverse, Sym.mark, suf⟩
      = ⟨Qmv.fin, pre.reverse, Sym.mark, d :: suf⟩ := by
  simp [TM.run, TM.step, TM.halted, moveM, TM.move, dflip]

/-! ### §1c 与 `tapeFwd` 的接口：出口带子 = `step_local` 说的形状 -/

/-- 右移后的出口带子（摊平）= `tapeFwd (moveRightCons cfg r1 rs)`；
右边是 `tapeFwd_stepRight_local` 的第二项，逐字对上。 -/
theorem moveM_right_tape (cfg : SimCfg) (r1 : ℕ) (rs : List ℕ)
    (hr : cfg.right = r1 :: rs) :
    tapeOf ((moveM Dir.right).run 4
        ⟨Qmv.idle, (cfg.left.map Sym.data).reverse, Sym.mark,
          Sym.data cfg.head :: Sym.data r1 :: rs.map Sym.data⟩)
      = tapeFwd (moveRightCons cfg r1 rs) := by
  rw [moveM_right_run]
  simp only [tapeOf, tapeFwd, moveRightCons, hr, List.map_append, List.append_assoc,
    List.reverse_cons, List.reverse_reverse, List.map_cons, List.cons_append, List.nil_append, List.map_nil]

/-- 左移后的出口带子（摊平）：底下的符号 `d` 与标记换位，当前符不动，
即 `moveLeftCons cfg pre d cfg.head` 的 `tapeFwd`（写新符号 `a'` 是 `carryM` 的活）。 -/
theorem moveM_left_tape (cfg : SimCfg) (pre : List ℕ) (d : ℕ)
    (hl : cfg.left = pre ++ [d]) :
    tapeOf ((moveM Dir.left).run 4
        ⟨Qmv.idle, Sym.data d :: (pre.map Sym.data).reverse, Sym.mark,
          Sym.data cfg.head :: cfg.right.map Sym.data⟩)
      = tapeFwd (moveLeftCons cfg pre d cfg.head) := by
  rw [moveM_left_run]
  simp only [tapeOf, tapeFwd, moveLeftCons, hl, List.map_append, List.append_assoc,
    List.reverse_cons, List.reverse_reverse, List.map_cons, List.cons_append, List.nil_append, List.map_nil]

/-! ### §1d 中途不停机 -/

/-- 右移的 `4` 步里每一步的状态都不是停机态（`fin`）。 -/
theorem moveM_right_noHalt (pre suf : List Sym) (c : Sym) :
    ∀ t < 4, ¬ (moveM Dir.right).halted
      ((moveM Dir.right).run t ⟨Qmv.idle, pre.reverse, Sym.mark, c :: suf⟩) := by
  intro t ht
  interval_cases t <;> simp [TM.run, TM.step, TM.halted, moveM, TM.move, dflip]

/-- 左移的 `4` 步里每一步的状态都不是停机态（`fin`）。 -/
theorem moveM_left_noHalt (pre suf : List Sym) (d : Sym) :
    ∀ t < 4, ¬ (moveM Dir.left).halted
      ((moveM Dir.left).run t ⟨Qmv.idle, d :: pre.reverse, Sym.mark, suf⟩) := by
  intro t ht
  interval_cases t <;> simp [TM.run, TM.step, TM.halted, moveM, TM.move, dflip]

/-! ### §1e 不涨格 -/

/-- 右移不涨格：出口与入口格数相等。 -/
theorem moveM_right_space (pre suf : List Sym) (c : Sym) :
    zLen ((moveM Dir.right).run 4 ⟨Qmv.idle, pre.reverse, Sym.mark, c :: suf⟩)
      = zLen (⟨Qmv.idle, pre.reverse, Sym.mark, c :: suf⟩ : Cfg Qmv Sym) := by
  rw [moveM_right_run]
  simp only [zLen_mk, List.length_reverse, List.length_cons]
  omega

/-- 左移不涨格。 -/
theorem moveM_left_space (pre suf : List Sym) (d : Sym) :
    zLen ((moveM Dir.left).run 4 ⟨Qmv.idle, d :: pre.reverse, Sym.mark, suf⟩)
      = zLen (⟨Qmv.idle, d :: pre.reverse, Sym.mark, suf⟩ : Cfg Qmv Sym) := by
  rw [moveM_left_run]
  simp only [zLen_mk, List.length_reverse, List.length_cons]
  omega
/-! ## §2 改状态机 `setStateM`

入口：头**恰在状态块最左格**（位置 `0`，左边没有格）。机器一路向右，第 `t` 步把第 `t` 位
（`bitAt k' t`）写进当前格，走 `width` 步后停在 `sep` 上；状态集 `Fin (width+2)`，
停机态是 `⟨width⟩`。**步数恰 `width`**，中途不停机，格数不涨。

为什么入口在「最左格」而不是「`sep`」：`stateBlock` 低位在前，从左往右走时第 `t` 步写的
就是第 `t` 位，计数器只增 ⇒ 归纳里没有下标减法。从 `sep` 走回最左格是**纯左扫（零写）**，
`InterpStep` 的 `toLeft` 相给过同型骨架，本卡不重复造。 -/

/-- `k'` 的第 `i` 位（= `stateBlock` 的第 `i` 项，见 `stateBlock_getElem`）。 -/
def bitAt (k' i : ℕ) : Sym := Sym.data (k' / 2 ^ i % 2)

/-- 改状态机的状态集：`Fin (width + 2)` —— 「已经写了几位」这个计数器。 -/
abbrev Qst (width : ℕ) := Fin (width + 2)

/-- 计数器 `t ≤ width` 当作状态用（省掉正文里每处 `by omega`）。 -/
def Qst.ofLe (width t : ℕ) (h : t ≤ width) : Qst width :=
  ⟨t, Nat.lt_of_le_of_lt h (Nat.lt_succ_of_le (Nat.le_succ width))⟩

/-- 改状态机：从状态块最左格一路向右写 `stateBlock width k'` 的各位，停在 `sep` 上。 -/
def setStateM (width k' : ℕ) : TM (Qst width) Sym where
  start := ⟨0, by omega⟩
  accept := ⟨width, by omega⟩
  reject := ⟨width, by omega⟩
  blank := Sym.data 0
  inp b := Sym.data (if b then 1 else 0)
  δ s a :=
    if _hs : s.val < width then
      (⟨s.val + 1, by omega⟩, bitAt k' s.val, Dir.right)
    else (⟨width, by omega⟩, a, Dir.stay)

/-! ### §2a 单步（写一位、右移一格） -/

theorem setStateM_step (width k' : ℕ) (s s' : Qst width) (hss : s'.val = s.val + 1)
    (hs : s.val < width) (l : List Sym) (a b : Sym) (rs : List Sym) :
    (setStateM width k').step ⟨s, l, a, b :: rs⟩
      = ⟨s', bitAt k' s.val :: l, b, rs⟩ := by
  have hne : ¬ (setStateM width k').halted ⟨s, l, a, b :: rs⟩ := by
    intro h
    have hval : s.val = width := by
      rcases h with h | h
      · exact Fin.ext_iff.mp h
      · exact Fin.ext_iff.mp h
    omega
  have hdelta : (setStateM width k').δ s a = (s', bitAt k' s.val, Dir.right) := by
    simp only [setStateM]
    split_ifs
    exact Prod.ext (Fin.ext (by simpa using hss.symm)) rfl
  rw [TM.step, if_neg hne, hdelta]
  simp [TM.move]

instance : Inhabited Sym := ⟨Sym.data 0⟩

/-- `(xs.drop n).tail = xs.drop (n+1)` —— 左扫时「当前格」往左挪一格。 -/
theorem tail_drop {α : Type*} (xs : List α) : ∀ n, (xs.drop n).tail = xs.drop (n + 1)
  | 0 => by cases xs <;> rfl
  | n + 1 => by
      cases xs with
      | nil => rfl
      | cons a as => rw [List.drop_succ_cons, List.drop_succ_cons]; exact tail_drop as n

/-- `run 1` 就是 `step`（`run` 的定义就是这个）。 -/
theorem tm_run_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

/-! ### §2b 主归纳：走 `t` 步后「已写前缀 · 未写后缀」

不变式（记 `l := bsS.drop t ++ rest`）：
`run t = ⟨⟨t⟩, (bsS'.take t).reverse, l.headD d, l.tail⟩`，
`bsS` = **旧**状态块 + `sep`，`bsS'` = **新**状态块 + `sep`。
注意**只有一条**前提 `htake`：它说「新块的第 `t` 位 = 机器第 `t` 步写的 `bitAt k' t`」——
这是唯一需要块结构的地方（机器写什么 vs `stateBlock` 的第 `t` 项）。
当前格的**读符号**根本不用管：`δ` 在写相里不看读符号（写的是 `bitAt`），
所以「旧块 `bsS` 的内容」完全自由 ⇒ 结论对**任意** `bsS`（只要长度对）成立。 -/

theorem setStateM_run_aux (width k' : ℕ) (bsS bsS' : List Sym) (rest : List Sym)
    (hS : bsS.length = width + 1)
    (htake : ∀ t, t < width → bsS'.take (t + 1) = bsS'.take t ++ [bitAt k' t])
    (t : ℕ) (ht : t ≤ width) :
    (setStateM width k').run t
        ⟨⟨0, by omega⟩, [], (bsS ++ rest).headD (Sym.data 0), (bsS ++ rest).tail⟩
      = ⟨Qst.ofLe width t ht, (bsS'.take t).reverse,
          (bsS.drop t ++ rest).headD (Sym.data 0), (bsS.drop t ++ rest).tail⟩ := by
  revert ht
  induction t with
  | zero =>
      intro _
      rw [Cfg.mk.injEq]
      exact ⟨Fin.ext rfl, rfl, rfl, rfl⟩
  | succ t ih =>
      intro ht1
      have ht : t ≤ width := by omega
      have hlt : t < width := by omega
      rw [TM.run_add (setStateM width k') t 1, ih ht, tm_run_one]
      obtain ⟨a, b, restD, hdr⟩ : ∃ a b restD, bsS.drop t = a :: b :: restD :=
        ⟨bsS[t]'(by rw [hS]; omega), bsS[t + 1]'(by rw [hS]; omega), bsS.drop (t + 2),
          by rw [List.drop_eq_getElem_cons (l := bsS) (i := t) (by rw [hS]; omega),
              List.drop_eq_getElem_cons (l := bsS) (i := t + 1) (by rw [hS]; omega)]⟩
      have hl1 : bsS.drop t ++ rest = a :: (b :: (restD ++ rest)) := by
        rw [hdr, List.cons_append, List.cons_append]
      have hl2 : bsS.drop (t + 1) ++ rest = b :: (restD ++ rest) := by
        rw [← tail_drop bsS t, hdr]
        rfl
      rw [hl1, hl2, List.headD_cons, List.tail_cons, List.headD_cons, List.tail_cons]
      simp only [Qst.ofLe]
      rw [setStateM_step width k' ⟨t, by omega⟩ ⟨t + 1, by omega⟩ (by simp) hlt]
      rw [Cfg.mk.injEq]
      refine ⟨Fin.ext rfl, ?_, rfl, rfl⟩
      rw [htake t hlt, List.reverse_append, List.reverse_singleton, List.singleton_append]

/-! ### §2c `stateBlock` 的第 `i` 项 = `bitAt k i`（两条按位前提的兑现） -/

theorem stateBlock_getElem? (width k i : ℕ) :
    (stateBlock width k)[i]? = if i < width then some (bitAt k i) else none := by
  induction width generalizing i k with
  | zero => cases i <;> simp [stateBlock_zero]
  | succ n ih =>
      cases i with
      | zero => simp [stateBlock_succ, bitAt]
      | succ i =>
          rw [stateBlock_succ, List.getElem?_cons_succ, ih (k / 2) i]
          by_cases h : i < n
          · rw [if_pos h, if_pos (by omega)]
            simp only [bitAt]
            congr 2
            rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
          · rw [if_neg h, if_neg (by omega)]

theorem stateBlock_getElem?_append_sep (width k i : ℕ) (h : i < width) :
    (stateBlock width k ++ [Sym.sep])[i]? = some (bitAt k i) := by
  rw [List.getElem?_append_left (by simp [stateBlock_length]; omega), stateBlock_getElem?, if_pos h]

theorem stateBlock_getElem (width k i : ℕ) (h : i < width) :
    (stateBlock width k)[i]'(by simpa [stateBlock_length] using h) = bitAt k i := by
  have h1 := stateBlock_getElem? width k i
  rw [if_pos h] at h1
  rw [List.getElem?_eq_getElem (by simpa [stateBlock_length] using h)] at h1
  exact Option.some.inj h1

theorem stateBlock_take_succ_bit (width k' t : ℕ) (ht : t < width) :
    (stateBlock width k' ++ [Sym.sep]).take (t + 1)
      = (stateBlock width k' ++ [Sym.sep]).take t ++ [bitAt k' t] := by
  rw [List.take_add_one, stateBlock_getElem?_append_sep width k' t ht]
  simp


/-! ### §2d 取长/截断的零碎（`take`/`drop` 在块长处的值） -/

theorem take_left_of_length {α : Type*} (xs ys : List α) (n : ℕ) (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  subst h
  exact List.take_left

theorem drop_left_of_length {α : Type*} (xs ys : List α) (n : ℕ) (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  subst h
  exact List.drop_left

/-! ### §2e 承重：精确运行等式

入口 = `⟨[], w, r⟩`，其中 `w, r` 是带子的头两段（`(bs ++ sep) ++ rest = w :: r`，
即头在状态块最左格）。出口 = 头在 `sep` 上、带子 = `stateBlock width k' ++ sep :: rest`。
**步数恰 `width`，精确等式。** -/

theorem setStateM_run (width k k' : ℕ) (rest : List Sym) (w : Sym) (r : List Sym)
    (hw : (stateBlock width k ++ [Sym.sep]) ++ rest = w :: r) :
    (setStateM width k').run width ⟨⟨0, by omega⟩, [], w, r⟩
      = ⟨⟨width, by omega⟩, (stateBlock width k').reverse, Sym.sep, rest⟩ := by
  have h := setStateM_run_aux width k' (stateBlock width k ++ [Sym.sep])
    (stateBlock width k' ++ [Sym.sep]) rest
    (by simp [stateBlock_length])
    (fun t ht => stateBlock_take_succ_bit width k' t ht)
    width le_rfl
  rw [show (⟨⟨0, by omega⟩, [],
        ((stateBlock width k ++ [Sym.sep]) ++ rest).headD (Sym.data 0),
        ((stateBlock width k ++ [Sym.sep]) ++ rest).tail⟩ : Cfg (Qst width) Sym)
      = ⟨⟨0, by omega⟩, [], w, r⟩ from by rw [hw]; rfl] at h
  rw [h, Cfg.mk.injEq]
  have hdr : (stateBlock width k ++ [Sym.sep]).drop width ++ rest = Sym.sep :: rest := by
    rw [drop_left_of_length _ _ _ (stateBlock_length width k)]
    rfl
  refine ⟨Fin.ext rfl, ?_, ?_, ?_⟩
  · rw [take_left_of_length _ _ _ (stateBlock_length width k')]
  · rw [hdr]
    rfl
  · rw [hdr]
    rfl

/-- **§2 承重（与 `setState_local` / `layoutFixed` 对齐）**：跑完后的带子（摊平）
恰是 `layoutFixed width ⟨k', …⟩` —— `stateBlock width k` 换成 `stateBlock width k'`，
`sep` 与磁带区逐字不动。 -/
theorem setStateM_tape (width : ℕ) (cfg : SimCfg) (k' : ℕ) (w : Sym) (r : List Sym)
    (hw : (stateBlock width cfg.state ++ [Sym.sep]) ++ TapeLayout.tapeFwd cfg = w :: r) :
    tapeOf ((setStateM width k').run width ⟨⟨0, by omega⟩, [], w, r⟩)
      = layoutFixed width ⟨k', cfg.left, cfg.head, cfg.right⟩ := by
  obtain ⟨st, l, hd, rr⟩ := cfg
  rw [setStateM_run width st k' (TapeLayout.tapeFwd ⟨st, l, hd, rr⟩) w r hw]
  simp only [tapeOf, layoutFixed, TapeLayout.tapeFwd, List.reverse_reverse]

/-! ### §2f 中途不停机 -/

theorem setStateM_noHalt (width k k' : ℕ) (rest : List Sym) (w : Sym) (r : List Sym)
    (hw : (stateBlock width k ++ [Sym.sep]) ++ rest = w :: r) :
    ∀ t < width, ¬ (setStateM width k').halted
      ((setStateM width k').run t ⟨⟨0, by omega⟩, [], w, r⟩) := by
  intro t ht
  have h := setStateM_run_aux width k' (stateBlock width k ++ [Sym.sep])
    (stateBlock width k' ++ [Sym.sep]) rest
    (by simp [stateBlock_length])
    (fun t ht => stateBlock_take_succ_bit width k' t ht)
    t (le_of_lt ht)
  rw [show (⟨⟨0, by omega⟩, [],
        ((stateBlock width k ++ [Sym.sep]) ++ rest).headD (Sym.data 0),
        ((stateBlock width k ++ [Sym.sep]) ++ rest).tail⟩ : Cfg (Qst width) Sym)
      = ⟨⟨0, by omega⟩, [], w, r⟩ from by rw [hw]; rfl] at h
  rw [h, TM.halted]
  intro hc
  have htw : t = width := Fin.ext_iff.mp (hc.elim id id)
  omega

/-! ### §2g 不涨格 -/

theorem setStateM_space (width k k' : ℕ) (rest : List Sym) (w : Sym) (r : List Sym)
    (hw : (stateBlock width k ++ [Sym.sep]) ++ rest = w :: r) :
    zLen ((setStateM width k').run width ⟨⟨0, by omega⟩, [], w, r⟩)
      = zLen (⟨⟨0, by omega⟩, [], w, r⟩ : Cfg (Qst width) Sym) := by
  rw [setStateM_run width k k' rest w r hw]
  have hlen : r.length = width + rest.length := by
    have := congrArg List.length hw
    simp [List.length_append, stateBlock_length] at this
    omega
  simp only [zLen_mk, List.length_reverse, stateBlock_length, List.length_cons, List.length_nil,
    hlen]
  omega

/-! ## §3 非空前提自检（具体算例） -/

-- §1：右移一台真跑 4 步
example : (moveM Dir.right).run 4 ⟨Qmv.idle, [Sym.data 3], Sym.mark, [Sym.data 5]⟩
    = ⟨Qmv.fin, [Sym.data 5, Sym.data 3], Sym.mark, []⟩ :=
  moveM_right_run [Sym.data 3] [] (Sym.data 5)

-- §1：左移一台真跑 4 步
example : (moveM Dir.left).run 4 ⟨Qmv.idle, [Sym.data 7], Sym.mark, []⟩
    = ⟨Qmv.fin, [], Sym.mark, [Sym.data 7]⟩ :=
  moveM_left_run [] [] (Sym.data 7)

-- §2：`width = 3`, `k = 0`, `k' = 5`（二进制 `101`，低位在前 `[1,0,1]`）
example : (setStateM 3 5).run 3
    ⟨⟨0, by decide⟩, [], Sym.data 0, [Sym.data 0, Sym.data 0, Sym.sep]⟩
    = ⟨⟨3, by decide⟩, [Sym.data 1, Sym.data 0, Sym.data 1], Sym.sep, []⟩ :=
  setStateM_run 3 0 5 [] (Sym.data 0) [Sym.data 0, Sym.data 0, Sym.sep] rfl

/-! ## §4 为什么不是空前提（逐条）

* `moveM_right_run` / `moveM_left_run` / `*_noHalt` / `*_space`：**零假设**，
  `pre`、`suf`、符号全任意。§3 的 `example` 就是真跑一遍（`pre = [data 3]` 等），
  左右两边都是具体带子，不是 `∃` 界、不是 `≤ +c`。
* `moveM_right_tape` / `moveM_left_tape`：唯一假设是「`cfg.right` 非空 / `cfg.left` 以
  `d` 结尾」这种**分解事实**——`step_local` 本身也必须有（否则没有「右边那格」可当新头）。
  结论是 `tapeOf` 的**等式**（不是包含或界）。
* `setStateM_run_aux`：假设只有 `bsS.length = width + 1`（长度）与 `htake`
  （「新块第 `t` 位 = 机器第 `t` 步写的 `bitAt k' t`」）。**注意没有**「旧块 = 新块」之类的
  自噬假设：读符号在写相里根本不参与，所以旧块内容完全自由。
* `setStateM_run` / `_tape` / `_noHalt` / `_space`：`k`、`k'`、`rest` 任意；`w, r` + `hw` 只是
  把入口带子「拆出头两段」（`hw` 恒可满足：`w`/`r` 就取那一段的头/尾）。§3 的
  `width = 3, k = 0, k' = 5` 是实例。
* 步数是**精确常数**：`moveM` 各 `4`；`setStateM` 恰 `width`（不是 `≤ width + c`）。 -/

/-! ## 公理自检 -/

#print axioms moveM_right_run
#print axioms moveM_left_run
#print axioms moveM_right_tape
#print axioms moveM_left_tape
#print axioms moveM_right_noHalt
#print axioms moveM_left_noHalt
#print axioms moveM_right_space
#print axioms moveM_left_space
#print axioms setStateM_step
#print axioms setStateM_run_aux
#print axioms stateBlock_getElem
#print axioms setStateM_run
#print axioms setStateM_tape
#print axioms setStateM_noHalt
#print axioms setStateM_space

end StateMoveTM
end PvsNP
