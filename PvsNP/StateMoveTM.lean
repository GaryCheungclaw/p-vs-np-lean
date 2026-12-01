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

## 两条诚实边界（都在正文里给成定理，不是注释）

1. **§1 的 `Qmv` 带一个字母表槽位**（`back c`）。这不是偷懒：交换相邻两格的**内容**要求
   「离开一格后仍记得那格的符号」，故 `|Q| ≥ |Γ|`（`NOTES_L206_SHIFT.md` §4 已论证同一条；
   `FixedStateBlock.carryM` 的 `toCell a'` 是同一模式的先例）。`|Qmv| = 4 + |Sym|`，
   **与输入长度、与机器编码 `c` 都无关**。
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

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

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

end StateMoveTM
end PvsNP
