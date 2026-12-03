/-
# L11n · 对齐验证（三）：上升段 `backOpen → peekGo → readParent → pushRd`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 五案（4 条边，`peekGo` 两案）逐条对照 `enc13`（以 `delta10` 源码为准）

| # | 边 | 源码支（`delta10`） | 真机单步 | `enc13` 比对 | 判定 |
|---|---|---|---|---|---|
| 1 | `backOpen → peekGo` | `(peekGo c, g, stay)` 写回原符 | 带面一格不动，`32+c → 84+c` | 同形 `rfl` | ✅ |
| 2 | `peekGo`（头=`md`） | `(readParent c, g, stay)` | 带面不动，`84+c → 40+c` | 落 `readParent` 分格形（`take k`/`drop k`） | ✅ |
| 3 | `peekGo`（头=空白） | `(q, g, right)` | 右移一格，状态字不动 | 中间空白格不在 `enc13` 像里（`SG` 列表不能存空白） | ✅ 单步 / — 无可编码比对 |
| 4 | `readParent → pushRd`（头=符号） | `(pushRd (sgOf g), g, stay)` | 读数进**进位**，头格不动 | `⟨a, pushRd, pre, t⟩` 逐字 | ✅ |
| 5 | `readParent → pushRd`（头=空白） | 同上 | 头格仍是 `blankA` | `enc13(pushRd)` 要 `symOf bl = 0` | ❌ 差 1 格（`4 ≠ 0`） |

**要报的卡面不符**：卡第 3 条写「`readParent` 写 `symOf g`」——源码写的是 `g`（原样），
读音进**状态字的进位**（`sgOf g`），不是写带。卡第 4 条的 `enc13` 落点问题：
`enc13(readParent)` 把读数放在**左带**（`stack.drop k` 的头格），`enc13(pushRd)`
把它放在**状态字进位 + 同一格的头**，两者靠 `sgOf` 对上——非空白时逐字成立。

## 数字

`backOpen = 32 + c / peekGo = 84 + c / readParent = 40 + c / pushRd = 8 + c`；
`32 ≠ 40`、`84 ≠ 8`（`SavitchBaseAlign` 已钉 `base = 44+c`）。
-/

import PvsNP.SavitchEnc13Shapes
import PvsNP.SavitchDriverBackFix
import PvsNP.SavitchBaseAlign

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchAscendAlign

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchAlternation SavitchEdgePlan
  SavitchFinalLoop SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2
  SavitchBackMerge SavitchEnc13Shapes SavitchDriverBackFix SavitchBaseAlign

/-! ## §1 `Fin 108` 上的四个状态字 -/

/-- `backOpen`（`Ph13.p11 (Ph11.p10 (Ph10.backOpen))`）状态字。 -/
abbrev sbOpen (c : SG) : Fin 108 := st13 (.p11 (.p10 .backOpen)) c

/-- `peekGo` 状态字。 -/
abbrev sPeek (c : SG) : Fin 108 := st13 (.p11 (.p10 .peekGo)) c

/-- `readParent` 状态字。 -/
abbrev sRead (c : SG) : Fin 108 := st13 (.p11 (.p10 .readParent)) c

/-- `pushRd` 状态字。 -/
abbrev sPush (c : SG) : Fin 108 := st13 (.p11 (.p10 .pushRd)) c

/-! ## §2 `delta10` 上升段四支（逐字，`Fin 96`） -/

/-- `backOpen`：写回原符、`stay`、转 `peekGo`（带面一格不动）。 -/
theorem delta10_backOpen (c : SG) (g : Alph) :
    delta10 (st10 .backOpen c) g = (st10 .peekGo c, g, Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-- `peekGo`（头空白）：状态字不动、右移一格。 -/
theorem delta10_peek_blank (c : SG) :
    delta10 (st10 .peekGo c) blankA = (st10 .peekGo c, blankA, Dir.right) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-- `peekGo`（头=`md`）：`stay`、转 `readParent`。 -/
theorem delta10_peek_md (c : SG) :
    delta10 (st10 .peekGo c) (symOf SG.md)
      = (st10 .readParent c, symOf SG.md, Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st, symOf_ne_blank SG.md]

/-- `readParent`：**写原符 `g`**、读数 `sgOf g` 进进位、`stay`、转 `pushRd`。 -/
theorem delta10_readParent (c : SG) (g : Alph) :
    delta10 (st10 .readParent c) g = (st10 .pushRd (sgOf g), g, Dir.stay) := by
  simp [delta10, phOf10_st, carryOf10_st]

/-! ## §3 `delta12` 四支（`Fin 100`，本文件本地补，`delta10` 经 `lift3`） -/

/-- `delta12` 的 `backOpen` 支。 -/
theorem delta12_backOpen (c : SG) (g : Alph) :
    delta12 (st11 (.p10 .backOpen) c) g = (st11 (.p10 .peekGo) c, g, Dir.stay) := by
  have hq : phOf11 (st11 (.p10 .backOpen) c) = .p10 .backOpen := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .backOpen) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .backOpen c) g = (st10 .peekGo c, g, Dir.stay) :=
    delta10_backOpen c g
  have hfin : lift3 (st10 .peekGo c, g, Dir.stay)
      = (st11 (.p10 .peekGo) c, g, Dir.stay) := by
    simp [lift3, st11_lift]
  simp only [delta12, hq, hc, hδ10, hfin]

/-- `delta12` 的 `peekGo` 空白支。 -/
theorem delta12_peek_blank (c : SG) :
    delta12 (st11 (.p10 .peekGo) c) blankA
      = (st11 (.p10 .peekGo) c, blankA, Dir.right) := by
  have hq : phOf11 (st11 (.p10 .peekGo) c) = .p10 .peekGo := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .peekGo) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .peekGo c) blankA = (st10 .peekGo c, blankA, Dir.right) :=
    delta10_peek_blank c
  have hfin : lift3 (st10 .peekGo c, blankA, Dir.right)
      = (st11 (.p10 .peekGo) c, blankA, Dir.right) := by
    simp [lift3, st11_lift]
  simp only [delta12, hq, hc, hδ10, hfin]

/-- `delta12` 的 `peekGo` 记号支。 -/
theorem delta12_peek_md (c : SG) :
    delta12 (st11 (.p10 .peekGo) c) (symOf SG.md)
      = (st11 (.p10 .readParent) c, symOf SG.md, Dir.stay) := by
  have hq : phOf11 (st11 (.p10 .peekGo) c) = .p10 .peekGo := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .peekGo) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .peekGo c) (symOf SG.md)
      = (st10 .readParent c, symOf SG.md, Dir.stay) := delta10_peek_md c
  have hfin : lift3 (st10 .readParent c, symOf SG.md, Dir.stay)
      = (st11 (.p10 .readParent) c, symOf SG.md, Dir.stay) := by
    simp [lift3, st11_lift]
  simp only [delta12, hq, hc, hδ10, hfin]

/-- `delta12` 的 `readParent` 支。 -/
theorem delta12_readParent (c : SG) (g : Alph) :
    delta12 (st11 (.p10 .readParent) c) g
      = (st11 (.p10 .pushRd) (sgOf g), g, Dir.stay) := by
  have hq : phOf11 (st11 (.p10 .readParent) c) = .p10 .readParent := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .readParent) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .readParent c) g = (st10 .pushRd (sgOf g), g, Dir.stay) :=
    delta10_readParent c g
  have hfin : lift3 (st10 .pushRd (sgOf g), g, Dir.stay)
      = (st11 (.p10 .pushRd) (sgOf g), g, Dir.stay) := by
    simp [lift3, st11_lift]
  simp only [delta12, hq, hc, hδ10, hfin]

/-! ## §4 `delta15` 四支（`Fin 108`，经 `lift3_13`） -/

/-- `delta15` 的 `backOpen` 支：`sbOpen c → sPeek c`。 -/
theorem delta15_backOpen (c : SG) (g : Alph) :
    delta15 (sbOpen c) g = (sPeek c, g, Dir.stay) := by
  have hq : phOf13 (sbOpen c) = .p11 (.p10 .backOpen) := phOf13_st _ c
  have hc : carryOf13 (sbOpen c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .backOpen) c) g = (st11 (.p10 .peekGo) c, g, Dir.stay) :=
    delta12_backOpen c g
  have hlift : lift3_13 (st11 (.p10 .peekGo) c, g, Dir.stay) = (sPeek c, g, Dir.stay) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

/-- `delta15` 的 `peekGo` 空白支：`sPeek c → sPeek c`、右移。 -/
theorem delta15_peek_blank (c : SG) :
    delta15 (sPeek c) blankA = (sPeek c, blankA, Dir.right) := by
  have hq : phOf13 (sPeek c) = .p11 (.p10 .peekGo) := phOf13_st _ c
  have hc : carryOf13 (sPeek c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .peekGo) c) blankA
      = (st11 (.p10 .peekGo) c, blankA, Dir.right) := delta12_peek_blank c
  have hlift : lift3_13 (st11 (.p10 .peekGo) c, blankA, Dir.right)
      = (sPeek c, blankA, Dir.right) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

/-- `delta15` 的 `peekGo` 记号支：`sPeek c → sRead c`。 -/
theorem delta15_peek_md (c : SG) :
    delta15 (sPeek c) (symOf SG.md) = (sRead c, symOf SG.md, Dir.stay) := by
  have hq : phOf13 (sPeek c) = .p11 (.p10 .peekGo) := phOf13_st _ c
  have hc : carryOf13 (sPeek c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .peekGo) c) (symOf SG.md)
      = (st11 (.p10 .readParent) c, symOf SG.md, Dir.stay) := delta12_peek_md c
  have hlift : lift3_13 (st11 (.p10 .readParent) c, symOf SG.md, Dir.stay)
      = (sRead c, symOf SG.md, Dir.stay) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

/-- `delta15` 的 `readParent` 支：`sRead c → sPush (sgOf g)`，写原符。 -/
theorem delta15_readParent (c : SG) (g : Alph) :
    delta15 (sRead c) g = (sPush (sgOf g), g, Dir.stay) := by
  have hq : phOf13 (sRead c) = .p11 (.p10 .readParent) := phOf13_st _ c
  have hc : carryOf13 (sRead c) = c := carryOf13_st _ c
  have h12 : delta12 (st11 (.p10 .readParent) c) g
      = (st11 (.p10 .pushRd) (sgOf g), g, Dir.stay) := delta12_readParent c g
  have hlift : lift3_13 (st11 (.p10 .pushRd) (sgOf g), g, Dir.stay)
      = (sPush (sgOf g), g, Dir.stay) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, h12, hlift]

/-! ## §5 五个真单步（`Cfg` 逐字段） -/

/-- **案 1**：`backOpen → peekGo`，带面一格不动、写回原符 `g`。 -/
theorem step_backOpen_peek15 (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    realTM15.step (⟨sbOpen c, L, g, R⟩ : Cfg (Fin 108) Alph)
      = ⟨sPeek c, L, g, R⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .backOpen)) (by decide) c L g R
  have hδ : delta15 (sbOpen c) g = (sPeek c, g, Dir.stay) := delta15_backOpen c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- **案 3a**：`peekGo` 读空白、右侧非空——右移一格（左带多一格空白）。 -/
theorem step_peek_blank_cons15 (c : SG) (L : List Alph) (R : List Alph) :
    realTM15.step (⟨sPeek c, L, blankA, blankA :: R⟩ : Cfg (Fin 108) Alph)
      = ⟨sPeek c, blankA :: L, blankA, R⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .peekGo)) (by decide) c L blankA (blankA :: R)
  have hδ : delta15 (sPeek c) blankA = (sPeek c, blankA, Dir.right) := delta15_peek_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- **案 3b**：`peekGo` 读空白、右侧空——右移一格进新空白格。 -/
theorem step_peek_blank_nil15 (c : SG) (L : List Alph) :
    realTM15.step (⟨sPeek c, L, blankA, []⟩ : Cfg (Fin 108) Alph)
      = ⟨sPeek c, blankA :: L, blankA, []⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .peekGo)) (by decide) c L blankA []
  have hδ : delta15 (sPeek c) blankA = (sPeek c, blankA, Dir.right) := delta15_peek_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- **案 2**：`peekGo` 读 `md`、`stay`，带面一格不动、转 `readParent`。 -/
theorem step_peek_md15 (c : SG) (L : List Alph) (R : List Alph) :
    realTM15.step (⟨sPeek c, L, symOf SG.md, R⟩ : Cfg (Fin 108) Alph)
      = ⟨sRead c, L, symOf SG.md, R⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .peekGo)) (by decide) c L (symOf SG.md) R
  have hδ : delta15 (sPeek c) (symOf SG.md) = (sRead c, symOf SG.md, Dir.stay) :=
    delta15_peek_md c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- **案 4**：`readParent` 写原符 `g`、读数进进位、`stay`、转 `pushRd`。 -/
theorem step_readParent15 (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    realTM15.step (⟨sRead c, L, g, R⟩ : Cfg (Fin 108) Alph)
      = ⟨sPush (sgOf g), L, g, R⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .readParent)) (by decide) c L g R
  have hδ : delta15 (sRead c) g = (sPush (sgOf g), g, Dir.stay) := delta15_readParent c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-! ## §6 `enc13` 在 `peekGo` / `readParent` 上的形状（`rfl`；后者 `enc13` 文件未单列） -/

/-- `peekGo`：落默认 arm，左 = 栈、头 = 草稿头、右 = 草稿尾。 -/
theorem enc13_peekGo (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .peekGo), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨sPeek c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-- `readParent`：与 `enc13` 源码逐字一致——左 = `stack.take k`、头 = `stack.drop k` 的头、
右 = `stack.drop (k+1)`（`k = parentAccOffset n`），**`scratch` 字段不参与**。 -/
theorem enc13_readParent (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .readParent), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨sRead c, (stk.take (parentAccOffset n)).map symOf,
       headSym (stk.drop (parentAccOffset n)),
       (stk.drop (parentAccOffset n + 1)).map symOf⟩ := rfl

/-! ## §7 对齐定理（`step ∘ enc13 = enc13 ∘ 设计步`） -/

/-- **案 1 对齐**：`backOpen → peekGo` 三字段逐字（`enc13` 同形）。 -/
theorem backOpen_align (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .backOpen), stk, scr⟩) =
      enc13 n ⟨c, .p11 (.p10 .peekGo), stk, scr⟩ := by
  rw [enc13_backOpen, enc13_peekGo]
  exact step_backOpen_peek15 c _ _ _

/-- **案 2 的编码观测**：`enc13(readParent)` 的读数落在**左带**（`stack.drop k` 的头格），
不在进位里（进位是旧 `c`）。 -/
theorem enc13_readParent_head_on_left (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .readParent), stk, scr⟩).head
      = headSym (stk.drop (parentAccOffset n)) := rfl

/-- **案 2 对齐**：`peekGo` 踏到 `md` 后，`enc13` 的 `readParent` 分格形逐字对上
（`pre.length = parentAccOffset n` 时 `take`/`drop` 正好切开）。 -/
theorem peekGo_md_align (n : ℕ) (c : SG) (pre t : List SG)
    (hpre : pre.length = parentAccOffset n) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .peekGo), pre, SG.md :: t⟩) =
      enc13 n ⟨c, .p11 (.p10 .readParent), pre ++ SG.md :: t, []⟩ := by
  rw [enc13_peekGo, enc13_readParent]
  have htake : (pre ++ SG.md :: t).take (parentAccOffset n) = pre := by
    rw [← hpre, List.take_left]
  have hdropk : (pre ++ SG.md :: t).drop (parentAccOffset n) = SG.md :: t := by
    rw [← hpre, List.drop_left]
  have hdrop : (pre ++ SG.md :: t).drop (parentAccOffset n + 1) = t := by
    rw [← hpre, ← List.drop_drop (i := 1) (j := pre.length),
      List.drop_left, List.drop_one]
    rfl
  rw [htake, hdropk, hdrop]
  rw [show headSym (SG.md :: t) = symOf SG.md from rfl]
  exact step_peek_md15 c _ _

/-- **案 4 对齐**：`readParent` 读出的符号进**进位**，`enc13(pushRd)` 的
`symOf carry` 就是同一格——非空白头时逐字成立。 -/
theorem readParent_align (n : ℕ) (c : SG) (pre t scr : List SG) (a : SG)
    (hpre : pre.length = parentAccOffset n) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .readParent), pre ++ a :: t, scr⟩) =
      enc13 n ⟨a, .p11 (.p10 .pushRd), pre, t⟩ := by
  rw [enc13_readParent, enc13_pushRd]
  have htake : (pre ++ a :: t).take (parentAccOffset n) = pre := by
    rw [← hpre, List.take_left]
  have hdropk : (pre ++ a :: t).drop (parentAccOffset n) = a :: t := by
    rw [← hpre, List.drop_left]
  have hdrop : (pre ++ a :: t).drop (parentAccOffset n + 1) = t := by
    rw [← hpre, ← List.drop_drop (i := 1) (j := pre.length),
      List.drop_left, List.drop_one]
    rfl
  rw [htake, hdropk, hdrop]
  rw [show headSym (a :: t) = symOf a from rfl]
  rw [step_readParent15, sgOf_symOf]

/-! ## §8 案 5 的差项（头 = 空白时不对齐）：`blankA ≠ symOf bl` -/

/-- `symOf bl = 0`。 -/
theorem symOf_bl_val : (symOf SG.bl).val = 0 := rfl

/-- 空白格 `blankA = 4`，不是任何 `SG` 的像（`4 ≠ 0`）。 -/
theorem blank_ne_symOf_bl : blankA ≠ symOf SG.bl := by decide

/-- **案 5 见证**：`readParent` 头格是空白（`stack` 恰好在 `k` 处结束）时，真机写回
`blankA`（头仍是 `4`），而 `enc13(pushRd)` 要求 `symOf (sgOf blankA) = symOf bl = 0`。
具体实例：`n = 0`（`parentAccOffset 0 = 6`）、`stack = replicate 6 bl`。 -/
theorem readParent_blank_gap :
    realTM15.step
        (enc13 0 ⟨SG.bl, .p11 (.p10 .readParent), List.replicate 6 SG.bl, []⟩)
      ≠ enc13 0 ⟨SG.bl, .p11 (.p10 .pushRd), List.replicate 6 SG.bl, []⟩ := by
  decide

/-! ## §9 数字（`#eval` + 定理 + `≠`） -/

#eval (sbOpen SG.bl).val
#eval (sPeek SG.bl).val
#eval (sRead SG.bl).val
#eval (sPush SG.bl).val
#eval parentAccOffset 0
#eval (symOf SG.bl).val
#eval (blankA : Alph).val

/-- `backOpen` 状态字 = `32 + carryIdx`。 -/
theorem sbOpen_val (c : SG) : (sbOpen c).val = 32 + carryIdx c := rfl

/-- `peekGo` 状态字 = `84 + carryIdx`。 -/
theorem sPeek_val (c : SG) : (sPeek c).val = 84 + carryIdx c := rfl

/-- `readParent` 状态字 = `40 + carryIdx`。 -/
theorem sRead_val (c : SG) : (sRead c).val = 40 + carryIdx c := rfl

/-- `pushRd` 状态字 = `8 + carryIdx`。 -/
theorem sPush_val (c : SG) : (sPush c).val = 8 + carryIdx c := rfl

/-- **`32 ≠ 40`**：`backOpen` 与 `readParent` 永不是同一状态。 -/
theorem backOpen_ne_readParent_num : (32 : ℕ) ≠ 40 := by decide

/-- **`84 ≠ 8`**：`peekGo` 与 `pushRd` 永不是同一状态。 -/
theorem peekGo_ne_pushRd_num : (84 : ℕ) ≠ 8 := by decide

/-- 状态层面：`sbOpen c ≠ sRead c'`（相位号 8 vs 10）。 -/
theorem backOpen_ne_readParent_state {c c' : SG} : sbOpen c ≠ sRead c' := by
  intro h
  have hv : (sbOpen c).val = (sRead c').val := by rw [h]
  rw [sbOpen_val, sRead_val] at hv
  have h1 := carryIdx_lt c
  have h2 := carryIdx_lt c'
  omega

/-- 状态层面：`sPeek c ≠ sPush c'`（相位号 21 vs 2）。 -/
theorem peekGo_ne_pushRd_state {c c' : SG} : sPeek c ≠ sPush c' := by
  intro h
  have hv : (sPeek c).val = (sPush c').val := by rw [h]
  rw [sPeek_val, sPush_val] at hv
  have h1 := carryIdx_lt c
  have h2 := carryIdx_lt c'
  omega

/-! ## §10 公理表 -/

#print axioms delta10_backOpen
#print axioms delta10_peek_blank
#print axioms delta10_peek_md
#print axioms delta10_readParent
#print axioms delta15_backOpen
#print axioms delta15_peek_blank
#print axioms delta15_peek_md
#print axioms delta15_readParent
#print axioms step_backOpen_peek15
#print axioms step_peek_blank_cons15
#print axioms step_peek_blank_nil15
#print axioms step_peek_md15
#print axioms step_readParent15
#print axioms backOpen_align
#print axioms enc13_readParent_head_on_left
#print axioms peekGo_md_align
#print axioms readParent_align
#print axioms readParent_blank_gap
#print axioms backOpen_ne_readParent_num
#print axioms peekGo_ne_pushRd_num
#print axioms backOpen_ne_readParent_state
#print axioms peekGo_ne_pushRd_state

end SavitchAscendAlign
end PvsNP
