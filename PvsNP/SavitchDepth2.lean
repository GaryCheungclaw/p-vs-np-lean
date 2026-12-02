/-
# L8g · 递归第二层：`test → descend → 压子帧 → popRd → base` 一整轮

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 现状（接 `c0e10eb` / `SavitchPushExit`）

`realTM11`（`Fin 100`）能把整帧压到 `test`（`push_then_test`），但 `test` / `descend`
两个相位在 `delta10`/`delta11` 里是**恒等支**（`_` 支），`test` 上一脚都不动，
所以「`test → descend → 压子帧`」这段从未连起来跑过。

## 本文件做了什么

新机器 `realTM12`（**同 `Fin 100`，零新状态**）：δ 只在三处与 `delta11` 不同——

| 边 | 动作 | 结果 |
|---|---|---|
| `test → descend` | 读头写回、`stay`，只换状态字 | 带面一格不动 |
| `descend → pushRd` | 同上 | 带面一格不动 |
| `postPush → popTst` | 同上（`delta11` 是 `postPush → test`） | 带面一格不动 |

其余逐字照抄 `delta11`（`pushRd/pushWr/popRd/popMv/base/popTst` 全同）。
三条边的目标相位**本来就在 100 个状态里**，所以状态数仍是 `100`（`stateCount12`）。

## 唯一验收 `descend_run`（一条连续 `run`，不拼）

从 `test`（头在待压子帧首格）起 `2·|F| + 5` 个真步：

`test → descend → pushRd`（2 步，换状态字）→ 压子帧 `F`（`2·|F|` 步，`pushLoop12`）
→ `pushRd` 撞空白 → `postPush`（1）→ `postPush → popTst`（1）→ `popTst` 见空白 → `base`（1）。

出口逐字：状态 `base(lastCarry11 c F)`、左带 `F.reverse ++ stk`、头空白、右带空。

## 两条分支（`popTst` 的出口，都给）

- **base 支（默认）**：一整帧压完后源段必空 → `popTst` 读到空白 → `base`。
  这就是上面的 `descend_run`，再 1 步 `base → backOpen` 得 `descend_to_backOpen`。
- **popRd 支**：`popTst` 读到非空白 → `popRd → popMv → back`，3 步，
  出口**逐字就是 `back` 入口面**（`descend_popRd_run` = `backEntry`）。

## 诚实边界（断在哪，指出来）

1. **一条 `run` 里 `popRd` 与 `base` 不可能都出现**：它们是 `popTst` 的两个互斥出口，
   而 `popRd` 的下一相是 `popMv → back`（`delta10` 原样，本文件没改）。
   一条 run 只能走一支，所以 `popRd` 支单独给（3 步到 `back` 入口面）。
2. **压完必然走 base 支**：`pushLoop12` 的出口右带是空的、头是空白，`popTst` 只能读空白。
   要让 `popTst` 读非空白，得在压帧时保留边界（本文件没做，`F` 是整段到空白为止）。
3. `back` 之后的 `back→bkShift→bkJoin→mergeAll→postMerge→depthDec→back` 尾段
   已在 `SavitchRound96.tail_run`（6 步，`ab3c89b`）证过，这里**引用不重证**。
-/

import PvsNP.SavitchPushExit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDepth2

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit

/-! ## §1 新机器 `realTM12`（`Fin 100`，只加三条边） -/

/-- δ：`delta11` + 三条控制边（`test→descend`、`descend→pushRd`、`postPush→popTst`）；
其余逐字照抄（`pushRd`/`pushWr` 与 `delta11` 同；`popTst`/`popRd`/`popMv`/`base`
经 `lift3 ∘ delta10` 与 `delta11` 同）。 -/
def delta12 (q : Fin 100) (g : Alph) : Fin 100 × Alph × Dir :=
  match phOf11 q with
  | .postPush => (st11 (.p10 .popTst) (carryOf11 q), g, Dir.stay)
  | .p10 .test => (st11 (.p10 .descend) (carryOf11 q), g, Dir.stay)
  | .p10 .descend => (st11 (.p10 .pushRd) (carryOf11 q), g, Dir.stay)
  | .p10 .pushRd =>
      if g = blankA then (st11 .postPush (carryOf11 q), g, Dir.stay)
      else (st11 (.p10 .pushWr) (sgOf g), g, Dir.stay)
  | .p10 p => lift3 (delta10 (st10 p (carryOf11 q)) g)

/-- **真机器 `realTM12`**：`Fin 100`（与 `realTM11` 同状态空间，零新状态）。 -/
def realTM12 : TM (Fin 100) Alph where
  start := st11 (.p10 .init) .bl
  accept := st11 (.p10 .halt) .z1
  reject := st11 (.p10 .halt) .z0
  blank := blankA
  inp := fun b => if b then symOf .z1 else symOf .z0
  δ := delta12

theorem not_halted12 {p : Ph11} (hp : p ≠ .p10 .halt) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM12.halted (⟨st11 p c, l, a, r⟩ : Cfg (Fin 100) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st11_inj (show st11 p c = st11 (.p10 .halt) .z1 from hh)).1
  · exact hp (st11_inj (show st11 p c = st11 (.p10 .halt) .z0 from hh)).1

/-! ## §2 δ 的单支（逐字） -/

theorem delta12_test (c : SG) (g : Alph) :
    delta12 (st11 (.p10 .test) c) g = (st11 (.p10 .descend) c, g, Dir.stay) := by
  simp [delta12, phOf11_st, carryOf11_st]

theorem delta12_descend (c : SG) (g : Alph) :
    delta12 (st11 (.p10 .descend) c) g = (st11 (.p10 .pushRd) c, g, Dir.stay) := by
  simp [delta12, phOf11_st, carryOf11_st]

theorem delta12_postPush (c : SG) (g : Alph) :
    delta12 (st11 .postPush c) g = (st11 (.p10 .popTst) c, g, Dir.stay) := by
  simp [delta12, phOf11_st, carryOf11_st]

theorem delta12_pushRd_blank (c : SG) :
    delta12 (st11 (.p10 .pushRd) c) blankA = (st11 .postPush c, blankA, Dir.stay) := by
  simp [delta12, phOf11_st, carryOf11_st]

theorem delta12_pushRd_nonblank (c : SG) (g : Alph) (h : g ≠ blankA) :
    delta12 (st11 (.p10 .pushRd) c) g
      = (st11 (.p10 .pushWr) (sgOf g), g, Dir.stay) := by
  simp [delta12, phOf11_st, carryOf11_st, h]

/-- `pushWr`：写进位符、`right`、转 `pushRd`（与 `delta11` 逐字一致）。 -/
theorem delta12_pushWr (c : SG) :
    delta12 (st11 (.p10 .pushWr) c) (symOf c)
      = (st11 (.p10 .pushRd) c, symOf c, Dir.right) := by
  have hq : phOf11 (st11 (.p10 .pushWr) c) = .p10 .pushWr := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .pushWr) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .pushWr c) (symOf c)
      = (st10 .pushRd c, symOf c, Dir.right) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hfin : lift3 (st10 .pushRd c, symOf c, Dir.right)
      = (st11 (.p10 .pushRd) c, symOf c, Dir.right) := by
    simp [lift3, st11_lift]
  simp only [delta12, hq, hc, hδ10, hfin]

theorem delta12_popTst_blank (c : SG) :
    delta12 (st11 (.p10 .popTst) c) blankA = (st11 (.p10 .base) c, blankA, Dir.stay) := by
  have hq : phOf11 (st11 (.p10 .popTst) c) = .p10 .popTst := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .popTst) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .popTst c) blankA = (st10 .base c, blankA, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hfin : lift3 (st10 .base c, blankA, Dir.stay)
      = (st11 (.p10 .base) c, blankA, Dir.stay) := by
    simp [lift3, st11_lift]
  simp only [delta12, hq, hc, hδ10, hfin]

theorem delta12_popTst_nonblank (c : SG) (g : Alph) (h : g ≠ blankA) :
    delta12 (st11 (.p10 .popTst) c) g = (st11 (.p10 .popRd) c, g, Dir.stay) := by
  have hq : phOf11 (st11 (.p10 .popTst) c) = .p10 .popTst := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .popTst) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .popTst c) g = (st10 .popRd c, g, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st, h]
  have hfin : lift3 (st10 .popRd c, g, Dir.stay)
      = (st11 (.p10 .popRd) c, g, Dir.stay) := by
    simp [lift3, st11_lift]
  simp only [delta12, hq, hc, hδ10, hfin]

theorem delta12_popRd (c : SG) (g : Alph) :
    delta12 (st11 (.p10 .popRd) c) g
      = (st11 (.p10 .popMv) (sgOf g), blankA, Dir.stay) := by
  have hq : phOf11 (st11 (.p10 .popRd) c) = .p10 .popRd := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .popRd) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .popRd c) g = (st10 .popMv (sgOf g), blankA, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hfin : lift3 (st10 .popMv (sgOf g), blankA, Dir.stay)
      = (st11 (.p10 .popMv) (sgOf g), blankA, Dir.stay) := by
    simp [lift3, st11_lift]
  simp only [delta12, hq, hc, hδ10, hfin]

theorem delta12_popMv (c : SG) (g : Alph) :
    delta12 (st11 (.p10 .popMv) c) g = (st11 (.p10 .back) c, symOf c, Dir.stay) := by
  have hq : phOf11 (st11 (.p10 .popMv) c) = .p10 .popMv := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .popMv) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .popMv c) g = (st10 .back c, symOf c, Dir.stay) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hfin : lift3 (st10 .back c, symOf c, Dir.stay)
      = (st11 (.p10 .back) c, symOf c, Dir.stay) := by
    simp [lift3, st11_lift]
  simp only [delta12, hq, hc, hδ10, hfin]

theorem delta12_base (c : SG) (g : Alph) :
    delta12 (st11 (.p10 .base) c) g = (st11 (.p10 .backOpen) c, symOf c, Dir.right) := by
  have hq : phOf11 (st11 (.p10 .base) c) = .p10 .base := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .base) c) = c := carryOf11_st _ c
  have hδ10 : delta10 (st10 .base c) g = (st10 .backOpen c, symOf c, Dir.right) := by
    simp [delta10, phOf10_st, carryOf10_st]
  have hfin : lift3 (st10 .backOpen c, symOf c, Dir.right)
      = (st11 (.p10 .backOpen) c, symOf c, Dir.right) := by
    simp [lift3, st11_lift]
  simp only [delta12, hq, hc, hδ10, hfin]

/-! ## §3 单步定理（逐字带面） -/

theorem step_test12 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM12.step (⟨st11 (.p10 .test) c, l, g, r⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .descend) c, l, g, r⟩ := by
  have hlt := not_halted12 (p := .p10 .test) (by decide) c l g r
  have hδ : delta12 (st11 (.p10 .test) c) g = (st11 (.p10 .descend) c, g, Dir.stay) :=
    delta12_test c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

theorem step_descend12 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM12.step (⟨st11 (.p10 .descend) c, l, g, r⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .pushRd) c, l, g, r⟩ := by
  have hlt := not_halted12 (p := .p10 .descend) (by decide) c l g r
  have hδ : delta12 (st11 (.p10 .descend) c) g = (st11 (.p10 .pushRd) c, g, Dir.stay) :=
    delta12_descend c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

theorem step_postPush12 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM12.step (⟨st11 .postPush c, l, g, r⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .popTst) c, l, g, r⟩ := by
  have hlt := not_halted12 (p := .postPush) (by decide) c l g r
  have hδ : delta12 (st11 .postPush c) g = (st11 (.p10 .popTst) c, g, Dir.stay) :=
    delta12_postPush c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

/-- `pushRd` 读到非空白：写回、`stay`，转 `pushWr`，进位 := 读到的格。 -/
theorem step_pushRd_cons12 (c : SG) (stk : List SG) (a : SG) (t : List SG) :
    realTM12.step (⟨st11 (.p10 .pushRd) c, stk.map symOf, symOf a, t.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .pushWr) a, stk.map symOf, symOf a, t.map symOf⟩ := by
  have hlt := not_halted12 (p := .p10 .pushRd) (by decide) c (stk.map symOf) (symOf a) (t.map symOf)
  have hδ : delta12 (st11 (.p10 .pushRd) c) (symOf a)
      = (st11 (.p10 .pushWr) a, symOf a, Dir.stay) := by
    rw [delta12_pushRd_nonblank c (symOf a) (symOf_ne_blank a), sgOf_symOf]
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

/-- `pushWr`：写进位符、`right`，该格压进左带栈顶，转 `pushRd`。 -/
theorem step_pushWr12 (c : SG) (stk scr : List SG) :
    realTM12.step (⟨st11 (.p10 .pushWr) c, stk.map symOf, symOf c, scr.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .pushRd) c, symOf c :: stk.map symOf, headSym scr, scr.tail.map symOf⟩ := by
  have hlt := not_halted12 (p := .p10 .pushWr) (by decide) c (stk.map symOf) (symOf c) (scr.map symOf)
  have hδ : delta12 (st11 (.p10 .pushWr) c) (symOf c)
      = (st11 (.p10 .pushRd) c, symOf c, Dir.right) := delta12_pushWr c
  simp only [TM.step, hlt, ite_false]
  cases scr with
  | nil => simp [TM.move, hδ, realTM12]
  | cons b t => simp [TM.move, hδ, realTM12, List.map_cons]

/-- `pushRd` 读到空白（源段搬空）：转 **`postPush`**，带面一格不动。 -/
theorem step_pushRd_blank12 (c : SG) (stk : List SG) :
    realTM12.step (⟨st11 (.p10 .pushRd) c, stk.map symOf, blankA, []⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 .postPush c, stk.map symOf, blankA, []⟩ := by
  have hlt := not_halted12 (p := .p10 .pushRd) (by decide) c (stk.map symOf) blankA []
  have hδ : delta12 (st11 (.p10 .pushRd) c) blankA = (st11 .postPush c, blankA, Dir.stay) :=
    delta12_pushRd_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

/-- `popTst` 见空白（帧空）：转 `base`，带面一格不动。 -/
theorem step_popTst_blank12 (c : SG) (l : List Alph) (r : List Alph) :
    realTM12.step (⟨st11 (.p10 .popTst) c, l, blankA, r⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .base) c, l, blankA, r⟩ := by
  have hlt := not_halted12 (p := .p10 .popTst) (by decide) c l blankA r
  have hδ : delta12 (st11 (.p10 .popTst) c) blankA = (st11 (.p10 .base) c, blankA, Dir.stay) :=
    delta12_popTst_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

/-- `popTst` 见非空白：转 `popRd`（剥一格），带面一格不动。 -/
theorem step_popTst_nonblank12 (c a : SG) (l : List Alph) (r : List Alph) :
    realTM12.step (⟨st11 (.p10 .popTst) c, l, symOf a, r⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .popRd) c, l, symOf a, r⟩ := by
  have hlt := not_halted12 (p := .p10 .popTst) (by decide) c l (symOf a) r
  have hδ : delta12 (st11 (.p10 .popTst) c) (symOf a)
      = (st11 (.p10 .popRd) c, symOf a, Dir.stay) :=
    delta12_popTst_nonblank c (symOf a) (symOf_ne_blank a)
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

/-- `popRd`：擦头格（写空白），进位 := 读到的那格，转 `popMv`。 -/
theorem step_popRd12 (c a : SG) (l : List Alph) (r : List Alph) :
    realTM12.step (⟨st11 (.p10 .popRd) c, l, symOf a, r⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .popMv) a, l, blankA, r⟩ := by
  have hlt := not_halted12 (p := .p10 .popRd) (by decide) c l (symOf a) r
  have hδ : delta12 (st11 (.p10 .popRd) c) (symOf a)
      = (st11 (.p10 .popMv) (sgOf (symOf a)), blankA, Dir.stay) :=
    delta12_popRd c (symOf a)
  rw [sgOf_symOf] at hδ
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

/-- `popMv`：写回进位符、`stay`，转 `back`（`back` 入口面）。 -/
theorem step_popMv12 (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM12.step (⟨st11 (.p10 .popMv) c, l, g, r⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .back) c, l, symOf c, r⟩ := by
  have hlt := not_halted12 (p := .p10 .popMv) (by decide) c l g r
  have hδ : delta12 (st11 (.p10 .popMv) c) g = (st11 (.p10 .back) c, symOf c, Dir.stay) :=
    delta12_popMv c g
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

/-- `base`：把进位压到左带、右移一格，转 `backOpen`。 -/
theorem step_base12 (c : SG) (stk : List SG) :
    realTM12.step (⟨st11 (.p10 .base) c, stk.map symOf, blankA, []⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .backOpen) c, symOf c :: stk.map symOf, blankA, []⟩ := by
  have hlt := not_halted12 (p := .p10 .base) (by decide) c (stk.map symOf) blankA []
  have hδ : delta12 (st11 (.p10 .base) c) blankA = (st11 (.p10 .backOpen) c, symOf c, Dir.right) :=
    delta12_base c blankA
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM12]

/-! ## §4 压子帧整段：`2·|F|` 步连续跑（归纳） -/

/-- **压子帧整段**：`pushRd` 入口起 `2·|F|` 个真步，出口逐字
（栈面 `F.reverse ++ stk`、进位 `lastCarry11 c F`、头空白、右带空）。 -/
theorem pushLoop12 (F : List SG) (stk : List SG) (c : SG) :
    realTM12.run (2 * F.length)
      (⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym F, F.tail.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .pushRd) (lastCarry11 c F), (F.reverse ++ stk).map symOf, blankA, []⟩ := by
  induction F generalizing stk c with
  | nil => rfl
  | cons a t ih =>
      have hlen : 2 * (a :: t).length = 2 + 2 * t.length := by
        simp only [List.length_cons]; ring
      rw [hlen, TM.run_add realTM12 2 (2 * t.length)]
      show realTM12.run (2 * t.length)
        (realTM12.step (realTM12.step
          (⟨st11 (.p10 .pushRd) c, stk.map symOf, symOf a, t.map symOf⟩
            : Cfg (Fin 100) Alph)))
        = ⟨st11 (.p10 .pushRd) (lastCarry11 c (a :: t)), ((a :: t).reverse ++ stk).map symOf,
           blankA, []⟩
      rw [step_pushRd_cons12, step_pushWr12, ← List.map_cons]
      rw [ih (a :: stk) a]
      simp [lastCarry11, List.foldl_cons, List.reverse_cons, List.map_cons, List.append_assoc]

/-! ## §5 唯一验收：一条连续 `run`，`test → descend → 压子帧 → popRd 支/ base` -/

/-- **唯一验收 `descend_run`**：从 `test` 起 `2·|F| + 5` 个真步，一条连续 run 走
`test → descend → pushRd`（2 步换状态字）→ 压子帧（`2·|F|`）→ `postPush` → `popTst`
→ `base`。出口逐字：`base(lastCarry11 c F)`、左带 `F.reverse ++ stk`、头空白、右带空。 -/
theorem descend_run (F : List SG) (stk : List SG) (c : SG) :
    realTM12.run (2 * F.length + 5)
      (⟨st11 (.p10 .test) c, stk.map symOf, headSym F, F.tail.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .base) (lastCarry11 c F), (F.reverse ++ stk).map symOf, blankA, []⟩ := by
  rw [show 2 * F.length + 5 = (2 + 2 * F.length + 1 + 1) + 1 from by omega,
    TM.run_add realTM12 (2 + 2 * F.length + 1 + 1) 1,
    show 2 + 2 * F.length + 1 + 1 = (2 + 2 * F.length + 1) + 1 from by omega,
    TM.run_add realTM12 (2 + 2 * F.length + 1) 1,
    show 2 + 2 * F.length + 1 = (2 + 2 * F.length) + 1 from by omega,
    TM.run_add realTM12 (2 + 2 * F.length) 1,
    TM.run_add realTM12 2 (2 * F.length)]
  show realTM12.step (realTM12.step (realTM12.step
      (realTM12.run (2 * F.length) (realTM12.run 2 (⟨st11 (.p10 .test) c, stk.map symOf,
        headSym F, F.tail.map symOf⟩ : Cfg (Fin 100) Alph))))) = _
  rw [show realTM12.run 2 (⟨st11 (.p10 .test) c, stk.map symOf, headSym F,
        F.tail.map symOf⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .pushRd) c, stk.map symOf, headSym F, F.tail.map symOf⟩ from by
    change realTM12.step (realTM12.step (⟨st11 (.p10 .test) c, stk.map symOf, headSym F,
      F.tail.map symOf⟩ : Cfg (Fin 100) Alph)) = _
    rw [step_test12, step_descend12]]
  rw [pushLoop12 F stk c]
  show realTM12.step (realTM12.step (realTM12.step
      (⟨st11 (.p10 .pushRd) (lastCarry11 c F), (F.reverse ++ stk).map symOf, blankA, []⟩
        : Cfg (Fin 100) Alph))) = _
  rw [step_pushRd_blank12, step_postPush12, step_popTst_blank12]

/-- **`descend_face`**：出口带面逐字——左带 `F.reverse ++ stk`、头空白、右带空，
状态是 `base`。 -/
theorem descend_face (F : List SG) (stk : List SG) (c : SG) :
    (realTM12.run (2 * F.length + 5)
      (⟨st11 (.p10 .test) c, stk.map symOf, headSym F, F.tail.map symOf⟩
        : Cfg (Fin 100) Alph)).left = (F.reverse ++ stk).map symOf ∧
    (realTM12.run (2 * F.length + 5)
      (⟨st11 (.p10 .test) c, stk.map symOf, headSym F, F.tail.map symOf⟩
        : Cfg (Fin 100) Alph)).head = blankA ∧
    (realTM12.run (2 * F.length + 5)
      (⟨st11 (.p10 .test) c, stk.map symOf, headSym F, F.tail.map symOf⟩
        : Cfg (Fin 100) Alph)).right = [] := by
  rw [descend_run]; exact ⟨rfl, rfl, rfl⟩

/-- **base 支再走一步**：`base → backOpen`，共 `2·|F| + 6` 步，出口把进位压到左带。 -/
theorem descend_to_backOpen (F : List SG) (stk : List SG) (c : SG) :
    realTM12.run (2 * F.length + 6)
      (⟨st11 (.p10 .test) c, stk.map symOf, headSym F, F.tail.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .backOpen) (lastCarry11 c F),
         symOf (lastCarry11 c F) :: (F.reverse ++ stk).map symOf, blankA, []⟩ := by
  rw [show 2 * F.length + 6 = (2 * F.length + 5) + 1 from by omega,
    TM.run_add realTM12 (2 * F.length + 5) 1, descend_run]
  show realTM12.step (⟨st11 (.p10 .base) (lastCarry11 c F), (F.reverse ++ stk).map symOf,
    blankA, []⟩ : Cfg (Fin 100) Alph) = _
  rw [step_base12]

/-! ## §6 `popRd` 支：终点逐字 = `back` 入口面 -/

/-- **`back` 入口面**（`SavitchRound96.tail_run` 要求的形状）。 -/
def backEntry (a : SG) (stk scr : List SG) : Cfg (Fin 100) Alph :=
  ⟨st11 (.p10 .back) a, stk.map symOf, symOf a, scr.map symOf⟩

/-- **`popRd` 支**：`popTst` 见非空白 → `popRd` → `popMv` → `back`，3 步，
出口逐字 = `backEntry a stk scr`（`back` 入口要求：进位 = 头格、左带 = 栈面）。 -/
theorem descend_popRd_run (c a : SG) (stk t : List SG) :
    realTM12.run 3
      (⟨st11 (.p10 .popTst) c, stk.map symOf, symOf a, t.map symOf⟩ : Cfg (Fin 100) Alph)
      = backEntry a stk t := by
  show realTM12.step (realTM12.step (realTM12.step
    (⟨st11 (.p10 .popTst) c, stk.map symOf, symOf a, t.map symOf⟩
      : Cfg (Fin 100) Alph))) = _
  rw [step_popTst_nonblank12, step_popRd12, step_popMv12]
  rfl

/-- 同一条 `popRd` 支的带面逐字（不靠 `backEntry` 缩写）。 -/
theorem descend_popRd_face (c a : SG) (stk t : List SG) :
    realTM12.run 3
      (⟨st11 (.p10 .popTst) c, stk.map symOf, symOf a, t.map symOf⟩
        : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .back) a, stk.map symOf, symOf a, t.map symOf⟩ := by
  rw [descend_popRd_run]; rfl

/-! ## §7 帧实例与步数闭式 -/

/-- 整帧 `F = frame n l r c'`（源段是它的反序）：`2·frameWidth n + 5` 步落到 `base`。 -/
theorem descend_run_frame (n l r c' : ℕ) (stk : List SG) (c : SG) :
    realTM12.run (2 * frameWidth n + 5)
      (⟨st11 (.p10 .test) c, stk.map symOf, headSym (frame n l r c').reverse,
        (frame n l r c').reverse.tail.map symOf⟩ : Cfg (Fin 100) Alph)
      = ⟨st11 (.p10 .base) (lastCarry11 c (frame n l r c').reverse),
         (frame n l r c' ++ stk).map symOf, blankA, []⟩ := by
  simpa [frame_length, List.length_reverse, List.reverse_reverse]
    using descend_run (frame n l r c').reverse stk c

/-- **步数闭式**：`2·frameWidth n + 5 = 6·W n + 7`
（`test/descend` 2 步 + 压帧 `2·frameWidth n` + `postPush/popTst/base` 3 步）。 -/
theorem descend_steps_closed (n : ℕ) : 2 * frameWidth n + 5 = 6 * W n + 7 := by
  unfold frameWidth; ring

/-- `popRd` 支步数闭式（字面）：`3 = 1 + 1 + 1`。 -/
theorem descend_popRd_steps_closed : (3 : ℕ) = 1 + 1 + 1 := rfl

/-! ## §8 状态数：三条新边，零新状态（仍是 100） -/

def stateCount12 (_n : ℕ) : ℕ := phaseList11.length * 4

theorem stateCount12_eq (n : ℕ) : stateCount12 n = 100 := by
  simp [stateCount12, phaseList11_length]

theorem machineStates12 : Fintype.card (Fin 100) = 100 := Fintype.card_fin 100

/-! ## §9 `≠` 证据（字面） -/

/-- `base` 状态字 ≠ 任何 `halt` 状态字（真能往下跑）。 -/
theorem descend_state_ne_halt (c c' : SG) : st11 (.p10 .base) c ≠ st11 (.p10 .halt) c' := by
  intro h
  exact absurd (st11_inj h).1 (by decide)

/-- 数值差：`base` 字面 `44 + cid`，`halt` 字面 `36 + cid`。 -/
theorem base_val_ne_halt_val (c : SG) :
    (st11 (.p10 .base) c).val ≠ (st11 (.p10 .halt) c).val := by
  rw [st11_val, st11_val]
  simp only [phIdx11, phIdx10]
  have := carryIdx_lt c
  omega

/-- `test` 字面 `4 + cid` ≠ `descend` 字面 `16 + cid`（换状态字是真动，不是恒等）。 -/
theorem test_val_ne_descend_val (c : SG) :
    (st11 (.p10 .test) c).val ≠ (st11 (.p10 .descend) c).val := by
  rw [st11_val, st11_val]
  simp only [phIdx11, phIdx10]
  have := carryIdx_lt c
  omega

/-- **落到 `base` 后不是停机**：`base` 相位不是 `halt`，所以 `¬ halted`。 -/
theorem descend_not_halted (F : List SG) (stk : List SG) (c : SG) :
    ¬ realTM12.halted (realTM12.run (2 * F.length + 5)
      (⟨st11 (.p10 .test) c, stk.map symOf, headSym F, F.tail.map symOf⟩
        : Cfg (Fin 100) Alph)) := by
  rw [descend_run]
  exact not_halted12 (p := .p10 .base) (by decide) _ _ _ _

/-- `popRd` 支出口（`back`）也不是停机。 -/
theorem descend_popRd_not_halted (c a : SG) (stk t : List SG) :
    ¬ realTM12.halted (realTM12.run 3
      (⟨st11 (.p10 .popTst) c, stk.map symOf, symOf a, t.map symOf⟩
        : Cfg (Fin 100) Alph)) := by
  rw [descend_popRd_run]
  exact not_halted12 (p := .p10 .back) (by decide) _ _ _ _

/-! ## §10 数值自检 -/

#eval (2 * frameWidth 4 + 5, 6 * W 4 + 7)
#eval (st11 (.p10 .test) SG.bl).val
#eval (st11 (.p10 .descend) SG.bl).val
#eval (st11 (.p10 .base) SG.bl).val
#eval (st11 (.p10 .halt) SG.bl).val
#eval (realTM12.run 1 (⟨st11 (.p10 .test) SG.bl, [], symOf SG.z1, []⟩
        : Cfg (Fin 100) Alph)).state.val
#eval (realTM12.run 7 (⟨st11 (.p10 .test) SG.bl, [],
        headSym [SG.z1, SG.z0], ([SG.z1, SG.z0]).tail.map symOf⟩
        : Cfg (Fin 100) Alph)).state.val

example : 2 * frameWidth 1024 + 5 = 6 * W 1024 + 7 := by
  rw [descend_steps_closed]

example : (realTM12.step (⟨st11 (.p10 .test) SG.bl, [], symOf SG.z1, []⟩
    : Cfg (Fin 100) Alph)).state ≠ st11 (.p10 .test) SG.bl := by
  rw [step_test12]
  show st11 (.p10 .descend) SG.bl ≠ st11 (.p10 .test) SG.bl
  intro h
  exact test_val_ne_descend_val SG.bl (congrArg Fin.val h).symm

/-! ## §11 公理自检 -/

#print axioms delta12_test
#print axioms delta12_descend
#print axioms delta12_postPush
#print axioms delta12_pushWr
#print axioms delta12_popTst_blank
#print axioms delta12_popRd
#print axioms delta12_popMv
#print axioms delta12_base
#print axioms step_test12
#print axioms step_descend12
#print axioms step_postPush12
#print axioms step_pushWr12
#print axioms step_pushRd_blank12
#print axioms step_popTst_blank12
#print axioms step_popTst_nonblank12
#print axioms step_popRd12
#print axioms step_popMv12
#print axioms step_base12
#print axioms pushLoop12
#print axioms descend_run
#print axioms descend_face
#print axioms descend_to_backOpen
#print axioms descend_popRd_run
#print axioms descend_popRd_face
#print axioms descend_run_frame
#print axioms descend_steps_closed
#print axioms stateCount12_eq
#print axioms descend_not_halted
#print axioms descend_popRd_not_halted

end SavitchDepth2
end PvsNP
