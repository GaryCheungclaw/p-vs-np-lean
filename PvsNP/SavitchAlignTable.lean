/-
# L11x · 全表复验：`enc13b` 下逐边复验（唯一权威对齐表）

本文件**只新建**，不改任何已有文件。零 `sorry` / `admit` / 新 `axiom`；
文末 `#print axioms` 只应出现 `propext` / `Classical.choice` / `Quot.sound`。

## 全对齐表（`enc13b`，21 条边；✅ = 有对齐定理，❌ = 对不上）

| # | 边 | 依据 | 判定 | 差项 / 条件 |
|---|---|---|---|---|
| 1 | `init → test` | 本文件 `init_test` | ✅ | 无（`stay`，带面不动） |
| 2 | `test → descend` | 本文件 `test_descend` | ✅ | 无 |
| 3 | `descend → pushRd` | 本文件 `descend_pushRd` | ✅ | 条件：`scr ≠ []` 且 `c = sgOf (headSym scr)`（设计不变式：进位 = 头符） |
| 4 | `pushRd(符号) → pushWr` | 本文件 `pushRd_pushWr` | ✅ | 无（头 `symOf c ≠ 4` 自动非空白） |
| 5 | `pushRd(空白) → postPush` | 本文件 `pushRd_head_never_blank` | ❌ | **空白出口不可达**：`enc13b` 的 `pushRd` 头恒 = `symOf c ≠ blankA`，机器那条「读空白收尾」在编码里不存在（`4` vs `3`） |
| 6 | `pushWr → pushRd` | 本文件 `pushWr_pushRd_gap` | ❌ | **差一格**：机器写完右移，头落栈顶**右侧空白**（`head = 4`），编码要 `head = symOf c`（`3`）；`4 ≠ 3` |
| 7 | `postPush → popTst`（修后 `realTM15p`） | 本文件 `postPush_fix_popTst_gap` | ❌ | 左移把头修回栈顶 `a`，但写回的 `blankA` 落进**右带**（`blankA :: r`），`scratch.map symOf` 取不到 `4` |
| 8 | `popTst → popRd`（栈非空） | 本文件 `popTst_popRd` | ✅ | 无（头 = `symOf a ≠ 4` 自动） |
| 9 | `popTst(空白) → base`（栈空） | 本文件 `popTst_base` | ✅ | 条件：`stk = []` |
| 10 | `popRd → popMv` | 本文件 `popRd_popMv` | ✅ | 无（擦头、进位 `sgOf g`） |
| 11 | `popMv → back` | 本文件 `popMv_back` | ✅ | 无 |
| 12 | `back → bkShift` | 本文件 `back_bkShift` | ✅ | 无（左带 +`symOf c`，栈参数 `c :: stk`） |
| 13 | `bkShift → bkJoin` | 本文件 `bkShift_bkJoin` | ✅ | 无（纯换状态字） |
| 14 | `bkJoin → merge*` | 本文件 `bkJoin_mergeAll` / `bkJoin_mergeAny` | ✅ | 无（`stay`；`z1`→∧、`z0`→∨） |
| 15 | `merge* → postMerge` | 本文件 `mergeAll_postMerge` / `mergeAny_postMerge` | ✅ | 条件：`scr = b :: rest`；**重切**：新栈 = `合并位 :: rest`、新草稿 = 旧栈 |
| 16 | `postMerge → depthDec` | `SavitchEnc13b.step_postMerge_depthDec` | ✅ | 无（带面一格不动） |
| 17 | `depthDec → back` | `SavitchEnc13b.step_depthDec_back` | ✅ | 条件：`headSym stk = symOf z1`（计数器带收尾符） |
| 18 | `backOpen → peekGo` | 本文件 `backOpen_peekGo`（搬 L11p） | ✅ | 无 |
| 19 | `peekGo → readParent` | 本文件 `peekGo_readParent`（搬 L11p） | ✅ | 条件：`pre.length = parentAccOffset n` 且 `scr = []` |
| 20 | `readParent → pushRd` | 本文件 `readParent_pushRd`（搬 L11p） | ✅ / ❌ | 非空白头 ✅（`a ≠ blankA`）；**空白头 ❌**（`4` vs 编码要 `symOf bl = 0`，`SavitchAscendAlign.readParent_blank_gap`） |
| 21 | `base → backOpen` | 本文件 `base_backOpen`（搬 L11k） | ✅ | 无（`scr` 空/非空两案都成立） |
| 22 | `depthInc → postInc` | `SavitchEnc13b.step_depthInc_postInc`（现证） | ✅ | 无（`enc13b` 两相已同带，`enc13` 的 `1 vs 0` 已修） |

**✅ 18 行 / ❌ 3 行（#5、#6、#7）+ 1 个分叉 ❌（#20 空白头）**。
三个 ❌ 的根是同一处：机器把「写回/写入格」留在**栈顶右侧**（`write; move`）或把**空白**带进右带，
而 `enc13b` 要求头格 = 栈顶且右带 / 草稿带全是 `symOf` 的像（`4 ∉ range symOf`）。
-/

import PvsNP.SavitchEnc13b
import PvsNP.SavitchBaseAlign
import PvsNP.SavitchClearStackAlign
import PvsNP.SavitchAscendAlign
import PvsNP.SavitchDepthAlign
import PvsNP.SavitchPushLayoutGap
import PvsNP.SavitchPopAlignFix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchAlignTable

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchPushExit SavitchDepth2 SavitchBackMerge SavitchDepthAlign SavitchClearStackAlign
  SavitchDriverBackFix SavitchDriverEntry SavitchRealTQBF2 SavitchBandVerdict
  SavitchEnc13Shapes SavitchAscendAlign SavitchPopAlignFix SavitchEnc13b
  SavitchAlternation

/-! ## §1 搬移引理 + 通用单步 -/

/-- **搬移引理（示范）**：`enc13b` 与 `enc13` 在 `postInc`/`postMerge` 以外逐字相同，
故任一条 `enc13` 的对齐边可整体搬到 `enc13b`（其余搬移边同法）。 -/
theorem step_transfer (n : ℕ) (c c' : SG) (ph ph' : Ph13) (stk stk' scr scr' : List SG)
    (h : realTM15.step (enc13 n ⟨c, ph, stk, scr⟩) = enc13 n ⟨c', ph', stk', scr'⟩)
    (h1 : ph ≠ .p11 (.p10 .postInc)) (h2 : ph ≠ .p11 (.p10 .postMerge))
    (h1' : ph' ≠ .p11 (.p10 .postInc)) (h2' : ph' ≠ .p11 (.p10 .postMerge)) :
    realTM15.step (enc13b n ⟨c, ph, stk, scr⟩) = enc13b n ⟨c', ph', stk', scr'⟩ := by
  rw [enc13b_eq_enc13_elsewhere n c stk scr ph h1 h2,
    enc13b_eq_enc13_elsewhere n c' stk' scr' ph' h1' h2', h]

/-- 通用 `stay` 单步：`δ` 写回原符、原地不动 → 带面三字段逐字不变。 -/
theorem step_stay (p q : Ph13) (c c' : SG) (g : Alph) (L R : List Alph)
    (hp : p ≠ .p11 (.p10 .halt))
    (hd : delta15 (st13 p c) g = (st13 q c', g, Dir.stay)) :
    realTM15.step (⟨st13 p c, L, g, R⟩ : Cfg (Fin 108) Alph) = ⟨st13 q c', L, g, R⟩ := by
  have hlt := not_halted15 hp c L g R
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hd, realTM15]

/-- 通用 `stay` 单步（读写可不同）：读 `g`、写 `g'`、原地。 -/
theorem step_stay_w (p q : Ph13) (c c' : SG) (g g' : Alph) (L R : List Alph)
    (hp : p ≠ .p11 (.p10 .halt))
    (hd : delta15 (st13 p c) g = (st13 q c', g', Dir.stay)) :
    realTM15.step (⟨st13 p c, L, g, R⟩ : Cfg (Fin 108) Alph) = ⟨st13 q c', L, g', R⟩ := by
  have hlt := not_halted15 hp c L g R
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hd, realTM15]

/-- 通用右移单步：写 `g'` 进左带、头前进一格。 -/
theorem step_right (p q : Ph13) (c c' : SG) (g g' : Alph) (L R : List Alph)
    (hp : p ≠ .p11 (.p10 .halt))
    (hd : delta15 (st13 p c) g = (st13 q c', g', Dir.right)) :
    realTM15.step (⟨st13 p c, L, g, R⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 q c', g' :: L, headAlph R, R.tail⟩ := by
  have hlt := not_halted15 hp c L g R
  cases R with
  | nil =>
      simp only [TM.step, hlt, ite_false]
      simp [TM.move, hd, realTM15]
  | cons b r =>
      simp only [TM.step, hlt, ite_false]
      simp [TM.move, hd, realTM15]

theorem headAlph_mapSym (l : List SG) : headAlph (l.map symOf) = headSym l := by
  cases l with
  | nil => rfl
  | cons a t => rfl

theorem tail_mapSym (l : List SG) : (l.map symOf).tail = l.tail.map symOf := by
  cases l with
  | nil => rfl
  | cons a t => rfl

/-! ## §2 `enc13b` 形态引理（`rfl`，逐相） -/

theorem encb_init (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .init), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .init)) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

theorem encb_test (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .test), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .test)) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

theorem encb_descend (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .descend), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .descend)) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

theorem encb_pushRd (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .pushRd), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .pushRd)) c, stk.map symOf, symOf c, scr.map symOf⟩ := rfl

theorem encb_pushWr (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .pushWr), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .pushWr)) c, stk.map symOf, symOf c, scr.map symOf⟩ := rfl

theorem encb_postPush (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 .postPush, stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 .postPush) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

theorem encb_popTst (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .popTst), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .popTst)) c, stk.tail.map symOf, headSym stk, scr.map symOf⟩ := rfl

theorem encb_popRd (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .popRd), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .popRd)) c, stk.tail.map symOf, headSym stk, scr.map symOf⟩ := rfl

theorem encb_popMv (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .popMv), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .popMv)) c, stk.map symOf, blankA, scr.map symOf⟩ := rfl

theorem encb_back (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .back), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .back)) c, stk.map symOf, symOf c, scr.map symOf⟩ := rfl

theorem encb_base (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .base), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .base)) c, stk.map symOf, blankA, scr.map symOf⟩ := rfl

theorem encb_bkShift (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .bkShift, stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 .bkShift c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

theorem encb_bkJoin (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .bkJoin, stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 .bkJoin c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

theorem encb_mergeAll (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .mergeAll), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .mergeAll)) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

theorem encb_mergeAny (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .mergeAny), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .mergeAny)) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

theorem encb_backOpen (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .backOpen), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .backOpen)) c, stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-! ## §3 逐边对齐（✅，本文件直接证） -/

/-- **边 1** ✅：`init → test`（读头进进位、原地）。 -/
theorem init_test (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .init), stk, scr⟩) =
      enc13b n ⟨sgOf (headSym scr), .p11 (.p10 .test), stk, scr⟩ := by
  rw [encb_init, encb_test]
  exact step_stay (.p11 (.p10 .init)) (.p11 (.p10 .test)) c (sgOf (headSym scr)) (headSym scr)
    (stk.map symOf) (scr.tail.map symOf) (by decide) (delta15_init c (headSym scr))

/-- **边 2** ✅：`test → descend`。 -/
theorem test_descend (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .test), stk, scr⟩) =
      enc13b n ⟨c, .p11 (.p10 .descend), stk, scr⟩ := by
  rw [encb_test, encb_descend]
  exact step_stay (.p11 (.p10 .test)) (.p11 (.p10 .descend)) c c (headSym scr)
    (stk.map symOf) (scr.tail.map symOf) (by decide) (delta15_test c (headSym scr))

/-- **边 3** ✅（条件式）：`descend → pushRd`。前提是设计不变式「进位 = 头格符号」
（`init` 读头后 `test/descend` 都不动带面），且头格存在（`scr ≠ []`）。 -/
theorem descend_pushRd (n : ℕ) (c : SG) (stk scr : List SG)
    (hc : c = sgOf (headSym scr)) (hne : scr ≠ []) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .descend), stk, scr⟩) =
      enc13b n ⟨c, .p11 (.p10 .pushRd), stk, scr.tail⟩ := by
  cases scr with
  | nil => exact absurd rfl hne
  | cons a t =>
      have hsym : symOf c = symOf a := by
        rw [hc]; exact symOf_sgOf (symOf a) (symOf_ne_blank a)
      rw [encb_descend, encb_pushRd, hsym]
      try simp only [List.tail_cons]
      exact step_stay (.p11 (.p10 .descend)) (.p11 (.p10 .pushRd)) c c (headSym (a :: t))
        (stk.map symOf) (t.map symOf) (by decide) (delta15_descend c (headSym (a :: t)))

/-- **边 4** ✅：`pushRd` 读到符号 → `pushWr`（写回；进位 `sgOf (symOf c) = c`）。 -/
theorem pushRd_pushWr (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .pushRd), stk, scr⟩) =
      enc13b n ⟨c, .p11 (.p10 .pushWr), stk, scr⟩ := by
  have hd : delta15 (st13 (.p11 (.p10 .pushRd)) c) (symOf c)
      = (st13 (.p11 (.p10 .pushWr)) c, symOf c, Dir.stay) := by
    rw [delta15_pushRd_nonblank c (symOf c) (symOf_ne_blank c), sgOf_symOf]
  rw [encb_pushRd, encb_pushWr]
  exact step_stay (.p11 (.p10 .pushRd)) (.p11 (.p10 .pushWr)) c c (symOf c)
    (stk.map symOf) (scr.map symOf) (by decide) hd

/-- **边 8** ✅：`popTst` 见非空白（栈非空）→ `popRd`，带面不动。 -/
theorem popTst_popRd (n : ℕ) (c : SG) (a : SG) (t scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .popTst), a :: t, scr⟩) =
      enc13b n ⟨c, .p11 (.p10 .popRd), a :: t, scr⟩ := by
  rw [encb_popTst, encb_popRd]
  try simp only [List.tail_cons]
  exact step_stay (.p11 (.p10 .popTst)) (.p11 (.p10 .popRd)) c c (symOf a)
    (t.map symOf) (scr.map symOf) (by decide)
    (delta15_popTst_nonblank c (symOf a) (symOf_ne_blank a))

/-- **边 9** ✅（`stk = []`）：栈空，`popTst` 见空白 → `base`。 -/
theorem popTst_base (n : ℕ) (c : SG) (scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .popTst), [], scr⟩) =
      enc13b n ⟨c, .p11 (.p10 .base), [], scr⟩ := by
  rw [encb_popTst, encb_base]
  try simp only [List.tail_cons, List.map_nil, headSym_nil]
  exact step_stay (.p11 (.p10 .popTst)) (.p11 (.p10 .base)) c c blankA
    ([] : List Alph) (scr.map symOf) (by decide) (delta15_popTst_blank c)

/-- **边 10** ✅：`popRd → popMv`（擦头、进位 := 读到的格）。 -/
theorem popRd_popMv (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .popRd), stk, scr⟩) =
      enc13b n ⟨sgOf (headSym stk), .p11 (.p10 .popMv), stk.tail, scr⟩ := by
  rw [encb_popRd, encb_popMv]
  exact step_stay_w (.p11 (.p10 .popRd)) (.p11 (.p10 .popMv)) c (sgOf (headSym stk))
    (headSym stk) blankA (stk.tail.map symOf) (scr.map symOf) (by decide)
    (delta15_popRd c (headSym stk))

/-- **边 11** ✅：`popMv → back`（写回进位符）。 -/
theorem popMv_back (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .popMv), stk, scr⟩) =
      enc13b n ⟨c, .p11 (.p10 .back), stk, scr⟩ := by
  rw [encb_popMv, encb_back]
  exact step_stay_w (.p11 (.p10 .popMv)) (.p11 (.p10 .back)) c c blankA (symOf c)
    (stk.map symOf) (scr.map symOf) (by decide) (delta15_popMv c blankA)

/-- **边 12** ✅：`back → bkShift`（写 `symOf c` 进左带、右移一格）。 -/
theorem back_bkShift (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .back), stk, scr⟩) =
      enc13b n ⟨c, .bkShift, c :: stk, scr⟩ := by
  rw [encb_back, encb_bkShift]
  rw [step_right _ _ c c (symOf c) (symOf c) (stk.map symOf) (scr.map symOf)
    (by decide) (delta15_back c (symOf c)), headAlph_mapSym, tail_mapSym]
  rfl

/-- **边 13** ✅：`bkShift → bkJoin`（纯换状态字）。 -/
theorem bkShift_bkJoin (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨c, .bkShift, stk, scr⟩) =
      enc13b n ⟨c, .bkJoin, stk, scr⟩ := by
  rw [encb_bkShift, encb_bkJoin]
  exact step_stay .bkShift .bkJoin c c (headSym scr) (stk.map symOf) (scr.tail.map symOf)
    (by decide) (delta15_bkShift c (headSym scr))

/-- **边 14a** ✅：`bkJoin`（τ=`z1`）→ `mergeAll`。 -/
theorem bkJoin_mergeAll (n : ℕ) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨SG.z1, .bkJoin, stk, scr⟩) =
      enc13b n ⟨SG.z1, .p11 (.p10 .mergeAll), stk, scr⟩ := by
  rw [encb_bkJoin, encb_mergeAll]
  exact step_stay .bkJoin (.p11 (.p10 .mergeAll)) SG.z1 SG.z1 (headSym scr)
    (stk.map symOf) (scr.tail.map symOf) (by decide) (delta15_bkJoin_z1 (headSym scr))

/-- **边 14b** ✅：`bkJoin`（τ=`z0`）→ `mergeAny`。 -/
theorem bkJoin_mergeAny (n : ℕ) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨SG.z0, .bkJoin, stk, scr⟩) =
      enc13b n ⟨SG.z0, .p11 (.p10 .mergeAny), stk, scr⟩ := by
  rw [encb_bkJoin, encb_mergeAny]
  exact step_stay .bkJoin (.p11 (.p10 .mergeAny)) SG.z0 SG.z0 (headSym scr)
    (stk.map symOf) (scr.tail.map symOf) (by decide) (delta15_bkJoin_z0 (headSym scr))

/-! ## §4 merge 段：δ 形式（照源码给出；`SavitchMergeAudit` 不在本卡 import 范围） -/

/-- `mergeAll`：读 `symOf b`、写回 `andSG c b`、`stay`、转 `postMerge`。 -/
theorem delta15_mergeAll' (c b : SG) :
    delta15 (st13 (.p11 (.p10 .mergeAll)) c) (symOf b)
      = (st13 (.p11 (.p10 .postMerge)) (andSG c b), symOf (andSG c b), Dir.stay) := by
  have h1 : phOf13 (st13 (.p11 (.p10 .mergeAll)) c) = .p11 (.p10 .mergeAll) :=
    phOf13_st _ c
  have h2 : carryOf13 (st13 (.p11 (.p10 .mergeAll)) c) = c := carryOf13_st _ c
  simp only [delta15, h1, h2]
  have hq : phOf11 (st11 (.p10 .mergeAll) c) = .p10 .mergeAll := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .mergeAll) c) = c := carryOf11_st _ c
  have hq10 : phOf10 (st10 .mergeAll c) = .mergeAll := phOf10_st _ c
  have hc10 : carryOf10 (st10 .mergeAll c) = c := carryOf10_st _ c
  simp only [delta12, hq, hc, delta10, hq10, hc10, sgOf_symOf]
  simp [lift3, lift3_13, st11_lift, st13_lift]

/-- `mergeAny`：读 `symOf b`、写回 `orSG c b`、`stay`、转 `postMerge`。 -/
theorem delta15_mergeAny' (c b : SG) :
    delta15 (st13 (.p11 (.p10 .mergeAny)) c) (symOf b)
      = (st13 (.p11 (.p10 .postMerge)) (orSG c b), symOf (orSG c b), Dir.stay) := by
  have h1 : phOf13 (st13 (.p11 (.p10 .mergeAny)) c) = .p11 (.p10 .mergeAny) :=
    phOf13_st _ c
  have h2 : carryOf13 (st13 (.p11 (.p10 .mergeAny)) c) = c := carryOf13_st _ c
  simp only [delta15, h1, h2]
  have hq : phOf11 (st11 (.p10 .mergeAny) c) = .p10 .mergeAny := phOf11_st _ c
  have hc : carryOf11 (st11 (.p10 .mergeAny) c) = c := carryOf11_st _ c
  have hq10 : phOf10 (st10 .mergeAny c) = .mergeAny := phOf10_st _ c
  have hc10 : carryOf10 (st10 .mergeAny c) = c := carryOf10_st _ c
  simp only [delta12, hq, hc, delta10, hq10, hc10, sgOf_symOf]
  simp [lift3, lift3_13, st11_lift, st13_lift]

/-- **边 15a** ✅（重切）：`mergeAll → postMerge`。新栈 = `andSG c b :: rest`，新草稿 = 旧栈。 -/
theorem mergeAll_postMerge (n : ℕ) (c b : SG) (stk rest : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .mergeAll), stk, b :: rest⟩) =
      enc13b n ⟨andSG c b, .p11 (.p10 .postMerge), andSG c b :: rest, stk⟩ := by
  rw [encb_mergeAll, enc13b_postMerge]
  try simp only [headSym_cons]
  exact step_stay_w (.p11 (.p10 .mergeAll)) (.p11 (.p10 .postMerge)) c (andSG c b)
    (symOf b) (symOf (andSG c b)) (stk.map symOf) (rest.map symOf) (by decide)
    (delta15_mergeAll' c b)

/-- **边 15b** ✅（重切）：`mergeAny → postMerge`。 -/
theorem mergeAny_postMerge (n : ℕ) (c b : SG) (stk rest : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .mergeAny), stk, b :: rest⟩) =
      enc13b n ⟨orSG c b, .p11 (.p10 .postMerge), orSG c b :: rest, stk⟩ := by
  rw [encb_mergeAny, enc13b_postMerge]
  try simp only [headSym_cons]
  exact step_stay_w (.p11 (.p10 .mergeAny)) (.p11 (.p10 .postMerge)) c (orSG c b)
    (symOf b) (symOf (orSG c b)) (stk.map symOf) (rest.map symOf) (by decide)
    (delta15_mergeAny' c b)

/-! ## §5 搬移边（#18–#21：旧定理经 `step_transfer` 搬过来，不重证） -/

/-- **边 18** ✅：`backOpen → peekGo`（搬 L11p 的 `backOpen_align`）。 -/
theorem backOpen_peekGo (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .backOpen), stk, scr⟩) =
      enc13b n ⟨c, .p11 (.p10 .peekGo), stk, scr⟩ :=
  step_transfer n c c (.p11 (.p10 .backOpen)) (.p11 (.p10 .peekGo)) stk stk scr scr
    (SavitchAscendAlign.backOpen_align n c stk scr) (by decide) (by decide) (by decide) (by decide)

/-- **边 19** ✅（条件式）：`peekGo` 踏到 `md` → `readParent`
（`pre.length = parentAccOffset n`、草稿带交空；搬 L11p 的 `peekGo_md_align`）。 -/
theorem peekGo_readParent (n : ℕ) (c : SG) (pre t : List SG)
    (hpre : pre.length = parentAccOffset n) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .peekGo), pre, SG.md :: t⟩) =
      enc13b n ⟨c, .p11 (.p10 .readParent), pre ++ SG.md :: t, []⟩ :=
  step_transfer n c c (.p11 (.p10 .peekGo)) (.p11 (.p10 .readParent)) pre
    (pre ++ SG.md :: t) (SG.md :: t) [] (SavitchAscendAlign.peekGo_md_align n c pre t hpre)
    (by decide) (by decide) (by decide) (by decide)

/-- **边 20** ✅（非空白头）：`readParent → pushRd`（读出的符号进进位；
搬 L11p 的 `readParent_align`）。 -/
theorem readParent_pushRd (n : ℕ) (c : SG) (pre t scr : List SG) (a : SG)
    (hpre : pre.length = parentAccOffset n) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .readParent), pre ++ a :: t, scr⟩) =
      enc13b n ⟨a, .p11 (.p10 .pushRd), pre, t⟩ :=
  step_transfer n c a (.p11 (.p10 .readParent)) (.p11 (.p10 .pushRd))
    (pre ++ a :: t) pre scr t
    (SavitchAscendAlign.readParent_align n c pre t scr a hpre)
    (by decide) (by decide) (by decide) (by decide)

/-- **边 21** ✅：`base → backOpen`（搬 L11k 的 `base_align`）。 -/
theorem base_backOpen (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .base), stk, scr⟩) =
      enc13b n ⟨c, .p11 (.p10 .backOpen), c :: stk, scr⟩ :=
  step_transfer n c c (.p11 (.p10 .base)) (.p11 (.p10 .backOpen)) stk (c :: stk) scr scr
    (SavitchBaseAlign.base_align n c stk scr) (by decide) (by decide) (by decide) (by decide)

-- `enc13b` 与 `enc13` 不同的两相（`postInc`/`postMerge`）的边：只能现证，不能搬 —
-- 这里 `#check` 钉死 L11v 已交的三步复验（本文件不重证）。
#check SavitchEnc13b.step_depthInc_postInc
#check SavitchEnc13b.step_postMerge_depthDec
#check SavitchEnc13b.step_depthDec_back

/-! ## §6 ❌ 见证 + 补丁清单 -/

/-- **边 5 ❌**：`enc13b` 的 `pushRd` 头格恒 = `symOf c ≠ blankA`，
机器「读空白收尾 → `postPush`」这条路在编码里**不可达**（`4` 永不等于 `symOf c`）。 -/
theorem pushRd_head_never_blank (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .pushRd), stk, scr⟩).head ≠ blankA := by
  rw [encb_pushRd]
  exact symOf_ne_blank c

/-- 同一构型在编码里只能走 `pushWr`（非空白支）：补丁的靶子。 -/
theorem pushRd_only_pushWr (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .pushRd), stk, scr⟩) =
      enc13b n ⟨c, .p11 (.p10 .pushWr), stk, scr⟩ :=
  pushRd_pushWr n c stk scr

/-- **边 6 ❌**：`pushWr → pushRd` 差一格。机器写 `symOf c` 后**右移**，
头落进栈顶**右侧**的空白格；编码要求头 = 栈顶 `symOf c`。 -/
theorem pushWr_pushRd_gap :
    realTM15.step (enc13b 0 ⟨SG.z1, .p11 (.p10 .pushWr), [], []⟩)
      ≠ enc13b 0 ⟨SG.z1, .p11 (.p10 .pushRd), [SG.z1], []⟩ := by
  decide

/-- **边 6 的机器事实**：同一构型下一步的头是空白 `4`（不是栈顶 `3`）。 -/
theorem pushWr_step_head_blank :
    (realTM15.step (enc13b 0 ⟨SG.z1, .p11 (.p10 .pushWr), [], []⟩)).head = blankA := by
  decide

/-- **边 7 ❌**：`postPush` 左移修法（`realTM15p`）把头修回栈顶 `a`，
但写回的 `blankA` 留在**右带** `blankA :: r`；编码草稿带 `scratch.map symOf` 取不到 `4`。 -/
theorem postPush_fix_popTst_gap :
    realTM15p.step (enc13b 0 ⟨SG.z1, .p11 .postPush, [SG.z1], []⟩)
      ≠ enc13b 0 ⟨SG.z1, .p11 (.p10 .popTst), [], []⟩ := by
  decide

/-- **边 7 的机器事实**：修后 2 步确实进 `popRd`（头 = `a`），代价是右带多出 `blankA`。 -/
theorem postPush_fix_lands (c : SG) (a : Alph) (t r : List Alph) (ha : a ≠ blankA) :
    realTM15p.run 2 ⟨st13 (.p11 .postPush) c, a :: t, blankA, r⟩ =
      ⟨st13 (.p11 (.p10 .popRd)) c, t, a, blankA :: r⟩ :=
  SavitchPopAlignFix.popAlign_nonempty c a t r ha

/-- **边 20 空白头 ❌**（搬 L11p 见证）：`readParent` 头格是空白时机器写 `blankA`，
而编码要求 `symOf (sgOf blankA) = symOf bl = 0`（`4 ≠ 0`）。 -/
theorem readParent_blank_head_gap :
    realTM15.step
        (enc13 0 ⟨SG.bl, .p11 (.p10 .readParent), List.replicate 6 SG.bl, []⟩)
      ≠ enc13 0 ⟨SG.bl, .p11 (.p10 .pushRd), List.replicate 6 SG.bl, []⟩ :=
  SavitchAscendAlign.readParent_blank_gap

/-- **补丁清单**：
1. `#5/#6/#7` 共同根：编码的头格必须 = 栈顶，而机器 `write; move`（`pushWr`）/
   `write; left`（修法 `postPush`）都把**写回格**留在头格之外。补法二选一：
   (a) `pushWr` 改 `stay`（头不离栈顶，`popTst` 免检、空白出口也不需要）；
   (b) 右带允许空白车道（`scratch : List (Option SG)`，空白 ↔ `none`，`4` 有了家）。
2. `#20` 空白头：`readParent` 在 `stack.length = parentAccOffset n` 时读空白 → 机器写 `blankA`，
   `enc13b(pushRd)` 要 `symOf bl = 0`。补法：`readParent`/`pushRd` arm 加「空白头 → `blankA`」
   显式车道（或改用 `Option SG` 同一条车道）。 -/
theorem patch_note : True := trivial

/-! ## §7 数字（`4 ≠ 3` / `56 ≠ 68` / `48 ≠ 52`） -/

#eval (blankA : Alph).val
#eval (st13 (.p11 (.p10 .depthInc)) SG.bl).val
#eval (st13 (.p11 (.p10 .mergeAll)) SG.bl).val

/-- **`4 ≠ 3`**：空白格 vs 栈顶 `z1` 的符号（#5/#6/#7 的差项）。 -/
theorem four_ne_three : (4 : ℕ) ≠ 3 := by decide

/-- **`56 ≠ 68`**：`depthInc` vs `postInc` 状态字（L11v 修好后的两相）。 -/
theorem fiftySix_ne_sixtyEight : (56 : ℕ) ≠ 68 := by decide

/-- **`48 ≠ 52`**：`mergeAll` vs `mergeAny` 入口状态字。 -/
theorem fortyEight_ne_fiftyTwo : (48 : ℕ) ≠ 52 := by decide

/-- 状态字读数与 `#eval` 对账：`depthInc=56 / postInc=68 / mergeAll=48 / mergeAny=52`。 -/
theorem phase_words :
    (st13 (.p11 (.p10 .depthInc)) SG.bl).val = 56 ∧
    (st13 (.p11 (.p10 .postInc)) SG.bl).val = 68 ∧
    (st13 (.p11 (.p10 .mergeAll)) SG.bl).val = 48 ∧
    (st13 (.p11 (.p10 .mergeAny)) SG.bl).val = 52 := by
  decide

/-- 状态层：`blankA` 永不在 `symOf` 的像里 —— 三个 ❌ 的差项不是巧合。 -/
theorem blank_not_symOf (a : SG) : blankA ≠ symOf a := fun h => symOf_ne_blank a h.symm

/-! ## §8 公理表 -/

#print axioms step_transfer
#print axioms step_stay
#print axioms step_stay_w
#print axioms step_right
#print axioms init_test
#print axioms test_descend
#print axioms descend_pushRd
#print axioms pushRd_pushWr
#print axioms popTst_popRd
#print axioms popTst_base
#print axioms popRd_popMv
#print axioms popMv_back
#print axioms back_bkShift
#print axioms bkShift_bkJoin
#print axioms bkJoin_mergeAll
#print axioms bkJoin_mergeAny
#print axioms delta15_mergeAll'
#print axioms delta15_mergeAny'
#print axioms mergeAll_postMerge
#print axioms mergeAny_postMerge
#print axioms backOpen_peekGo
#print axioms peekGo_readParent
#print axioms readParent_pushRd
#print axioms base_backOpen
#print axioms pushRd_head_never_blank
#print axioms pushWr_pushRd_gap
#print axioms pushWr_step_head_blank
#print axioms postPush_fix_popTst_gap
#print axioms postPush_fix_lands
#print axioms four_ne_three
#print axioms fiftySix_ne_sixtyEight
#print axioms fortyEight_ne_fiftyTwo
#print axioms phase_words
#print axioms blank_not_symOf

end SavitchAlignTable
end PvsNP
