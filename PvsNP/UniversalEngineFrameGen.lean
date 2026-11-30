/-
# L124 · 引擎帧 `EngineFrameGen`：左帧任意 `Sym6`、右尾首格 `g ↦ f6 (dec6 g)`

新文件，不改任何已存在 `.lean`。**零 sorry / 零假定理**。

## 分解（本文件按相交付，每相单独 gate）

| 相 | 内容 | 作用 |
|---|---|---|
| §1 | `deltaEngine_run_any`：投影引擎跑 `7w+3` 步，**右哨兵格 `b` 任意**（不限于 `none`） | 装配要 `b = dec6 g`（`g` 可以是裸锚、也可以是像） |
| §2 | `mapTM_step_frameS` / `mapTM_run_frameS`：**守卫版帧引理**（把 L117 的「左长 `>` 帧长」换成「在窗口左边界上时不左移」） | 这是 L120 §2 说的「帧引理归纳真正吃的条件」，L120 只把条件写成 `Prop` 没用上 |
| §3 | `engineFrameGen_of_guard`：守卫 ⇒ `EngineFrameGen`（右尾首格那一格由**末两步显式走**：`wr (3w-1) → wr 3w → halt`，末步 `stay` 写 `f6 (dec6 g)`） | 本卡主交付 |
| §4 | 守卫本身：`EngineGuard` 的精确形 + 已证的相（`back` 相位置 = 计数器、`δ` 方向判据） | 剩余义务诚实记账 |

**关键结构点**（与 L122 的判词一致）：帧引理的窗口必须整条是 `f6` 像，而 `EngineFrameGen` 的
右尾首格 `g` 可以是裸锚 ⇒ **窗口不能含 `g`**。所以 §3 的分解是：
帧引理跑 `7w+1` 步（此时头在窗口第 `3w-1` 格，仍是像；`g :: rest` 整个当**右帧**），
然后**再走两步**：`(wr q a (3w-1))` 右移（写像，头落到 `g`），`(wr q a (3w))` `stay`（写 `f6 (dec6 g)`、停机）。
-/
import PvsNP.UniversalStep6RouteA
import PvsNP.UniversalEngineConfined
import PvsNP.UniversalDelta

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivEngineFrameGen

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivEngineFrame
open PvsNP.UnivEngineConfined
open PvsNP.UnivStep6
open PvsNP.UnivStep6RouteA

/-! ## §1 `wr` 相与整跑的**任意哨兵**版（投影层）

`UniversalDelta.wr_run` / `deltaEngine_run` 都把右哨兵格写死成 `none`。装配需要 `b = dec6 g`，
所以这里原样重抄一遍，只把 `none` 换成变量 `b`（其余一字不改；`step_wr_done` 本就对任意符号通用）。 -/

/-- **`wr` 写回（哨兵任意）**：`cells` = 待覆写的格（位置 `j..3w-1`），其后 `b :: post`。 -/
theorem wr_run_any {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (he' : EntFits w (entryOf U q a)) (cells : List (Option Bool)) :
    ∀ (j : ℕ) (l : List (Option Bool)) (post : List (Option Bool)) (b : Option Bool)
      (hd : Option Bool) (rest : List (Option Bool)),
    j + cells.length = 3 * w → hd :: rest = cells ++ b :: post →
    (deltaEngineTM U w).run (cells.length + 1) ⟨DSt.wr q a j, l, hd, rest⟩
      = ⟨DSt.haltAccept, ((bitsList w (entryOf U q a)).drop j).reverse ++ l, b, post⟩ := by
  have hlen3 : (bitsList w (entryOf U q a)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he']
  induction cells with
  | nil =>
    intro j l post b hd rest hj hshape
    simp only [List.length_nil, List.nil_append] at hj hshape
    injection hshape with hhd hrest
    rw [hrest, hhd]
    have hj3 : j = 3 * w := by omega
    subst hj3
    simp only [List.length_nil]
    rw [show (deltaEngineTM U w).run (0 + 1) ⟨DSt.wr q a (3 * w), l, b, post⟩
          = (deltaEngineTM U w).step ⟨DSt.wr q a (3 * w), l, b, post⟩ from rfl]
    rw [step_wr_done U q a l b post]
    rw [List.drop_eq_nil_of_le (by rw [hlen3])]
    simp
  | cons c0 cells' ih =>
    intro j l post b hd rest hj hshape
    rw [List.length_cons] at hj
    have hj' : j + 1 + cells'.length = 3 * w := by omega
    have hshape' : hd :: rest = c0 :: (cells' ++ b :: post) := hshape
    injection hshape' with hhd hrest
    rw [hrest, hhd]
    have hjw : j ≠ 3 * w := by omega
    rw [show ((c0 :: cells').length + 1 : ℕ) = 1 + (cells'.length + 1) from by
      simp only [List.length_cons]; ring]
    rw [TM.run_add]
    rw [show (deltaEngineTM U w).run 1 ⟨DSt.wr q a j, l, c0, cells' ++ b :: post⟩
          = (deltaEngineTM U w).step ⟨DSt.wr q a j, l, c0, cells' ++ b :: post⟩ from rfl]
    rw [step_wr_go U q a hjw l c0 (cells' ++ b :: post)]
    have hshape2 : ((cells' ++ b :: post).headD none) :: ((cells' ++ b :: post).tailD [])
        = cells' ++ b :: post := by cases cells' <;> simp
    rw [ih (j + 1) (some (bitAt U w q a j) :: l) post b _ _ hj' hshape2]
    have hlt : j < (bitsList w (entryOf U q a)).length := by rw [hlen3]; omega
    have hdrop : (bitsList w (entryOf U q a)).drop j
        = some (bitAt U w q a j) :: (bitsList w (entryOf U q a)).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hlt,
        bitsList_getElem U q a (j := j) (by rw [padEnt_length w _ he']; omega)]
    rw [hdrop, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **δ 引擎主定理（哨兵任意）**：读 `padEnt w ⟨q,a,d₀⟩`、右哨兵格 `b`，
`7w+3` 步后逐字改写为 `padEnt w (U.δ q a)`，**哨兵格原样留在头上**（`stay` 写回）。 -/
theorem deltaEngine_run_any {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w)
    (pre post : List (Option Bool)) (b : Option Bool) :
    (deltaEngineTM U w).run (7 * w + 3)
        ⟨DSt.go1 0, pre, some true,
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ b :: post⟩
      = ⟨DSt.haltAccept, (bitsList w (entryOf U q a)).reverse ++ pre, b, post⟩ := by
  rw [bitsList_tail_decomp]
  simp only [List.append_assoc]
  -- 相 1：field1（`w` 步）
  rw [show (deltaEngineTM U w).run (7 * w + 3) ⟨DSt.go1 0, pre, some true,
          ((padU w (q:ℕ)).map some).tail ++ ((padU w (a:ℕ)).map some ++ ((padU w d0).map some ++ b :: post))⟩
        = (deltaEngineTM U w).run (w + (w + (1 + (2*w + (1 + (3*w+1)))))) ⟨DSt.go1 0, pre, some true,
          ((padU w (q:ℕ)).map some).tail ++ ((padU w (a:ℕ)).map some ++ ((padU w d0).map some ++ b :: post))⟩ from
      congrArg (fun n => (deltaEngineTM U w).run n ⟨DSt.go1 0, pre, some true,
          ((padU w (q:ℕ)).map some).tail ++ ((padU w (a:ℕ)).map some ++ ((padU w d0).map some ++ b :: post))⟩) (by omega)]
  rw [TM.run_add]
  rw [field1_run U q hq pre (((padU w (a:ℕ)).map some) ++ ((padU w d0).map some ++ b :: post))]
  rw [headD_append_map_padU, tailD_append_map_padU]
  -- 相 2：field2（`w` 步）
  rw [TM.run_add]
  rw [field2_run U q a ha (((padU w (q:ℕ)).map some).reverse ++ pre)
        (((padU w d0).map some) ++ b :: post)]
  rw [headD_append_map_padU, tailD_append_map_padU]
  -- 相 3：skip2_true（1 步）
  rw [TM.run_add]
  rw [show (deltaEngineTM U w).run 1
        ⟨DSt.skip2 q a, ((padU w (a:ℕ)).map some).reverse ++ (((padU w (q:ℕ)).map some).reverse ++ pre), some true,
          ((padU w d0).map some).tail ++ b :: post⟩
      = (deltaEngineTM U w).step
        ⟨DSt.skip2 q a, ((padU w (a:ℕ)).map some).reverse ++ (((padU w (q:ℕ)).map some).reverse ++ pre), some true,
          ((padU w d0).map some).tail ++ b :: post⟩ from rfl]
  rw [step_skip2_true U q a _ _]
  -- 相 4：back（`2w` 步）
  rw [TM.run_add]
  rw [show 2 * w = List.length (((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse) from by
        rw [List.length_append, List.length_reverse, List.length_reverse,
          length_map_padU w (a:ℕ) (by omega), length_map_padU w (q:ℕ) (by omega)]
        ring]
  rw [← List.append_assoc]
  rw [back_run_gen U q a (((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse) pre (some true)
        (((padU w d0).map some).tail ++ b :: post)
        (by intro h; have hh := congrArg List.length h
            rw [List.length_append, List.length_reverse, List.length_reverse,
              length_map_padU w (a:ℕ) (by omega), length_map_padU w (q:ℕ) (by omega)] at hh
            simp at hh; omega)]
  -- 相 5：back_zero（1 步，`stay`）
  have hLrev : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse)
      = ((padU w (q:ℕ)).map some) ++ ((padU w (a:ℕ)).map some) := by
    rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse]
  have hhead : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse).headD none = some true := by
    rw [hLrev]; exact headD_append_map_padU ((padU w (a:ℕ)).map some) w (q:ℕ)
  rw [show ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).reverse).headD none = some true from hhead]
  rw [TM.run_add]
  rw [show (deltaEngineTM U w).run 1
        ⟨DSt.back q a 0, pre, some true,
          ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
            ++ some true :: (((padU w d0).map some).tail ++ b :: post)⟩
      = (deltaEngineTM U w).step
        ⟨DSt.back q a 0, pre, some true,
          ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
            ++ some true :: (((padU w d0).map some).tail ++ b :: post)⟩ from rfl]
  rw [step_back_zero U q a pre (some true) _]
  -- 相 6：wr（`3w+1` 步）
  have hlen : (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he]
  rw [show 3 * w + 1 = (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).length + 1 from by rw [hlen]]
  have hrest : ((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
        ++ some true :: (((padU w d0).map some).tail ++ b :: post)
      = ((padU w (q:ℕ)).map some).tail ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ b :: post)) := by
    rw [dropLast_reverse_tail, hLrev, tail_append_map_padU]
    have hd0 : some true :: (((padU w d0).map some).tail ++ b :: post)
        = ((padU w d0).map some) ++ b :: post := by
      rw [← List.cons_append, ← padU_map_cons]
    rw [hd0]
    simp only [List.append_assoc]
  have hshape : some true ::
        (((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
          ++ some true :: (((padU w d0).map some).tail ++ b :: post))
      = (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) ++ b :: post := by
    rw [hrest]
    have hq0 : some true :: (((padU w (q:ℕ)).map some).tail ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ b :: post)))
        = ((padU w (q:ℕ)).map some) ++ (((padU w (a:ℕ)).map some)
          ++ (((padU w d0).map some) ++ b :: post)) := by
      rw [← List.cons_append, ← padU_map_cons]
    rw [hq0, bitsList_eq]
    simp only [List.append_assoc]
  rw [wr_run_any U q a he' (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) 0 pre post b (some true) _ (by rw [hlen]; ring) hshape]
  simp only [List.drop_zero]

end UnivEngineFrameGen
end PvsNP

#print axioms PvsNP.UnivEngineFrameGen.wr_run_any
#print axioms PvsNP.UnivEngineFrameGen.deltaEngine_run_any
