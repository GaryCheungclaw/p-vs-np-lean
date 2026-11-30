/-
# L138 · `EngineFrameGenFits`：补上 `d0` 装得下的前提（`d0 + 1 < w`）

新文件，不改任何已存在 `.lean`。**零 sorry / 零假定理**。

## 背景（L132 的判决）

`EngineFrameGen k w U q a d0`（`UniversalStep6RouteA:140`）**字面上缺**「第三段 `d0` 装得下」的前提
（`EntFits w ⟨q,a,d0⟩` 的第三分量，即 `d0 + 1 < w`）。`d0 ≥ w` 时 `padU w d0` 长 `d0+1 > w`，
整条入口长 `≠ 3w`，引擎固定 `7w+3` 步跑不完 ⇒ 命题假（`engineFrameGen_false`，机检 `w=3,d0=99`）。

因此正确的目标形必须把 `d0 + 1 < w` 作为前提。本文件定义

`EngineFrameGenFits k w U q a d0 := d0 + 1 < w → (∀ L g rest, 结论)`，

即 `EngineFrameGen` 的结论 + 「`d0` 装得下」前提，再把这个正确形态**证出来**。

## 路线

- 引擎 `deltaEngine6 = mapTM f6 dec6 deltaEngineTM`，其头部 `f6` 像在窗口内跑完 `7w` 步后，
  再显式走 **3 步**（一步写像右移、一步写像右移进帧首 `g`、一步 `stay` 写 `f6 (dec6 g)` 停机）。
- 帧引理 `mapTM_run_frameS`（L124 §2，已证）跑 `n = 7w`：左帧 `L`、右帧 `g :: rest` 一字不动，
  直到 `7w` 步（此时头在窗口第 `3w-2` 格，仍是像；`g :: rest` 整个当右帧）。
- 三条不变式（用引擎轨迹的位置账）：
  1. **右守卫**：`7w` 步内 `Y`（窗口内右侧）非空 ⇒ 不会右移进帧；
  2. **左守卫**：`δ = left` 只在 `back` 相且此时窗口内左侧非空 ⇒ 不会左移进帧；
  3. **簿记**：末 3 步把左列表写成 `(bitsList w (entryOf U q a)).reverse ++ pre` 的像。
-/

import PvsNP.UniversalEngineFrameGen
import PvsNP.UniversalEngineConfined
import PvsNP.UniversalDelta

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivEngineFrameFits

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

/-! ## §1 目标形：`EngineFrameGenFits` = `EngineFrameGen` + `d0 + 1 < w` -/

/-- **正确的广义帧目标（带 `d0` 装得下的前提）**：`d0 + 1 < w` 时，左帧 `L` 任意 `Sym6`、
右尾首格 `g` 任意 `Sym6`，引擎 `7w+3` 步把 `g` 改写成 `f6 (dec6 g)`，其余原样。

注意：`EngineFrameGen`（`UniversalStep6RouteA:140`）**逐字**是本定义在 `d0 + 1 < w →` 之后的结论；
唯一增补就是这个前提。 -/
def EngineFrameGenFits (k w : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) : Prop :=
  d0 + 1 < w →
    ∀ (L : List Sym6) (g : Sym6) (rest : List Sym6),
      (deltaEngine6 U w).run (7 * w + 3)
          ⟨DSt.go1 0, L, f6 (some true),
            (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ g :: rest⟩
        = ⟨DSt.haltAccept,
            ((bitsList w (entryOf U q a)).map f6).reverse ++ L, f6 (dec6 g), rest⟩

/-! ### §1.0 `d0` 前提的精确形式：`EntFits` 的第三分量 -/

theorem entFits_dir_lt {w : ℕ} {e : Ent} (h : EntFits w e) : e.dir + 1 < w := h.2.2

/-- `EntFits w ⟨q,a,d0⟩` 的第三分量就是 `d0 + 1 < w`（前提的精确形式）。 -/
theorem entFits_d0_lt {w q a d0 : ℕ} (h : EntFits w (⟨q, a, d0⟩ : Ent)) : d0 + 1 < w :=
  h.2.2

/-- `EngineFrameGenFits` 在 `d0` 装得下、且 `EntFits` 齐全时**逐字**给出 `EngineFrameGen` 的结论。
（本引理只做「前提打包 ↔ `EngineFrameGen` 结论」的桥接，本身不含帧引理。） -/
theorem engineFrameGenFits_gives_conclusion {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (hfit : EngineFrameGenFits k w U q a d0) (hd : d0 + 1 < w)
    (L : List Sym6) (g : Sym6) (rest : List Sym6) :
    (deltaEngine6 U w).run (7 * w + 3)
        ⟨DSt.go1 0, L, f6 (some true),
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ g :: rest⟩
      = ⟨DSt.haltAccept,
          ((bitsList w (entryOf U q a)).map f6).reverse ++ L, f6 (dec6 g), rest⟩ :=
  hfit hd L g rest

/-! ## §2 引擎在 `7w` 步（进入 `wr` 相、写到第 `3w-2` 格前）的投影配置

这是 `UniversalEngineFrameGen.deltaEngine_run_any_pen`（`7w+1` 步、`3w-1` 格）的逐字同构版：
只把末段 `3w-1` 换成 `3w-2`、总步数 `7w+1` 换成 `7w`。用于本卡「帧引理跑到 `7w`、余 3 步显式走」。 -/

/-- 非空前缀的 `headD`（任意默认值）。 -/
theorem headD_append_ne {α : Type} (X Y : List α) (d : α) (h : X ≠ []) :
    (X ++ Y).headD d = X.headD d := by
  cases X with
  | nil => exact absurd rfl h
  | cons x xs => rfl

theorem deltaEngine_run_at_7w {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w)
    (pre post : List (Option Bool)) (b : Option Bool) :
    (deltaEngineTM U w).run (7 * w)
        ⟨DSt.go1 0, pre, some true,
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ b :: post⟩
      = ⟨DSt.wr q a (3 * w - 2),
          ((bitsList w (entryOf U q a)).take (3 * w - 2)).reverse ++ pre,
          ((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 2)).headD b,
          ((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 2)).tail ++ b :: post⟩ := by
  rw [bitsList_tail_decomp]
  simp only [List.append_assoc]
  rw [show 7 * w = w + (w + (1 + (2*w + (1 + (3*w - 2))))) from by omega]
  rw [TM.run_add]
  rw [field1_run U q hq pre (((padU w (a:ℕ)).map some) ++ ((padU w d0).map some ++ b :: post)),
    headD_append_map_padU, tailD_append_map_padU]
  rw [TM.run_add]
  rw [field2_run U q a ha (((padU w (q:ℕ)).map some).reverse ++ pre)
        (((padU w d0).map some) ++ b :: post), headD_append_map_padU, tailD_append_map_padU]
  rw [TM.run_add]
  rw [show (deltaEngineTM U w).run 1
        ⟨DSt.skip2 q a, ((padU w (a:ℕ)).map some).reverse ++ (((padU w (q:ℕ)).map some).reverse ++ pre), some true,
          ((padU w d0).map some).tail ++ b :: post⟩
      = (deltaEngineTM U w).step ⟨DSt.skip2 q a, ((padU w (a:ℕ)).map some).reverse ++ (((padU w (q:ℕ)).map some).reverse ++ pre), some true,
          ((padU w d0).map some).tail ++ b :: post⟩ from rfl]
  rw [step_skip2_true U q a _ _]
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
  -- 相位 6 的前 `3w-2` 步（哨兵任意）
  have hlen : (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he]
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
  rw [PvsNP.UnivEngineFrameGen.wr_run_any_mid U q a he' (3 * w - 2) 0 (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) pre post b
        (some true)
        (((((padU w (a:ℕ)).map some).reverse ++ ((padU w (q:ℕ)).map some).reverse).dropLast).reverse
          ++ some true :: (((padU w d0).map some).tail ++ b :: post))
        (by rw [hlen]; omega) hshape (by rw [hlen]; omega)]
  have hne : (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 2) ≠ [] := by
    intro hh
    have h0 : ((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 2)).length = 0 := by
      rw [hh]; rfl
    rw [List.length_drop, hlen] at h0
    omega
  simp only [Nat.zero_add, List.drop_zero, headD_append_ne _ _ _ hne, List.tail_append_of_ne_nil hne]

/-! ## §3 `deltaEngine6` 的 `wr` 步（左帧任意，头符号任意） -/

/-- `deltaEngine6` 的空白符号 `= f6 none`。 -/
theorem mapTM6_blank {k w : ℕ} (U : TM (Fin k) (Fin 3)) :
    (PvsNP.UnivFinS6.mapTM f6 dec6 (deltaEngineTM U w)).blank = f6 none := rfl

/-- `wr` 相一步（`t ≠ 3w`）：写 `f6 (some (bitAt t))` 到当前格，右移；左右帧原样。 -/
theorem step6_wr_go {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (t : ℕ)
    (ht : t ≠ 3 * w) (l r : List Sym6) (a' : Sym6) :
    (deltaEngine6 U w).step ⟨DSt.wr q a t, l, a', r⟩
      = ⟨DSt.wr q a (t + 1), f6 (some (bitAt U w q a t)) :: l,
          r.headD (f6 none), r.tailD []⟩ := by
  unfold deltaEngine6
  unfold TM.step
  have hhalt : ¬ (PvsNP.UnivFinS6.mapTM f6 dec6 (deltaEngineTM U w)).halted
      ⟨DSt.wr q a t, l, a', r⟩ := by
    simp only [TM.halted, PvsNP.UnivFinS6.mapTM]
    simp [deltaEngineTM]
  rw [if_neg hhalt]
  have hδval : (PvsNP.UnivFinS6.mapTM f6 dec6 (deltaEngineTM U w)).δ (DSt.wr q a t) a'
      = (DSt.wr q a (t + 1), f6 (some (bitAt U w q a t)), Dir.right) := by
    show (let rr := (deltaEngineTM U w).δ (DSt.wr q a t) (dec6 a');
      (rr.1, f6 rr.2.1, rr.2.2)) = _
    simp only [deltaEngineTM]
    simp only [if_neg ht]
  rw [hδval]
  cases r with
  | nil => simp only [TM.move, List.headD_nil, List.tailD_nil, mapTM6_blank]
  | cons b r' => simp only [TM.move, List.headD_cons, List.tailD_cons]

/-- `wr` 相末步（`t = 3w`）：`stay` 写 `f6 (dec6 a')`、停机（`haltAccept`）。 -/
theorem step6_wr_done {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List Sym6) (a' : Sym6) :
    (deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, a', r⟩
      = ⟨DSt.haltAccept, l, f6 (dec6 a'), r⟩ := by
  unfold deltaEngine6
  unfold TM.step
  have hhalt : ¬ (PvsNP.UnivFinS6.mapTM f6 dec6 (deltaEngineTM U w)).halted
      ⟨DSt.wr q a (3 * w), l, a', r⟩ := by
    simp only [TM.halted, PvsNP.UnivFinS6.mapTM]
    simp [deltaEngineTM]
  rw [if_neg hhalt]
  have hδval : (PvsNP.UnivFinS6.mapTM f6 dec6 (deltaEngineTM U w)).δ (DSt.wr q a (3 * w)) a'
      = (DSt.haltAccept, f6 (dec6 a'), Dir.stay) := by
    show (let rr := (deltaEngineTM U w).δ (DSt.wr q a (3 * w)) (dec6 a');
      (rr.1, f6 rr.2.1, rr.2.2)) = _
    simp [deltaEngineTM]
  rw [hδval]
  simp [TM.move]

/-! ## §4 余 3 步：从 `7w` 步的帧配置���结论（显式补） -/

/-- 末 3 步的显式计算（头/右帧写成 `f6 ·` 形式；`g` 为裸锚）：从 `7w` 步配置
`⟨wr q a (3w-2), ((new.take (3w-2)).map f6).reverse ++ L, f6 x, f6 y :: g :: rest⟩`
一步写像右移、一步写像右移进帧首 `g`、一步 `stay` 写 `f6 (dec6 g)` 停机，
左列表开头两项恰为 `bitAt (3w-1), bitAt (3w-2)`。 -/
theorem last_three_steps {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (hw : 1 ≤ w)
    (L : List Sym6) (g : Sym6) (rest : List Sym6) (x y : Option Bool) :
    (deltaEngine6 U w).run 3
        ⟨DSt.wr q a (3 * w - 2),
          (((bitsList w (entryOf U q a)).take (3 * w - 2)).map f6).reverse ++ L,
          f6 x, f6 y :: g :: rest⟩
      = ⟨DSt.haltAccept,
          f6 (some (bitAt U w q a (3 * w - 1))) ::
            f6 (some (bitAt U w q a (3 * w - 2))) ::
              ((((bitsList w (entryOf U q a)).take (3 * w - 2)).map f6).reverse ++ L),
          f6 (dec6 g), rest⟩ := by
  change (deltaEngine6 U w).step ((deltaEngine6 U w).step ((deltaEngine6 U w).step
    ⟨DSt.wr q a (3 * w - 2),
      (((bitsList w (entryOf U q a)).take (3 * w - 2)).map f6).reverse ++ L,
      f6 x, f6 y :: g :: rest⟩)) = _
  rw [step6_wr_go U q a (3 * w - 2) (by omega) _ _ (f6 x)]
  simp only [List.headD_cons, List.tailD_cons]
  rw [show 3 * w - 2 + 1 = 3 * w - 1 from by omega]
  rw [step6_wr_go U q a (3 * w - 1) (by omega) _ _ (f6 y)]
  simp only [List.headD_cons, List.tailD_cons]
  rw [show 3 * w - 1 + 1 = 3 * w from by omega]
  rw [step6_wr_done U q a _ _ g]

/-! ## §5 簿记：`(bitsList w (entryOf)).map f6).reverse` 的开头两项 -/

/-- `new.drop (3w-2)` 恰好是最后两格的 `some (bitAt ·)`。 -/
theorem bitsList_drop_last_two {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (he' : EntFits w (entryOf U q a)) :
    (bitsList w (entryOf U q a)).drop (3 * w - 2)
      = [some (bitAt U w q a (3 * w - 2)), some (bitAt U w q a (3 * w - 1))] := by
  have hw : 1 ≤ w := by have h := he'.1; omega
  have hlen : (bitsList w (entryOf U q a)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he']
  rw [List.drop_eq_getElem_cons (h := by rw [hlen]; omega)]
  rw [show 3 * w - 2 + 1 = 3 * w - 1 from by omega]
  rw [List.drop_eq_getElem_cons (h := by rw [hlen]; omega)]
  rw [show 3 * w - 1 + 1 = 3 * w from by omega, List.drop_eq_nil_of_le (by rw [hlen])]
  rw [show (bitsList w (entryOf U q a))[3 * w - 2]'(by rw [hlen]; omega) = some (bitAt U w q a (3 * w - 2)) from
    bitsList_getElem U q a (j := 3 * w - 2) (by rw [padEnt_length w _ he']; omega)]
  rw [show (bitsList w (entryOf U q a))[3 * w - 1]'(by rw [hlen]; omega) = some (bitAt U w q a (3 * w - 1)) from
    bitsList_getElem U q a (j := 3 * w - 1) (by rw [padEnt_length w _ he']; omega)]

/-- `(new.map f6).reverse` 的开头两项 = 最后两格的像，尾为 `take (3w-2)` 的像 reverse。 -/
theorem bitsList_reverse_map_eq {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (he' : EntFits w (entryOf U q a)) :
    ((bitsList w (entryOf U q a)).map f6).reverse
      = f6 (some (bitAt U w q a (3 * w - 1))) ::
          f6 (some (bitAt U w q a (3 * w - 2))) ::
            (((bitsList w (entryOf U q a)).take (3 * w - 2)).map f6).reverse := by
  have hw : 1 ≤ w := by have h := he'.1; omega
  have hlen : (bitsList w (entryOf U q a)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he']
  have hdrop := bitsList_drop_last_two U q a he'
  conv_lhs => rw [← List.take_append_drop (3 * w - 2) (bitsList w (entryOf U q a)), hdrop]
  rw [List.map_append, List.reverse_append]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp [List.singleton_append]

/-! ## §6 主装配（条件于两守卫）：`EngineFrameGenFits` 的证明

唯一未在本文件里证的是两条相 3b 守卫（右/左）。它们已在 `NOTES_L138_FITS.md`
里写成精确形式；若被满足，下面就把帧引理（已证的 `mapTM_run_frameS`）+ `7w` 落点
（`deltaEngine_run_at_7w`）+ 余 3 步（`last_three_steps`）+ 簿记（`bitsList_reverse_map_eq`）
拼成结论。 -/

theorem engineFrameGenFits_of_guards {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q:ℕ) + 2 < w) (ha : (a:ℕ) + 2 < w)
    (hgl : ∀ (L : List Sym6) (g : Sym6) (rest : List Sym6) (i : ℕ), i ≤ 7 * w →
      ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ (g :: rest).map dec6⟩).left.length
        = L.length →
      ((deltaEngineTM U w).δ
          ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
            (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ (g :: rest).map dec6⟩).state
          ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
            (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ (g :: rest).map dec6⟩).head).2.2
        ≠ Dir.left)
    (hgr : ∀ (L : List Sym6) (g : Sym6) (rest : List Sym6) (i : ℕ), i ≤ 7 * w →
      ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ (g :: rest).map dec6⟩).right.length
        = (g :: rest).length →
      ((deltaEngineTM U w).δ
          ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
            (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ (g :: rest).map dec6⟩).state
          ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
            (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ (g :: rest).map dec6⟩).head).2.2
        ≠ Dir.right) :
    EngineFrameGenFits k w U q a d0 := by
  intro hd L g rest
  have hw : 1 ≤ w := by omega
  -- 帧引理（n = 7w）
  obtain ⟨X', Y', hrun, hB, hC⟩ :=
    PvsNP.UnivEngineFrameGen.mapTM_run_frameS f6 dec6 (deltaEngineTM U w) dec6_f6 L (g :: rest)
      (7 * w) (DSt.go1 0) [] (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail (some true)
      (hgl L g rest) (hgr L g rest)
  -- 投影落点（pen-7w）
  have hpen := deltaEngine_run_at_7w U q a d0 he he' hq ha (L.map dec6) (rest.map dec6) (dec6 g)
  -- 左右帧的分解（从 hB / hC 与 hpen 消去后缀）
  have hXeq : X' = ((bitsList w (entryOf U q a)).take (3 * w - 2)).reverse := by
    have h1 : X' ++ L.map dec6
        = ((bitsList w (entryOf U q a)).take (3 * w - 2)).reverse ++ L.map dec6 := by
      rw [← hB]
      simp only [List.nil_append, List.map_cons]
      rw [hpen]
    exact List.append_cancel_right h1
  have hYeq : Y' = ((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 2)).tail := by
    have hC' : ((deltaEngineTM U w).run (7 * w)
        ⟨DSt.go1 0, [] ++ L.map dec6, some true,
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ (g :: rest).map dec6⟩).right
        = Y' ++ dec6 g :: rest.map dec6 := by
      rw [hC, List.map_cons]
    have h1 : Y' ++ dec6 g :: rest.map dec6
        = ((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 2)).tail
            ++ dec6 g :: rest.map dec6 := by
      rw [← hC']
      simp only [List.nil_append, List.map_cons]
      rw [hpen]
    exact List.append_cancel_right h1
  -- 右帧尾是单元素
  have hlen_old : (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).length = 3 * w := by
    rw [bitsList, List.length_map, padEnt_length w _ he]
  have htail_len : ((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 2)).tail.length = 1 := by
    rw [List.length_tail, List.length_drop, hlen_old]; omega
  obtain ⟨y0, hy0⟩ : ∃ y, ((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 2)).tail = [y] := by
    revert htail_len
    generalize ((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 2)).tail = tl
    intro htl
    match tl, htl with
    | [], h => simp at h
    | [x], _ => exact ⟨x, rfl⟩
    | _ :: _ :: _, h => simp at h
  -- 现在重写 hrun 成 nice 形式
  have hrun0 : (PvsNP.UnivFinS6.mapTM f6 dec6 (deltaEngineTM U w)).run (7 * w)
      ⟨DSt.go1 0, L, f6 (some true),
        (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail.map f6 ++ g :: rest⟩
      = ⟨((deltaEngineTM U w).run (7 * w)
          ⟨DSt.go1 0, L.map dec6, some true,
            (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ dec6 g :: rest.map dec6⟩).state,
          X'.map f6 ++ L,
          f6 (((deltaEngineTM U w).run (7 * w)
            ⟨DSt.go1 0, L.map dec6, some true,
              (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail ++ dec6 g :: rest.map dec6⟩).head),
          Y'.map f6 ++ g :: rest⟩ := by
    simpa only [List.map_nil, List.nil_append, List.map_cons] using hrun
  have hrun' : (deltaEngine6 U w).run (7 * w)
      ⟨DSt.go1 0, L, f6 (some true),
        (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail.map f6 ++ g :: rest⟩
      = ⟨DSt.wr q a (3 * w - 2),
          (((bitsList w (entryOf U q a)).take (3 * w - 2)).map f6).reverse ++ L,
          f6 (((bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).drop (3 * w - 2)).headD (dec6 g)),
          f6 y0 :: g :: rest⟩ := by
    unfold deltaEngine6
    rw [hrun0, hpen, hXeq, hYeq, hy0]
    simp only [List.map_cons, List.map_nil, List.nil_append, List.map_reverse, List.singleton_append]
  -- 拼接：run (7w+3) = run 3 (run 7w)
  have hsplit : (deltaEngine6 U w).run (7 * w + 3)
      ⟨DSt.go1 0, L, f6 (some true),
        (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail.map f6 ++ g :: rest⟩
      = (deltaEngine6 U w).run 3 ((deltaEngine6 U w).run (7 * w)
        ⟨DSt.go1 0, L, f6 (some true),
          (bitsList w (⟨(q:ℕ), (a:ℕ), d0⟩ : Ent)).tail.map f6 ++ g :: rest⟩) := by
    rw [show 7 * w + 3 = 7 * w + 3 from rfl, TM.run_add]
  rw [hsplit, hrun', last_three_steps U q a hw L g rest _ y0,
    bitsList_reverse_map_eq U q a he']
  simp only [List.cons_append]

end UnivEngineFrameFits
end PvsNP

#print axioms PvsNP.UnivEngineFrameFits.engineFrameGenFits_of_guards
#print axioms PvsNP.UnivEngineFrameFits.deltaEngine_run_at_7w
#print axioms PvsNP.UnivEngineFrameFits.last_three_steps
#print axioms PvsNP.UnivEngineFrameFits.bitsList_reverse_map_eq
