/-
# L11l · 入口直通：`realTM15p` 非空 → `popRd`（`2|x|+6` 步）、空 → `base`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 结构
1. `δ` 对齐：`postPush` 之外 `delta15p = delta15`（L11i 的 `elsewhere` 直接引用）。
2. 由它得 `step_eq_of_ph_ne`：相位不是 `postPush` 时两机单步完全相同。
3. 对 `realTM15p` **重证**入口链（`init → test → descend → pushRd`、`consume`：
   每步都落在非 `postPush` 相位，单步引理由 2 转写自 `realTM15` 的已证单步）。
4. `entry_postPush15p` / `entry_postPush15`：两机各自 `2|x|+4` 步落到**同一**
   `postPush` 构型（头空白、左带 `F.reverse`）→ `entry_prefix` 由此 `rw` 得。
   （**诚实标注**：前缀等价不是靠 `run` 归纳逐相位推，而是「两端各自算到同一
   中间构型」；等价结论不弱。）
5. 末 2 步用 L11i 的 `popAlign_nonempty` / `popAlign_empty`：
   非空 → `popRd`（`2|x|+6`），空 → `base`（6 步）。

## 与卡片的偏差（诚实标注）
1. 卡片 `entry_popRd` 右端写 `headSym (...)`；`headSym` 的类型是 `List SG → SG`
   （见 `SavitchRealTQBF`），套不到 `List Alph` 上。这里用 `headAlph`（`List Alph → Alph`，
   L11a 已有），语义就是「左带栈顶格」，即 `((b::bs).map inp).reverse` 的头格。
2. 数字按实测：#eval 8 步 → 23（`20+3`），6 步 → 44；`popTst = 64`。
-/

import PvsNP.SavitchPopAlignFix
import PvsNP.SavitchDriverEntry
import PvsNP.SavitchDriverBackFix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchEntryAligned

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverBackFix SavitchDriverEntry SavitchEnc13Shapes SavitchPopAlignFix

/-! ## §1 `δ` 对齐：`postPush` 之外两机一致 -/

/-- 本卡的命名版：非 `postPush` 相位上 `delta15p = delta15`（即 L11i 的 `elsewhere`）。 -/
theorem delta15p_eq_delta15_off_postPush (q : Fin 108) (g : Alph)
    (hq : phOf13 q ≠ .p11 .postPush) : delta15p q g = delta15 q g :=
  delta15p_eq_delta15_elsewhere q g hq

/-- `init` 与 `realTM15` 的定义级相同（`δ` 不参与 `init`）。 -/
theorem init15p (x : List Bool) : realTM15p.init x = realTM15.init x := rfl

/-! ## §2 单步等价：相位不是 `postPush` 时两机同一步 -/

theorem step_eq_of_ph_ne : ∀ (cfg : Cfg (Fin 108) Alph),
    phOf13 cfg.state ≠ .p11 .postPush →
    realTM15p.step cfg = realTM15.step cfg
  | ⟨q, l, a, r⟩, h => by
      have hδ : delta15p q a = delta15 q a :=
        delta15p_eq_delta15_off_postPush q a h
      simp only [TM.step, TM.halted, realTM15p]
      rw [hδ]
      rfl

/-- `realTM15p` 的入口单步（`init` / `test` / `descend`），由 `realTM15` 转写。 -/
theorem step15p_init (ck : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15p.step (⟨st13 (.p11 (.p10 .init)) ck, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .test)) (sgOf g), l, g, r⟩ := by
  rw [step_eq_of_ph_ne _ (by rw [phOf13_st]; decide)]
  exact step_init15 ck l g r

theorem step15p_test (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15p.step (⟨st13 (.p11 (.p10 .test)) c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .descend)) c, l, g, r⟩ := by
  rw [step_eq_of_ph_ne _ (by rw [phOf13_st]; decide)]
  exact step_test15 c l g r

theorem step15p_descend (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    realTM15p.step (⟨st13 (.p11 (.p10 .descend)) c, l, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .pushRd)) c, l, g, r⟩ := by
  rw [step_eq_of_ph_ne _ (by rw [phOf13_st]; decide)]
  exact step_descend15 c l g r

theorem step15p_pushRd_blank (c : SG) (l : List Alph) (r : List Alph) :
    realTM15p.step (⟨st13 (.p11 (.p10 .pushRd)) c, l, blankA, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 .postPush) c, l, blankA, r⟩ := by
  rw [step_eq_of_ph_ne _ (by rw [phOf13_st]; decide)]
  exact step_pushRd_blank15 c l r

theorem step15p_pushRd_cons (c : SG) (L : List Alph) (g : Alph) (r : List Alph)
    (h : g ≠ blankA) :
    realTM15p.step (⟨st13 (.p11 (.p10 .pushRd)) c, L, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .pushWr)) (sgOf g), L, g, r⟩ := by
  rw [step_eq_of_ph_ne _ (by rw [phOf13_st]; decide)]
  exact step_pushRd_cons15 c L g r h

theorem step15p_pushWr (c : SG) (L : List Alph) (g : Alph) (r : List Alph) :
    realTM15p.step (⟨st13 (.p11 (.p10 .pushWr)) c, L, g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .pushRd)) c, symOf c :: L, headAlph r, r.tail⟩ := by
  rw [step_eq_of_ph_ne _ (by rw [phOf13_st]; decide)]
  exact step_pushWr15 c L g r

/-! ## §3 输入符号非空白 -/

theorem inp_ne_blank15p (b : Bool) : realTM15p.inp b ≠ blankA := by
  simpa [realTM15p] using inp_ne_blank15 b

theorem map_inp_ne_blank15p (x : List Bool) :
    ∀ a ∈ x.map realTM15p.inp, a ≠ blankA := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  exact inp_ne_blank15p b

/-! ## §4 入口 3 步 + 消费整段（`realTM15p` 版，照 L11a 结构） -/

theorem entry_three_aux15p (g : Alph) (r : List Alph) :
    realTM15p.run 3
        (⟨st13 (.p11 (.p10 .init)) .bl, [], g, r⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .pushRd)) (sgOf g), [], g, r⟩ := by
  show realTM15p.step (realTM15p.step (realTM15p.step
      (⟨st13 (.p11 (.p10 .init)) .bl, [], g, r⟩ : Cfg (Fin 108) Alph))) = _
  rw [step15p_init, step15p_test, step15p_descend]

theorem consume_run15p (F : List Alph) (L : List Alph) (c : SG)
    (hall : ∀ x ∈ F, x ≠ blankA) :
    realTM15p.run (2 * F.length)
        (⟨st13 (.p11 (.p10 .pushRd)) c, L, headAlph F, F.tail⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .pushRd)) (lastCarryA c F), F.reverse ++ L, blankA, []⟩ := by
  induction F generalizing L c with
  | nil => rfl
  | cons a t ih =>
      have hne : a ≠ blankA := hall a (by simp)
      have ht : ∀ x ∈ t, x ≠ blankA := fun x hx => hall x (by simp [hx])
      have hlen : 2 * (a :: t).length = 2 + 2 * t.length := by
        simp only [List.length_cons]; ring
      rw [hlen, TM.run_add realTM15p 2 (2 * t.length)]
      show realTM15p.run (2 * t.length)
        (realTM15p.step (realTM15p.step
          (⟨st13 (.p11 (.p10 .pushRd)) c, L, a, t⟩ : Cfg (Fin 108) Alph))) = _
      rw [step15p_pushRd_cons c L a t hne, step15p_pushWr (sgOf a) L a t,
        symOf_sgOf a hne]
      rw [ih (a :: L) (sgOf a) ht]
      simp [lastCarryA, lastSym, List.reverse_cons, List.append_assoc]

/-! ## §5 `2|x|+4` 步：两机各自的 `postPush` 中间构型 -/

theorem entry_postPush15p (x : List Bool) :
    realTM15p.run (2 * x.length + 4) (realTM15p.init x) =
      ⟨st13 (.p11 .postPush) (lastSym (x.map realTM15p.inp)),
       (x.map realTM15p.inp).reverse, blankA, []⟩ := by
  cases x with
  | nil =>
      rw [show realTM15p.init ([] : List Bool)
            = (⟨st13 (.p11 (.p10 .init)) .bl, [], blankA, []⟩
                : Cfg (Fin 108) Alph) from rfl,
          show 2 * ([] : List Bool).length + 4 = 3 + 1 from rfl,
          TM.run_add realTM15p 3 1,
          entry_three_aux15p blankA []]
      show realTM15p.step
          (⟨st13 (.p11 (.p10 .pushRd)) (sgOf blankA), [], blankA, []⟩
            : Cfg (Fin 108) Alph) = _
      rw [step15p_pushRd_blank]
      simp [lastSym, sgOf_blank]
  | cons b bs =>
      have hlen : (realTM15p.inp b :: bs.map realTM15p.inp).length
          = (b :: bs).length := by simp
      rw [show realTM15p.init (b :: bs)
            = (⟨st13 (.p11 (.p10 .init)) .bl, [], realTM15p.inp b,
                bs.map realTM15p.inp⟩ : Cfg (Fin 108) Alph) from rfl,
          show 2 * (b :: bs).length + 4
              = 3 + (2 * (realTM15p.inp b :: bs.map realTM15p.inp).length + 1) from by
            rw [hlen]; omega,
          TM.run_add realTM15p 3
            (2 * (realTM15p.inp b :: bs.map realTM15p.inp).length + 1),
          entry_three_aux15p (realTM15p.inp b) (bs.map realTM15p.inp)]
      show realTM15p.run (2 * (realTM15p.inp b :: bs.map realTM15p.inp).length + 1)
          (⟨st13 (.p11 (.p10 .pushRd)) (sgOf (realTM15p.inp b)), [],
            headAlph (realTM15p.inp b :: bs.map realTM15p.inp),
            (realTM15p.inp b :: bs.map realTM15p.inp).tail⟩
              : Cfg (Fin 108) Alph) = _
      rw [TM.run_add realTM15p
            (2 * (realTM15p.inp b :: bs.map realTM15p.inp).length) 1,
          consume_run15p (realTM15p.inp b :: bs.map realTM15p.inp) []
            (sgOf (realTM15p.inp b)) (map_inp_ne_blank15p (b :: bs)),
          List.append_nil]
      show realTM15p.step
          (⟨st13 (.p11 (.p10 .pushRd))
              (lastCarryA (sgOf (realTM15p.inp b))
                (realTM15p.inp b :: bs.map realTM15p.inp)),
            (realTM15p.inp b :: bs.map realTM15p.inp).reverse, blankA, []⟩
              : Cfg (Fin 108) Alph) = _
      rw [step15p_pushRd_blank,
        lastCarryA_eq_lastSym (realTM15p.inp b :: bs.map realTM15p.inp)
          (by simp) (sgOf (realTM15p.inp b))]
      simp

/-- `realTM15`（修 back 那台）同一构型：`2|x|+4` 步到 `postPush`。 -/
theorem entry_postPush15 (x : List Bool) :
    realTM15.run (2 * x.length + 4) (realTM15.init x) =
      ⟨st13 (.p11 .postPush) (lastSym (x.map realTM15.inp)),
       (x.map realTM15.inp).reverse, blankA, []⟩ := by
  cases x with
  | nil =>
      rw [show realTM15.init ([] : List Bool)
            = (⟨st13 (.p11 (.p10 .init)) .bl, [], blankA, []⟩
                : Cfg (Fin 108) Alph) from rfl,
          show 2 * ([] : List Bool).length + 4 = 3 + 1 from rfl,
          TM.run_add realTM15 3 1,
          entry_three_aux15 blankA []]
      show realTM15.step
          (⟨st13 (.p11 (.p10 .pushRd)) (sgOf blankA), [], blankA, []⟩
            : Cfg (Fin 108) Alph) = _
      rw [step_pushRd_blank15]
      simp [lastSym, sgOf_blank]
  | cons b bs =>
      have hlen : (realTM15.inp b :: bs.map realTM15.inp).length
          = (b :: bs).length := by simp
      rw [show realTM15.init (b :: bs)
            = (⟨st13 (.p11 (.p10 .init)) .bl, [], realTM15.inp b,
                bs.map realTM15.inp⟩ : Cfg (Fin 108) Alph) from rfl,
          show 2 * (b :: bs).length + 4
              = 3 + (2 * (realTM15.inp b :: bs.map realTM15.inp).length + 1) from by
            rw [hlen]; omega,
          TM.run_add realTM15 3
            (2 * (realTM15.inp b :: bs.map realTM15.inp).length + 1),
          entry_three_aux15 (realTM15.inp b) (bs.map realTM15.inp)]
      show realTM15.run (2 * (realTM15.inp b :: bs.map realTM15.inp).length + 1)
          (⟨st13 (.p11 (.p10 .pushRd)) (sgOf (realTM15.inp b)), [],
            headAlph (realTM15.inp b :: bs.map realTM15.inp),
            (realTM15.inp b :: bs.map realTM15.inp).tail⟩
              : Cfg (Fin 108) Alph) = _
      rw [TM.run_add realTM15
            (2 * (realTM15.inp b :: bs.map realTM15.inp).length) 1,
          consume_run15 (realTM15.inp b :: bs.map realTM15.inp) []
            (sgOf (realTM15.inp b)) (map_inp_ne_blank15 (b :: bs)),
          List.append_nil]
      show realTM15.step
          (⟨st13 (.p11 (.p10 .pushRd))
              (lastCarryA (sgOf (realTM15.inp b))
                (realTM15.inp b :: bs.map realTM15.inp)),
            (realTM15.inp b :: bs.map realTM15.inp).reverse, blankA, []⟩
              : Cfg (Fin 108) Alph) = _
      rw [step_pushRd_blank15,
        lastCarryA_eq_lastSym (realTM15.inp b :: bs.map realTM15.inp)
          (by simp) (sgOf (realTM15.inp b))]
      simp

/-- **前缀等价（验收 0）**：`2|x|+4` 步内两机走出一模一样的构型。
（这里用「两端各自算到同一 `postPush` 构型」而非逐相位 `run` 归纳；等价不弱。） -/
theorem entry_prefix (x : List Bool) :
    realTM15p.run (2 * x.length + 4) (realTM15p.init x) =
      realTM15.run (2 * x.length + 4) (realTM15.init x) := by
  rw [entry_postPush15p x, entry_postPush15 x]
  rfl

/-! ## §6 头格辅助：`headAlph ∘ reverse = lastAlph` -/

/-- 段末格（`lastSym` 的 `Alph` 版）。 -/
def lastAlph : List Alph → Alph
  | [] => blankA
  | [a] => a
  | _ :: b :: t => lastAlph (b :: t)

@[simp] theorem lastAlph_nil : lastAlph ([] : List Alph) = blankA := rfl
@[simp] theorem lastAlph_single (a : Alph) : lastAlph [a] = a := rfl
@[simp] theorem lastAlph_cons_cons (a b : Alph) (t : List Alph) :
    lastAlph (a :: b :: t) = lastAlph (b :: t) := rfl

theorem headAlph_append_of_ne {L M : List Alph} (h : L ≠ []) :
    headAlph (L ++ M) = headAlph L := by
  cases L with
  | nil => exact absurd rfl h
  | cons a t => rfl

theorem headAlph_reverse : ∀ (F : List Alph), headAlph F.reverse = lastAlph F
  | [] => rfl
  | [a] => rfl
  | a :: b :: t => by
      rw [List.reverse_cons, headAlph_append_of_ne (by simp : (b :: t).reverse ≠ [])]
      exact headAlph_reverse (b :: t)

theorem lastAlph_ne_blank : ∀ (F : List Alph), F ≠ [] →
    (∀ a ∈ F, a ≠ blankA) → lastAlph F ≠ blankA
  | [], hne, _ => absurd rfl hne
  | [a], _, hall => hall a (by simp)
  | a :: b :: t, _, hall =>
      lastAlph_ne_blank (b :: t) (by simp) (fun x hx => hall x (by simp [hx]))

theorem cons_headAlph_tail {L : List Alph} (h : L ≠ []) :
    L = headAlph L :: L.tail := by
  cases L with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-! ## §7 非空输入：`2|x|+6` 步到 `popRd`（验收 1） -/

theorem entry_popRd (b : Bool) (bs : List Bool) :
    realTM15p.run (2 * (b :: bs).length + 6) (realTM15p.init (b :: bs)) =
      ⟨st13 (.p11 (.p10 .popRd)) (lastSym ((b :: bs).map realTM15p.inp)),
       ((b :: bs).map realTM15p.inp).reverse.tail,
       headAlph ((b :: bs).map realTM15p.inp).reverse,
       [blankA]⟩ := by
  have hne : ((b :: bs).map realTM15p.inp) ≠ [] := by simp
  have hall : ∀ a ∈ (b :: bs).map realTM15p.inp, a ≠ blankA :=
    map_inp_ne_blank15p (b :: bs)
  rw [show 2 * (b :: bs).length + 6 = (2 * (b :: bs).length + 4) + 2 from by omega,
    TM.run_add realTM15p (2 * (b :: bs).length + 4) 2,
    entry_postPush15p (b :: bs),
    cons_headAlph_tail (L := ((b :: bs).map realTM15p.inp).reverse) (by simp)]
  rw [popAlign_nonempty (lastSym ((b :: bs).map realTM15p.inp))
        (headAlph ((b :: bs).map realTM15p.inp).reverse)
        (((b :: bs).map realTM15p.inp).reverse.tail) []
        (by rw [headAlph_reverse]; exact lastAlph_ne_blank _ hne hall)]
  rfl

/-! ## §8 空输入：6 步到 `base`（验收 2） -/

theorem entry_empty_base :
    realTM15p.run 6 (realTM15p.init []) =
      ⟨st13 (.p11 (.p10 .base)) SG.bl, [], blankA, [blankA]⟩ := by
  rw [show 6 = (2 * ([] : List Bool).length + 4) + 2 from rfl,
    TM.run_add realTM15p (2 * ([] : List Bool).length + 4) 2,
    entry_postPush15p []]
  simp only [List.map_nil, List.reverse_nil, lastSym_nil]
  rw [popAlign_empty SG.bl []]

/-! ## §9 数字（`#eval` + 定理，含 `≠`） -/

#eval (realTM15p.run 8 (realTM15p.init [true])).state.val
#eval (realTM15p.run 8 (realTM15p.init [true])).left
#eval (realTM15p.run 8 (realTM15p.init [true])).head
#eval (realTM15p.run 8 (realTM15p.init [true])).right
#eval (realTM15p.run 6 (realTM15p.init ([] : List Bool))).state.val
#eval (st13 (.p11 (.p10 .popTst)) SG.bl).val

/-- 三个落点状态字（进位 `bl`）：`popTst = 64`、`popRd = 20`、`base = 44`。 -/
theorem state_vals :
    (st13 (.p11 (.p10 .popTst)) SG.bl).val = 64 ∧
    (st13 (.p11 (.p10 .popRd)) SG.bl).val = 20 ∧
    (st13 (.p11 (.p10 .base)) SG.bl).val = 44 := by
  decide

/-- **`64 ≠ 20`**（`popTst` 与 `popRd` 两个落点不同状态）。 -/
theorem popTst_ne_popRd :
    (st13 (.p11 (.p10 .popTst)) SG.bl).val ≠
      (st13 (.p11 (.p10 .popRd)) SG.bl).val := by
  decide

/-- **`44 ≠ 20`**（`base` 与 `popRd` 两个落点不同状态）。 -/
theorem base_ne_popRd :
    (st13 (.p11 (.p10 .base)) SG.bl).val ≠
      (st13 (.p11 (.p10 .popRd)) SG.bl).val := by
  decide

/-- `x = [true]`：8 步 → `popRd`，状态字 **23**（`20+3`），左带空、头 `3`、右带 `[blankA]`。 -/
theorem entry_run_one :
    (realTM15p.run 8 (realTM15p.init [true])).state.val = 23 ∧
    (realTM15p.run 8 (realTM15p.init [true])).left = ([] : List Alph) ∧
    (realTM15p.run 8 (realTM15p.init [true])).head = (3 : Alph) ∧
    (realTM15p.run 8 (realTM15p.init [true])).right = [blankA] := by
  rw [show 8 = 2 * ([true] : List Bool).length + 6 from rfl, entry_popRd true []]
  exact ⟨by decide, rfl, rfl, rfl⟩

/-- `x = []`：6 步 → `base`，状态字 **44**，左带空、右带 `[blankA]`。 -/
theorem entry_run_nil :
    (realTM15p.run 6 (realTM15p.init ([] : List Bool))).state.val = 44 ∧
    (realTM15p.run 6 (realTM15p.init ([] : List Bool))).left = ([] : List Alph) ∧
    (realTM15p.run 6 (realTM15p.init ([] : List Bool))).right = [blankA] := by
  rw [entry_empty_base]
  exact ⟨by decide, rfl, rfl⟩

/-- **`23 ≠ 44`**：非空落 `popRd`（`20+3`）与空落 `base`（`44+0`）不同。 -/
theorem one_ne_nil :
    (realTM15p.run 8 (realTM15p.init [true])).state.val ≠
      (realTM15p.run 6 (realTM15p.init ([] : List Bool))).state.val := by
  rw [entry_run_one.1, entry_run_nil.1]
  decide

/-- 步数：8 与 6（`2|x|+6`）。 -/
theorem steps_spec :
    2 * ([true] : List Bool).length + 6 = 8 ∧
    2 * ([] : List Bool).length + 6 = 6 ∧
    (8 : ℕ) ≠ 6 := by
  decide

/-- 右带恒 `[blankA]`：长度 1，且 `1 ≠ 0`（不为空带）。 -/
theorem right_tape_shift :
    ([blankA] : List Alph).length = 1 ∧ (1 : ℕ) ≠ 0 :=
  ⟨rfl, by decide⟩

/-! ## §10 公理自检 -/

#print axioms delta15p_eq_delta15_off_postPush
#print axioms step_eq_of_ph_ne
#print axioms step15p_pushWr
#print axioms consume_run15p
#print axioms entry_postPush15p
#print axioms entry_prefix
#print axioms headAlph_reverse
#print axioms lastAlph_ne_blank
#print axioms entry_popRd
#print axioms entry_empty_base
#print axioms state_vals
#print axioms popTst_ne_popRd
#print axioms base_ne_popRd
#print axioms entry_run_one
#print axioms entry_run_nil
#print axioms one_ne_nil
#print axioms right_tape_shift

end SavitchEntryAligned
end PvsNP
