/-
# L11e · `enc13`：`Fin 108` 的相位形状编码（正确性桥的地基）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 交付

1. `K13` + `enc13`：与 `enc8` 逐字同构，相位抬到 `Ph13`（`p11 (p10 …)` 与 `p11 postPush`
   分开匹配；`bkShift` / `bkJoin` 落默认 arm）。`pushRd` 与 `pushWr` 同形（卡指定）。
2. 7 条形状定理（全部 `rfl`）：`pushWr / pushRd / popTst / popRd / base / backOpen / mergeAll`。
3. `TM.init` 的像：`init_image_cons` / `init_image_nil`。
4. 数字：`init→0`、`pushRd→8`、`popTst→64`、`bkShift→100`、`bkJoin→104`，且 `8 ≠ 64`。
-/

import PvsNP.SavitchBackMerge
import PvsNP.SavitchEdgePlan

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchEnc13Shapes

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchAlternation
  SavitchFinalLoop SavitchEdgePlan SavitchPushExit SavitchDepth2 SavitchBackMerge

/-! ## §1 设计态 `K13` 与编码 `enc13` -/

/-- 设计层构型：进位符 + 相位 + 栈（左带）+ 草稿（右带）。 -/
structure K13 where
  carry : SG
  ph : Ph13
  stack : List SG
  scratch : List SG
  deriving DecidableEq, Repr

/-- **编码**：与 `enc8` 逐字同构，相位抬到 `Ph13`；`bkShift` / `bkJoin`（以及
`p11 (p10 …)` 里未单列的相位）落默认 arm `⟨st, 栈, 草稿头, 草稿尾⟩`。 -/
def enc13 (n : ℕ) (s : K13) : Cfg (Fin 108) Alph :=
  match s.ph with
  | .p11 (.p10 .pushWr) =>
      ⟨st13 (.p11 (.p10 .pushWr)) s.carry,
       s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | .p11 (.p10 .pushRd) =>
      ⟨st13 (.p11 (.p10 .pushRd)) s.carry,
       s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | .p11 (.p10 .readParent) =>
      ⟨st13 (.p11 (.p10 .readParent)) s.carry,
       (s.stack.take (parentAccOffset n)).map symOf,
       headSym (s.stack.drop (parentAccOffset n)),
       (s.stack.drop (parentAccOffset n + 1)).map symOf⟩
  | .p11 (.p10 .base) =>
      ⟨st13 (.p11 (.p10 .base)) s.carry,
       s.stack.map symOf, blankA, s.scratch.map symOf⟩
  | .p11 (.p10 .popTst) =>
      ⟨st13 (.p11 (.p10 .popTst)) s.carry,
       s.stack.tail.map symOf, headSym s.stack, s.scratch.map symOf⟩
  | .p11 (.p10 .popRd) =>
      ⟨st13 (.p11 (.p10 .popRd)) s.carry,
       s.stack.tail.map symOf, headSym s.stack, s.scratch.map symOf⟩
  | .p11 (.p10 .popMv) =>
      ⟨st13 (.p11 (.p10 .popMv)) s.carry,
       s.stack.map symOf, blankA, s.scratch.map symOf⟩
  | .p11 (.p10 .mergeAll) | .p11 (.p10 .mergeAny) =>
      ⟨st13 s.ph s.carry,
       s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩
  | .p11 (.p10 .back) =>
      ⟨st13 (.p11 (.p10 .back)) s.carry,
       s.stack.map symOf, symOf s.carry, s.scratch.map symOf⟩
  | .p11 (.p10 .backOpen) =>
      ⟨st13 (.p11 (.p10 .backOpen)) s.carry,
       s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩
  | .p11 (.p10 .depthInc) | .p11 (.p10 .depthDec) =>
      ⟨st13 s.ph s.carry,
       s.scratch.map symOf, headSym s.stack, s.stack.tail.map symOf⟩
  | .p11 .postPush =>
      ⟨st13 (.p11 .postPush) s.carry,
       s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩
  | _ =>
      ⟨st13 s.ph s.carry,
       s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩

/-! ## §2 七条形状定理（全部 `rfl`） -/

/-- `pushWr`：左 = 栈、头 = 进位符、右 = 草稿。 -/
theorem enc13_pushWr (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .pushWr), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .pushWr)) c,
       stk.map symOf, symOf c, scr.map symOf⟩ := rfl

/-- `pushRd`：与 `pushWr` 同形（卡指定）。 -/
theorem enc13_pushRd (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .pushRd), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .pushRd)) c,
       stk.map symOf, symOf c, scr.map symOf⟩ := rfl

/-- `popTst`：左 = 栈尾、头 = 栈顶、右 = 草稿（与 `popRd` 同形）。 -/
theorem enc13_popTst (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .popTst), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .popTst)) c,
       stk.tail.map symOf, headSym stk, scr.map symOf⟩ := rfl

/-- `popRd`：左 = 栈尾、头 = 栈顶、右 = 草稿。 -/
theorem enc13_popRd (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .popRd)) c,
       stk.tail.map symOf, headSym stk, scr.map symOf⟩ := rfl

/-- `base`：左 = 栈、头 = 空白、右 = 草稿。 -/
theorem enc13_base (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .base), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .base)) c,
       stk.map symOf, blankA, scr.map symOf⟩ := rfl

/-- `backOpen`：左 = 栈、头 = 草稿头、右 = 草稿尾。 -/
theorem enc13_backOpen (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .backOpen), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .backOpen)) c,
       stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-- `mergeAll`：左 = 栈、头 = 草稿头、右 = 草稿尾。 -/
theorem enc13_mergeAll (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .mergeAll), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .mergeAll)) c,
       stk.map symOf, headSym scr, scr.tail.map symOf⟩ := rfl

/-- 附带：`pushWr` 左带长度 = 栈长（数格子用）。 -/
theorem enc13_pushWr_left_length (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13 n ⟨c, .p11 (.p10 .pushWr), stk, scr⟩).left.length = stk.length := by
  simp [enc13]

/-! ## §3 `TM.init` 的像 -/

/-- `inp` 回代：`symOf (sgOf (inp b)) = inp b`。 -/
theorem symOf_sgOf_inp (b : Bool) :
    symOf (sgOf (realTM13.inp b)) = realTM13.inp b := by
  cases b <;> rfl

/-- `scratch.map symOf` 还原成 `bs.map inp`。 -/
theorem map_symOf_sgOf_inp (bs : List Bool) :
    bs.map (fun b => symOf (sgOf (realTM13.inp b))) = bs.map realTM13.inp := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [symOf_sgOf_inp, ih]

/-- **验收 1a**：`init (b :: bs)` 的像 = 默认 arm 的形状。

（卡片原文写 `bs.map …`，与 `TM.init` 的逐字定义不符：`init (b :: bs)` 的头是 `inp b`，
故 `scratch` 必须从 `b` 起——实测以 `(b :: bs).map …` 为准。） -/
theorem init_image_cons (n : ℕ) (b : Bool) (bs : List Bool) :
    realTM13.init (b :: bs) =
      enc13 n ⟨SG.bl, .p11 (.p10 .init), [],
        (b :: bs).map (fun b => sgOf (realTM13.inp b))⟩ := by
  rw [show realTM13.init (b :: bs)
        = (⟨st13 (.p11 (.p10 .init)) SG.bl, [], realTM13.inp b,
            bs.map realTM13.inp⟩ : Cfg (Fin 108) Alph) from rfl]
  cases bs with
  | nil =>
      simp [enc13, symOf_sgOf_inp]
  | cons c cs =>
      simp [enc13, symOf_sgOf_inp, List.map_map, map_symOf_sgOf_inp]

/-- **验收 1b**：`init []` 的像 = 空白头、空带。 -/
theorem init_image_nil (n : ℕ) :
    realTM13.init ([] : List Bool) =
      enc13 n ⟨SG.bl, .p11 (.p10 .init), [], []⟩ := rfl

/-! ## §4 数字（相位字面） -/

/-- `init` 相位字面 = 0。 -/
theorem num_init : (st13 (.p11 (.p10 .init)) SG.bl).val = 0 := rfl

/-- `pushRd` 相位字面 = 8。 -/
theorem num_pushRd : (st13 (.p11 (.p10 .pushRd)) SG.bl).val = 8 := rfl

/-- `popTst` 相位字面 = 64。 -/
theorem num_popTst : (st13 (.p11 (.p10 .popTst)) SG.bl).val = 64 := rfl

/-- `bkShift` 状态字 = 100（`25 * 4`）。 -/
theorem num_bkShift : (st13 .bkShift SG.bl).val = 100 := rfl

/-- `bkJoin` 状态字 = 104（`26 * 4`）。 -/
theorem num_bkJoin : (st13 .bkJoin SG.bl).val = 104 := rfl

/-- **至少一条 `≠`**：`pushRd`（8）与 `popTst`（64）是不同状态。 -/
theorem pushRd_ne_popTst :
    st13 (.p11 (.p10 .pushRd)) SG.bl ≠ st13 (.p11 (.p10 .popTst)) SG.bl := by
  decide

/-- 8 ≠ 64 的算术收尾（同一事实的数值版）。 -/
theorem eight_ne_sixtyfour : (8 : ℕ) ≠ 64 := by decide

/-! ## §5 公理表 -/

#print axioms enc13_pushWr
#print axioms enc13_pushRd
#print axioms enc13_popTst
#print axioms enc13_popRd
#print axioms enc13_base
#print axioms enc13_backOpen
#print axioms enc13_mergeAll
#print axioms init_image_cons
#print axioms init_image_nil
#print axioms num_init
#print axioms num_pushRd
#print axioms num_popTst
#print axioms num_bkShift
#print axioms num_bkJoin
#print axioms pushRd_ne_popTst

end SavitchEnc13Shapes
end PvsNP
