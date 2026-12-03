/-
# L11v · `enc13b`：补 `postInc`/`postMerge` 两条显式 arm（计数器回到 `stack` 带）

本文件**只新建**，`enc13` 原文原样保留在 `SavitchEnc13Shapes`。零 `sorry`/`admit`/新 `axiom`。

依据（L11s 裁定）：计数器住在 **`stack` 带**（帧的 `c` 字段），`scratch` 只是草稿带。
`enc13` 里 `postInc`/`postMerge` 落默认 arm（`left = stack`、头记在 `scratch` 上）是机器侧标签
错位 → 本文件给这 **2 条 arm** 换成显式 arm `⟨st, scratch, head stack, stack.tail⟩`（与
`depthInc`/`depthDec` 同形），得 `enc13b`；其余 arm 逐字相同；δ 支 / 设计 `stepK` 均 0 条改动。

交付：`K13b`+`enc13b`；`enc13b_eq_enc13_elsewhere`；三步复验 `step_depthInc_postInc` /
`step_depthDec_back` / `step_postMerge_depthDec`（全部同带转发，无换带）；数字：修复后两相左带
长相等（旧 `enc13` 是 `1 vs 0`）、`enc13b` vs `enc13` 在 `postInc` 上左带 `0 vs 1`、`56 ≠ 68`。
-/

import PvsNP.SavitchBandVerdict
import PvsNP.SavitchEnc13Shapes
import PvsNP.SavitchDepthAlign

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchEnc13b

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchAlternation
  SavitchFinalLoop SavitchEdgePlan SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchEnc13Shapes SavitchDepthAlign SavitchClearStackAlign SavitchDriverBackFix

/-! ## §1 设计态 `K13b` 与编码 `enc13b`（`enc13` 逐字 + 两条显式 arm） -/
/-- 设计层构型：进位符 + 相位 + 栈（左带）+ 草稿（右带）。（与 `K13` 同形，独立定义。） -/
structure K13b where
  carry : SG
  ph : Ph13
  stack : List SG
  scratch : List SG
  deriving DecidableEq, Repr

/-- **编码**：`enc13` 逐字复制；仅 `postInc`/`postMerge` 两相由默认 arm 改成显式 arm
（`left = scratch`、头 = `stack` 顶、右 = `stack` 尾 —— 计数器在 **`stack`** 带）。 -/
def enc13b (n : ℕ) (s : K13b) : Cfg (Fin 108) Alph :=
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
  | .p11 (.p10 .postInc) =>
      ⟨st13 (.p11 (.p10 .postInc)) s.carry,
       s.scratch.map symOf, headSym s.stack, s.stack.tail.map symOf⟩
  | .p11 (.p10 .postMerge) =>
      ⟨st13 (.p11 (.p10 .postMerge)) s.carry,
       s.scratch.map symOf, headSym s.stack, s.stack.tail.map symOf⟩
  | .p11 .postPush =>
      ⟨st13 (.p11 .postPush) s.carry,
       s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩
  | _ =>
      ⟨st13 s.ph s.carry,
       s.stack.map symOf, headSym s.scratch, s.scratch.tail.map symOf⟩

/-! ## §2 验收 1：除两相外 `enc13b = enc13` -/
/-- **验收 1**：除 `postInc`/`postMerge` 两相外，`enc13b` 与 `enc13` 逐字相同。 -/
theorem enc13b_eq_enc13_elsewhere (n : ℕ) (c : SG) (stk scr : List SG) (ph : Ph13)
    (h1 : ph ≠ .p11 (.p10 .postInc)) (h2 : ph ≠ .p11 (.p10 .postMerge)) :
    enc13b n ⟨c, ph, stk, scr⟩ = enc13 n ⟨c, ph, stk, scr⟩ := by
  cases ph with
  | p11 p =>
      cases p with
      | p10 p10 => cases p10 <;> simp_all [enc13b, enc13]
      | postPush => simp [enc13b, enc13]
  | bkShift => simp [enc13b, enc13]
  | bkJoin => simp [enc13b, enc13]

/-- 两相形状（`rfl`）：`postInc` 显式 arm —— 左 = 草稿、头 = 栈顶、右 = 栈尾。 -/
theorem enc13b_postInc (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .postInc), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .postInc)) c,
       scr.map symOf, headSym stk, stk.tail.map symOf⟩ := rfl

/-- 两相形状（`rfl`）：`postMerge` 显式 arm —— 同 `postInc`（同 `depthDec`）。 -/
theorem enc13b_postMerge (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .postMerge), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .postMerge)) c,
       scr.map symOf, headSym stk, stk.tail.map symOf⟩ := rfl

theorem enc13b_depthInc (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .depthInc), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .depthInc)) c,
       scr.map symOf, headSym stk, stk.tail.map symOf⟩ := rfl

theorem enc13b_depthDec (n : ℕ) (c : SG) (stk scr : List SG) :
    (enc13b n ⟨c, .p11 (.p10 .depthDec), stk, scr⟩ : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .depthDec)) c,
       scr.map symOf, headSym stk, stk.tail.map symOf⟩ := rfl

/-! ## §3 验收 2：三步复验（`enc13b` 内部同带转发，零换带） -/
/-- **步 1** ✅：`depthInc(读 z0) → postInc`。左带 = `scr` 前后不变（无换带）。 -/
theorem step_depthInc_postInc (n : ℕ) (c : SG) (stk scr : List SG)
    (h : headSym stk = symOf SG.z0) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .depthInc), stk, scr⟩) =
      enc13b n ⟨SG.z1, .p11 (.p10 .postInc), SG.z1 :: stk.tail, scr⟩ := by
  rw [enc13b_eq_enc13_elsewhere n c stk scr _ (by decide) (by decide), enc13_depthInc,
    enc13b_postInc]
  show realTM15.step
      (⟨st13 (.p11 (.p10 .depthInc)) c, scr.map symOf, headSym stk,
        stk.tail.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [h, step_depthInc_z0]
  rfl

/-- **步 2** ✅：`depthDec(读 z1) → back`（`back` arm 与 `enc13` 逐字相同）。 -/
theorem step_depthDec_back (n : ℕ) (c : SG) (stk scr : List SG)
    (h : headSym stk = symOf SG.z1) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .depthDec), stk, scr⟩) =
      enc13b n ⟨SG.z1, .p11 (.p10 .back), scr, stk.tail⟩ := by
  rw [enc13b_eq_enc13_elsewhere n c stk scr _ (by decide) (by decide),
    enc13b_eq_enc13_elsewhere n SG.z1 scr stk.tail _ (by decide) (by decide),
    enc13_depthDec, enc13_back]
  show realTM15.step
      (⟨st13 (.p11 (.p10 .depthDec)) c, scr.map symOf, headSym stk,
        stk.tail.map symOf⟩ : Cfg (Fin 108) Alph) = _
  rw [h, step_depthDec_z1]

/-- **步 3** ✅：`postMerge → depthDec`。带面一格不动、参数 `(stk, scr)` 原样（无换带）。 -/
theorem step_postMerge_depthDec (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM15.step (enc13b n ⟨c, .p11 (.p10 .postMerge), stk, scr⟩) =
      enc13b n ⟨c, .p11 (.p10 .depthDec), stk, scr⟩ := by
  rw [enc13b_postMerge, enc13b_depthDec, SavitchDepthAlign.step_postMerge]

/-! ## §4 数字（`≠` + 修复前后对比） -/
/-- **修复后两相左带长度相等**（实例 `n=4,c=bl`，`decide`；旧 `enc13` 是 `1 vs 0`）。 -/
theorem enc13b_bands_equal :
    (enc13b 4 ⟨SG.bl, .p11 (.p10 .depthInc), [], [SG.z1]⟩).left.length =
      (enc13b 4 ⟨SG.bl, .p11 (.p10 .postInc), [], [SG.z1]⟩).left.length := by
  decide

/-- 同一实例逐边读出（任意 `n`/进位符）：`depthInc` 与 `postInc` 左带均 **1**（修复后无差）。 -/
theorem enc13b_band_witness (n : ℕ) (c : SG) :
    (enc13b n ⟨c, .p11 (.p10 .depthInc), [], [SG.z1]⟩).left.length = 1 ∧
    (enc13b n ⟨c, .p11 (.p10 .postInc), [], [SG.z1]⟩).left.length = 1 :=
  ⟨rfl, rfl⟩

/-- **`enc13b` vs `enc13` 在 `postInc` 上的具体差异**：`([z0], [])` 下左带长 `enc13b = 0`、
`enc13 = 1`（旧默认 arm 把 `stack` 当左带，修复后左带是 `scratch`）。 -/
theorem enc13b_vs_enc13_postInc_gap (n : ℕ) (c : SG) :
    (enc13b n ⟨c, .p11 (.p10 .postInc), [SG.z0], []⟩).left.length = 0 ∧
    (enc13 n ⟨c, .p11 (.p10 .postInc), [SG.z0], []⟩).left.length = 1 :=
  ⟨rfl, rfl⟩

/-- **头格也换边**：`enc13b` 的 `postInc` 头 = `symOf z0`（在 `stack` 顶），`enc13` 的头 = 空白。 -/
theorem enc13b_vs_enc13_postInc_head (n : ℕ) (c : SG) :
    (enc13b n ⟨c, .p11 (.p10 .postInc), [SG.z0], []⟩).head = symOf SG.z0 ∧
    (enc13 n ⟨c, .p11 (.p10 .postInc), [SG.z0], []⟩).head = blankA :=
  ⟨rfl, rfl⟩

/-- **保留 `56 ≠ 68`**：`depthInc` 与 `postInc` 是不同状态字（相位部分）。 -/
theorem fiftySix_ne_sixtyEight : (56 : ℕ) ≠ 68 := by decide

/-- 状态层版：`st13 depthInc c ≠ st13 postInc c'`（任一进位符）。 -/
theorem depthInc_ne_postInc_state {c c' : SG} :
    st13 (.p11 (.p10 .depthInc)) c ≠ st13 (.p11 (.p10 .postInc)) c' := by
  intro h
  have hv := congrArg Fin.val h
  rw [SavitchBandVerdict.st13_depthInc_val, SavitchBandVerdict.st13_postInc_val] at hv
  have h1 := carryIdx_lt c; have h2 := carryIdx_lt c'
  omega

-- 数值读数（`#eval`，与 §4 定理一致）:
#eval (enc13b 4 ⟨SG.bl, .p11 (.p10 .depthInc), [], [SG.z1]⟩).left.length
#eval (enc13b 4 ⟨SG.bl, .p11 (.p10 .postInc), [], [SG.z1]⟩).left.length
#eval (enc13 4 ⟨SG.bl, .p11 (.p10 .postInc), [SG.z0], []⟩).left.length
#eval (enc13b 4 ⟨SG.bl, .p11 (.p10 .postInc), [SG.z0], []⟩).left.length

/-! ## §5 公理表 -/
#print axioms enc13b_eq_enc13_elsewhere
#print axioms enc13b_postInc
#print axioms enc13b_postMerge
#print axioms enc13b_depthInc
#print axioms enc13b_depthDec
#print axioms step_depthInc_postInc
#print axioms step_depthDec_back
#print axioms step_postMerge_depthDec
#print axioms enc13b_bands_equal
#print axioms enc13b_band_witness
#print axioms enc13b_vs_enc13_postInc_gap
#print axioms enc13b_vs_enc13_postInc_head
#print axioms fiftySix_ne_sixtyEight
#print axioms depthInc_ne_postInc_state

end SavitchEnc13b
end PvsNP
