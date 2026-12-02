import PvsNP.EmitRotate
import PvsNP.EmitAccReach
import PvsNP.UniversalLoop

/-!
# L7er · 发带机端到端：真旋转把「编码 → 解释器」接成一条

三块料（都已在库里）：

1. 编码机：`EmitTM.emit_acc_run` —— `18k+26` 步落 `eAcc`，出口带面逐字 = `emitFrame`；
2. 真旋转：`EmitRotate.rotPass` / `rotPass_iter` —— δ 里**没有内容参数**
   （`rotate_state_indep`），单趟 `2|V|+1`，`m` 趟 `m(2|V|+1)`；
3. 解释器：`UniversalLoop.universal_run_entry` —— 从空左带帧一条 `TM.run (12k+36)`。

本文件交：

* `rot3P / rot3Q / rot3V / rot3Target`：`start` 后 3 块（`3(k+1)` 符号）与尾帧的
  显式布局（`rot3Q k nd s` 就是解释器入口 `R0 k nd s`）；
* `rotPow_append_length`：**任意内容** `P Q`，`rotPow |P| (P ++ Q) = Q ++ P`；
* `rotate3_run`：`3(k+1)` 趟真旋转，步数闭式 `3(k+1)·(2N+1)`（`N = 5(k+1)+3`），
  出口状态/左带/读头全给；
* `rotate3_face`：出口带面**逐字** `start :: (rot3Q ++ rot3P) ++ [none]`；
* `rotate3_lands`：该带面 = 解释器入口带面 ++ 三块 ++ 一格空白记账
  ⇒ 「三块搬到 `endSt` 后」；`emit_then_interp` 把编码机面与旋转落地焊成一条；
* `end_to_end_steps`：`18k+26`（编码）+ `3(k+1)(2N+1)`（旋转）+ `12k+36`（解释器）
  = `30k²+111k+113`；再加 1 步把读头从 `[]/start` 挪到 `[start]/V.head`（旋转机入口）
  即 `30k²+111k+114`。

诚实记账：旋转机出口右带尾部多一格 `none`（`rotPass_iter` 的既有记账，与
`EmitRotate` 注释一致），故「解释器入口面」是出口面的**前缀**，尾部 `rot3P ++ [none]`
是刚搬走的三块——正是第 3 条说的「清尾部」对象。无 sorry / admit / 新公理。
-/

namespace PvsNP
namespace EmitUniversalEnd

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (cellm)
open PvsNP.EmitRotate (RPh RSt rotPass rotPow rotL1 rotPass_iter st)

set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev G : Type := Option V3Sym

/-! ## 1. 布局 -/

/-- `start` 后要搬走的三块（`3(k+1)` 个符号）。 -/
def rot3P (k na nq' na' : ℕ) : List G :=
  cellm k na ++ cellm k nq' ++ cellm k na'

/-- 三块之后的尾帧：`hd · cellm nd · endCfg · cellm s · endSt`（`rot3Q k nd s = R0 k nd s`）。 -/
def rot3Q (k nd s : ℕ) : List G :=
  some V3Sym.hd :: (cellm k nd ++ (some V3Sym.endCfg :: (cellm k s ++ [some V3Sym.endSt])))

/-- 旋转区域 `V`（内容无关：全由长度/位置决定）。 -/
def rot3V (k na nq' na' nd s : ℕ) : List G := rot3P k na nq' na' ++ rot3Q k nd s

/-- 目标：三块搬到 `endSt` 之后。 -/
def rot3Target (k na nq' na' nd s : ℕ) : List G := rot3Q k nd s ++ rot3P k na nq' na'

/-- `cellm` 长度（自备，免 namespace 歧义）。 -/
theorem rot_cellm_len (k n : ℕ) : (cellm k n).length = k + 1 := by
  rw [PvsNP.Read3Fixed.cellm, List.length_map, PvsNP.TapeV3.cell_length]

/-- 区域长度 `N = 5(k+1)+3`。 -/
theorem rot3V_length (k na nq' na' nd s : ℕ) :
    (rot3V k na nq' na' nd s).length = 5 * (k + 1) + 3 := by
  simp [rot3V, rot3P, rot3Q, rot_cellm_len]
  ring

/-- 三块长度 `3(k+1)`。 -/
theorem rot3P_length (k na nq' na' : ℕ) :
    (rot3P k na nq' na').length = 3 * (k + 1) := by
  simp [rot3P, rot_cellm_len]
  ring

/-- 尾帧长度 `2(k+1)+3`。 -/
theorem rot3Q_length (k nd s : ℕ) : (rot3Q k nd s).length = 2 * (k + 1) + 3 := by
  simp [rot3Q, rot_cellm_len]
  ring

/-! ## 2. `rotPow`：任意内容的前缀左移（`rotPow |P| (P ++ Q) = Q ++ P`） -/

/-- 一步右移首元素，等价于整表左移一格。 -/
theorem rotPow_succ_cons (n : ℕ) (x : G) (W : List G) :
    rotPow (n + 1) (x :: W) = rotPow n (W ++ [x]) := by
  induction n with
  | zero => simp [rotPow, rotL1]
  | succ n ih =>
      show rotL1 (rotPow (n + 1) (x :: W)) = rotL1 (rotPow n (W ++ [x]))
      rw [ih]

/-- **内容无关**：对任意 `P Q`，`|P|` 趟左旋把前缀 `P` 搬到尾部。 -/
theorem rotPow_append_length (P Q : List G) :
    rotPow P.length (P ++ Q) = Q ++ P := by
  induction P generalizing Q with
  | nil => simp [rotPow]
  | cons p ps ih =>
      rw [List.length_cons, show (p :: ps) ++ Q = p :: (ps ++ Q) from rfl,
        rotPow_succ_cons, List.append_assoc, ih, List.append_assoc]
      rfl

/-! ## 3. 区域无空白、无 `start`（真旋转的两条前提） -/

theorem rot_cellm_ne_none (k n : ℕ) : ∀ x ∈ cellm k n, x ≠ none := by
  intro x hx
  simp only [PvsNP.Read3Fixed.cellm, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  intro h; cases h

theorem rot3V_ne_none (k na nq' na' nd s : ℕ) :
    ∀ x ∈ rot3V k na nq' na' nd s, x ≠ none := by
  intro x hx
  change x ∈ rot3P k na nq' na' ++ rot3Q k nd s at hx
  rcases List.mem_append.mp hx with hP | hQ
  · change x ∈ cellm k na ++ cellm k nq' ++ cellm k na' at hP
    rcases List.mem_append.mp hP with hAB | hC
    · rcases List.mem_append.mp hAB with hA | hB
      · exact rot_cellm_ne_none k na x hA
      · exact rot_cellm_ne_none k nq' x hB
    · exact rot_cellm_ne_none k na' x hC
  · change x ∈ some V3Sym.hd ::
        (cellm k nd ++ (some V3Sym.endCfg :: (cellm k s ++ [some V3Sym.endSt]))) at hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · intro hh; cases hh
    · rcases List.mem_append.mp hQ with hD | hE
      · exact rot_cellm_ne_none k nd x hD
      · rcases List.mem_cons.mp hE with rfl | hF
        · intro hh; cases hh
        · rcases List.mem_append.mp hF with hFs | hG
          · exact rot_cellm_ne_none k s x hFs
          · rw [List.mem_singleton] at hG
            rw [hG]; intro hh; cases hh

theorem rot3V_ne_start (k na nq' na' nd s : ℕ) :
    ∀ x ∈ rot3V k na nq' na' nd s, x ≠ some V3Sym.start := by
  intro x hx
  change x ∈ rot3P k na nq' na' ++ rot3Q k nd s at hx
  rcases List.mem_append.mp hx with hP | hQ
  · change x ∈ cellm k na ++ cellm k nq' ++ cellm k na' at hP
    rcases List.mem_append.mp hP with hAB | hC
    · rcases List.mem_append.mp hAB with hA | hB
      · exact PvsNP.EmitTM.cellm_ne_start k na x hA
      · exact PvsNP.EmitTM.cellm_ne_start k nq' x hB
    · exact PvsNP.EmitTM.cellm_ne_start k na' x hC
  · change x ∈ some V3Sym.hd ::
        (cellm k nd ++ (some V3Sym.endCfg :: (cellm k s ++ [some V3Sym.endSt]))) at hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact PvsNP.EmitTM.some_ne_start_of V3Sym.hd (by intro hh; cases hh)
    · rcases List.mem_append.mp hQ with hD | hE
      · exact PvsNP.EmitTM.cellm_ne_start k nd x hD
      · rcases List.mem_cons.mp hE with rfl | hF
        · exact PvsNP.EmitTM.some_ne_start_of V3Sym.endCfg (by intro hh; cases hh)
        · rcases List.mem_append.mp hF with hFs | hG
          · exact PvsNP.EmitTM.cellm_ne_start k s x hFs
          · rw [List.mem_singleton] at hG
            rw [hG]
            exact PvsNP.EmitTM.some_ne_start_of V3Sym.endSt (by intro hh; cases hh)

/-! ## 4. 三块旋转：步数闭式 + 出口全给 -/

/-- **`rotate3_run`**：`3(k+1)` 趟真旋转（`rotPass`，转移表无内容参数），
步数 `3(k+1)·(2N+1)`（`N = 5(k+1)+3`），出口状态/左带/读头/右带全给。 -/
theorem rotate3_run (k na nq' na' nd s : ℕ) :
    rotPass.run (3 * (k + 1) * (2 * (5 * (k + 1) + 3) + 1))
        ⟨⟨RPh.capt, 0, none⟩, [st], (rot3V k na nq' na' nd s).headD none,
          (rot3V k na nq' na' nd s).tail ++ [none]⟩
      = ⟨⟨RPh.capt, 0, (rot3Target k na nq' na' nd s).headD none⟩, [st],
          (rot3Target k na nq' na' nd s).headD none,
          (rot3Target k na nq' na' nd s).tail ++ [none]⟩ := by
  have hVlen : (rot3V k na nq' na' nd s).length = 5 * (k + 1) + 3 :=
    rot3V_length k na nq' na' nd s
  have hsteps : 3 * (k + 1) * (2 * (5 * (k + 1) + 3) + 1)
      = (3 * k + 2 + 1) * (2 * (rot3V k na nq' na' nd s).length + 1) := by
    rw [hVlen]; ring
  have h2 : 2 ≤ (rot3V k na nq' na' nd s).length := by rw [hVlen]; omega
  rw [hsteps,
    rotPass_iter (3 * k + 2) (rot3V k na nq' na' nd s) none h2
      (rot3V_ne_none k na nq' na' nd s) (rot3V_ne_start k na nq' na' nd s)]
  have hidx : 3 * k + 2 + 1 = (rot3P k na nq' na').length := by
    rw [rot3P_length]; ring
  rw [hidx,
    show rot3V k na nq' na' nd s = rot3P k na nq' na' ++ rot3Q k nd s from rfl,
    rotPow_append_length]
  rfl

/-- **`rotate3_face`（验收）**：出口带面逐字 `start :: (rot3Q ++ rot3P) ++ [none]`。 -/
theorem rotate3_face (k na nq' na' nd s : ℕ) :
    flat (rotPass.run (3 * (k + 1) * (2 * (5 * (k + 1) + 3) + 1))
        ⟨⟨RPh.capt, 0, none⟩, [st], (rot3V k na nq' na' nd s).headD none,
          (rot3V k na nq' na' nd s).tail ++ [none]⟩)
      = some V3Sym.start :: (rot3Target k na nq' na' nd s ++ [none]) := by
  rw [rotate3_run]
  have htarget : rot3Target k na nq' na' nd s
      = (rot3Target k na nq' na' nd s).headD none
        :: (rot3Target k na nq' na' nd s).tail := by
    simp [rot3Target, rot3Q]
  simp only [flat, List.reverse_singleton, List.singleton_append]
  conv_rhs => rw [htarget]
  simp [List.cons_append, st]

/-! ## 5. 解释器入口面 = `start :: rot3Q`（`rot3Q = R0`） -/

theorem rot3Q_eq_R0 (k nd s : ℕ) : rot3Q k nd s = StepV2RunGeneral.R0 k nd s := by
  rw [PvsNP.UniversalLoop.R0_tail]
  rfl

/-- 解释器入口（`rew1` 起点）带面逐字 `start :: rot3Q k nd s`。 -/
theorem interp_face_eq (k nd s : ℕ) :
    flat (⟨PvsNP.StepTMV2.runSt PvsNP.StepTMV2.Ph.rew1 RewindV3TM.St.go,
        [], some V3Sym.start, StepV2RunGeneral.R0 k nd s⟩ :
        Cfg (PvsNP.StepTMV2.St (PvsNP.StepTMV2General.stepV2 k nd s))
          (Option V3Sym))
      = some V3Sym.start :: rot3Q k nd s := by
  rw [PvsNP.UniversalLoop.interpEntry_flat, rot3Q_eq_R0, PvsNP.UniversalLoop.R0_tail]

/-! ## 6. 端到端 -/

/-- 编码机出口面 = `start :: 三块 ++ 尾帧`（`emit_acc_run` 的 `18k+26` 步）。 -/
theorem emit_out_face (k na nq' na' nd s : ℕ) :
    flat ((PvsNP.EmitTM.emitTM k s).run (5 * k + 8)
        ((PvsNP.EmitTM.eTailSel k s).run (2 * k + 4)
          ((PvsNP.EmitTM.emitTM k s).run (11 * k + 14)
            (PvsNP.EmitTM.entryCfg k na nq' na' nd))))
      = some V3Sym.start :: rot3V k na nq' na' nd s := by
  rw [PvsNP.EmitTM.emit_acc_face, PvsNP.UniversalLoop.flat_emitFrame_three]
  rfl

/-- **`rotate3_lands`**：旋转后带面 = 解释器入口面 ++ 三块 ++ 一格空白。
⇒ 前 `1 + |rot3Q|` 格逐字就是解释器入口（三块已在 `endSt` 之后）。 -/
theorem rotate3_lands (k na nq' na' nd s : ℕ) :
    flat (rotPass.run (3 * (k + 1) * (2 * (5 * (k + 1) + 3) + 1))
        ⟨⟨RPh.capt, 0, none⟩, [st], (rot3V k na nq' na' nd s).headD none,
          (rot3V k na nq' na' nd s).tail ++ [none]⟩)
      = flat (⟨PvsNP.StepTMV2.runSt PvsNP.StepTMV2.Ph.rew1 RewindV3TM.St.go,
          [], some V3Sym.start, StepV2RunGeneral.R0 k nd s⟩ :
          Cfg (PvsNP.StepTMV2.St (PvsNP.StepTMV2General.stepV2 k nd s))
            (Option V3Sym))
        ++ (rot3P k na nq' na' ++ [none]) := by
  rw [rotate3_face, interp_face_eq]
  simp only [rot3Target, List.append_assoc, List.cons_append]

/-- **`emit_then_interp`**：编码机 `18k+26` 步的面 + 旋转 `3(k+1)(2N+1)` 步的落地，
焊成一条（编码机 → 真旋转 → 解释器入口前缀）。 -/
theorem emit_then_interp (k na nq' na' nd s : ℕ) :
    flat ((PvsNP.EmitTM.emitTM k s).run (5 * k + 8)
        ((PvsNP.EmitTM.eTailSel k s).run (2 * k + 4)
          ((PvsNP.EmitTM.emitTM k s).run (11 * k + 14)
            (PvsNP.EmitTM.entryCfg k na nq' na' nd))))
        = some V3Sym.start :: rot3V k na nq' na' nd s
    ∧ flat (rotPass.run (3 * (k + 1) * (2 * (5 * (k + 1) + 3) + 1))
        ⟨⟨RPh.capt, 0, none⟩, [st], (rot3V k na nq' na' nd s).headD none,
          (rot3V k na nq' na' nd s).tail ++ [none]⟩)
        = flat (⟨PvsNP.StepTMV2.runSt PvsNP.StepTMV2.Ph.rew1 RewindV3TM.St.go,
            [], some V3Sym.start, StepV2RunGeneral.R0 k nd s⟩ :
            Cfg (PvsNP.StepTMV2.St (PvsNP.StepTMV2General.stepV2 k nd s))
              (Option V3Sym))
          ++ (rot3P k na nq' na' ++ [none]) :=
  ⟨emit_out_face k na nq' na' nd s, rotate3_lands k na nq' na' nd s⟩

/-- **总步数**：`18k+26`（编码）+ `3(k+1)(2N+1)`（旋转）+ `12k+36`（解释器）
= `30k²+111k+113`（`N = 5(k+1)+3`，故旋转 = `3(k+1)(10k+17)`）。 -/
theorem end_to_end_steps (k : ℕ) :
    (5 * k + 8) + (2 * k + 4) + (11 * k + 14)
        + 3 * (k + 1) * (2 * (5 * (k + 1) + 3) + 1) + (12 * k + 36)
      = 30 * k ^ 2 + 111 * k + 113 := by
  ring

/-- 再加 1 步（读头从 `[]/start` 挪到 `[start]/V.head`，即 `rotPass` 的 `capt` 入口）。 -/
theorem end_to_end_steps_with_cursor (k : ℕ) :
    (5 * k + 8) + (2 * k + 4) + (11 * k + 14) + 1
        + 3 * (k + 1) * (2 * (5 * (k + 1) + 3) + 1) + (12 * k + 36)
      = 30 * k ^ 2 + 111 * k + 114 := by
  ring

#print axioms rot3V_length
#print axioms rot3P_length
#print axioms rotPow_succ_cons
#print axioms rotPow_append_length
#print axioms rot3V_ne_none
#print axioms rot3V_ne_start
#print axioms rotate3_run
#print axioms rotate3_face
#print axioms rot3Q_eq_R0
#print axioms interp_face_eq
#print axioms emit_out_face
#print axioms rotate3_lands
#print axioms emit_then_interp
#print axioms end_to_end_steps
#print axioms end_to_end_steps_with_cursor

end EmitUniversalEnd
end PvsNP
