import PvsNP.EmitTailFix

/-!
# L7dq · 整机接回：`eTailSel` 接到段 A–D 之后，出口带面逐字等于 `emitFrame`

本文件只**新加**（老文件一字不改）：

* `emitTMFixed`：δ 换成 `eTailSelδ`（与 `emitδ` 只在 `eTail` 相位不同）的整机；
* `eTailSelδ_agree` / `step_agree_offtail` / `step_fixed_eq_sel`：三处「同 δ 即同步」的接口；
* `eFwdWrite_entry_run`：老段 A–D 恰 `11k+14` 步，落到 `eTail` 入口
  （**左带/头/右带与 `eTailSel_run` 的输入逐字一致**）；
* `emit_full_face_fixed`：`eTailSel` 从该入口再跑 `2k+4` 步，出口带面

      `start · cellm na · cellm nq' · cellm na' · hd · cellm nd · endCfg · cellm s · endSt`

  **逐字等于** `emitFrame k [na', nq', na] nd [] s []`（唯一验收）。

总账：段 A–D `11k+14` + 新尾段 `2k+4` = **`13k+18`** 步到 `eHome` 入口。
（若接老 `eHome_run` 段再收笔到 `eAcc`：出口左带
`(blk k s)ᴿ ++ [endCfg] ++ (cellm k nd)ᴿ ++ [hd] ++ (cellm k na')ᴿ ++ (cellm k nq')ᴿ ++ (cellm k na)ᴿ ++ [start]`，
`A` 长 `5k+6` ⇒ 再 `5k+8` 步，全机 `18k+26`；与本卡预写的 `17k+26` 不同——
老 `eHome` 段 `4k+8` 变 `5k+8`，不是只多的 `k`。本文件未形式化该 `eHome` 接续：
它需要尾段**配置级**出口（`eTailSel_run` 只给带面），超出本卡唯一验收。）

无 sorry / admit / 新公理。
-/

namespace PvsNP
namespace EmitTM

set_option maxHeartbeats 1000000

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (cellm)

/-! ## 1. 整机 δ：只在 `eTail` 相位与 `emitδ` 不同 -/

/-- `eTailSelδ` 与 `emitδ` 在**非 `eTail`** 相位上逐字相同。 -/
theorem eTailSelδ_agree (k s : ℕ) (q : ES) (g : Γ) (h : q.ph ≠ EPh.eTail) :
    eTailSelδ k s q g = emitδ k s q g := by
  obtain ⟨ph, c, b⟩ := q
  cases ph with
  | eTail => exact absurd rfl h
  | eBack => rfl
  | eBackWrite => rfl
  | eFwd => rfl
  | eFwdWrite => rfl
  | eHome => rfl
  | eAcc => rfl
  | eRej => rfl

/-- 整机：`emitTM` 的骨架 + `eTailSel` 的尾语义。 -/
def emitTMFixed (k s : ℕ) : TM ES Γ :=
  { emitTM k s with δ := eTailSelδ k s }

/-- 非 `eTail` 相位上，老机与新机单步相同。 -/
theorem step_agree_offtail (k s : ℕ) (c : Cfg ES Γ)
    (h : c.state.ph ≠ EPh.eTail) :
    (emitTM k s).step c = (emitTMFixed k s).step c := by
  have hδ := eTailSelδ_agree k s c.state c.head h
  simp only [TM.step, TM.halted, emitTMFixed, emitTM, hδ]
  by_cases hh : c.state = ⟨EPh.eAcc, 0, 0⟩ ∨ c.state = ⟨EPh.eRej, 0, 0⟩
  · simp [hh]
  · cases (emitδ k s c.state c.head).2.2 <;> simp [hh, TM.move]

/-- 新整机与尾段机 `eTailSel` 的单步处处相同（δ / 出口 / blank 全同）。 -/
theorem step_fixed_eq_sel (k s : ℕ) (c : Cfg ES Γ) :
    (emitTMFixed k s).step c = (eTailSel k s).step c := by
  simp only [TM.step, TM.halted, emitTMFixed, emitTM, eTailSel]
  by_cases hh : c.state = ⟨EPh.eAcc, 0, 0⟩ ∨ c.state = ⟨EPh.eRej, 0, 0⟩
  · simp [hh]
  · cases (eTailSelδ k s c.state c.head).2.2 <;> simp [hh, TM.move]

/-- 单步函数相同 ⇒ `n` 步结果相同。 -/
theorem run_eq_of_step_eq {M N : TM ES Γ} (h : ∀ c, M.step c = N.step c) :
    ∀ (n : ℕ) (c : Cfg ES Γ), M.run n c = N.run n c := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
      intro c
      show M.run n (M.step c) = N.run n (N.step c)
      rw [← h c]
      exact ih (M.step c)

/-- 尾段在**新整机**上也成立（与 `eTailSel_run` 同结论）。 -/
theorem eTailSel_run_fixed (k s na nq' na' nd : ℕ) :
    flat ((emitTMFixed k s).run (2 * k + 4)
      ⟨⟨EPh.eTail, 0, 0⟩,
        (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na'
          ++ [some V3Sym.hd]).reverse,
        (cellm k nd).headD none, (cellm k nd).tail⟩)
      = flat (PvsNP.Read3Emit.emitFrame k [na', nq', na] nd [] s []) := by
  rw [run_eq_of_step_eq (step_fixed_eq_sel k s), eTailSel_run]

/-! ## 2. 段 A–D 恰 `11k+14` 步，落到 `eTail` 入口（与尾段入口逐字一致） -/

/-- 老段 A–D：`3(k+1) + 1 + 3(k+1) + (5k+7) = 11k+14` 步，出口正是 `eTailSel_run` 的入口。 -/
theorem eFwdWrite_entry_run (k s na nq' na' nd : ℕ) :
    (emitTM k s).run (11 * k + 14) (entryCfg k na nq' na' nd)
      = ⟨⟨EPh.eTail, 0, 0⟩,
          (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na'
            ++ [some V3Sym.hd]).reverse,
          (cellm k nd).headD none, (cellm k nd).tail⟩ := by
  rw [show 11 * k + 14
        = (3 * (k + 1) + 1 + 3 * (k + 1)) + (5 * k + 7) from by omega,
    TM.run_add, eFwd_run, eFwdWrite_run]

/-! ## 3. 唯一验收：出口带面逐字等于 `emitFrame` -/

/-- **主定理**：段 A–D（`11k+14` 步）+ 新尾段 `eTailSel`（`2k+4` 步），
出口带面逐字等于 `emitFrame k [na', nq', na] nd [] s []`。 -/
theorem emit_full_face_fixed (k s na nq' na' nd : ℕ) :
    flat ((eTailSel k s).run (2 * k + 4)
      ((emitTM k s).run (11 * k + 14) (entryCfg k na nq' na' nd)))
      = flat (PvsNP.Read3Emit.emitFrame k [na', nq', na] nd [] s []) := by
  rw [eFwdWrite_entry_run, eTailSel_run]

#print axioms eTailSelδ_agree
#print axioms step_agree_offtail
#print axioms step_fixed_eq_sel
#print axioms run_eq_of_step_eq
#print axioms eTailSel_run_fixed
#print axioms eFwdWrite_entry_run
#print axioms emit_full_face_fixed

end EmitTM
end PvsNP
