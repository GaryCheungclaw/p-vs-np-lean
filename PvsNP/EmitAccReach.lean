import PvsNP.EmitFullFixed

/-!
# L7dt · 全机贯通：`eTailSel` 配置级出口 → `eHome` → `eAcc`

`87557fc` 的 `eTailSel_run` 只给**带面**，`eHome` 接不上。本文件把尾段的结论升级为
**配置级**（完整 `Cfg`，含状态与读头），于是能直接喂给老 `eHome_run`：

* `eTailIn` / `eTailInit`：尾段入口左带，及其「去掉末尾 `start`」的形态；
* `accT` / `accA`：尾段出口左带（`accT = accA ++ [start]`）；
* `eTailSel_run_cfg`：`2k+4` 步后的完整配置（落 `eHome`）；
* `eHome_reach`：接老 `eHome_run`，再 `5k+8` 步落 `eAcc`；
* `emit_acc_run`：全机一条定理，段 A–D `11k+14` + 尾段 `2k+4` + `eHome` `5k+8`
  = **`18k+26`** 步落 `eAcc`；
* `emit_acc_face`：出口带面逐字等于 `emitFrame k [na', nq', na] nd [] s []`。

无 sorry / admit / 新公理。
-/

namespace PvsNP
namespace EmitTM

set_option maxHeartbeats 1000000

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (cellm)

/-! ## 0. 尾段入口左带及其拆分 -/

/-- 尾段输入左带（与 `eTailSel_run` 的入口逐字一致）。 -/
def eTailIn (k na nq' na' : ℕ) : List Γ :=
  (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na'
    ++ [some V3Sym.hd]).reverse

/-- 尾段入口左带去掉末尾 `start`。 -/
def eTailInit (k na nq' na' : ℕ) : List Γ :=
  some V3Sym.hd :: (cellm k na').reverse ++ (cellm k nq').reverse
    ++ (cellm k na).reverse

theorem eTailIn_eq (k na nq' na' : ℕ) :
    eTailIn k na nq' na' = eTailInit k na nq' na' ++ [some V3Sym.start] := by
  simp [eTailIn, eTailInit, List.reverse_append, List.reverse_cons,
    List.append_assoc]

/-! ## 1. 尾段出口左带（`accT = accA ++ [start]`） -/

/-- 尾段出口左带：`eHome` 从它左走（末尾是 `start`）。 -/
def accT (k s na nq' na' nd : ℕ) : List Γ :=
  (cellm k s).reverse.tail ++ ([some V3Sym.endCfg]
    ++ ((cellm k nd).reverse ++ eTailIn k na nq' na'))

/-- 尾段出口左带去掉末尾 `start`。 -/
def accA (k s na nq' na' nd : ℕ) : List Γ :=
  (cellm k s).reverse.tail ++ ([some V3Sym.endCfg]
    ++ ((cellm k nd).reverse ++ eTailInit k na nq' na'))

theorem accT_eq (k s na nq' na' nd : ℕ) :
    accT k s na nq' na' nd = accA k s na nq' na' nd ++ [some V3Sym.start] := by
  simp [accT, accA, eTailIn_eq, List.append_assoc]

/-! ## 2. 尾段：配置级出口（重跑一遍尾段证明，接受代价） -/

theorem eTailSel_run_cfg (k s na nq' na' nd : ℕ) :
    (eTailSel k s).run (2 * k + 4)
      ⟨⟨EPh.eTail, 0, 0⟩, eTailIn k na nq' na',
        (cellm k nd).headD none, (cellm k nd).tail⟩
      = ⟨⟨EPh.eHome, 0, 0⟩, accT k s na nq' na' nd,
          ((cellm k s).reverse).headD none, [tailGet k s (k + 2)]⟩ := by
  have hcellne : (cellm k s).reverse ≠ [] := by
    intro h
    have h1 : (cellm k s).length = 0 := by
      rw [← List.length_reverse, h]
      rfl
    rw [cellm_len] at h1
    omega
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hcellne
  rw [show 2 * k + 4 = (k + 1) + ((k + 2) + 1) from by omega, TM.run_add, TM.run_add]
  rw [show k + 1 = (cellm k nd).length from by rw [cellm_len]]
  -- 第一段：右走 k+1 格越过 cellm nd
  rw [eTailSel_walk_aux k s 0 (cellm k nd) (eTailIn k na nq' na')
    (by rw [cellm_len]; omega)]
  have hst0 : (⟨EPh.eTail, 0 + (cellm k nd).length, 0⟩ : ES)
      = ⟨EPh.eTail, k + 1, 0⟩ := by
    rw [cellm_len]
    exact congrArg (fun n => (⟨EPh.eTail, n, 0⟩ : ES)) (Nat.zero_add (k + 1))
  rw [hst0]
  have hlenS : ((tailList k s).take (k + 2)).length = k + 2 := by
    rw [List.length_take, tailList_length]
    exact Nat.min_eq_left (by omega)
  -- 第二段：写 endCfg · cellm s（k+2 格）
  rw [show (eTailSel k s).run (k + 2)
        ⟨⟨EPh.eTail, k + 1, 0⟩, (cellm k nd).reverse ++ eTailIn k na nq' na', none, []⟩
      = (eTailSel k s).run ((tailList k s).take (k + 2)).length
          ⟨⟨EPh.eTail, k + 1, 0⟩,
            (cellm k nd).reverse ++ eTailIn k na nq' na', none, []⟩
      from congrArg (fun n => (eTailSel k s).run n
        ⟨⟨EPh.eTail, k + 1, 0⟩,
          (cellm k nd).reverse ++ eTailIn k na nq' na', none, []⟩) hlenS.symm]
  rw [eTailSel_write_aux k s 0 ((tailList k s).take (k + 2))
    ((cellm k nd).reverse ++ eTailIn k na nq' na') none [] (by simp)]
  have hro : rightOf (none :: ([] : List Γ)) ((tailList k s).take (k + 2)).length
      = (none, []) := by
    rw [hlenS, rightOf_eq_drop,
      List.drop_eq_nil_of_le (by simp : (none :: ([] : List Γ)).length ≤ k + 2)]
    rfl
  rw [show (⟨EPh.eTail, k + 1 + 0 + ((tailList k s).take (k + 2)).length, 0⟩ : ES)
        = ⟨EPh.eTail, 2 * k + 3, 0⟩ from by
      rw [hlenS]
      exact congrArg (fun n => (⟨EPh.eTail, n, 0⟩ : ES)) (by omega)]
  rw [show (rightOf (none :: ([] : List Γ)) ((tailList k s).take (k + 2)).length).1
        = none from by rw [hro],
      show (rightOf (none :: ([] : List Γ)) ((tailList k s).take (k + 2)).length).2
        = [] from by rw [hro]]
  -- 第三段：写末格 endSt 左移收笔，转 eHome
  rw [show (eTailSel k s).run 1
        ⟨⟨EPh.eTail, 2 * k + 3, 0⟩,
          ((tailList k s).take (k + 2)).reverse
            ++ ((cellm k nd).reverse ++ eTailIn k na nq' na'),
          none, []⟩
      = (eTailSel k s).step
          ⟨⟨EPh.eTail, 2 * k + 3, 0⟩,
            ((tailList k s).take (k + 2)).reverse
              ++ ((cellm k nd).reverse ++ eTailIn k na nq' na'),
            none, []⟩ from rfl,
    eTailSel_final_step k s
      (((tailList k s).take (k + 2)).reverse
        ++ ((cellm k nd).reverse ++ eTailIn k na nq' na')) none []]
  -- 出口配置
  have hL : ((tailList k s).take (k + 2)).reverse
        ++ ((cellm k nd).reverse ++ eTailIn k na nq' na')
      = a :: accT k s na nq' na' nd := by
    rw [take_tailList_eq, List.reverse_cons, List.append_assoc, ht]
    simp only [accT]
    rw [ht]
    rfl
  rw [hL, ht]
  simp

/-! ## 3. 接老 `eHome_run` -/

/-- `cellm` 反序的成员都不是 `start`。 -/
theorem not_start_rev (k n : ℕ) :
    ∀ x ∈ (cellm k n).reverse, x ≠ some V3Sym.start := by
  intro x hx
  exact cellm_ne_start k n x (List.mem_reverse.mp hx)

/-- `cellm` 反序再取尾的成员都不是 `start`。 -/
theorem not_start_rev_tail (k n : ℕ) :
    ∀ x ∈ (cellm k n).reverse.tail, x ≠ some V3Sym.start := by
  intro x hx
  exact cellm_ne_start k n x (List.mem_reverse.mp (List.mem_of_mem_tail hx))

theorem accA_ne_start (k s na nq' na' nd : ℕ) :
    ∀ x ∈ accA k s na nq' na' nd, x ≠ some V3Sym.start := by
  unfold accA eTailInit
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact not_start_rev_tail k s x h
  · rcases List.mem_append.mp h with h | h
    · rw [List.mem_singleton] at h
      subst h
      exact some_ne_start_of V3Sym.endCfg (by intro hh; cases hh)
    · rcases List.mem_append.mp h with h | h
      · exact not_start_rev k nd x h
      · rcases List.mem_cons.mp h with h | h
        · subst h
          exact some_ne_start_of V3Sym.hd (by intro hh; cases hh)
        · rcases List.mem_append.mp h with h | h
          · rcases List.mem_append.mp h with h | h
            · exact not_start_rev k na' x h
            · exact not_start_rev k nq' x h
          · exact not_start_rev k na x h

/-- `cellm` 反序的读头（第一格）不是 `start`。 -/
theorem rev_cellm_headD_ne_start (k s : ℕ) :
    ((cellm k s).reverse).headD none ≠ some V3Sym.start := by
  have hne : (cellm k s).reverse ≠ [] := by
    intro h
    have h1 : (cellm k s).length = 0 := by
      rw [← List.length_reverse, h]
      rfl
    rw [cellm_len] at h1
    omega
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
  have ha : a ∈ cellm k s := by
    rw [← List.mem_reverse, ht]
    simp
  rw [ht]
  exact cellm_ne_start k s a ha

theorem eHome_reach (k s na nq' na' nd : ℕ) :
    (emitTM k s).run (5 * k + 8)
      ⟨⟨EPh.eHome, 0, 0⟩, accT k s na nq' na' nd,
        ((cellm k s).reverse).headD none, [some V3Sym.endSt]⟩
      = ⟨⟨EPh.eAcc, 0, 0⟩, [], some V3Sym.start,
          (accA k s na nq' na' nd).reverse
            ++ ((cellm k s).reverse).headD none :: [some V3Sym.endSt]⟩ := by
  rw [accT_eq]
  have hlen : (accA k s na nq' na' nd).length + 2 = 5 * k + 8 := by
    simp [accA, eTailInit, cellm_len, List.length_reverse]
    omega
  rw [← hlen]
  exact eHome_run k s (accA k s na nq' na' nd) (((cellm k s).reverse).headD none)
    [some V3Sym.endSt] (accA_ne_start k s na nq' na' nd) (rev_cellm_headD_ne_start k s)

/-! ## 4. 全机：`18k+26` 步落 `eAcc` -/

theorem emit_acc_run (k s na nq' na' nd : ℕ) :
    (emitTM k s).run (5 * k + 8)
      ((eTailSel k s).run (2 * k + 4)
        ((emitTM k s).run (11 * k + 14) (entryCfg k na nq' na' nd)))
      = ⟨⟨EPh.eAcc, 0, 0⟩, [], some V3Sym.start,
          (accA k s na nq' na' nd).reverse
            ++ ((cellm k s).reverse).headD none :: [some V3Sym.endSt]⟩ := by
  rw [eFwdWrite_entry_run]
  rw [show (⟨⟨EPh.eTail, 0, 0⟩,
        (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na'
          ++ [some V3Sym.hd]).reverse,
        (cellm k nd).headD none, (cellm k nd).tail⟩ : Cfg ES Γ)
      = ⟨⟨EPh.eTail, 0, 0⟩, eTailIn k na nq' na',
        (cellm k nd).headD none, (cellm k nd).tail⟩ from rfl]
  rw [eTailSel_run_cfg, tailGet_last k s, eHome_reach]

/-! ## 5. 唯一验收：出口带面逐字等于 `emitFrame` -/

theorem rev_tail_append_headD (l : List Γ) (h : l ≠ []) (t : List Γ) :
    l.tail.reverse ++ l.headD none :: t = l.reverse ++ t := by
  have hh : l.reverse = l.tail.reverse ++ [l.headD none] := by
    conv_lhs => rw [show l = l.headD none :: l.tail from (cons_headD_tail l none h).symm]
    rw [List.reverse_cons]
  rw [hh, List.append_assoc, List.singleton_append]

theorem accA_rev_headD (k s na nq' na' nd : ℕ) :
    (accA k s na nq' na' nd).reverse
        ++ ((cellm k s).reverse).headD none :: [some V3Sym.endSt]
      = (cellm k na ++ cellm k nq' ++ cellm k na')
        ++ (some V3Sym.hd :: (cellm k nd
            ++ (some V3Sym.endCfg :: (cellm k s ++ [some V3Sym.endSt])))) := by
  have hcellne : (cellm k s).reverse ≠ [] := by
    intro h
    have h1 : (cellm k s).length = 0 := by
      rw [← List.length_reverse, h]
      rfl
    rw [cellm_len] at h1
    omega
  have hrev := rev_tail_append_headD ((cellm k s).reverse) hcellne [some V3Sym.endSt]
  simp only [accA, eTailInit, List.reverse_append, List.reverse_cons,
    List.reverse_reverse, List.reverse_nil, List.append_assoc]
  rw [hrev]
  simp only [List.reverse_reverse, List.nil_append, List.cons_append]

theorem emit_acc_face (k s na nq' na' nd : ℕ) :
    flat ((emitTM k s).run (5 * k + 8)
      ((eTailSel k s).run (2 * k + 4)
        ((emitTM k s).run (11 * k + 14) (entryCfg k na nq' na' nd))))
      = flat (PvsNP.Read3Emit.emitFrame k [na', nq', na] nd [] s []) := by
  rw [emit_acc_run]
  show some V3Sym.start
      :: ((accA k s na nq' na' nd).reverse
          ++ ((cellm k s).reverse).headD none :: [some V3Sym.endSt])
    = flat (PvsNP.Read3Emit.emitFrame k [na', nq', na] nd [] s [])
  rw [accA_rev_headD, (PvsNP.Read3Emit.emit_gap k 0 na nq' na' nd s).2]

#print axioms eTailIn_eq
#print axioms accT_eq
#print axioms eTailSel_run_cfg
#print axioms not_start_rev
#print axioms not_start_rev_tail
#print axioms accA_ne_start
#print axioms rev_cellm_headD_ne_start
#print axioms eHome_reach
#print axioms emit_acc_run
#print axioms rev_tail_append_headD
#print axioms accA_rev_headD
#print axioms emit_acc_face

end EmitTM
end PvsNP
