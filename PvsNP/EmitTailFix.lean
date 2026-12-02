import PvsNP.EmitRunTail

/-!
# L7dg · 新尾段 `eTailSel`：出口带面逐字等于 `emitFrame`

老 `eTail`（`EmitRunTail.lean`）的 δ 是「就地写」：从 `cellm nd` 首格起写
`tailList = endCfg · cellm s · endSt`，`cellm nd`（`k+1` 格）被尾串前 `k+1` 格覆盖，
且 `k+3 > k+1` 使末尾多出一格空白。⇒ 带面 `hd · endCfg · cellm s · endSt · blank`，
与 `emitFrame` 差两处（缺 `cellm nd` 整块、末多一格 `blank`）。

本文件只加新尾段机 `eTailSel`（**不改** `EmitTM.lean` 的老 δ 表）：

* 相位 `eTail`：`cnt < k+1` 时**只右走不写**（写回原符），越过 `cellm nd`；
  `k+1 ≤ cnt < 2k+3` 时写 `tailList` 前 `k+2` 格（`endCfg · cellm s`）；
  `cnt = 2k+3` 时写末格 `endSt` 并**左移收笔**（不制造尾部空白），转 `eHome`。
* `eTailSel_run`：`2k+4` 步后出口带面逐字等于 `emitFrame k [na', nq', na] nd [] s []`。

无 sorry / admit / 新公理。
-/

namespace PvsNP
namespace EmitTM

set_option maxHeartbeats 1000000

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (cellm)

/-! ## 0. 新 δ 表 -/

/-- `eTailSel` 的 δ：`eTail` 相位分三段（右走越过 / 写前 `k+2` 格 / 写末格左移），
其余相位照抄 `emitδ`。 -/
def eTailSelδ (k s : ℕ) : ES → Γ → ES × Γ × Dir :=
  fun q g =>
    match q.ph with
    | EPh.eTail =>
        if q.cnt < k + 1 then
          (⟨EPh.eTail, q.cnt + 1, 0⟩, g, Dir.right)
        else if q.cnt < 2 * k + 3 then
          (⟨EPh.eTail, q.cnt + 1, 0⟩, tailGet k s (q.cnt - (k + 1)), Dir.right)
        else
          (⟨EPh.eHome, 0, 0⟩, tailGet k s (k + 2), Dir.left)
    | _ => emitδ k s q g

/-- 新尾段机（状态类型复用 `ES`，只换 `eTail` 相位的语义）。 -/
def eTailSel (k s : ℕ) : TM ES Γ where
  start := ⟨EPh.eTail, 0, 0⟩
  accept := ⟨EPh.eAcc, 0, 0⟩
  reject := ⟨EPh.eRej, 0, 0⟩
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := eTailSelδ k s

/-! ## 1. 单步引理 -/

/-- `eTail` 第一段：未越 `k+1` 时右走（**写回原符**，不改带）。 -/
theorem eTailSel_step_walk (k s cnt : ℕ) (g : Γ) (L R : List Γ) (h : cnt < k + 1) :
    (eTailSel k s).step ⟨⟨EPh.eTail, cnt, 0⟩, L, g, R⟩
      = ⟨⟨EPh.eTail, cnt + 1, 0⟩, g :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [TM.step, TM.halted, eTailSel, eTailSelδ, h, TM.move]
  | cons b r' => simp [TM.step, TM.halted, eTailSel, eTailSelδ, h, TM.move]

/-- `eTail` 第二段：写 `tailList` 的第 `j` 格并右移。 -/
theorem eTailSel_step_write (k s j : ℕ) (g : Γ)
    (hlo : ¬ (k + 1 + j < k + 1)) (hhi : k + 1 + j < 2 * k + 3)
    (L R : List Γ) (x : Γ) (hx : tailGet k s j = x) :
    (eTailSel k s).step ⟨⟨EPh.eTail, k + 1 + j, 0⟩, L, g, R⟩
      = ⟨⟨EPh.eTail, k + 1 + (j + 1), 0⟩, x :: L, R.headD none, R.tail⟩ := by
  have hsub : k + 1 + j - (k + 1) = j := by omega
  cases R with
  | nil =>
      simp [TM.step, TM.halted, eTailSel, eTailSelδ, hlo, hhi, hsub, hx, TM.move]
      omega
  | cons b r' =>
      simp [TM.step, TM.halted, eTailSel, eTailSelδ, hlo, hhi, hsub, hx, TM.move]
      omega

/-- `eTail` 第三段：写末格 `endSt` 并**左移**（收笔无尾空），转 `eHome`。 -/
theorem eTailSel_final_step (k s : ℕ) (L : List Γ) (g : Γ) (R : List Γ) :
    (eTailSel k s).step ⟨⟨EPh.eTail, 2 * k + 3, 0⟩, L, g, R⟩
      = ⟨⟨EPh.eHome, 0, 0⟩, L.tail, L.headD none, tailGet k s (k + 2) :: R⟩ := by
  cases L with
  | nil =>
      simp [TM.step, TM.halted, eTailSel, eTailSelδ, TM.move,
        show ¬ (2 * k + 3 < k + 1) from by omega]
  | cons b l' =>
      simp [TM.step, TM.halted, eTailSel, eTailSelδ, TM.move,
        show ¬ (2 * k + 3 < k + 1) from by omega]

/-! ## 2. 第一段：右走 `k+1` 格越过 `cellm nd` -/

theorem eTailSel_walk_aux (k s : ℕ) :
    ∀ (j : ℕ) (W : List Γ) (L : List Γ),
      j + W.length ≤ k + 1 →
      (eTailSel k s).run W.length ⟨⟨EPh.eTail, j, 0⟩, L, W.headD none, W.tail⟩
        = ⟨⟨EPh.eTail, j + W.length, 0⟩, W.reverse ++ L, none, []⟩ := by
  intro j W
  induction W generalizing j with
  | nil =>
      intro L _
      simp [TM.run]
  | cons x W' ih =>
      intro L h
      have hj : j < k + 1 := by simp only [List.length_cons] at h; omega
      rw [show (x :: W').length = W'.length + 1 from rfl,
        show (eTailSel k s).run (W'.length + 1)
            ⟨⟨EPh.eTail, j, 0⟩, L, (x :: W').headD none, (x :: W').tail⟩
          = (eTailSel k s).run W'.length
              ((eTailSel k s).step ⟨⟨EPh.eTail, j, 0⟩, L, x, W'⟩) from rfl,
        eTailSel_step_walk k s j x L W' hj]
      have h' : (j + 1) + W'.length ≤ k + 1 := by
        simp only [List.length_cons] at h; omega
      rw [ih (j + 1) (x :: L) h']
      have hst : (⟨EPh.eTail, (j + 1) + W'.length, 0⟩ : ES)
          = ⟨EPh.eTail, j + (W'.length + 1), 0⟩ := by
        exact congrArg (fun n => (⟨EPh.eTail, n, 0⟩ : ES)) (by omega)
      rw [hst]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 3. 第二段：写 `tailList` 前 `k+2` 格 -/

theorem eTailSel_write_aux (k s : ℕ) :
    ∀ (j : ℕ) (S : List Γ) (L : List Γ) (g : Γ) (R : List Γ),
      S = ((tailList k s).take (k + 2)).drop j →
      (eTailSel k s).run S.length ⟨⟨EPh.eTail, k + 1 + j, 0⟩, L, g, R⟩
        = ⟨⟨EPh.eTail, k + 1 + j + S.length, 0⟩, S.reverse ++ L,
            (rightOf (g :: R) S.length).1, (rightOf (g :: R) S.length).2⟩ := by
  intro j S
  induction S generalizing j with
  | nil =>
      intro L g R _
      simp [TM.run, rightOf]
  | cons x S' ih =>
      intro L g R hS
      have hlenT : ((tailList k s).take (k + 2)).length = k + 2 := by
        rw [List.length_take, tailList_length]
        exact Nat.min_eq_left (by omega)
      have hlen : j < k + 2 := by
        by_contra hcon
        have hle : k + 2 ≤ j := by omega
        have hnil : ((tailList k s).take (k + 2)).drop j = [] :=
          List.drop_eq_nil_of_le (by rw [hlenT]; omega)
        rw [← hS] at hnil
        exact absurd hnil (by simp)
      have hhi : k + 1 + j < 2 * k + 3 := by omega
      have hlo : ¬ (k + 1 + j < k + 1) := by omega
      have hx : tailGet k s j = x := by
        rw [tailGet_eq_drop]
        have h2 : ((tailList k s).drop j).take ((k + 2) - j) = x :: S' := by
          rw [← List.drop_take]
          exact hS.symm
        have h3 : ((tailList k s).drop j).headD none = x := by
          have hm0 : (k + 2) - j ≠ 0 := by omega
          have hh : ((tailList k s).drop j).head? = some x := by
            have hc := congrArg List.head? h2
            simpa [List.head?_take, hm0] using hc
          rw [List.headD_eq_head?_getD, hh]
          rfl
        exact h3
      have hd1 : S' = ((tailList k s).take (k + 2)).drop (j + 1) := by
        rw [drop_succ_tail, ← hS]
        rfl
      rw [show (x :: S').length = S'.length + 1 from rfl,
        show (eTailSel k s).run (S'.length + 1)
            ⟨⟨EPh.eTail, k + 1 + j, 0⟩, L, g, R⟩
          = (eTailSel k s).run S'.length
              ((eTailSel k s).step ⟨⟨EPh.eTail, k + 1 + j, 0⟩, L, g, R⟩) from rfl,
        eTailSel_step_write k s j g hlo hhi L R x hx,
        ih (j + 1) (x :: L) (R.headD none) R.tail hd1,
        rightOf_cons_headD_tail R S'.length]
      have hst : (⟨EPh.eTail, k + 1 + (j + 1) + S'.length, 0⟩ : ES)
          = ⟨EPh.eTail, k + 1 + j + (S'.length + 1), 0⟩ := by
        exact congrArg (fun n => (⟨EPh.eTail, n, 0⟩ : ES)) (by omega)
      rw [hst]
      rw [show rightOf (g :: R) (S'.length + 1) = rightOf R S'.length from rfl]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ## 4. 收尾小工具 -/

/-- `tailList` 前 `k+2` 格 = `endCfg · cellm s`（去掉末格 `endSt`）。 -/
theorem take_tailList_eq (k s : ℕ) :
    (tailList k s).take (k + 2) = some V3Sym.endCfg :: cellm k s := by
  rw [tailList_eq, List.take_cons (by omega)]
  congr 1
  have hlen : (cellm k s).length = k + 1 := cellm_len k s
  rw [show (k + 2) - 1 = (cellm k s).length from by omega, List.take_left]

/-- 末格取到 `endSt`。 -/
theorem tailGet_last (k s : ℕ) : tailGet k s (k + 2) = some V3Sym.endSt := by
  rw [tailGet_eq_drop, tailList_eq]
  rw [show k + 2 = k + 1 + 1 from rfl, List.drop_succ_cons]
  have hlen : (cellm k s).length = k + 1 := cellm_len k s
  rw [show k + 1 = (cellm k s).length from by omega, List.drop_left]
  rfl

/-- 末格 `endSt` 左移后，`flat` 就是 `左带.reverse ++ endSt :: 右带`。 -/
theorem flat_tail_headD (L : List Γ) (h : L ≠ []) (st : ES)
    (g : Γ) (R : List Γ) :
    flat (⟨st, L.tail, L.headD none, g :: R⟩ : Cfg ES Γ) = L.reverse ++ (g :: R) := by
  cases L with
  | nil => exact absurd rfl h
  | cons a t => simp [flat, List.reverse_cons, List.append_assoc]

/-! ## 5. 主定理：出口带面逐字等于 `emitFrame` -/

/-- **新尾段主定理**：从段 C 出口（头压 `cellm nd` 首格）跑 `2k+4` 步，
出口带面逐字等于 `emitFrame k [na', nq', na] nd [] s []`。 -/
theorem eTailSel_run (k s na nq' na' nd : ℕ) :
    flat ((eTailSel k s).run (2 * k + 4)
      ⟨⟨EPh.eTail, 0, 0⟩,
        (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na'
          ++ [some V3Sym.hd]).reverse,
        (cellm k nd).headD none, (cellm k nd).tail⟩)
      = flat (PvsNP.Read3Emit.emitFrame k [na', nq', na] nd [] s []) := by
  set left0 := (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na'
    ++ [some V3Sym.hd]).reverse with hleft0
  rw [show 2 * k + 4 = (k + 1) + ((k + 2) + 1) from by omega, TM.run_add,
    TM.run_add]
  rw [show k + 1 = (cellm k nd).length from by rw [cellm_len]]
  -- 第一段：右走 k+1 格越过 cellm nd
  rw [eTailSel_walk_aux k s 0 (cellm k nd) left0 (by rw [cellm_len]; omega)]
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
        ⟨⟨EPh.eTail, k + 1, 0⟩, (cellm k nd).reverse ++ left0, none, []⟩
      = (eTailSel k s).run ((tailList k s).take (k + 2)).length
          ⟨⟨EPh.eTail, k + 1, 0⟩, (cellm k nd).reverse ++ left0, none, []⟩
      from congrArg (fun n => (eTailSel k s).run n
        ⟨⟨EPh.eTail, k + 1, 0⟩, (cellm k nd).reverse ++ left0, none, []⟩) hlenS.symm]
  rw [eTailSel_write_aux k s 0 ((tailList k s).take (k + 2))
    ((cellm k nd).reverse ++ left0) none [] (by simp)]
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
  -- 第三段：写末格 endSt 左移收笔
  rw [show (eTailSel k s).run 1
        ⟨⟨EPh.eTail, 2 * k + 3, 0⟩,
          ((tailList k s).take (k + 2)).reverse ++ ((cellm k nd).reverse ++ left0),
          none, []⟩
      = (eTailSel k s).step
          ⟨⟨EPh.eTail, 2 * k + 3, 0⟩,
            ((tailList k s).take (k + 2)).reverse ++ ((cellm k nd).reverse ++ left0),
            none, []⟩ from rfl,
    eTailSel_final_step k s
      (((tailList k s).take (k + 2)).reverse ++ ((cellm k nd).reverse ++ left0)) none []]
  -- 出口带面
  have hSne : ((tailList k s).take (k + 2)).reverse ≠ [] := by
    intro h
    have h1 := congrArg List.length h
    rw [List.length_reverse, hlenS] at h1
    simp at h1
  have hT : ((tailList k s).take (k + 2)).reverse
      ++ ((cellm k nd).reverse ++ left0) ≠ [] :=
    List.append_ne_nil_of_left_ne_nil hSne _
  rw [flat_tail_headD
    (((tailList k s).take (k + 2)).reverse ++ ((cellm k nd).reverse ++ left0))
    hT ⟨EPh.eHome, 0, 0⟩ (tailGet k s (k + 2)) []]
  rcases PvsNP.Read3Emit.emit_gap k 0 na nq' na' nd s with ⟨-, h2⟩
  rw [h2]
  simp [hleft0, take_tailList_eq, tailGet_last, List.append_assoc, List.cons_append]

#print axioms eTailSel_step_walk
#print axioms eTailSel_step_write
#print axioms eTailSel_final_step
#print axioms eTailSel_walk_aux
#print axioms eTailSel_write_aux
#print axioms take_tailList_eq
#print axioms tailGet_last
#print axioms flat_tail_headD
#print axioms eTailSel_run

end EmitTM
end PvsNP
