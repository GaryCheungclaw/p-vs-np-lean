import PvsNP.TailForms

/-!
# E24 · 把 `∃ j ≤ k` 收紧成 `j = k`

`run_pad_rep` 只给「右带最多多一串空白」。本文件先做**通用**部分：

* `step_pad_eq`：若这一步不是「右带已空 + 往右走 + 未停机」，则 `pad` 精确交换；
* `run_pad_exact`：整跑程里处处满足上述条件 ⇒ `pad` 精确交换（`j' = j`）；
* `run_pad_exact_of_right_ne`：右带全程非空 ⇒ 精确。

机器专用的四台机不变量在 §末单独谈（见 NOTES_E24_PADEXACT.md）。
-/

namespace PvsNP
namespace PadExact

open PvsNP.HeadTM3

set_option synthInstance.maxSize 4000

/-! ## 1. 单步精确交换 -/

/-- `move` 在 `Dir.stay` 下与 `pad` 精确交换。 -/
theorem move_pad_stay {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ)
    (r p : List Γ) :
    M.move s l a (r ++ p) Dir.stay = TailForms.pad p (M.move s l a r Dir.stay) := rfl

/-- `move` 在 `Dir.left`（左带有格）下与 `pad` 精确交换。 -/
theorem move_pad_left_cons {Q Γ : Type} (M : TM Q Γ) (s : Q) (b : Γ) (l' : List Γ)
    (a : Γ) (r p : List Γ) :
    M.move s (b :: l') a (r ++ p) Dir.left
      = TailForms.pad p (M.move s (b :: l') a r Dir.left) := rfl

/-- `move` 在 `Dir.left`（左带已空）下与 `pad` 精确交换。 -/
theorem move_pad_left_nil {Q Γ : Type} (M : TM Q Γ) (s : Q) (a : Γ)
    (r p : List Γ) :
    M.move s [] a (r ++ p) Dir.left = TailForms.pad p (M.move s [] a r Dir.left) := rfl

/-- `move` 在 `Dir.right`（右带有格）下与 `pad` 精确交换。 -/
theorem move_pad_right_cons {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a b : Γ)
    (r' p : List Γ) :
    M.move s l a ((b :: r') ++ p) Dir.right
      = TailForms.pad p (M.move s l a (b :: r') Dir.right) := rfl

/-- `move` 在 `Dir.right`（右带已空）下**不与** `pad` 交换（会吃掉一格空白）——
但 `j = 0` 时平凡相等，`j ≥ 1` 与「右带空还往右」直接矛盾。 -/
theorem move_pad_right_nil_zero {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) :
    M.move s l a ([] ++ ([] : List Γ)) Dir.right
      = TailForms.pad ([] : List Γ) (M.move s l a [] Dir.right) := rfl

/-- 单步：只要不出现「右带空 ∧ 往右走 ∧ 未停机」，`pad` 就**精确**不动 `j`。 -/
theorem step_pad_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) (j : ℕ)
    (h : ¬ (c.right = [] ∧ (M.δ c.state c.head).2.2 = Dir.right ∧ ¬ M.halted c)) :
    M.step (TailForms.pad (List.replicate j M.blank) c)
      = TailForms.pad (List.replicate j M.blank) (M.step c) := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases hh : M.halted (⟨q, l, a, r⟩ : Cfg Q Γ)
  · have hP : M.halted (⟨q, l, a, r ++ List.replicate j M.blank⟩ : Cfg Q Γ) := hh
    rw [show TailForms.pad (List.replicate j M.blank) (⟨q, l, a, r⟩ : Cfg Q Γ)
          = (⟨q, l, a, r ++ List.replicate j M.blank⟩ : Cfg Q Γ) from rfl]
    rw [TM.step_of_halted M hP, TM.step_of_halted M hh]
    rfl
  · have hP : ¬ M.halted (⟨q, l, a, r ++ List.replicate j M.blank⟩ : Cfg Q Γ) := hh
    rw [show TailForms.pad (List.replicate j M.blank) (⟨q, l, a, r⟩ : Cfg Q Γ)
          = (⟨q, l, a, r ++ List.replicate j M.blank⟩ : Cfg Q Γ) from rfl]
    rw [TM.step, if_neg hP, TM.step, if_neg hh]
    cases hδ : M.δ q a with
    | mk s rest =>
      cases hδ2 : rest with
      | mk a' d =>
      simp only [hδ, hδ2] at h ⊢
      cases d with
      | stay => exact move_pad_stay M s l a' r (List.replicate j M.blank)
      | left =>
        cases l with
        | nil => exact move_pad_left_nil M s a' r (List.replicate j M.blank)
        | cons b l' => exact move_pad_left_cons M s b l' a' r (List.replicate j M.blank)
      | right =>
        cases r with
        | cons b bs => rw [List.cons_append]; exact move_pad_right_cons M s l a' b bs (List.replicate j M.blank)
        | nil =>
          rw [List.nil_append]
          cases j with
          | zero => rfl
          | succ k =>
            exfalso
            exact h ⟨rfl, rfl, hh⟩

/-! ## 2. 整跑程精确交换 -/

/-- **主定律（精确版）**：跑程内处处不「右带空 + 往右」⇒ `pad` 一字不动地交换。 -/
theorem run_pad_exact {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) :
    ∀ (c : Cfg Q Γ) (j : ℕ),
      (∀ i, i < n → ¬ ((M.run i c).right = []
        ∧ (M.δ (M.run i c).state (M.run i c).head).2.2 = Dir.right
        ∧ ¬ M.halted (M.run i c))) →
      M.run n (TailForms.pad (List.replicate j M.blank) c)
        = TailForms.pad (List.replicate j M.blank) (M.run n c) := by
  induction n with
  | zero => intro c j _; rfl
  | succ n ih =>
    intro c j hsafe
    have h0 : ¬ (c.right = [] ∧ (M.δ c.state c.head).2.2 = Dir.right ∧ ¬ M.halted c) :=
      hsafe 0 (Nat.zero_lt_succ n)
    have hstep := step_pad_eq M c j h0
    have ih' : M.run n (TailForms.pad (List.replicate j M.blank) (M.step c))
        = TailForms.pad (List.replicate j M.blank) (M.run n (M.step c)) :=
      ih (M.step c) j (fun i hi => hsafe (i + 1) (Nat.succ_lt_succ hi))
    show M.run n (M.step (TailForms.pad (List.replicate j M.blank) c))
        = TailForms.pad (List.replicate j M.blank) (M.run n (M.step c))
    rw [hstep]
    exact ih'

/-- 右带全程非空 ⇒ 精确交换。 -/
theorem run_pad_exact_of_right_ne {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ)
    (c : Cfg Q Γ) (j : ℕ) (h : ∀ i, i < n → (M.run i c).right ≠ []) :
    M.run n (TailForms.pad (List.replicate j M.blank) c)
      = TailForms.pad (List.replicate j M.blank) (M.run n c) :=
  run_pad_exact M n c j (fun i hi hc => h i hi hc.1)


/-! ## 3. 四台机：`j = k` 到底成不成立（`decide` 判据） -/

open PvsNP.HeadTM3

/-- `addU(1,1)`：空白尾巴 `hz^3` **逐字保留**（`pad` 精确交换）。 -/
theorem addU_pad_exact_decide :
    PvsNP.AddU.addU.run (PvsNP.AddU.addSteps 1 1)
        (TailForms.pad (List.replicate 3 PvsNP.AddU.addU.blank)
          (cfH 0 [] [hw, hx, hw, hz]))
      = TailForms.pad (List.replicate 3 PvsNP.AddU.addU.blank)
          (PvsNP.AddU.addU.run (PvsNP.AddU.addSteps 1 1) (cfH 0 [] [hw, hx, hw, hz])) := by
  decide

/-- **反例** `mulU(1,1)`：尾巴 `hz^3` **没有**逐字保留（跑程内往右吃了空白）。 -/
theorem mulU_pad_exact_refute :
    PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps 1 1)
        (TailForms.pad (List.replicate 3 PvsNP.MulU.mulU.blank)
          (cfH 0 [] [hw, hx, hw, hz]))
      ≠ TailForms.pad (List.replicate 3 PvsNP.MulU.mulU.blank)
          (PvsNP.MulU.mulU.run (PvsNP.MulU.mulSteps 1 1) (cfH 0 [] [hw, hx, hw, hz])) := by
  decide

/-- **反例** `roundMove(1)`，尾巴 `hz^5`：同样没有逐字保留。 -/
theorem roundMove_pad_exact_refute :
    (PvsNP.RoundMove.roundMove 1).run (PvsNP.RoundMove.roundMoveSteps 1 1)
        (TailForms.pad (List.replicate 5 (PvsNP.RoundMove.roundMove 1).blank)
          (cfH 9 [hz] (List.replicate 1 hw ++ [hz])))
      ≠ TailForms.pad (List.replicate 5 (PvsNP.RoundMove.roundMove 1).blank)
          ((PvsNP.RoundMove.roundMove 1).run (PvsNP.RoundMove.roundMoveSteps 1 1)
            (cfH 9 [hz] (List.replicate 1 hw ++ [hz]))) := by
  decide

end PadExact
end PvsNP
