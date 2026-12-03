import PvsNP.TuringMachine

/-!
# A46s — 单步的局部性（最小版）

带子在本项目里是 zipper `(left, head, right)`。把它读成一条列表

`tapeOf c = c.left.reverse ++ c.head :: c.right`

后，本文件证明三件事：

1. `step_length_le`：一步之后带长最多 +1（只有头越过某一端、补空白时才 +1）；
2. `step_length`：只要头不在两端（`left ≠ []` 且 `right ≠ []`），一步之后带长完全不变；
3. `step_local`：同样条件下，除头所在那一格（下标 `c.left.length`）外，逐格不变。

零 sorry、零 axiom。`cellDag` / `step_decompose` / `SavitchDag` 一概不碰。
-/

namespace PvsNP

variable {Q Γ : Type}

/-- 把格局读成一条带子：左段（离头最近在前）+ 头下符号 + 右段。 -/
def tapeOf (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

@[simp] theorem tapeOf_length (c : Cfg Q Γ) :
    (tapeOf c).length = c.left.length + 1 + c.right.length := by
  simp [tapeOf]
  omega

/-! ### §1 列表改写小引理（`List.set` 版本） -/

theorem set_append_cons {Γ : Type} (P : List Γ) (z a : Γ) (r : List Γ) :
    (P ++ z :: r).set P.length a = P ++ a :: r := by
  induction P with
  | nil => simp
  | cons c P ih =>
      simp only [List.cons_append, List.length_cons]
      rw [List.set_cons_succ, ih]

theorem set_append_cons_zero {Γ : Type} (P : List Γ) (b a : Γ) (Y : List Γ) :
    (P ++ b :: Y).set (P.length + 1) a = P ++ b :: (Y.set 0 a) := by
  induction P with
  | nil => simp
  | cons c P ih =>
      simp only [List.cons_append, List.length_cons]
      rw [List.set_cons_succ, ih]

/-- 把「左段反向 ++ 头下符号 :: 右段」里的头格改写成 `y`。 -/
theorem set_rev_cons {Γ : Type} (l : List Γ) (x y : Γ) (r : List Γ) :
    (l.reverse ++ x :: r).set l.length y = l.reverse ++ y :: r := by
  induction l with
  | nil => simp
  | cons b l ih =>
      rw [List.reverse_cons, List.append_assoc, List.singleton_append,
        List.length_cons, ← List.length_reverse]
      rw [set_append_cons_zero]
      simp

variable [DecidableEq Q]

namespace TM

variable (M : TM Q Γ)

/-- 一步之内，带子最多在一个位置被改写：写头符号落到下标 `c.left.length`。 -/
theorem step_tapeOf (c : Cfg Q Γ) (hl : c.left ≠ []) (hr : c.right ≠ []) :
    ∃ a, tapeOf (M.step c) = (tapeOf c).set c.left.length a := by
  obtain ⟨s, w, d, hδ⟩ : ∃ s w d, M.δ c.state c.head = (s, w, d) := ⟨_, _, _, rfl⟩
  by_cases h : M.halted c
  · refine ⟨c.head, ?_⟩
    have hstep : M.step c = c := by simp [TM.step, h]
    rw [hstep]
    simp only [tapeOf]
    rw [set_rev_cons]
  · rw [TM.step]
    simp only [h, ite_false, hδ]
    cases d with
    | stay => exact ⟨w, by simp [TM.move, tapeOf]⟩
    | left =>
        cases hl' : c.left with
        | nil => exact absurd hl' hl
        | cons b l' =>
            refine ⟨w, ?_⟩
            have hc : tapeOf c = l'.reverse ++ b :: c.head :: c.right := by
              simp [tapeOf, hl', List.reverse_cons]
            rw [hc, show (b :: l').length = l'.reverse.length + 1 by simp]
            simp [TM.move, tapeOf, List.set_cons_zero]
    | right =>
        cases hr' : c.right with
        | nil => exact absurd hr' hr
        | cons b r' =>
            refine ⟨w, ?_⟩
            have hc : tapeOf c = c.left.reverse ++ c.head :: b :: r' := by
              simp [tapeOf, hr']
            rw [hc]
            simp [TM.move, tapeOf, List.reverse_cons]

/-- 一步之后带长最多 +1（只在头越过端点补空白时发生）。 -/
theorem step_length_le (c : Cfg Q Γ) :
    (tapeOf (M.step c)).length ≤ (tapeOf c).length + 1 := by
  obtain ⟨s, w, d, hδ⟩ : ∃ s w d, M.δ c.state c.head = (s, w, d) := ⟨_, _, _, rfl⟩
  by_cases h : M.halted c
  · simp [TM.step, h]
  · rw [TM.step]
    simp only [h, ite_false, hδ]
    cases d with
    | stay => simp [TM.move, tapeOf]
    | left =>
        cases hl : c.left with
        | nil => simp [TM.move, tapeOf, hl]
        | cons b l' => simp [TM.move, tapeOf, hl]
    | right =>
        cases hr : c.right with
        | nil => simp [TM.move, tapeOf, hr]
        | cons b r' => simp [TM.move, tapeOf, hr]

/-- 头不在两端时，一步不改带长。 -/
theorem step_length (c : Cfg Q Γ) (hl : c.left ≠ []) (hr : c.right ≠ []) :
    (tapeOf (M.step c)).length = (tapeOf c).length := by
  obtain ⟨a, ha⟩ := M.step_tapeOf c hl hr
  rw [ha, List.length_set]

/-- 头不在两端时，除头所在格（下标 `c.left.length`）外逐格不变。 -/
theorem step_local (c : Cfg Q Γ) (hl : c.left ≠ []) (hr : c.right ≠ [])
    (i : ℕ) (hi : i ≠ c.left.length) :
    (tapeOf (M.step c))[i]? = (tapeOf c)[i]? := by
  obtain ⟨a, ha⟩ := M.step_tapeOf c hl hr
  rw [ha, List.getElem?_set]
  simp [Ne.symm hi]

end TM

/-! ## 实测：`w = 4`（带宽 4 格）、`k = 5`（状态数 5），跑一步 -/

namespace DemoA46s

/-- 5 个状态（k = 5）。 -/
abbrev DQ := Fin 5
/-- 字母表 4 个符号（w = 4）。 -/
abbrev DΓ := Fin 4

/-- 一步机器：永远写符号 3 并右移。 -/
def M : TM DQ DΓ where
  start := 0
  accept := 4
  reject := 3
  blank := 0
  inp b := if b then 1 else 0
  δ _ _ := (1, 3, Dir.right)

/-- 初始格局：带长 4（w = 4），头在最左格。 -/
def c0 : Cfg DQ DΓ := ⟨0, [], 1, [1, 1, 1]⟩

/-- 两条带子逐格比较，数出不同的格数。 -/
def diffCount (a b : List DΓ) : Nat := ((a.zip b).filter fun p => p.1 != p.2).length

end DemoA46s

open DemoA46s in
#eval IO.println s!"A46s w=4 k=5: 带长 {(tapeOf c0).length} -> {(tapeOf (M.step c0)).length}; 改动格数 {diffCount (tapeOf c0) (tapeOf (M.step c0))}; 头位置 {(M.step c0).left.length}"

end PvsNP
