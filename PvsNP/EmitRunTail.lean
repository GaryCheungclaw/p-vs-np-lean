import PvsNP.EmitRunWrite

/-!
# L7cy · 段 D：`eTail`（补尾 `endCfg · cellm s · endSt`）

接 `a87638e`（段 C 全证）：`eFwdWrite_run` 恰 `5k+7` 步落 `eTail`，出口带面
`start :: cellm na ++ cellm nq' ++ cellm na' ++ hd :: cellm nd`，**头压 `cellm nd` 首格**。

实测（`#eval` + 本文件形式化）：`eTail` 的 δ 是「**就地写**」——从 `cnt = 0` 起
逐格写 `tailList k s = endCfg · cellm s · endSt` 并右移，**并不先走过 `cellm nd`**。
所以从段 C 的出口直接接上去，尾串落在 `cellm nd` 首格起：`cellm nd`（`k+1` 格）
被尾串前 `k+1` 格覆盖；因 `k+3 > k+1`，还会多写 2 格空白（末态右带多一格 `blank`）。

本文件交（段 D）：
* `eTail_write_aux`：从 `cnt = j` 起写 `(tailList k s).drop j` 这么多格；
* `eTail_run`：`|tailList| + 1 = k+4` 步 ⇒ `eHome`，头压在 `endSt`。

无 sorry / admit / 新公理。
-/

namespace PvsNP
namespace EmitTM

set_option maxHeartbeats 1000000

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (cellm)

/-! ## 0. 工具 -/

/-- 非 `start` 符号的 `some` 提升仍非 `start`。 -/
theorem some_ne_start_of (s : V3Sym) (h : s ≠ V3Sym.start) :
    (some s : Γ) ≠ some V3Sym.start := by
  intro hh
  exact h (Option.some.inj hh)

/-- `blk` 的格全不是 `start`。 -/
theorem blk_ne_start (k n : ℕ) : ∀ s ∈ PvsNP.TapeV3.blk k n, s ≠ V3Sym.start := by
  intro s hs
  rw [PvsNP.TapeV3.blk_eq_range, List.mem_map] at hs
  obtain ⟨i, -, rfl⟩ := hs
  intro hh
  cases hh

/-- `cellm` 的格全不是 `start`。 -/
theorem cellm_ne_start (k n : ℕ) : ∀ g ∈ cellm k n, g ≠ some V3Sym.start := by
  intro g hg
  rw [cellm_eq_blk'] at hg
  rcases List.mem_append.mp hg with h | h
  · rw [List.mem_map] at h
    obtain ⟨s, hs, rfl⟩ := h
    exact some_ne_start_of s (blk_ne_start k n s hs)
  · rw [List.mem_singleton] at h
    subst h
    exact some_ne_start_of V3Sym.sep (by intro hh; cases hh)

/-- `tailList` 走 `cellm` 的展开式。 -/
theorem tailList_eq (k s : ℕ) :
    tailList k s = some V3Sym.endCfg :: (cellm k s ++ [some V3Sym.endSt]) := rfl

/-- 尾串长度：`1 + (k+1) + 1 = k+3`。 -/
theorem tailList_length (k s : ℕ) : (tailList k s).length = k + 3 := by
  simp [tailList, cellm_len]

/-- 尾串里没有 `start`。 -/
theorem tailList_ne_start (k s : ℕ) : ∀ g ∈ tailList k s, g ≠ some V3Sym.start := by
  intro g hg
  rw [tailList_eq] at hg
  rcases List.mem_cons.mp hg with h | h
  · subst h
    exact some_ne_start_of V3Sym.endCfg (by intro hh; cases hh)
  · rcases List.mem_append.mp h with h | h
    · exact cellm_ne_start k s g h
    · rw [List.mem_singleton] at h
      subst h
      exact some_ne_start_of V3Sym.endSt (by intro hh; cases hh)

/-- `l[j]?.getD d = (l.drop j).headD d`。 -/
theorem getD_eq_headD_drop {α : Type} (l : List α) (j : ℕ) (d : α) :
    l[j]?.getD d = (l.drop j).headD d := by
  induction j generalizing l with
  | zero => cases l with
    | nil => rfl
    | cons a t => rfl
  | succ j ih => cases l with
    | nil => rfl
    | cons a t => exact ih t

/-- `tailGet` = 剩余尾串的首格。 -/
theorem tailGet_eq_drop (k s j : ℕ) :
    tailGet k s j = ((tailList k s).drop j).headD none :=
  getD_eq_headD_drop _ j _

/-- `l.drop (j+1) = (l.drop j).tail`。 -/
theorem drop_succ_tail {α : Type} (l : List α) (j : ℕ) :
    l.drop (j + 1) = (l.drop j).tail := by
  induction j generalizing l with
  | zero => simp
  | succ j ih => cases l with
    | nil => rfl
    | cons a t => exact ih t

/-- 「头 + 右带」在 `n` 次右移后的位置：走到带外就给 `blank`（带子向右长一格）。 -/
def rightOf : List Γ → ℕ → Γ × List Γ
  | l, 0 => (l.headD none, l.tail)
  | [], _ + 1 => (none, [])
  | _ :: t, n + 1 => rightOf t n

/-- 空带之后永远停在「空白 + 空右带」。 -/
theorem rightOf_nil (n : ℕ) : rightOf ([] : List Γ) n = (none, []) := by
  cases n with
  | zero => rfl
  | succ n => rfl

/-- `rightOf` 对 `headD :: tail` 的还原不变（`[]` 与 `[none]` 视为同）。 -/
theorem rightOf_cons_headD_tail (R : List Γ) (n : ℕ) :
    rightOf (R.headD none :: R.tail) n = rightOf R n := by
  cases R with
  | nil =>
      have h : ([].headD none :: ([] : List Γ).tail) = [none] := rfl
      rw [h]
      cases n with
      | zero => simp [rightOf]
      | succ n => exact rightOf_nil n
  | cons a t => rfl

/-- 带子走完以后（`|l| ≤ n`）恒为「空白 + 空右带」。 -/
theorem rightOf_eq_none (l : List Γ) (n : ℕ) (h : l.length ≤ n) :
    (l.drop n).headD none = none ∧ (l.drop n).tail = ([] : List Γ) := by
  rw [List.drop_eq_nil_of_le h]
  exact ⟨rfl, rfl⟩

/-! ## 1. 写循环（`cnt = j` 起，逐格写后缀 `S`） -/

theorem eTail_write_aux (k s : ℕ) :
    ∀ (j : ℕ) (S : List Γ) (L : List Γ) (g : Γ) (R : List Γ),
      S = (tailList k s).drop j →
      (emitTM k s).run S.length ⟨⟨EPh.eTail, j, 0⟩, L, g, R⟩
        = ⟨⟨EPh.eTail, j + S.length, 0⟩, S.reverse ++ L,
            (rightOf (g :: R) S.length).1, (rightOf (g :: R) S.length).2⟩ := by
  intro j S
  induction S generalizing j with
  | nil =>
      intro L g R _
      simp [TM.run, rightOf]
  | cons x S' ih =>
      intro L g R hS
      have hj : j < (tailList k s).length := by
        by_contra h
        have hle : (tailList k s).length ≤ j := by omega
        have hnil : (tailList k s).drop j = [] := List.drop_eq_nil_of_le hle
        rw [← hS] at hnil
        exact absurd hnil (by simp)
      have hx : tailGet k s j = x := by
        rw [tailGet_eq_drop, ← hS]
        rfl
      have hstep : (emitTM k s).step ⟨⟨EPh.eTail, j, 0⟩, L, g, R⟩
          = ⟨⟨EPh.eTail, j + 1, 0⟩, x :: L, R.headD none, R.tail⟩ := by
        cases R with
        | nil => simp [TM.step, TM.halted, emitTM, emitδ, hj, hx, TM.move]
        | cons b r' => simp [TM.step, TM.halted, emitTM, emitδ, hj, hx, TM.move]
      have hd1 : S' = (tailList k s).drop (j + 1) := by
        rw [drop_succ_tail, ← hS]
        rfl
      rw [show (x :: S').length = S'.length + 1 from rfl,
        show (emitTM k s).run (S'.length + 1) ⟨⟨EPh.eTail, j, 0⟩, L, g, R⟩
          = (emitTM k s).run S'.length
              ((emitTM k s).step ⟨⟨EPh.eTail, j, 0⟩, L, g, R⟩) from rfl,
        hstep, ih (j + 1) (x :: L) (R.headD none) R.tail hd1,
        rightOf_cons_headD_tail R S'.length]
      have hst : (⟨EPh.eTail, (j + 1) + S'.length, 0⟩ : ES)
          = ⟨EPh.eTail, j + (S'.length + 1), 0⟩ := by
        congr 1
        omega
      rw [hst]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl

/-! ## 2. 段 D 主定理：`k+4` 步 ⇒ `eHome` -/

/-- `tailList.reverse` 的展开（尾 `endCfg` 落在 `tail` 位）。 -/
theorem tailList_rev_eq (k s : ℕ) :
    (tailList k s).reverse
      = some V3Sym.endSt :: ((cellm k s).reverse ++ [some V3Sym.endCfg]) := by
  simp [tailList, List.reverse_append]

/-- 尾串写完后的「左移一步」：转 `eHome`。 -/
theorem eTail_step_done (k s : ℕ) (a : Γ) (L : List Γ) (g : Γ) (R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eTail, (tailList k s).length, 0⟩, a :: L, g, R⟩
      = ⟨⟨EPh.eHome, 0, 0⟩, L, a, g :: R⟩ := by
  cases R with
  | nil => simp [TM.step, TM.halted, emitTM, emitδ, TM.move]
  | cons b r' => simp [TM.step, TM.halted, emitTM, emitδ, TM.move]

/-- **段 D**：`eTail` 恰 `|tailList| + 1 = k+4` 步，写完尾串、左移一步 ⇒ `eHome`。 -/
theorem eTail_run (k s : ℕ) (L : List Γ) (g : Γ) (R : List Γ) :
    (emitTM k s).run ((tailList k s).length + 1) ⟨⟨EPh.eTail, 0, 0⟩, L, g, R⟩
      = ⟨⟨EPh.eHome, 0, 0⟩,
          (tailList k s).reverse.tail ++ L,
          (tailList k s).reverse.headD none,
          (rightOf (g :: R) (tailList k s).length).1
            :: (rightOf (g :: R) (tailList k s).length).2⟩ := by
  rw [TM.run_add, eTail_write_aux k s 0 (tailList k s) L g R (by simp)]
  rw [show (⟨EPh.eTail, 0 + (tailList k s).length, 0⟩ : ES)
        = ⟨EPh.eTail, (tailList k s).length, 0⟩ from by congr 1; omega]
  obtain ⟨a, ta, ha⟩ : ∃ a ta, (tailList k s).reverse = a :: ta := by
    cases h : (tailList k s).reverse with
    | nil =>
        have hlen := congrArg List.length h
        rw [List.length_reverse, tailList_length, List.length_nil] at hlen
        omega
    | cons a ta => exact ⟨a, ta, rfl⟩
  rw [ha, List.cons_append]
  rw [show (emitTM k s).run 1
        ⟨⟨EPh.eTail, (tailList k s).length, 0⟩, a :: (ta ++ L),
          (rightOf (g :: R) (tailList k s).length).1,
          (rightOf (g :: R) (tailList k s).length).2⟩
      = (emitTM k s).step
          ⟨⟨EPh.eTail, (tailList k s).length, 0⟩, a :: (ta ++ L),
            (rightOf (g :: R) (tailList k s).length).1,
            (rightOf (g :: R) (tailList k s).length).2⟩ from rfl,
      eTail_step_done k s a (ta ++ L) _ _]
  rfl

#print axioms some_ne_start_of
#print axioms blk_ne_start
#print axioms cellm_ne_start
#print axioms tailList_length
#print axioms tailList_ne_start
#print axioms getD_eq_headD_drop
#print axioms tailGet_eq_drop
#print axioms drop_succ_tail
#print axioms rightOf_cons_headD_tail
#print axioms eTail_write_aux
#print axioms tailList_rev_eq
#print axioms eTail_step_done
#print axioms eTail_run

end EmitTM
end PvsNP
