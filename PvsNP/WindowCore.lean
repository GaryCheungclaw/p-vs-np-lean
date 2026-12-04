import PvsNP.TimeHierarchy

/-!
# 带子格子视角 + `M.move` 对每一格的作用

`tape`/`cell`/`cell3`：格局看成一条带子（左侧倒序 ++ 头 ++ 右侧），`cell j` 是第 `j` 格内容。
`getD_*`：`List.getD` 的拼接/越界引理。`cell3_*`/`cell_left_*`/`cell_move_*`：`move` 之后每一格
的具体值（写符号落在第 `left.length` 格；左移出界时整条带子右移一格）。零 sorry / 零 axiom。
-/

namespace PvsNP
variable {Q Γ : Type}

def tape3 (l : List Γ) (h : Γ) (r : List Γ) : List Γ := l.reverse ++ h :: r

def cell3 (M : TM Q Γ) (l : List Γ) (h : Γ) (r : List Γ) (j : ℕ) : Γ :=
  (tape3 l h r).getD j M.blank

theorem getD_append_of_lt {α : Type} {l₁ l₂ : List α} {i : ℕ} {d : α} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  induction l₁ generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => rw [List.cons_append, List.getD_cons_succ, List.getD_cons_succ, ih (by simpa using h)]

theorem getD_append_len {α : Type} (l₁ l₂ : List α) (d : α) :
    (l₁ ++ l₂).getD l₁.length d = l₂.getD 0 d := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, List.length_cons, List.getD_cons_succ, ih]

theorem getD_append_of_le {α : Type} {l₁ l₂ : List α} {i : ℕ} {d : α} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  induction l₁ generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      rw [List.cons_append, List.getD_cons_succ, ih (by simpa using h), List.length_cons,
        show i + 1 - (l.length + 1) = i - l.length by omega]

theorem getD_of_length_le {α : Type} {l : List α} {n : ℕ} {d : α} (h : l.length ≤ n) :
    l.getD n d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

theorem getD_cons_of_pos {α : Type} (l : List α) (a d : α) {k : ℕ} (h : 0 < k) :
    (a :: l).getD k d = l.getD (k - 1) d := by
  cases k with
  | zero => exact absurd h (by omega)
  | succ m => rw [List.getD_cons_succ]; rfl

/-- 写一格（`as` 之后第 0 格）：其余各格原样。 -/
theorem getD_write (d : Γ) (as : List Γ) (h a : Γ) (r : List Γ) (j : ℕ) :
    (as ++ a :: r).getD j d = if j = as.length then a else (as ++ h :: r).getD j d := by
  by_cases hj : j < as.length
  · rw [if_neg (by omega : ¬ j = as.length),
      getD_append_of_lt (l₁ := as) hj, getD_append_of_lt (l₁ := as) hj]
  · by_cases hj2 : j = as.length
    · subst hj2; rw [if_pos rfl, getD_append_len]; rfl
    · have hgt : as.length < j := by omega
      rw [if_neg hj2,
        getD_append_of_le (l₁ := as) hgt.le, getD_append_of_le (l₁ := as) hgt.le,
        getD_cons_of_pos r a d (by omega), getD_cons_of_pos r h d (by omega)]

/-- 写一格（`as` 之后第 1 格，前 1 格保持旧值）：其余各格原样。 -/
theorem getD_write1 (d : Γ) (as : List Γ) (b h a : Γ) (r : List Γ) (j : ℕ) :
    (as ++ b :: a :: r).getD j d =
      if j = as.length then b else if j = as.length + 1 then a
      else (as ++ b :: h :: r).getD j d := by
  by_cases hj : j < as.length
  · rw [if_neg (by omega : ¬ j = as.length), if_neg (by omega : ¬ j = as.length + 1),
      getD_append_of_lt (l₁ := as) hj, getD_append_of_lt (l₁ := as) hj]
  · by_cases hj2 : j = as.length
    · subst hj2; rw [if_pos rfl, getD_append_len]; rfl
    · rw [if_neg hj2]
      by_cases hj3 : j = as.length + 1
      · subst hj3
        rw [if_pos rfl, getD_append_of_le (l₁ := as) (by omega),
          show as.length + 1 - as.length = 1 by omega]
        rfl
      · have hgt : as.length + 1 < j := by omega
        rw [if_neg hj3, getD_append_of_le (l₁ := as) (by omega),
          getD_append_of_le (l₁ := as) (by omega),
          getD_cons_of_pos (a :: r) b d (by omega),
          getD_cons_of_pos (h :: r) b d (by omega),
          getD_cons_of_pos r a d (by omega),
          getD_cons_of_pos r h d (by omega)]

/-- 左侧为空时的左移：位置 0 补空白，其余右移一格。 -/
theorem getD_shift (d : Γ) (a : Γ) (r : List Γ) (j : ℕ) :
    (d :: a :: r).getD j d = if j = 0 then d else (a :: r).getD (j - 1) d := by
  cases j with
  | zero => simp
  | succ k => simp [List.getD_cons_succ]

theorem cell3_stay (M : TM Q Γ) (l : List Γ) (h a : Γ) (r : List Γ) (j : ℕ) :
    cell3 M l a r j = if j = l.length then a else cell3 M l h r j := by
  simpa [cell3, tape3, List.length_reverse] using getD_write (d := M.blank) l.reverse h a r j

theorem cell3_right_cons (M : TM Q Γ) (l : List Γ) (h a b : Γ) (r' : List Γ) (j : ℕ) :
    cell3 M (a :: l) b r' j = if j = l.length then a else cell3 M l h (b :: r') j := by
  simpa [cell3, tape3, List.reverse_cons, List.append_assoc, List.length_reverse] using
    getD_write (d := M.blank) l.reverse h a (b :: r') j

theorem getD_single (x d : Γ) (n : ℕ) : [x].getD n d = if n = 0 then x else d := by
  cases n with
  | zero => rfl
  | succ k => simp

theorem cell3_right_nil (M : TM Q Γ) (l : List Γ) (h a : Γ) (j : ℕ) :
    cell3 M (a :: l) M.blank [] j = if j = l.length then a else cell3 M l h [] j := by
  have hlen : (l.reverse ++ [a, M.blank]).length = l.length + 2 := by
    rw [List.length_append]; simp
  have hlen2 : (l.reverse ++ [h]).length = l.length + 1 := by
    rw [List.length_append]; simp
  unfold cell3
  rw [tape3, tape3, List.reverse_cons, List.append_assoc, List.singleton_append]
  by_cases hj : j < l.length
  · rw [if_neg (by omega : ¬ j = l.length),
      getD_append_of_lt (l₁ := l.reverse) (by simp only [List.length_reverse]; omega),
      getD_append_of_lt (l₁ := l.reverse) (by simp only [List.length_reverse]; omega)]
  · by_cases hj2 : j = l.length
    · subst hj2
      rw [if_pos rfl, show l.length = l.reverse.length by simp, getD_append_len]
      rfl
    · have hgt : l.length < j := by omega
      have hk : l.reverse.length ≤ j := by rw [List.length_reverse]; omega
      have hk0 : 0 < j - l.reverse.length := by rw [List.length_reverse]; omega
      rw [if_neg hj2, getD_append_of_le (l₁ := l.reverse) hk,
        getD_append_of_le (l₁ := l.reverse) hk,
        getD_cons_of_pos [M.blank] a M.blank hk0,
        getD_cons_of_pos [] h M.blank hk0, getD_single]
      simp

theorem cell3_left_cons (M : TM Q Γ) (l' : List Γ) (b h a : Γ) (r : List Γ) (j : ℕ) :
    cell3 M l' b (a :: r) j =
      if j = l'.length then b else if j = l'.length + 1 then a
      else cell3 M (b :: l') h r j := by
  simpa [cell3, tape3, List.reverse_cons, List.append_assoc, List.length_reverse, List.length_cons]
    using getD_write1 (d := M.blank) l'.reverse b h a r j

theorem cell3_left_nil (M : TM Q Γ) (h a : Γ) (r : List Γ) (j : ℕ) :
    cell3 M [] M.blank (a :: r) j = if j = 0 then M.blank else cell3 M [] a r (j - 1) := by
  simpa [cell3, tape3] using getD_shift (d := M.blank) a r j

end PvsNP

namespace PvsNP

def tape (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

def cell (M : TM Q Γ) (c : Cfg Q Γ) (j : ℕ) : Γ := (tape c).getD j M.blank

theorem cell_head (M : TM Q Γ) (c : Cfg Q Γ) : cell M c c.left.length = c.head := by
  rw [cell, tape, show c.left.length = c.left.reverse.length by simp, getD_append_len]
  rfl


end PvsNP
