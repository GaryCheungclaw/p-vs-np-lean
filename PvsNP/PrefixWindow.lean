import PvsNP.WindowCore

/-!
# 带子窗口引理（A2）：`Same` 与一格局部性 `Same_step`

`Same t c d`：状态、头位置、前 `t` 格内容都相同。`Same_step`：`Same t c d` 且头位置 `< t`
⇒ 一步之后仍 `Same t`。这就是「头每步最多走一格，窗口右边界外的差别一步之内读不到」。
零 sorry / 零 axiom。
-/

namespace PvsNP
variable {Q Γ : Type}

def Same (M : TM Q Γ) (r : ℕ) (c d : Cfg Q Γ) : Prop :=
  c.state = d.state ∧ c.left.length = d.left.length ∧
    ∀ j, j < r → cell M c j = cell M d j

theorem Same.mono (M : TM Q Γ) {r r' : ℕ} (h : r' ≤ r) {c d : Cfg Q Γ} (hs : Same M r c d) :
    Same M r' c d :=
  ⟨hs.1, hs.2.1, fun j hj => hs.2.2 j (lt_of_lt_of_le hj h)⟩

theorem cell3_cons_succ (M : TM Q Γ) (a : Γ) (r : List Γ) {k : ℕ} (hk : 0 < k) :
    cell3 M [] a r k = r.getD (k - 1) M.blank := by
  show (a :: r).getD k M.blank = _
  rw [getD_cons_of_pos r a M.blank hk]

theorem move_left_len (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (dir : Dir) :
    (M.move s l a r dir).left.length =
      match dir with | .left => l.length - 1 | .stay => l.length | .right => l.length + 1 := by
  cases dir with
  | stay => simp [TM.move]
  | right => cases r with
    | nil => simp [TM.move]
    | cons b r' => simp [TM.move]
  | left => cases l with
    | nil => simp [TM.move]
    | cons b l' => simp [TM.move]

theorem move_length_le (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (dir : Dir) :
    (M.move s l a r dir).left.length ≤ l.length + 1 := by
  cases dir with
  | stay => simp [TM.move]
  | right => cases r with
    | nil => simp [TM.move]
    | cons b r' => simp [TM.move]
  | left => cases l with
    | nil => simp [TM.move]
    | cons b l' => simp [TM.move]; omega

theorem cell_move_stay (M : TM Q Γ) (c : Cfg Q Γ) (s : Q) (a : Γ) (j : ℕ) :
    cell M (M.move s c.left a c.right .stay) j = if j = c.left.length then a else cell M c j := by
  obtain ⟨st, l, hd, r⟩ := c
  exact cell3_stay M l hd a r j

theorem cell_move_right (M : TM Q Γ) (c : Cfg Q Γ) (s : Q) (a : Γ) (j : ℕ) :
    cell M (M.move s c.left a c.right .right) j = if j = c.left.length then a else cell M c j := by
  obtain ⟨st, l, hd, r⟩ := c
  cases r with
  | nil => exact cell3_right_nil M l hd a j
  | cons b r' => exact cell3_right_cons M l hd a b r' j

theorem cell_stay_ne (M : TM Q Γ) (c : Cfg Q Γ) (s : Q) (a : Γ) {j : ℕ}
    (h : j ≠ c.left.length) :
    cell M (M.move s c.left a c.right .stay) j = cell M c j := by
  obtain ⟨st, l, hd, r⟩ := c
  have h1 := cell3_stay M l hd a r j
  rw [if_neg h] at h1
  exact h1

theorem cell_stay_eq (M : TM Q Γ) (c : Cfg Q Γ) (s : Q) (a : Γ) :
    cell M (M.move s c.left a c.right .stay) c.left.length = a := by
  obtain ⟨st, l, hd, r⟩ := c
  have h1 := cell3_stay M l hd a r l.length
  rw [if_pos rfl] at h1
  exact h1

theorem cell_right_ne (M : TM Q Γ) (c : Cfg Q Γ) (s : Q) (a : Γ) {j : ℕ}
    (h : j ≠ c.left.length) :
    cell M (M.move s c.left a c.right .right) j = cell M c j := by
  obtain ⟨st, l, hd, r⟩ := c
  cases r with
  | nil =>
    have h1 := cell3_right_nil M l hd a j
    rw [if_neg h] at h1
    exact h1
  | cons b r' =>
    have h1 := cell3_right_cons M l hd a b r' j
    rw [if_neg h] at h1
    exact h1

theorem cell_right_eq (M : TM Q Γ) (c : Cfg Q Γ) (s : Q) (a : Γ) :
    cell M (M.move s c.left a c.right .right) c.left.length = a := by
  obtain ⟨st, l, hd, r⟩ := c
  cases r with
  | nil =>
    have h1 := cell3_right_nil M l hd a l.length
    rw [if_pos rfl] at h1
    exact h1
  | cons b r' =>
    have h1 := cell3_right_cons M l hd a b r' l.length
    rw [if_pos rfl] at h1
    exact h1

theorem cell_left_nil_zero (M : TM Q Γ) (s : Q) (a : Γ) (r : List Γ) :
    cell M (M.move s [] a r .left) 0 = M.blank := by
  show cell3 M [] M.blank (a :: r) 0 = M.blank
  rfl

theorem cell_left_nil_one (M : TM Q Γ) (s : Q) (a : Γ) (r : List Γ) :
    cell M (M.move s [] a r .left) 1 = a := by
  show cell3 M [] M.blank (a :: r) 1 = a
  rfl

theorem cell_left_nil_ge (M : TM Q Γ) (s : Q) (a : Γ) (r : List Γ) {j : ℕ} (hj : 2 ≤ j) :
    cell M (M.move s [] a r .left) j = r.getD (j - 2) M.blank := by
  have h1 : cell3 M [] M.blank (a :: r) j = cell3 M [] a r (j - 1) := by
    have := cell3_left_nil (M := M) (h := M.blank) (a := a) (r := r) (j := j)
    rw [if_neg (by omega : ¬ j = 0)] at this
    exact this
  show cell3 M [] M.blank (a :: r) j = r.getD (j - 2) M.blank
  rw [h1, cell3_cons_succ M a r (by omega : 0 < j - 1),
    show j - 1 - 1 = j - 2 by omega]

theorem cell_left_cons_mid (M : TM Q Γ) (s : Q) (l' : List Γ) (b hd a : Γ) (r : List Γ) :
    cell3 M (b :: l') hd r l'.length = b := by
  rw [cell3, tape3, List.reverse_cons, List.append_assoc, List.singleton_append,
    show l'.length = l'.reverse.length by simp, getD_append_len]
  rfl

theorem cell_left_cons_ne (M : TM Q Γ) (s : Q) (l' : List Γ) (b hd a : Γ) (r : List Γ) {j : ℕ}
    (h : j ≠ l'.length + 1) :
    cell M (M.move s (b :: l') a r .left) j = cell3 M (b :: l') hd r j := by
  have h1 : cell3 M l' b (a :: r) j = cell3 M (b :: l') hd r j := by
    have h2 := cell3_left_cons M l' b hd a r (j := j)
    by_cases hj : j = l'.length
    · rw [if_pos hj] at h2
      rw [h2, hj]
      exact (cell_left_cons_mid M s l' b hd a r).symm
    · rw [if_neg hj, if_neg h] at h2
      exact h2
  show cell3 M l' b (a :: r) j = cell3 M (b :: l') hd r j
  exact h1

theorem cell_left_cons_eq (M : TM Q Γ) (s : Q) (l' : List Γ) (b hd a : Γ) (r : List Γ) :
    cell M (M.move s (b :: l') a r .left) (l'.length + 1) = a := by
  have h1 : cell3 M l' b (a :: r) (l'.length + 1) = a := by
    have h2 := cell3_left_cons M l' b hd a r (j := l'.length + 1)
    rw [if_neg (by omega : ¬ l'.length + 1 = l'.length), if_pos rfl] at h2
    exact h2
  show cell3 M l' b (a :: r) (l'.length + 1) = a
  exact h1

theorem getD_right_eq_cell (M : TM Q Γ) (c : Cfg Q Γ) (h : c.left = []) {j : ℕ} (hj : 2 ≤ j) :
    c.right.getD (j - 2) M.blank = cell M c (j - 1) := by
  obtain ⟨st, l, hd, r⟩ := c
  simp only at h
  subst h
  change r.getD (j - 2) M.blank = (hd :: r).getD (j - 1) M.blank
  rw [getD_cons_of_pos r hd M.blank (by omega : 0 < j - 1)]
  rw [show j - 1 - 1 = j - 2 by omega]

theorem Same_step (M : TM Q Γ) [DecidableEq Q] {t : ℕ} {c d : Cfg Q Γ}
    (hs : Same M t c d) (hp : c.left.length < t) : Same M t (M.step c) (M.step d) := by
  obtain ⟨hst, hpos, hcell⟩ := hs
  have hhead : c.head = d.head := by
    have hcc := hcell c.left.length hp
    rw [cell_head M c, hpos, cell_head M d] at hcc
    exact hcc
  by_cases hc : M.halted c
  · have hd : M.halted d := by
      unfold TM.halted at *; rw [← hst]; exact hc
    rw [M.step_of_halted hc, M.step_of_halted hd]
    exact ⟨hst, hpos, hcell⟩
  · have hd : ¬ M.halted d := by
      unfold TM.halted at *; rw [← hst]; exact hc
    have hcell3 : ∀ j, j < t →
        cell3 M c.left c.head c.right j = cell3 M d.left d.head d.right j := hcell
    cases hdel : M.δ c.state c.head with
    | mk s rest =>
     cases rest with
     | mk a dir =>
      have hdel2 : M.δ d.state d.head = (s, (a, dir)) := by
        rw [← hst, ← hhead]; exact hdel
      have hstep : M.step c = M.move s c.left a c.right dir := by
        simp only [TM.step, hc, hdel, ite_false]
      have hstep2 : M.step d = M.move s d.left a d.right dir := by
        simp only [TM.step, hd, hdel2, ite_false]
      rw [hstep, hstep2]
      refine ⟨?_, ?_, ?_⟩
      · simp only [move_state]
      · rw [move_left_len, move_left_len, hpos]
      · intro j hj
        cases dir with
        | stay =>
          rw [cell_move_stay (M := M) (c := c) (s := s) (a := a),
            cell_move_stay (M := M) (c := d) (s := s) (a := a), hpos]
          split_ifs with h
          · rfl
          · exact hcell j (by omega)
        | right =>
          rw [cell_move_right (M := M) (c := c) (s := s) (a := a),
            cell_move_right (M := M) (c := d) (s := s) (a := a), hpos]
          split_ifs with h
          · rfl
          · exact hcell j (by omega)
        | left =>
          cases hl : c.left with
          | nil =>
            have hdl : d.left = [] := by
              have h0 : d.left.length = 0 := by rw [← hpos]; simp [hl]
              exact List.eq_nil_of_length_eq_zero h0
            rw [hdl]
            by_cases hj0 : j = 0
            · rw [hj0, cell_left_nil_zero M s a c.right, cell_left_nil_zero M s a d.right]
            · by_cases hj1 : j = 1
              · rw [hj1, cell_left_nil_one M s a c.right, cell_left_nil_one M s a d.right]
              · have hj2 : 2 ≤ j := by omega
                rw [cell_left_nil_ge M s a c.right hj2,
                  cell_left_nil_ge M s a d.right hj2,
                  getD_right_eq_cell M c hl hj2, getD_right_eq_cell M d hdl hj2]
                exact hcell (j - 1) (by omega)
          | cons b l' =>
            have hne : d.left ≠ [] := by
              intro h0
              have h0' : c.left.length = 0 := by rw [hpos, h0]; rfl
              rw [hl] at h0'
              exact absurd h0' (by simp)
            obtain ⟨b', l'', hdl⟩ := List.exists_cons_of_ne_nil hne
            have hlen : l''.length = l'.length := by
              have h2 : (b' :: l'').length = (b :: l').length := by rw [← hdl, ← hpos, hl]
              simpa using h2
            rw [hdl]
            by_cases hje : j = l'.length + 1
            · rw [hje, cell_left_cons_eq M s l' b c.head a c.right,
                show l'.length + 1 = l''.length + 1 by rw [hlen],
                cell_left_cons_eq M s l'' b' d.head a d.right]
            · rw [cell_left_cons_ne M s l' b c.head a c.right hje]
              rw [cell_left_cons_ne M s l'' b' d.head a d.right
                (by rw [hlen]; exact hje)]
              rw [hl, hdl] at hcell3
              exact hcell3 j hj

end PvsNP

