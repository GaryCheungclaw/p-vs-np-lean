/-! ## 4. `dirStep`：按方向选入口的分支机 -/

/-- 改 `start` 不动 `run`（`start` 不出现在 `step` 的判定里）。 -/
theorem run_start_irrel {Q : Type} [DecidableEq Q] (M : TM Q ΓL) (s : Q) (n : ℕ)
    (c : Cfg Q ΓL) :
    ({ M with start := s } : TM Q ΓL).run n c = M.run n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hstep : ({ M with start := s } : TM Q ΓL).step c = M.step c := rfl
    show ({ M with start := s } : TM Q ΓL).run n
        (({ M with start := s } : TM Q ΓL).step c) = M.run n (M.step c)
    rw [hstep, ih]

/-- **`dirStep`**：两支并联的写状态机。`d` 只决定 `start` 落在哪一支的入口。 -/
def dirStep (d : Bool) : TM QD ΓL :=
  if d then orAcc StepB.tail3 BranchMirror.tail3L
  else { orAcc StepB.tail3 BranchMirror.tail3L with
    start := Sum.inr (Sum.inr BranchMirror.tail3L.start) }

theorem dirStep_start_true :
    (dirStep true).start = Sum.inr (Sum.inl StepB.tail3.start) := rfl

theorem dirStep_start_false :
    (dirStep false).start = Sum.inr (Sum.inr BranchMirror.tail3L.start) := rfl

theorem dirStep_accept (d : Bool) : (dirStep d).accept = (Sum.inl 0 : QD) := by
  cases d with
  | true => rfl
  | false => rfl

theorem dirStep_reject (d : Bool) : (dirStep d).reject = (Sum.inl 1 : QD) := by
  cases d with
  | true => rfl
  | false => rfl

/-- 两支的空白符号一致（`seq` / `orAcc` 的交接条件）。 -/
theorem tail3_blank_eq : StepB.tail3.blank = BranchMirror.tail3L.blank := rfl

theorem dirStep_blank (d : Bool) : (dirStep d).blank = StepB.tail3.blank := by
  cases d with
  | true => rfl
  | false => rfl

/-- `dirStep d` 与 `orAcc tail3 tail3L` 只差 `start`，所以 `run` 逐字相同。 -/
theorem dirStep_run_eq (d : Bool) (n : ℕ) (c : Cfg QD ΓL) :
    (dirStep d).run n c = (orAcc StepB.tail3 BranchMirror.tail3L).run n c := by
  cases d with
  | true => rfl
  | false => exact run_start_irrel _ _ n c

/-! ### 4a. 右支（`dir = 1`，格区在光标右） -/

/-- 右支入口（逐字 = `StepB.tail3` 的入口，状态注入进 `QD`）。 -/
def dirStepInR (npad u pad2 kk : ℕ) (L0 R : List ΓL) : Cfg QD ΓL :=
  mq (fun q => Sum.inr (Sum.inl q))
    ⟨Sum.inl (Sum.inl (0 : Fin 4)), L0, x,
      List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
        (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩

/-- `dirStepInR` 那个内层配置（`orAcc_run_*` 要的 `c`）。 -/
def coreR (npad u pad2 kk : ℕ) (L0 R : List ΓL) : Cfg Q3 ΓL :=
  ⟨Sum.inl (Sum.inl (0 : Fin 4)), L0, x,
    List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
      (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩

theorem dirStepInR_eq (npad u pad2 kk : ℕ) (L0 R : List ΓL) :
    dirStepInR npad u pad2 kk L0 R = mq (fun q => Sum.inr (Sum.inl q)) (coreR npad u pad2 kk L0 R) :=
  rfl

theorem dirStepInR_state (npad u pad2 kk : ℕ) (L0 R : List ΓL) :
    (dirStepInR npad u pad2 kk L0 R).state = (dirStep true).start := rfl

/-- 右支出口（逐字 = `StepBFree.tail3_run` 的出口，状态 = 共用接受 `Sum.inl 0`）。 -/
def dirStepOutR (npad u pad2 kk : ℕ) (L0 R : List ΓL) : Cfg QD ΓL :=
  ⟨Sum.inl 0,
    s :: (List.replicate (pad2 - (kk + 1)) w ++
      (x :: (List.replicate (kk + 1) o ++
        ((List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: L0)))),
    o, List.replicate kk o ++ z :: R⟩

/-- **`dirStep_run_right`**：向右那支整趟 + 汇合到共用接受态（多 1 步）。 -/
theorem dirStep_run_right (npad u pad2 kk : ℕ) (L0 R : List ΓL) (h4 : kk + 2 ≤ pad2) :
    (dirStep true).run (StepB.tail3steps npad u pad2 kk + 1) (dirStepInR npad u pad2 kk L0 R)
      = dirStepOutR npad u pad2 kk L0 R := by
  have h3 := StepB.tail3_run npad u pad2 kk L0 R h4
  have hacc : (StepB.tail3.run (StepB.tail3steps npad u pad2 kk) (coreR npad u pad2 kk L0 R)).state
      = StepB.tail3.accept := by
    rw [h3.1]; rfl
  have hmain := orAcc_run_right StepB.tail3 BranchMirror.tail3L
    (coreR npad u pad2 kk L0 R) (StepB.tail3steps npad u pad2 kk) h3.2 hacc
  rw [h3.1] at hmain
  rw [dirStep_run_eq, dirStepInR_eq]
  simpa [dirStepOutR, List.append_assoc] using hmain

/-- **`dirStep_nohalt_right`**：右支全程不停机（两条半句）。 -/
theorem dirStep_nohalt_right (npad u pad2 kk : ℕ) (L0 R : List ΓL) (h4 : kk + 2 ≤ pad2)
    (i : ℕ) (hi : i < StepB.tail3steps npad u pad2 kk + 1) :
    ((dirStep true).run i (dirStepInR npad u pad2 kk L0 R)).state ≠ (dirStep true).accept
      ∧ ((dirStep true).run i (dirStepInR npad u pad2 kk L0 R)).state
        ≠ (dirStep true).reject := by
  have h3 := StepB.tail3_run npad u pad2 kk L0 R h4
  have hmain := orAcc_nohalt_inl StepB.tail3 BranchMirror.tail3L
    (coreR npad u pad2 kk L0 R) (StepB.tail3steps npad u pad2 kk) h3.2 i hi
  rw [dirStep_run_eq, dirStepInR_eq]
  exact hmain

/-! ### 4b. 左支（`dir = 0`，格区在光标左） -/

/-- 左支入口（逐字 = `BranchMirror.tail3LIn`，状态注入进 `QD`）。 -/
def dirStepInL (npad u v : ℕ) (L0 R : List ΓL) : Cfg QD ΓL :=
  mq (fun q => Sum.inr (Sum.inr q)) (BranchMirror.tail3LIn npad u v L0 R)

theorem dirStepInL_state (npad u v : ℕ) (L0 R : List ΓL) :
    (dirStepInL npad u v L0 R).state = (dirStep false).start := rfl

/-- 左支出口（逐字 = `BranchMirror.tail3LOut` 的带子，状态 = 共用接受 `Sum.inl 0`）。 -/
def dirStepOutL (npad u v : ℕ) (L0 R : List ΓL) : Cfg QD ΓL :=
  ⟨Sum.inl 0,
    s :: (List.replicate (v + npad - (u + 1)) w ++
      (x :: (List.replicate (u + 1) o ++ s :: L0))),
    o, List.replicate u o ++ z :: R⟩

/-- **`dirStep_run_left`**：向左那支整趟 + 汇合到共用接受态（多 1 步）。 -/
theorem dirStep_run_left (npad u v : ℕ) (L0 R : List ΓL) (hpad : u + 2 ≤ v + npad) :
    (dirStep false).run (BranchMirror.tail3Lsteps npad u v + 1)
        (dirStepInL npad u v L0 R)
      = dirStepOutL npad u v L0 R := by
  have h3 := BranchMirror.tail3L_run npad u v L0 R hpad
  have hacc : (BranchMirror.tail3L.run (BranchMirror.tail3Lsteps npad u v)
      (BranchMirror.tail3LIn npad u v L0 R)).state = BranchMirror.tail3L.accept := by
    rw [h3.1]; rfl
  have hmain := orAcc_run_left StepB.tail3 BranchMirror.tail3L tail3_blank_eq
    (BranchMirror.tail3LIn npad u v L0 R) (BranchMirror.tail3Lsteps npad u v) h3.2 hacc
  rw [h3.1] at hmain
  rw [dirStep_run_eq]
  have hIn : dirStepInL npad u v L0 R
      = mq (fun q => Sum.inr (Sum.inr q)) (BranchMirror.tail3LIn npad u v L0 R) := rfl
  rw [hIn]
  simpa [dirStepOutL, BranchMirror.tail3LOut, BranchMirror.tail3LOut3] using hmain

/-- **`dirStep_nohalt_left`**：左支全程不停机（两条半句）。 -/
theorem dirStep_nohalt_left (npad u v : ℕ) (L0 R : List ΓL) (hpad : u + 2 ≤ v + npad)
    (i : ℕ) (hi : i < BranchMirror.tail3Lsteps npad u v + 1) :
    ((dirStep false).run i (dirStepInL npad u v L0 R)).state ≠ (dirStep false).accept
      ∧ ((dirStep false).run i (dirStepInL npad u v L0 R)).state
        ≠ (dirStep false).reject := by
  have h3 := BranchMirror.tail3L_run npad u v L0 R hpad
  have hmain := orAcc_nohalt_inr StepB.tail3 BranchMirror.tail3L tail3_blank_eq
    (BranchMirror.tail3LIn npad u v L0 R) (BranchMirror.tail3Lsteps npad u v) h3.2 i hi
  rw [dirStep_run_eq]
  have hIn : dirStepInL npad u v L0 R
      = mq (fun q => Sum.inr (Sum.inr q)) (BranchMirror.tail3LIn npad u v L0 R) := rfl
  rw [hIn]
  exact hmain

end StepBAssemble
end PvsNP

#print axioms PvsNP.StepBAssemble.orAcc_run_right
#print axioms PvsNP.StepBAssemble.orAcc_run_left
#print axioms PvsNP.StepBAssemble.dirStep_run_right
#print axioms PvsNP.StepBAssemble.dirStep_run_left
#print axioms PvsNP.StepBAssemble.dirStep_nohalt_right
#print axioms PvsNP.StepBAssemble.dirStep_nohalt_left
