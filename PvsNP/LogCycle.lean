import PvsNP.LogTM

/-!
# 对数机器的循环证明（brick 4 上半）

把「扫一遍折半」写成语法函数 `sweepFrom`，再证它与机器一致。

判据：零报错、无 sorryAx。
-/

set_option linter.dupNamespace false

namespace PvsNP
open Relation

/-- 一步可达。 -/
def LogStepRel (c c' : Cfg LogQ Γ₅) : Prop := logTM.step c = c'

/-- 多步可达。 -/
def ReachesLog (c c' : Cfg LogQ Γ₅) : Prop := ReflTransGen LogStepRel c c'

theorem reaches_single_log {c c' : Cfg LogQ Γ₅} (h : logTM.step c = c') : ReachesLog c c' :=
  ReflTransGen.single h

theorem ReachesLog_trans {a b c : Cfg LogQ Γ₅} (h1 : ReachesLog a b) (h2 : ReachesLog b c) :
    ReachesLog a c := ReflTransGen.trans h1 h2

namespace LogProof

/-- 扫描一个格子：按当前奇偶状态决定删或留。 -/
def markNext (q : LogQ) (g : Γ₅) : LogQ × Γ₅ :=
  if q.val = 1 then (if g = c1 then (⟨2, by decide⟩, cX) else (q, g))
  else if q.val = 2 then (if g = c1 then (⟨3, by decide⟩, c1) else (q, g))
  else if q.val = 3 then (if g = c1 then (⟨2, by decide⟩, cX) else (q, g))
  else (q, g)

/-- 从右往左处理一整串（输入是反序的块）。 -/
def sweepFrom (q : LogQ) : List Γ₅ → LogQ × List Γ₅
  | [] => (q, [])
  | g :: l => let p := markNext q g; let s := sweepFrom p.1 l; (s.1, p.2 :: s.2)

/-! ## 单格一步 -/

/-- 状态 1 处理一个工作格，左移一格。 -/
theorem sweepStep_1 (K : List Γ₅) (Vr : List Γ₅) (a : Γ₅) (r : List Γ₅)
    (ha : a = c1 ∨ a = cX) :
    logTM.step (Cfg.mk ⟨1, by decide⟩ (Vr ++ cH :: K.reverse) a r) =
      (match Vr with
        | [] => Cfg.mk (markNext ⟨1, by decide⟩ a).1 K.reverse cH
            ((markNext ⟨1, by decide⟩ a).2 :: r)
        | b :: Vr' => Cfg.mk (markNext ⟨1, by decide⟩ a).1 (Vr' ++ cH :: K.reverse) b
            ((markNext ⟨1, by decide⟩ a).2 :: r)) := by
  cases Vr with
  | nil =>
    rcases ha with ha | ha
    · subst ha
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStep.halted_1 (l := cH :: K.reverse) (g := c1) (r := r))]
      simp [logTM, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStep.halted_1 (l := cH :: K.reverse) (g := cX) (r := r))]
      simp [logTM, markNext, ↓reduceIte, hX1, hXH, TM.move]
  | cons b Vr' =>
    rcases ha with ha | ha
    · subst ha
      rw [TM.step,
        ite_eq_right (LogStep.halted_1 (l := b :: Vr' ++ cH :: K.reverse) (g := c1) (r := r))]
      simp [logTM, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      rw [TM.step,
        ite_eq_right (LogStep.halted_1 (l := b :: Vr' ++ cH :: K.reverse) (g := cX) (r := r))]
      simp [logTM, markNext, ↓reduceIte, hX1, hXH, TM.move]

/-- 状态 2 处理一个工作格，左移一格。 -/
theorem sweepStep_2 (K : List Γ₅) (Vr : List Γ₅) (a : Γ₅) (r : List Γ₅)
    (ha : a = c1 ∨ a = cX) :
    logTM.step (Cfg.mk ⟨2, by decide⟩ (Vr ++ cH :: K.reverse) a r) =
      (match Vr with
        | [] => Cfg.mk (markNext ⟨2, by decide⟩ a).1 K.reverse cH
            ((markNext ⟨2, by decide⟩ a).2 :: r)
        | b :: Vr' => Cfg.mk (markNext ⟨2, by decide⟩ a).1 (Vr' ++ cH :: K.reverse) b
            ((markNext ⟨2, by decide⟩ a).2 :: r)) := by
  cases Vr with
  | nil =>
    rcases ha with ha | ha
    · subst ha
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStep.halted_2 (l := cH :: K.reverse) (g := c1) (r := r))]
      simp [logTM, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStep.halted_2 (l := cH :: K.reverse) (g := cX) (r := r))]
      simp [logTM, markNext, ↓reduceIte, hX1, hXH, TM.move]
  | cons b Vr' =>
    rcases ha with ha | ha
    · subst ha
      rw [TM.step,
        ite_eq_right (LogStep.halted_2 (l := b :: Vr' ++ cH :: K.reverse) (g := c1) (r := r))]
      simp [logTM, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      rw [TM.step,
        ite_eq_right (LogStep.halted_2 (l := b :: Vr' ++ cH :: K.reverse) (g := cX) (r := r))]
      simp [logTM, markNext, ↓reduceIte, hX1, hXH, TM.move]

/-- 状态 3 处理一个工作格，左移一格。 -/
theorem sweepStep_3 (K : List Γ₅) (Vr : List Γ₅) (a : Γ₅) (r : List Γ₅)
    (ha : a = c1 ∨ a = cX) :
    logTM.step (Cfg.mk ⟨3, by decide⟩ (Vr ++ cH :: K.reverse) a r) =
      (match Vr with
        | [] => Cfg.mk (markNext ⟨3, by decide⟩ a).1 K.reverse cH
            ((markNext ⟨3, by decide⟩ a).2 :: r)
        | b :: Vr' => Cfg.mk (markNext ⟨3, by decide⟩ a).1 (Vr' ++ cH :: K.reverse) b
            ((markNext ⟨3, by decide⟩ a).2 :: r)) := by
  cases Vr with
  | nil =>
    rcases ha with ha | ha
    · subst ha
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStep.halted_3 (l := cH :: K.reverse) (g := c1) (r := r))]
      simp [logTM, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStep.halted_3 (l := cH :: K.reverse) (g := cX) (r := r))]
      simp [logTM, markNext, ↓reduceIte, hX1, hXH, TM.move]
  | cons b Vr' =>
    rcases ha with ha | ha
    · subst ha
      rw [TM.step,
        ite_eq_right (LogStep.halted_3 (l := b :: Vr' ++ cH :: K.reverse) (g := c1) (r := r))]
      simp [logTM, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      rw [TM.step,
        ite_eq_right (LogStep.halted_3 (l := b :: Vr' ++ cH :: K.reverse) (g := cX) (r := r))]
      simp [logTM, markNext, ↓reduceIte, hX1, hXH, TM.move]

/-! ## 打包：单格一步（状态是变量） -/

theorem sweepStepGen (q : LogQ) (hq : q.val = 1 ∨ q.val = 2 ∨ q.val = 3) (K : List Γ₅)
    (Vr : List Γ₅) (a : Γ₅) (r : List Γ₅) (ha : a = c1 ∨ a = cX) :
    logTM.step (Cfg.mk q (Vr ++ cH :: K.reverse) a r) =
      (match Vr with
        | [] => Cfg.mk (markNext q a).1 K.reverse cH ((markNext q a).2 :: r)
        | b :: Vr' => Cfg.mk (markNext q a).1 (Vr' ++ cH :: K.reverse) b ((markNext q a).2 :: r)) := by
  rcases hq with h1 | h2 | h3
  · have hq1 : q = ⟨1, by decide⟩ := Fin.ext h1
    subst hq1
    exact sweepStep_1 K Vr a r ha
  · have hq2 : q = ⟨2, by decide⟩ := Fin.ext h2
    subst hq2
    exact sweepStep_2 K Vr a r ha
  · have hq3 : q = ⟨3, by decide⟩ := Fin.ext h3
    subst hq3
    exact sweepStep_3 K Vr a r ha

/-- 处理后状态仍在 `{1,2,3}`。 -/
theorem markNext_state (q : LogQ) (hq : q.val = 1 ∨ q.val = 2 ∨ q.val = 3) (a : Γ₅) :
    (markNext q a).1.val = 1 ∨ (markNext q a).1.val = 2 ∨ (markNext q a).1.val = 3 := by
  rcases hq with h1 | h2 | h3
  · have hq1 : q = ⟨1, by decide⟩ := Fin.ext h1
    subst hq1
    by_cases ha : a = c1
    · subst ha; simp [markNext]
    · simp [markNext, ha]
  · have hq2 : q = ⟨2, by decide⟩ := Fin.ext h2
    subst hq2
    by_cases ha : a = c1
    · subst ha; simp [markNext]
    · simp [markNext, ha]
  · have hq3 : q = ⟨3, by decide⟩ := Fin.ext h3
    subst hq3
    by_cases ha : a = c1
    · subst ha; simp [markNext]
    · simp [markNext, ha]

/-- 处理后的格子仍是标记。 -/
theorem markNext_clean (q : LogQ) (hq : q.val = 1 ∨ q.val = 2 ∨ q.val = 3) (a : Γ₅)
    (ha : a = c1 ∨ a = cX) : (markNext q a).2 = c1 ∨ (markNext q a).2 = cX := by
  rcases hq with h1 | h2 | h3
  · have hq1 : q = ⟨1, by decide⟩ := Fin.ext h1
    subst hq1
    rcases ha with ha | ha
    · subst ha; simp [markNext]
    · subst ha; simp [markNext, show cX ≠ c1 from by decide]
  · have hq2 : q = ⟨2, by decide⟩ := Fin.ext h2
    subst hq2
    rcases ha with ha | ha
    · subst ha; simp [markNext]
    · subst ha; simp [markNext, show cX ≠ c1 from by decide]
  · have hq3 : q = ⟨3, by decide⟩ := Fin.ext h3
    subst hq3
    rcases ha with ha | ha
    · subst ha; simp [markNext]
    · subst ha; simp [markNext, show cX ≠ c1 from by decide]

/-! ## 扫完一块 -/

/-- 从「读头落在块的右端格」出发，一直扫到分隔符 `#`。 -/
theorem sweepCell (K : List Γ₅) (Vr : List Γ₅) :
    ∀ (q : LogQ), (q.val = 1 ∨ q.val = 2 ∨ q.val = 3) →
      ∀ (a : Γ₅) (r : List Γ₅), (∀ x ∈ Vr, x = c1 ∨ x = cX) →
        (a = c1 ∨ a = cX) →
        ReachesLog (Cfg.mk q (Vr ++ cH :: K.reverse) a r)
          (Cfg.mk (sweepFrom q (a :: Vr)).1 K.reverse cH
            (((sweepFrom q (a :: Vr)).2).reverse ++ r)) := by
  induction Vr with
  | nil =>
    intro q hq a r _ ha
    have hstep := sweepStepGen q hq K [] a r ha
    exact reaches_single_log (by simpa [sweepFrom] using hstep)
  | cons b Vr' ih =>
    intro q hq a r hV ha
    have hstep := sweepStepGen q hq K (b :: Vr') a r ha
    have hV' : ∀ x ∈ Vr', x = c1 ∨ x = cX := fun x hx => hV x (by simp [hx])
    have hIH := ih (markNext q a).1 (markNext_state q hq a) b ((markNext q a).2 :: r)
      hV' (hV b (by simp))
    have hcomp := ReachesLog_trans (reaches_single_log (by simpa using hstep)) hIH
    simpa [sweepFrom, List.reverse_cons, List.append_assoc] using hcomp

end LogProof
end PvsNP
