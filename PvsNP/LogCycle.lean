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


/-! ## 字符互不相等（给 `simp` 用） -/

@[simp] theorem cX_ne_c1 : cX ≠ c1 := by decide
@[simp] theorem cX_ne_cH : cX ≠ cH := by decide
@[simp] theorem c1_ne_cH : c1 ≠ cH := by decide
@[simp] theorem cH_ne_c1 : cH ≠ c1 := by decide
@[simp] theorem cH_ne_cX : cH ≠ cX := by decide
@[simp] theorem c1_ne_blank : c1 ≠ 0 := by decide
@[simp] theorem cH_ne_blank : cH ≠ 0 := by decide
@[simp] theorem cX_ne_blank : cX ≠ 0 := by decide
@[simp] theorem blank_ne_c1 : (0 : Γ₅) ≠ c1 := by decide
@[simp] theorem blank_ne_cH : (0 : Γ₅) ≠ cH := by decide
@[simp] theorem blank_ne_cX : (0 : Γ₅) ≠ cX := by decide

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


/-! ## 扫前一步：从最右空白进入 -/

/-- 从最右空白（状态 0）进入，扫完整块，停在 `#`。 -/
theorem sweepAll (K : List Γ₅) (U : List Γ₅) (r : List Γ₅)
    (hU : ∀ x ∈ U, x = c1 ∨ x = cX) (hne : U ≠ []) :
    ReachesLog (Cfg.mk ⟨0, by decide⟩ (U ++ cH :: K.reverse) 0 r)
      (Cfg.mk (sweepFrom ⟨1, by decide⟩ U).1 K.reverse cH
        ((sweepFrom ⟨1, by decide⟩ U).2.reverse ++ 0 :: r)) := by
  cases U with
  | nil => exact absurd rfl hne
  | cons a Vr =>
    have hstep : logTM.step (Cfg.mk ⟨0, by decide⟩ ((a :: Vr) ++ cH :: K.reverse) 0 r)
        = Cfg.mk ⟨1, by decide⟩ (Vr ++ cH :: K.reverse) a (0 :: r) := by
      have h := LogStep.step0 (l := a :: (Vr ++ cH :: K.reverse)) (g := 0) (r := r)
      simpa using h
    have hrest := sweepCell K Vr ⟨1, by decide⟩ (Or.inl rfl) a (0 :: r)
      (fun x hx => hU x (by simp [hx])) (hU a (by simp))
    exact ReachesLog_trans (reaches_single_log hstep) hrest

/-! ## 语法侧：计数与终态 -/

/-- 全是死格时：扫完什么都不改，状态还是 1。 -/
theorem sweepFrom_dead (U : List Γ₅) (hU : ∀ x ∈ U, x = cX) :
    sweepFrom ⟨1, by decide⟩ U = (⟨1, by decide⟩, U) := by
  induction U with
  | nil => rfl
  | cons g U' ih =>
    have hg : g = cX := hU g (by simp)
    subst hg
    have hU' : ∀ x ∈ U', x = cX := fun x hx => hU x (by simp [hx])
    have hs := ih hU'
    simp [sweepFrom, markNext, ↓reduceIte]
    exact ⟨by simpa using congrArg Prod.fst hs, by simpa using congrArg Prod.snd hs⟩

/-- 状态落在 `{2,3}` 时，扫完仍落在 `{2,3}`。 -/
theorem markNext_23 (q : LogQ) (hq : q.val = 2 ∨ q.val = 3) (g : Γ₅)
    (hg : g = c1 ∨ g = cX) : (markNext q g).1.val = 2 ∨ (markNext q g).1.val = 3 := by
  rcases hq with h | h
  · have hq2 : q = ⟨2, by decide⟩ := Fin.ext h
    subst hq2
    rcases hg with rfl | rfl <;> simp [markNext]
  · have hq3 : q = ⟨3, by decide⟩ := Fin.ext h
    subst hq3
    rcases hg with rfl | rfl <;> simp [markNext]

theorem sweepFrom_live_state (U : List Γ₅) (hU : ∀ x ∈ U, x = c1 ∨ x = cX) :
    ∀ (q : LogQ), (q.val = 2 ∨ q.val = 3) →
      (sweepFrom q U).1.val = 2 ∨ (sweepFrom q U).1.val = 3 := by
  induction U with
  | nil => intro q hq; simpa [sweepFrom] using hq
  | cons g U' ih =>
    intro q hq
    have hU' : ∀ x ∈ U', x = c1 ∨ x = cX := fun x hx => hU x (by simp [hx])
    have hg : g = c1 ∨ g = cX := hU g (by simp)
    have hnext := markNext_23 q hq g hg
    simpa [sweepFrom] using ih hU' (markNext q g).1 hnext

/-- 活格数 `k ↦ ⌊k/2⌋`（状态 1 与 2 互相归纳）。 -/
theorem sweepFrom_count (U : List Γ₅) (hU : ∀ x ∈ U, x = c1 ∨ x = cX) :
    (sweepFrom ⟨1, by decide⟩ U).2.count c1 = U.count c1 / 2 ∧
    (sweepFrom ⟨2, by decide⟩ U).2.count c1 = (U.count c1 + 1) / 2 ∧
    (sweepFrom ⟨3, by decide⟩ U).2.count c1 = U.count c1 / 2 := by
  induction U with
  | nil => simp [sweepFrom]
  | cons g U' ih =>
    have hU' : ∀ x ∈ U', x = c1 ∨ x = cX := fun x hx => hU x (by simp [hx])
    obtain ⟨ih1, ih2, ih3⟩ := ih hU'
    rcases hU g (by simp) with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · simp [sweepFrom, markNext, ↓reduceIte, List.count_cons]
        exact ih2
      · simp [sweepFrom, markNext, ↓reduceIte, List.count_cons]
        have h3 : List.count c1 (sweepFrom (3 : LogQ) U').2 = List.count c1 U' / 2 := ih3
        omega
      · simp [sweepFrom, markNext, ↓reduceIte, List.count_cons]
        exact ih2
    · refine ⟨?_, ?_, ?_⟩
      · simp [sweepFrom, markNext, ↓reduceIte, List.count_cons]
        exact ih1
      · simp [sweepFrom, markNext, ↓reduceIte, List.count_cons]
        exact ih2
      · simp [sweepFrom, markNext, ↓reduceIte, List.count_cons]
        exact ih3

end LogProof
end PvsNP
