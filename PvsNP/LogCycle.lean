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
@[simp] theorem cC_ne_c1 : cC ≠ c1 := by decide
@[simp] theorem cC_ne_cX : cC ≠ cX := by decide
@[simp] theorem cC_ne_cH : cC ≠ cH := by decide
@[simp] theorem cC_ne_blank : cC ≠ 0 := by decide
@[simp] theorem cH_ne_cC : cH ≠ cC := by decide
@[simp] theorem c1_ne_cC : c1 ≠ cC := by decide
@[simp] theorem blank_ne_cC : (0 : Γ₅) ≠ cC := by decide
@[simp] theorem cX_ne_cC : cX ≠ cC := by decide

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


/-! ## 三段走带（计数、回来、清场） -/

/-- 状态 4 往左走过计数器，停在最左空白。 -/
theorem walkL4 (zs : List Γ₅) (hz : ∀ z ∈ zs, z = c1) :
    ∀ (a : Γ₅) (r : List Γ₅), a = c1 →
      ReachesLog (Cfg.mk ⟨4, by decide⟩ zs a r)
        (Cfg.mk ⟨4, by decide⟩ [] 0 (zs.reverse ++ a :: r)) := by
  induction zs with
  | nil =>
    intro a r ha
    refine reaches_single_log ?_
    have h := LogStep.step4_other (g := a) (l := []) (r := r) (by rw [ha]; decide)
    simpa using h
  | cons b zs' ih =>
    intro a r ha
    have hb : b = c1 := hz b (by simp)
    have hz' : ∀ z ∈ zs', z = c1 := fun z hzz => hz z (by simp [hzz])
    have hstep : logTM.step (Cfg.mk ⟨4, by decide⟩ (b :: zs') a r)
        = Cfg.mk ⟨4, by decide⟩ zs' b (a :: r) := by
      have h := LogStep.step4_other (g := a) (l := b :: zs') (r := r) (by rw [ha]; decide)
      simpa using h
    have hrest := ih hz' b (a :: r) hb
    refine ReachesLog_trans (reaches_single_log hstep) ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest

/-- 状态 5 往右走回最右空白，转状态 0。 -/
theorem walkR5 (zs : List Γ₅) (hz : ∀ z ∈ zs, z ≠ 0) :
    ∀ (A : List Γ₅) (b : Γ₅), b ≠ 0 →
      ReachesLog (Cfg.mk ⟨5, by decide⟩ A b (zs ++ [0]))
        (Cfg.mk ⟨0, by decide⟩ (zs.reverse ++ b :: A) 0 []) := by
  induction zs with
  | nil =>
    intro A b hb
    have h1 : logTM.step (Cfg.mk ⟨5, by decide⟩ A b ([] ++ [0])) = Cfg.mk ⟨5, by decide⟩ (b :: A) 0 [] := by
      have h := LogStep.step5_other (g := b) (l := A) (r := ([0] : List Γ₅)) hb
      simpa using h
    have h2 : logTM.step (Cfg.mk ⟨5, by decide⟩ (b :: A) 0 ([] : List Γ₅)) = Cfg.mk ⟨0, by decide⟩ (b :: A) 0 [] := by
      have h := LogStep.step5_blank (b :: A) ([] : List Γ₅)
      simpa using h
    exact ReachesLog_trans (reaches_single_log h1) (reaches_single_log h2)
  | cons c zs' ih =>
    intro A b hb
    have hc : c ≠ 0 := hz c (by simp)
    have hz' : ∀ z ∈ zs', z ≠ 0 := fun z hzz => hz z (by simp [hzz])
    have hstep : logTM.step (Cfg.mk ⟨5, by decide⟩ A b (c :: zs' ++ [0]))
        = Cfg.mk ⟨5, by decide⟩ (b :: A) c (zs' ++ [0]) := by
      have h := LogStep.step5_other (g := b) (l := A) (r := c :: zs' ++ [0]) hb
      simpa using h
    have hrest := ih hz' (b :: A) c hc
    refine ReachesLog_trans (reaches_single_log hstep) ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest

/-- 状态 6 往右把块全写成空白，撞到最右空白就接受。 -/
theorem walkR6 (zs : List Γ₅) (hz : ∀ z ∈ zs, z ≠ 0) :
    ∀ (A : List Γ₅) (b : Γ₅), b ≠ 0 →
      ReachesLog (Cfg.mk ⟨6, by decide⟩ A b (zs ++ [0]))
        (Cfg.mk ⟨7, by decide⟩ (List.replicate zs.length 0 ++ (0 :: A)) 0 []) := by
  induction zs with
  | nil =>
    intro A b hb
    have h1 : logTM.step (Cfg.mk ⟨6, by decide⟩ A b ([] ++ [0])) = Cfg.mk ⟨6, by decide⟩ (0 :: A) 0 [] := by
      have h := LogStep.step6_other (g := b) (l := A) (r := ([0] : List Γ₅)) hb
      simpa using h
    have h2 : logTM.step (Cfg.mk ⟨6, by decide⟩ (0 :: A) 0 ([] : List Γ₅)) = Cfg.mk ⟨7, by decide⟩ (0 :: A) 0 [] := by
      have h := LogStep.step6_blank (0 :: A) ([] : List Γ₅)
      simpa using h
    exact ReachesLog_trans (reaches_single_log h1) (reaches_single_log h2)
  | cons c zs' ih =>
    intro A b hb
    have hc : c ≠ 0 := hz c (by simp)
    have hz' : ∀ z ∈ zs', z ≠ 0 := fun z hzz => hz z (by simp [hzz])
    have hstep : logTM.step (Cfg.mk ⟨6, by decide⟩ A b (c :: zs' ++ [0]))
        = Cfg.mk ⟨6, by decide⟩ (0 :: A) c (zs' ++ [0]) := by
      have h := LogStep.step6_other (g := b) (l := A) (r := c :: zs' ++ [0]) hb
      simpa using h
    have hrest := ih hz' (0 :: A) c hc
    refine ReachesLog_trans (reaches_single_log hstep) ?_
    simpa [List.reverse_cons, List.append_assoc, List.replicate_succ'] using hrest


/-- 状态 5 往右走过 `rest`（非空白），停在末尾空白，转状态 0。 -/
theorem walkR5' (rest : List Γ₅) :
    ∀ (hrest : ∀ z ∈ rest, z ≠ 0) (A : List Γ₅),
      ReachesLog (Cfg.mk ⟨5, by decide⟩ A ((rest ++ [0]).headD (0 : Γ₅)) ((rest ++ [0]).tail))
        (Cfg.mk ⟨0, by decide⟩ (rest.reverse ++ A) 0 []) := by
  induction rest with
  | nil =>
    intro hrest A
    have h : logTM.step (Cfg.mk ⟨5, by decide⟩ A 0 ([] : List Γ₅)) = Cfg.mk ⟨0, by decide⟩ A 0 [] := by
      have hb := LogStep.step5_blank A ([] : List Γ₅)
      simpa using hb
    exact reaches_single_log h
  | cons c rest' ih =>
    intro hrest A
    have hc : c ≠ 0 := hrest c (by simp)
    have hrest' : ∀ z ∈ rest', z ≠ 0 := fun z hz => hrest z (by simp [hz])
    have hstep : logTM.step
        (Cfg.mk ⟨5, by decide⟩ A (((c :: rest') ++ [0]).headD (0 : Γ₅)) (((c :: rest') ++ [0]).tail))
        = Cfg.mk ⟨5, by decide⟩ (c :: A) ((rest' ++ [0]).headD (0 : Γ₅)) ((rest' ++ [0]).tail) := by
      have h := LogStep.step5_other (g := c) (l := A) (r := rest' ++ [0]) hc
      simpa using h
    have hrest2 := ih hrest' (c :: A)
    refine ReachesLog_trans (reaches_single_log hstep) ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest2

/-- 计数器加一：从 `#` 出发，往左写一个 `1`，再回到最右空白。 -/
theorem bump (L W2 : List Γ₅) (hL : ∀ x ∈ L, x = c1) (hW2 : ∀ x ∈ W2, x ≠ 0)
    (q : LogQ) (hq : q.val = 2 ∨ q.val = 3) :
    ReachesLog (Cfg.mk q L cH (W2 ++ [0]))
      (Cfg.mk ⟨0, by decide⟩ (W2.reverse ++ cH :: L ++ [c1]) 0 []) := by
  -- `#` 及其右边都不含空白
  have hcW2 : ∀ z ∈ (cH :: W2), z ≠ 0 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · simp
    · exact hW2 z hz'
  rcases hq with h2 | h3
  · have hq2 : q = ⟨2, by decide⟩ := Fin.ext h2
    subst hq2
    cases L with
    | nil =>
      have h1 : logTM.step (Cfg.mk ⟨2, by decide⟩ ([] : List Γ₅) cH (W2 ++ [0]))
          = Cfg.mk ⟨4, by decide⟩ [] 0 ((cH :: W2) ++ [0]) := by
        have h := LogStep.step2_H (l := ([] : List Γ₅)) (r := W2 ++ [0])
        simpa using h
      have h2' : logTM.step (Cfg.mk ⟨4, by decide⟩ ([] : List Γ₅) 0 (((cH :: W2)) ++ [0]))
          = Cfg.mk ⟨5, by decide⟩ (c1 :: []) ((((cH :: W2)) ++ [0]).headD (0 : Γ₅)) ((((cH :: W2)) ++ [0]).tail) := by
        have h := LogStep.step4_blank (l := ([] : List Γ₅)) (r := (cH :: W2) ++ [0])
        simpa using h
      have h3' := walkR5' (cH :: W2) hcW2 [c1]
      refine ReachesLog_trans (ReachesLog_trans (reaches_single_log h1) (reaches_single_log h2')) ?_
      simpa using h3'
    | cons b L' =>
      have hb : b = c1 := hL b (by simp)
      have hL' : ∀ x ∈ L', x = c1 := fun x hx => hL x (by simp [hx])
      have hstep : logTM.step (Cfg.mk ⟨2, by decide⟩ (b :: L') cH (W2 ++ [0]))
          = Cfg.mk ⟨4, by decide⟩ L' b (cH :: W2 ++ [0]) := by
        have h := LogStep.step2_H (l := b :: L') (r := W2 ++ [0])
        simpa using h
      have hwalk := walkL4 L' hL' b (cH :: W2 ++ [0]) hb
      have h4 : logTM.step (Cfg.mk ⟨4, by decide⟩ ([] : List Γ₅) 0 (L'.reverse ++ b :: cH :: W2 ++ [0]))
          = Cfg.mk ⟨5, by decide⟩ (c1 :: [])
              ((L'.reverse ++ b :: cH :: W2 ++ [0]).headD (0 : Γ₅))
              ((L'.reverse ++ b :: cH :: W2 ++ [0]).tail) := by
        have h := LogStep.step4_blank (l := ([] : List Γ₅)) (r := L'.reverse ++ b :: cH :: W2 ++ [0])
        simpa using h
      have hmem : ∀ z ∈ (L'.reverse ++ b :: cH :: W2), z ≠ 0 := by
        intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · have hz' : z ∈ L' := List.mem_reverse.mp hz1
          have hzc : z = c1 := hL' z hz'
          rw [hzc]; exact c1_ne_blank
        · rcases List.mem_cons.mp hz2 with rfl | hz3
          · rw [hb]; exact c1_ne_blank
          · exact hcW2 z hz3
      have h5 := walkR5' (L'.reverse ++ b :: cH :: W2) hmem [c1]
      refine ReachesLog_trans (ReachesLog_trans (reaches_single_log hstep) hwalk) ?_
      refine ReachesLog_trans (reaches_single_log (by simpa [List.append_assoc] using h4)) ?_
      simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using h5
  · have hq3 : q = ⟨3, by decide⟩ := Fin.ext h3
    subst hq3
    cases L with
    | nil =>
      have h1 : logTM.step (Cfg.mk ⟨3, by decide⟩ ([] : List Γ₅) cH (W2 ++ [0]))
          = Cfg.mk ⟨4, by decide⟩ [] 0 ((cH :: W2) ++ [0]) := by
        have h := LogStep.step3_H (l := ([] : List Γ₅)) (r := W2 ++ [0])
        simpa using h
      have h2' : logTM.step (Cfg.mk ⟨4, by decide⟩ ([] : List Γ₅) 0 (((cH :: W2)) ++ [0]))
          = Cfg.mk ⟨5, by decide⟩ (c1 :: []) ((((cH :: W2)) ++ [0]).headD (0 : Γ₅)) ((((cH :: W2)) ++ [0]).tail) := by
        have h := LogStep.step4_blank (l := ([] : List Γ₅)) (r := (cH :: W2) ++ [0])
        simpa using h
      have h3' := walkR5' (cH :: W2) hcW2 [c1]
      refine ReachesLog_trans (ReachesLog_trans (reaches_single_log h1) (reaches_single_log h2')) ?_
      simpa using h3'
    | cons b L' =>
      have hb : b = c1 := hL b (by simp)
      have hL' : ∀ x ∈ L', x = c1 := fun x hx => hL x (by simp [hx])
      have hstep : logTM.step (Cfg.mk ⟨3, by decide⟩ (b :: L') cH (W2 ++ [0]))
          = Cfg.mk ⟨4, by decide⟩ L' b (cH :: W2 ++ [0]) := by
        have h := LogStep.step3_H (l := b :: L') (r := W2 ++ [0])
        simpa using h
      have hwalk := walkL4 L' hL' b (cH :: W2 ++ [0]) hb
      have h4 : logTM.step (Cfg.mk ⟨4, by decide⟩ ([] : List Γ₅) 0 (L'.reverse ++ b :: cH :: W2 ++ [0]))
          = Cfg.mk ⟨5, by decide⟩ (c1 :: [])
              ((L'.reverse ++ b :: cH :: W2 ++ [0]).headD (0 : Γ₅))
              ((L'.reverse ++ b :: cH :: W2 ++ [0]).tail) := by
        have h := LogStep.step4_blank (l := ([] : List Γ₅)) (r := L'.reverse ++ b :: cH :: W2 ++ [0])
        simpa using h
      have hmem : ∀ z ∈ (L'.reverse ++ b :: cH :: W2), z ≠ 0 := by
        intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · have hz' : z ∈ L' := List.mem_reverse.mp hz1
          have hzc : z = c1 := hL' z hz'
          rw [hzc]; exact c1_ne_blank
        · rcases List.mem_cons.mp hz2 with rfl | hz3
          · rw [hb]; exact c1_ne_blank
          · exact hcW2 z hz3
      have h5 := walkR5' (L'.reverse ++ b :: cH :: W2) hmem [c1]
      refine ReachesLog_trans (ReachesLog_trans (reaches_single_log hstep) hwalk) ?_
      refine ReachesLog_trans (reaches_single_log (by simpa [List.append_assoc] using h4)) ?_
      simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using h5


/-- 扫完的块仍然只含标记。 -/
theorem sweepFrom_clean (U : List Γ₅) (hU : ∀ y ∈ U, y = c1 ∨ y = cX) :
    ∀ (q : LogQ), (q.val = 1 ∨ q.val = 2 ∨ q.val = 3) →
      ∀ x ∈ (sweepFrom q U).2, x = c1 ∨ x = cX := by
  induction U with
  | nil => intro q hq x hx; simp [sweepFrom] at hx
  | cons g U' ih =>
    intro q hq x hx
    have hg : g = c1 ∨ g = cX := hU g (by simp)
    have hU' : ∀ y ∈ U', y = c1 ∨ y = cX := fun y hy => hU y (by simp [hy])
    have hnext := markNext_state q hq g
    have hcell := markNext_clean q hq g hg
    have hrest := ih hU' (markNext q g).1 hnext x
    simp only [sweepFrom, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hcell
    · exact hrest hx'

/-- 从状态 1 扫完，终态只可能是 1／2／3。 -/
theorem sweepFrom_state_123 (U : List Γ₅) (hU : ∀ y ∈ U, y = c1 ∨ y = cX) :
    (sweepFrom ⟨1, by decide⟩ U).1.val = 1 ∨ (sweepFrom ⟨1, by decide⟩ U).1.val = 2 ∨
      (sweepFrom ⟨1, by decide⟩ U).1.val = 3 := by
  induction U with
  | nil => simp [sweepFrom]
  | cons g U' ih =>
    have hg : g = c1 ∨ g = cX := hU g (by simp)
    have hU' : ∀ y ∈ U', y = c1 ∨ y = cX := fun y hy => hU y (by simp [hy])
    rcases hg with rfl | rfl
    · have h23 := sweepFrom_live_state U' hU' ⟨2, by decide⟩ (Or.inl rfl)
      simpa [sweepFrom, markNext] using Or.inr h23
    · simpa [sweepFrom, markNext] using ih hU'

/-- 终态是 1 说明这一轮没见到活格。 -/
theorem sweepFrom_state_one_dead (U : List Γ₅) (hU : ∀ y ∈ U, y = c1 ∨ y = cX)
    (h1 : (sweepFrom ⟨1, by decide⟩ U).1.val = 1) : U.count c1 = 0 := by
  induction U with
  | nil => simp
  | cons g U' ih =>
    have hg : g = c1 ∨ g = cX := hU g (by simp)
    have hU' : ∀ y ∈ U', y = c1 ∨ y = cX := fun y hy => hU y (by simp [hy])
    rcases hg with rfl | rfl
    · have h23 := sweepFrom_live_state U' hU' ⟨2, by decide⟩ (Or.inl rfl)
      simp only [sweepFrom, markNext, ↓reduceIte] at h1
      rcases h23 with h | h <;> rw [h] at h1 <;> exact absurd h1 (by decide)
    · simp only [sweepFrom, markNext, ↓reduceIte] at h1
      have := ih hU' h1
      simpa [List.count_cons] using this

/-- `0^n ++ (0 :: A) = 0 :: (0^n ++ A)`。 -/
theorem replicate_blank_cons (n : ℕ) :
    ∀ (A : List Γ₅),
      List.replicate n (0 : Γ₅) ++ (0 :: A) = 0 :: (List.replicate n (0 : Γ₅) ++ A) := by
  induction n with
  | zero => intro A; rfl
  | succ k ih =>
    intro A
    rw [List.replicate_succ, List.cons_append, ih A, List.cons_append]

/-- 状态 6 往右清场到接受（`rest` 形式）。 -/
theorem walkR6' (rest : List Γ₅) :
    ∀ (hrest : ∀ z ∈ rest, z ≠ 0) (A : List Γ₅),
      ReachesLog (Cfg.mk ⟨6, by decide⟩ A ((rest ++ [0]).headD (0 : Γ₅)) ((rest ++ [0]).tail))
        (Cfg.mk ⟨7, by decide⟩ (List.replicate rest.length 0 ++ A) 0 []) := by
  induction rest with
  | nil =>
    intro hrest A
    have h : logTM.step (Cfg.mk ⟨6, by decide⟩ A 0 ([] : List Γ₅)) = Cfg.mk ⟨7, by decide⟩ A 0 [] := by
      have hb := LogStep.step6_blank A ([] : List Γ₅)
      simpa using hb
    exact reaches_single_log h
  | cons c rest' ih =>
    intro hrest A
    have hc : c ≠ 0 := hrest c (by simp)
    have hrest' : ∀ z ∈ rest', z ≠ 0 := fun z hz => hrest z (by simp [hz])
    have hstep : logTM.step
        (Cfg.mk ⟨6, by decide⟩ A (((c :: rest') ++ [0]).headD (0 : Γ₅)) (((c :: rest') ++ [0]).tail))
        = Cfg.mk ⟨6, by decide⟩ (0 :: A) ((rest' ++ [0]).headD (0 : Γ₅)) ((rest' ++ [0]).tail) := by
      have h := LogStep.step6_other (g := c) (l := A) (r := rest' ++ [0]) hc
      simpa using h
    have hrest2 := ih hrest' (0 :: A)
    refine ReachesLog_trans (reaches_single_log (by simpa using hstep)) ?_
    simpa [List.replicate_succ, List.append_assoc, replicate_blank_cons] using hrest2


/-! ## 两条轮出口 -/

/-- 这一轮已经没有活格：清场、接受。 -/
theorem round_dead (K U : List Γ₅) (hK : ∀ x ∈ K, x = c1)
    (hU : ∀ x ∈ U, x = c1 ∨ x = cX) (hne : U ≠ []) (hdead : U.count c1 = 0) :
    ReachesLog (Cfg.mk ⟨0, by decide⟩ (U ++ cH :: K.reverse) 0 [])
      (Cfg.mk ⟨7, by decide⟩ (List.replicate U.length 0 ++ (cH :: K.reverse)) 0 []) := by
  have hUx : ∀ x ∈ U, x = cX := by
    intro x hx
    rcases hU x hx with h | h
    · subst h
      exact absurd hx (List.count_eq_zero.mp hdead)
    · exact h
  have hsw := sweepAll K U [] hU hne
  have hdeadU : sweepFrom ⟨1, by decide⟩ U = (⟨1, by decide⟩, U) := sweepFrom_dead U hUx
  have hH : logTM.step (Cfg.mk ⟨1, by decide⟩ K.reverse cH (U.reverse ++ [0]))
      = Cfg.mk ⟨6, by decide⟩ (cH :: K.reverse) ((U.reverse ++ [0]).headD (0 : Γ₅))
          ((U.reverse ++ [0]).tail) := by
    have h := LogStep.step1_H (l := K.reverse) (r := U.reverse ++ [0])
    simpa using h
  have hrest : ∀ z ∈ U.reverse, z ≠ 0 := by
    intro z hz
    have hz' : z ∈ U := List.mem_reverse.mp hz
    rw [hUx z hz']; exact cX_ne_blank
  have h6 := walkR6' U.reverse hrest (cH :: K.reverse)
  have hsw' : ReachesLog (Cfg.mk ⟨0, by decide⟩ (U ++ cH :: K.reverse) 0 [])
      (Cfg.mk ⟨1, by decide⟩ K.reverse cH (U.reverse ++ [0])) := by
    rw [hdeadU] at hsw
    simpa using hsw
  have hstop := ReachesLog_trans hsw' (ReachesLog_trans (reaches_single_log hH) h6)
  simpa [List.length_reverse] using hstop

/-- 这一轮还有活格：折半、计数器 +1。 -/
theorem round_live (K U : List Γ₅) (hK : ∀ x ∈ K, x = c1)
    (hU : ∀ x ∈ U, x = c1 ∨ x = cX) (hne : U ≠ []) (hlive : 0 < U.count c1) :
    ReachesLog (Cfg.mk ⟨0, by decide⟩ (U ++ cH :: K.reverse) 0 [])
      (Cfg.mk ⟨0, by decide⟩ ((sweepFrom ⟨1, by decide⟩ U).2 ++ cH :: (c1 :: K).reverse) 0 []) := by
  have hsw := sweepAll K U [] hU hne
  have hstate : (sweepFrom ⟨1, by decide⟩ U).1.val = 2 ∨ (sweepFrom ⟨1, by decide⟩ U).1.val = 3 := by
    rcases sweepFrom_state_123 U hU with h1 | h2 | h3
    · exact absurd (sweepFrom_state_one_dead U hU h1) (by omega)
    · exact Or.inl h2
    · exact Or.inr h3
  have hW2 : ∀ z ∈ (sweepFrom ⟨1, by decide⟩ U).2.reverse, z ≠ 0 := by
    intro z hz
    have hz' : z ∈ (sweepFrom ⟨1, by decide⟩ U).2 := List.mem_reverse.mp hz
    rcases sweepFrom_clean U hU ⟨1, by decide⟩ (Or.inl rfl) z hz' with h | h
    · rw [h]; exact c1_ne_blank
    · rw [h]; exact cX_ne_blank
  have hK' : ∀ x ∈ K.reverse, x = c1 := fun x hx => hK x (List.mem_reverse.mp hx)
  have hb := bump K.reverse ((sweepFrom ⟨1, by decide⟩ U).2.reverse) hK' hW2
    (sweepFrom ⟨1, by decide⟩ U).1 hstate
  refine ReachesLog_trans hsw ?_
  simpa [List.reverse_reverse] using hb


/-! ## 循环与主定理 -/

/-- 折半 `i` 轮之后的块（反序形式）。 -/
def halveIte : ℕ → List Γ₅ → List Γ₅
  | 0, U => U
  | i + 1, U => halveIte i (sweepFrom ⟨1, by decide⟩ U).2

/-- 块长度不变。 -/
theorem sweepFrom_length (U : List Γ₅) : ∀ (q : LogQ), (sweepFrom q U).2.length = U.length := by
  induction U with
  | nil => intro q; rfl
  | cons g U' ih => intro q; simp [sweepFrom, ih]

theorem halveIte_length (i : ℕ) : ∀ (U : List Γ₅), (halveIte i U).length = U.length := by
  induction i with
  | zero => intro U; rfl
  | succ k ih =>
    intro U
    exact (ih (sweepFrom ⟨1, by decide⟩ U).2).trans (sweepFrom_length U ⟨1, by decide⟩)

theorem halveIte_clean (i : ℕ) :
    ∀ (U : List Γ₅), (∀ x ∈ U, x = c1 ∨ x = cX) →
      ∀ x ∈ halveIte i U, x = c1 ∨ x = cX := by
  induction i with
  | zero => intro U hU x hx; exact hU x hx
  | succ k ih =>
    intro U hU x hx
    exact ih (sweepFrom ⟨1, by decide⟩ U).2
      (sweepFrom_clean U hU ⟨1, by decide⟩ (Or.inl rfl)) x hx

/-- 活格数每轮减半。 -/
theorem halveIte_count (i : ℕ) :
    ∀ (U : List Γ₅), (∀ x ∈ U, x = c1 ∨ x = cX) →
      (halveIte i U).count c1 = U.count c1 / 2 ^ i := by
  induction i with
  | zero => intro U hU; simp [halveIte]
  | succ k ih =>
    intro U hU
    have hclean := sweepFrom_clean U hU ⟨1, by decide⟩ (Or.inl rfl)
    have hcnt := sweepFrom_count U hU
    calc (halveIte (k + 1) U).count c1
        = (halveIte k (sweepFrom ⟨1, by decide⟩ U).2).count c1 := rfl
      _ = ((sweepFrom ⟨1, by decide⟩ U).2).count c1 / 2 ^ k := ih _ hclean
      _ = (U.count c1 / 2) / 2 ^ k := by rw [hcnt.1]
      _ = U.count c1 / (2 * 2 ^ k) := Nat.div_div_eq_div_mul _ _ _
      _ = U.count c1 / 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- 跑 `j` 轮：计数器涨到 `j`，块折半 `j` 次。 -/
theorem rounds (j : ℕ) :
    ∀ (K U : List Γ₅), (∀ x ∈ K, x = c1) → (∀ x ∈ U, x = c1 ∨ x = cX) →
      (∀ i, i < j → halveIte i U ≠ []) → (∀ i, i < j → 0 < (halveIte i U).count c1) →
      ReachesLog (Cfg.mk ⟨0, by decide⟩ (U ++ cH :: K.reverse) 0 [])
        (Cfg.mk ⟨0, by decide⟩ (halveIte j U ++ cH :: (List.replicate j c1 ++ K).reverse) 0 []) := by
  induction j with
  | zero =>
    intro K U hK hU hne hlive
    exact ReflTransGen.refl
  | succ k ih =>
    intro K U hK hU hne hlive
    have hU1 : ∀ x ∈ halveIte 1 U, x = c1 ∨ x = cX := halveIte_clean 1 U hU
    have hne0 : U ≠ [] := hne 0 (by omega)
    have hlive0 : 0 < U.count c1 := hlive 0 (by omega)
    have h1 := round_live K U hK hU hne0 hlive0
    have hne' : ∀ i, i < k → halveIte i (halveIte 1 U) ≠ [] := by
      intro i hi
      have hh := hne (i + 1) (by omega)
      simpa [halveIte] using hh
    have hlive' : ∀ i, i < k → 0 < (halveIte i (halveIte 1 U)).count c1 := by
      intro i hi
      have hh := hlive (i + 1) (by omega)
      simpa [halveIte] using hh
    have hK' : ∀ x ∈ c1 :: K, x = c1 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · exact hK x hx'
    have h2 := ih (c1 :: K) (halveIte 1 U) hK' hU1 hne' hlive'
    refine ReachesLog_trans h1 ?_
    simpa [halveIte, List.replicate_succ', List.reverse_append, List.append_assoc] using h2


/-! ## 带子内容与主定理 -/

/-- 不同的字符在 `replicate` 里数出来是 0。 -/
@[simp] theorem count_replicate_ne {a b : Γ₅} (h : a ≠ b) (n : ℕ) :
    (List.replicate n b).count a = 0 := by
  apply List.count_eq_zero.mpr
  intro hmem
  exact h (List.eq_of_mem_replicate hmem)

/-- 带子从左到右的内容。 -/
def lcontent (c : Cfg LogQ Γ₅) : List Γ₅ := c.left.reverse ++ c.head :: c.right

/-- 一元计数（`1`、`X`、`C` 都算）。 -/
def luc (l : List Γ₅) : ℕ := l.count c1 + l.count cX + l.count cC

/-- 主定理：`1^n` 上停机，且带子一元计数正好 `⌊log₂ n⌋ + 1`（`n ≥ 1`）。 -/
theorem logTM_halt (n : ℕ) (hn : 1 ≤ n) :
    ∃ c, ReachesLog (Cfg.mk ⟨0, by decide⟩ (List.replicate n c1 ++ cH :: ([] : List Γ₅)) 0 []) c ∧
      c.state = ⟨7, by decide⟩ ∧ luc (lcontent c) = Nat.log 2 n + 1 := by
  set j := Nat.log 2 n + 1 with hj
  have hU : ∀ x ∈ List.replicate n c1, x = c1 ∨ x = cX := by
    intro x hx
    exact Or.inl (List.eq_of_mem_replicate hx)
  have hcnt0 : (List.replicate n c1).count c1 = n := by simp
  have hlen0 : (List.replicate n c1).length = n := List.length_replicate
  have hK0 : ∀ x ∈ ([] : List Γ₅), x = c1 := by intro x hx; simp at hx
  have hKrep : ∀ x ∈ List.replicate j c1, x = c1 := by
    intro x hx
    exact List.eq_of_mem_replicate hx
  have hne : ∀ i, i < j → halveIte i (List.replicate n c1) ≠ [] := by
    intro i hi hnil
    have hlen := halveIte_length i (List.replicate n c1)
    rw [hnil, hlen0] at hlen
    simp at hlen
    omega
  have hlive : ∀ i, i < j → 0 < (halveIte i (List.replicate n c1)).count c1 := by
    intro i hi
    have hc := halveIte_count i (List.replicate n c1) hU
    rw [hc, hcnt0]
    have hi' : i ≤ Nat.log 2 n := by omega
    have h1 : 2 ^ i ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hi'
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    exact Nat.div_pos (by omega) (Nat.two_pow_pos i)
  have hrun := rounds j [] (List.replicate n c1) hK0 hU hne hlive
  have hdead : (halveIte j (List.replicate n c1)).count c1 = 0 := by
    have hc := halveIte_count j (List.replicate n c1) hU
    rw [hc, hcnt0, Nat.div_eq_of_lt]
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    simpa [hj, Nat.succ_eq_add_one] using hlt
  have hUj : ∀ x ∈ halveIte j (List.replicate n c1), x = c1 ∨ x = cX :=
    halveIte_clean j (List.replicate n c1) hU
  have hneU : halveIte j (List.replicate n c1) ≠ [] := by
    intro hnil
    have hlen := halveIte_length j (List.replicate n c1)
    rw [hnil, hlen0] at hlen
    simp at hlen
    omega
  have hfin := round_dead (List.replicate j c1) (halveIte j (List.replicate n c1))
    hKrep hUj hneU hdead
  have hrun' := hrun
  rw [show (List.replicate j c1 ++ ([] : List Γ₅)).reverse = (List.replicate j c1).reverse from by simp]
    at hrun'
  refine ⟨_, ReachesLog_trans hrun' hfin, rfl, ?_⟩
  -- 最终带子上只剩下计数器 `1^j`（加上 `#` 和空白）
  have hlenU : (halveIte j (List.replicate n c1)).length = n := by
    rw [halveIte_length, hlen0]
  simp [luc, lcontent, hlenU, List.reverse_append, List.append_assoc, List.count_append]

end LogProof
end PvsNP
