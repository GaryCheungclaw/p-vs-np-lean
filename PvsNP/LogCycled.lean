import PvsNP.LogTMd

/-!
# 对数机器的循环证明（brick 4 上半）

把「扫一遍折半」写成语法函数 `sweepFrom`，再证它与机器一致。

判据：零报错、无 sorryAx。
-/

set_option linter.dupNamespace false

namespace PvsNP
open Relation

/-- 一步可达。 -/
def LogStepRelD {d : ℕ} (c c' : Cfg (LogQd d) Γ₅) : Prop := (logTMd d).step c = c'

/-- 多步可达。 -/
def ReachesLogD {d : ℕ} (c c' : Cfg (LogQd d) Γ₅) : Prop :=
  ReflTransGen (@LogStepRelD d) c c'

theorem reaches_single_logD {d : ℕ} {c c' : Cfg (LogQd d) Γ₅} (h : (logTMd d).step c = c') :
    ReachesLogD c c' := ReflTransGen.single h

theorem ReachesLogD_trans {d : ℕ} {a b c : Cfg (LogQd d) Γ₅} (h1 : ReachesLogD a b)
    (h2 : ReachesLogD b c) : ReachesLogD a c := ReflTransGen.trans h1 h2

namespace LogProofD

/-- `k < 9 + d`，上下文无关（给 `Fin.ext` 用，避免证明项里夹带被 `subst` 的变量）。 -/
theorem fin9 {d k : ℕ} (hk : k < 9) : k < 9 + d := lt_of_lt_of_le hk (Nat.le_add_right 9 d)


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
def markNext (q : LogQd d) (g : Γ₅) : LogQd d × Γ₅ :=
  if q.val = 1 then (if g = c1 then (⟨2, by omega⟩, cX) else (q, g))
  else if q.val = 2 then (if g = c1 then (⟨3, by omega⟩, c1) else (q, g))
  else if q.val = 3 then (if g = c1 then (⟨2, by omega⟩, cX) else (q, g))
  else (q, g)

/-- 从右往左处理一整串（输入是反序的块）。 -/
def sweepFrom (q : LogQd d) : List Γ₅ → LogQd d × List Γ₅
  | [] => (q, [])
  | g :: l => let p := markNext (d := d) q g; let s := sweepFrom p.1 l; (s.1, p.2 :: s.2)

/-! ## 单格一步 -/

/-- 状态 1 处理一个工作格，左移一格。 -/
theorem sweepStep_1 (K : List Γ₅) (Vr : List Γ₅) (a : Γ₅) (r : List Γ₅)
    (ha : a = c1 ∨ a = cX) :
    (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨1, by omega⟩ (Vr ++ cH :: K.reverse) a r) =
      (match Vr with
        | [] => Cfg.mk (markNext (d := d) ⟨1, by omega⟩ a).1 K.reverse cH
            ((markNext (d := d) ⟨1, by omega⟩ a).2 :: r)
        | b :: Vr' => Cfg.mk (markNext (d := d) ⟨1, by omega⟩ a).1 (Vr' ++ cH :: K.reverse) b
            ((markNext (d := d) ⟨1, by omega⟩ a).2 :: r)) := by
  cases Vr with
  | nil =>
    rcases ha with ha | ha
    · subst ha
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStepd.halted_1 (d := d) (l := cH :: K.reverse) (g := c1) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStepd.halted_1 (d := d) (l := cH :: K.reverse) (g := cX) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, hX1, hXH, TM.move]
  | cons b Vr' =>
    rcases ha with ha | ha
    · subst ha
      rw [TM.step,
        ite_eq_right (LogStepd.halted_1 (d := d) (l := b :: Vr' ++ cH :: K.reverse) (g := c1) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      rw [TM.step,
        ite_eq_right (LogStepd.halted_1 (d := d) (l := b :: Vr' ++ cH :: K.reverse) (g := cX) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, hX1, hXH, TM.move]

/-- 状态 2 处理一个工作格，左移一格。 -/
theorem sweepStep_2 (K : List Γ₅) (Vr : List Γ₅) (a : Γ₅) (r : List Γ₅)
    (ha : a = c1 ∨ a = cX) :
    (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨2, by omega⟩ (Vr ++ cH :: K.reverse) a r) =
      (match Vr with
        | [] => Cfg.mk (markNext (d := d) ⟨2, by omega⟩ a).1 K.reverse cH
            ((markNext (d := d) ⟨2, by omega⟩ a).2 :: r)
        | b :: Vr' => Cfg.mk (markNext (d := d) ⟨2, by omega⟩ a).1 (Vr' ++ cH :: K.reverse) b
            ((markNext (d := d) ⟨2, by omega⟩ a).2 :: r)) := by
  cases Vr with
  | nil =>
    rcases ha with ha | ha
    · subst ha
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStepd.halted_2 (d := d) (l := cH :: K.reverse) (g := c1) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStepd.halted_2 (d := d) (l := cH :: K.reverse) (g := cX) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, hX1, hXH, TM.move]
  | cons b Vr' =>
    rcases ha with ha | ha
    · subst ha
      rw [TM.step,
        ite_eq_right (LogStepd.halted_2 (d := d) (l := b :: Vr' ++ cH :: K.reverse) (g := c1) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      rw [TM.step,
        ite_eq_right (LogStepd.halted_2 (d := d) (l := b :: Vr' ++ cH :: K.reverse) (g := cX) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, hX1, hXH, TM.move]

/-- 状态 3 处理一个工作格，左移一格。 -/
theorem sweepStep_3 (K : List Γ₅) (Vr : List Γ₅) (a : Γ₅) (r : List Γ₅)
    (ha : a = c1 ∨ a = cX) :
    (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨3, by omega⟩ (Vr ++ cH :: K.reverse) a r) =
      (match Vr with
        | [] => Cfg.mk (markNext (d := d) ⟨3, by omega⟩ a).1 K.reverse cH
            ((markNext (d := d) ⟨3, by omega⟩ a).2 :: r)
        | b :: Vr' => Cfg.mk (markNext (d := d) ⟨3, by omega⟩ a).1 (Vr' ++ cH :: K.reverse) b
            ((markNext (d := d) ⟨3, by omega⟩ a).2 :: r)) := by
  cases Vr with
  | nil =>
    rcases ha with ha | ha
    · subst ha
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStepd.halted_3 (d := d) (l := cH :: K.reverse) (g := c1) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      simp only [List.nil_append]
      rw [TM.step, ite_eq_right (LogStepd.halted_3 (d := d) (l := cH :: K.reverse) (g := cX) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, hX1, hXH, TM.move]
  | cons b Vr' =>
    rcases ha with ha | ha
    · subst ha
      rw [TM.step,
        ite_eq_right (LogStepd.halted_3 (d := d) (l := b :: Vr' ++ cH :: K.reverse) (g := c1) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, TM.move]
    · subst ha
      have hX1 : cX ≠ c1 := by decide
      have hXH : cX ≠ cH := by decide
      rw [TM.step,
        ite_eq_right (LogStepd.halted_3 (d := d) (l := b :: Vr' ++ cH :: K.reverse) (g := cX) (r := r))]
      simp [logTMd, markNext, ↓reduceIte, hX1, hXH, TM.move]

/-! ## 打包：单格一步（状态是变量） -/

theorem sweepStepGen (q : LogQd d) (hq : q.val = 1 ∨ q.val = 2 ∨ q.val = 3) (K : List Γ₅)
    (Vr : List Γ₅) (a : Γ₅) (r : List Γ₅) (ha : a = c1 ∨ a = cX) :
    (logTMd d).step (Cfg.mk q (Vr ++ cH :: K.reverse) a r) =
      (match Vr with
        | [] => Cfg.mk (markNext (d := d) q a).1 K.reverse cH ((markNext (d := d) q a).2 :: r)
        | b :: Vr' => Cfg.mk (markNext (d := d) q a).1 (Vr' ++ cH :: K.reverse) b ((markNext (d := d) q a).2 :: r)) := by
  rcases hq with h1 | h2 | h3
  · have hq1 : q = ⟨1, fin9 (by decide)⟩ := Fin.ext h1
    subst hq1
    exact sweepStep_1 K Vr a r ha
  · have hq2 : q = ⟨2, fin9 (by decide)⟩ := Fin.ext h2
    subst hq2
    exact sweepStep_2 K Vr a r ha
  · have hq3 : q = ⟨3, fin9 (by decide)⟩ := Fin.ext h3
    subst hq3
    exact sweepStep_3 K Vr a r ha

/-- 处理后状态仍在 `{1,2,3}`。 -/
theorem markNext_state (q : LogQd d) (hq : q.val = 1 ∨ q.val = 2 ∨ q.val = 3) (a : Γ₅) :
    (markNext (d := d) q a).1.val = 1 ∨ (markNext (d := d) q a).1.val = 2 ∨ (markNext (d := d) q a).1.val = 3 := by
  rcases hq with h1 | h2 | h3
  · have hq1 : q = ⟨1, fin9 (by decide)⟩ := Fin.ext h1
    subst hq1
    by_cases ha : a = c1
    · subst ha; simp [markNext]
    · simp [markNext, ha]
  · have hq2 : q = ⟨2, fin9 (by decide)⟩ := Fin.ext h2
    subst hq2
    by_cases ha : a = c1
    · subst ha; simp [markNext]
    · simp [markNext, ha]
  · have hq3 : q = ⟨3, fin9 (by decide)⟩ := Fin.ext h3
    subst hq3
    by_cases ha : a = c1
    · subst ha; simp [markNext]
    · simp [markNext, ha]

/-- 处理后的格子仍是标记。 -/
theorem markNext_clean (q : LogQd d) (hq : q.val = 1 ∨ q.val = 2 ∨ q.val = 3) (a : Γ₅)
    (ha : a = c1 ∨ a = cX) : (markNext (d := d) q a).2 = c1 ∨ (markNext (d := d) q a).2 = cX := by
  rcases hq with h1 | h2 | h3
  · have hq1 : q = ⟨1, fin9 (by decide)⟩ := Fin.ext h1
    subst hq1
    rcases ha with ha | ha
    · subst ha; simp [markNext]
    · subst ha; simp [markNext, show cX ≠ c1 from by decide]
  · have hq2 : q = ⟨2, fin9 (by decide)⟩ := Fin.ext h2
    subst hq2
    rcases ha with ha | ha
    · subst ha; simp [markNext]
    · subst ha; simp [markNext, show cX ≠ c1 from by decide]
  · have hq3 : q = ⟨3, fin9 (by decide)⟩ := Fin.ext h3
    subst hq3
    rcases ha with ha | ha
    · subst ha; simp [markNext]
    · subst ha; simp [markNext, show cX ≠ c1 from by decide]

/-! ## 扫完一块 -/

/-- 从「读头落在块的右端格」出发，一直扫到分隔符 `#`。 -/
theorem sweepCell (K : List Γ₅) (Vr : List Γ₅) :
    ∀ (q : LogQd d), (q.val = 1 ∨ q.val = 2 ∨ q.val = 3) →
      ∀ (a : Γ₅) (r : List Γ₅), (∀ x ∈ Vr, x = c1 ∨ x = cX) →
        (a = c1 ∨ a = cX) →
        ReachesLogD (Cfg.mk q (Vr ++ cH :: K.reverse) a r)
          (Cfg.mk (sweepFrom q (a :: Vr)).1 K.reverse cH
            (((sweepFrom q (a :: Vr)).2).reverse ++ r)) := by
  induction Vr with
  | nil =>
    intro q hq a r _ ha
    have hstep := sweepStepGen q hq K [] a r ha
    exact reaches_single_logD (by simpa [sweepFrom] using hstep)
  | cons b Vr' ih =>
    intro q hq a r hV ha
    have hstep := sweepStepGen q hq K (b :: Vr') a r ha
    have hV' : ∀ x ∈ Vr', x = c1 ∨ x = cX := fun x hx => hV x (by simp [hx])
    have hIH := ih (markNext (d := d) q a).1 (markNext_state q hq a) b ((markNext (d := d) q a).2 :: r)
      hV' (hV b (by simp))
    have hcomp := ReachesLogD_trans (reaches_single_logD (by simpa using hstep)) hIH
    simpa [sweepFrom, List.reverse_cons, List.append_assoc] using hcomp


/-! ## 扫前一步：从最右空白进入 -/

/-- 从最右空白（状态 0）进入，扫完整块，停在 `#`。 -/
theorem sweepAll (K : List Γ₅) (U : List Γ₅) (r : List Γ₅)
    (hU : ∀ x ∈ U, x = c1 ∨ x = cX) (hne : U ≠ []) :
    ReachesLogD (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 r)
      (Cfg.mk (sweepFrom (d := d) ⟨1, by omega⟩ U).1 K.reverse cH
        ((sweepFrom (d := d) ⟨1, by omega⟩ U).2.reverse ++ 0 :: r)) := by
  cases U with
  | nil => exact absurd rfl hne
  | cons a Vr =>
    have hstep : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ ((a :: Vr) ++ cH :: K.reverse) 0 r)
        = Cfg.mk (Q := LogQd d) ⟨1, by omega⟩ (Vr ++ cH :: K.reverse) a (0 :: r) := by
      have h := LogStepd.step0 (d := d) (l := a :: (Vr ++ cH :: K.reverse)) (g := 0) (r := r)
      simpa using h
    have hrest := sweepCell (d := d) K Vr ⟨1, by omega⟩ (Or.inl rfl) a (0 :: r)
      (fun x hx => hU x (by simp [hx])) (hU a (by simp))
    exact ReachesLogD_trans (reaches_single_logD hstep) hrest

/-! ## 语法侧：计数与终态 -/

/-- 全是死格时：扫完什么都不改，状态还是 1。 -/
theorem sweepFrom_dead (U : List Γ₅) (hU : ∀ x ∈ U, x = cX) :
    sweepFrom (d := d) ⟨1, by omega⟩ U = (⟨1, by omega⟩, U) := by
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
theorem markNext_23 (q : LogQd d) (hq : q.val = 2 ∨ q.val = 3) (g : Γ₅)
    (hg : g = c1 ∨ g = cX) : (markNext (d := d) q g).1.val = 2 ∨ (markNext (d := d) q g).1.val = 3 := by
  rcases hq with h | h
  · have hq2 : q = ⟨2, fin9 (by decide)⟩ := Fin.ext h
    subst hq2
    rcases hg with rfl | rfl <;> simp [markNext]
  · have hq3 : q = ⟨3, fin9 (by decide)⟩ := Fin.ext h
    subst hq3
    rcases hg with rfl | rfl <;> simp [markNext]

theorem sweepFrom_live_state (U : List Γ₅) (hU : ∀ x ∈ U, x = c1 ∨ x = cX) :
    ∀ (q : LogQd d), (q.val = 2 ∨ q.val = 3) →
      (sweepFrom q U).1.val = 2 ∨ (sweepFrom q U).1.val = 3 := by
  induction U with
  | nil => intro q hq; simpa [sweepFrom] using hq
  | cons g U' ih =>
    intro q hq
    have hU' : ∀ x ∈ U', x = c1 ∨ x = cX := fun x hx => hU x (by simp [hx])
    have hg : g = c1 ∨ g = cX := hU g (by simp)
    have hnext := markNext_23 q hq g hg
    simpa [sweepFrom] using ih hU' (markNext (d := d) q g).1 hnext

/-- 活格数 `k ↦ ⌊k/2⌋`（状态 1 与 2 互相归纳）。 -/
theorem sweepFrom_count (U : List Γ₅) (hU : ∀ x ∈ U, x = c1 ∨ x = cX) :
    (sweepFrom (d := d) ⟨1, by omega⟩ U).2.count c1 = U.count c1 / 2 ∧
    (sweepFrom (d := d) ⟨2, by omega⟩ U).2.count c1 = (U.count c1 + 1) / 2 ∧
    (sweepFrom (d := d) ⟨3, by omega⟩ U).2.count c1 = U.count c1 / 2 := by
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
        have h3 : List.count c1 (sweepFrom ⟨3, by omega⟩ U').2 = List.count c1 U' / 2 := ih3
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
      ReachesLogD (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ zs a r)
        (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 (zs.reverse ++ a :: r)) := by
  induction zs with
  | nil =>
    intro a r ha
    refine reaches_single_logD ?_
    have h := LogStepd.step4_other (d := d) (g := a) (l := []) (r := r) (by rw [ha]; decide)
    simpa using h
  | cons b zs' ih =>
    intro a r ha
    have hb : b = c1 := hz b (by simp)
    have hz' : ∀ z ∈ zs', z = c1 := fun z hzz => hz z (by simp [hzz])
    have hstep : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ (b :: zs') a r)
        = Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ zs' b (a :: r) := by
      have h := LogStepd.step4_other (d := d) (g := a) (l := b :: zs') (r := r) (by rw [ha]; decide)
      simpa using h
    have hrest := ih hz' b (a :: r) hb
    refine ReachesLogD_trans (reaches_single_logD hstep) ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest

/-- 状态 5 往右走回最右空白，转状态 0。 -/
theorem walkR5 (zs : List Γ₅) (hz : ∀ z ∈ zs, z ≠ 0) :
    ∀ (A : List Γ₅) (b : Γ₅), b ≠ 0 →
      ReachesLogD (Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ A b (zs ++ [0]))
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (zs.reverse ++ b :: A) 0 []) := by
  induction zs with
  | nil =>
    intro A b hb
    have h1 : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ A b ([] ++ [0])) = Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ (b :: A) 0 [] := by
      have h := LogStepd.step5_other (d := d) (g := b) (l := A) (r := ([0] : List Γ₅)) hb
      simpa using h
    have h2 : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ (b :: A) 0 ([] : List Γ₅)) = Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (b :: A) 0 [] := by
      have h := LogStepd.step5_blank (d := d) (b :: A) ([] : List Γ₅)
      simpa using h
    exact ReachesLogD_trans (reaches_single_logD h1) (reaches_single_logD h2)
  | cons c zs' ih =>
    intro A b hb
    have hc : c ≠ 0 := hz c (by simp)
    have hz' : ∀ z ∈ zs', z ≠ 0 := fun z hzz => hz z (by simp [hzz])
    have hstep : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ A b (c :: zs' ++ [0]))
        = Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ (b :: A) c (zs' ++ [0]) := by
      have h := LogStepd.step5_other (d := d) (g := b) (l := A) (r := c :: zs' ++ [0]) hb
      simpa using h
    have hrest := ih hz' (b :: A) c hc
    refine ReachesLogD_trans (reaches_single_logD hstep) ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest

/-- 状态 6 往右把块全写成空白，撞到最右空白就接受。 -/
theorem walkR6 (zs : List Γ₅) (hz : ∀ z ∈ zs, z ≠ 0) :
    ∀ (A : List Γ₅) (b : Γ₅), b ≠ 0 →
      ReachesLogD (Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ A b (zs ++ [0]))
        (Cfg.mk (Q := LogQd d) ⟨7, by omega⟩ (List.replicate zs.length 0 ++ (0 :: A)) 0 []) := by
  induction zs with
  | nil =>
    intro A b hb
    have h1 : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ A b ([] ++ [0])) = Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ (0 :: A) 0 [] := by
      have h := LogStepd.step6_other (d := d) (g := b) (l := A) (r := ([0] : List Γ₅)) hb
      simpa using h
    have h2 : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ (0 :: A) 0 ([] : List Γ₅)) = Cfg.mk (Q := LogQd d) ⟨7, by omega⟩ (0 :: A) 0 [] := by
      have h := LogStepd.step6_blank (d := d) (0 :: A) ([] : List Γ₅)
      simpa using h
    exact ReachesLogD_trans (reaches_single_logD h1) (reaches_single_logD h2)
  | cons c zs' ih =>
    intro A b hb
    have hc : c ≠ 0 := hz c (by simp)
    have hz' : ∀ z ∈ zs', z ≠ 0 := fun z hzz => hz z (by simp [hzz])
    have hstep : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ A b (c :: zs' ++ [0]))
        = Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ (0 :: A) c (zs' ++ [0]) := by
      have h := LogStepd.step6_other (d := d) (g := b) (l := A) (r := c :: zs' ++ [0]) hb
      simpa using h
    have hrest := ih hz' (0 :: A) c hc
    refine ReachesLogD_trans (reaches_single_logD hstep) ?_
    simpa [List.reverse_cons, List.append_assoc, List.replicate_succ'] using hrest


/-- 状态 5 往右走过 `rest`（非空白），停在末尾空白，转状态 0。 -/
theorem walkR5' (rest : List Γ₅) :
    ∀ (hrest : ∀ z ∈ rest, z ≠ 0) (A : List Γ₅),
      ReachesLogD (Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ A ((rest ++ [0]).headD (0 : Γ₅)) ((rest ++ [0]).tail))
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (rest.reverse ++ A) 0 []) := by
  induction rest with
  | nil =>
    intro hrest A
    have h : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ A 0 ([] : List Γ₅)) = Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ A 0 [] := by
      have hb := LogStepd.step5_blank (d := d) A ([] : List Γ₅)
      simpa using hb
    exact reaches_single_logD h
  | cons c rest' ih =>
    intro hrest A
    have hc : c ≠ 0 := hrest c (by simp)
    have hrest' : ∀ z ∈ rest', z ≠ 0 := fun z hz => hrest z (by simp [hz])
    have hstep : (logTMd d).step
        (Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ A (((c :: rest') ++ [0]).headD (0 : Γ₅)) (((c :: rest') ++ [0]).tail))
        = Cfg.mk (Q := LogQd d) ⟨5, by omega⟩ (c :: A) ((rest' ++ [0]).headD (0 : Γ₅)) ((rest' ++ [0]).tail) := by
      have h := LogStepd.step5_other (d := d) (g := c) (l := A) (r := rest' ++ [0]) hc
      simpa using h
    have hrest2 := ih hrest' (c :: A)
    refine ReachesLogD_trans (reaches_single_logD hstep) ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest2

/-- `replicate n a ++ a :: rest = a :: (replicate n a ++ rest)`。 -/
theorem rep_cons_swap {α : Type} (a : α) (n : ℕ) (rest : List α) :
    List.replicate n a ++ a :: rest = a :: (List.replicate n a ++ rest) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih]; rfl

/-- 从状态 `9` 起写 `j` 个记号，停在 `9+j`（左边全是空白）。 -/
theorem stampTo (hd2 : 2 ≤ d) (j : ℕ) (hj : j ≤ d - 2) (r : List Γ₅) :
    ReachesLogD (Cfg.mk (Q := LogQd d) ⟨9, by omega⟩ [] 0 r)
      (Cfg.mk (Q := LogQd d) ⟨9 + j, by omega⟩ [] 0 (List.replicate j c1 ++ r)) := by
  induction j with
  | zero => exact ReflTransGen.refl
  | succ j ih =>
    have hj' : j ≤ d - 2 := by omega
    have h := ih hj'
    have hkb : 9 + j ≤ 7 + d := by omega
    have hne : 9 + j ≠ 7 + d := by omega
    have hstep := LogStepd.stepX_mid (d := d) (j := j) hkb hne ([] : List Γ₅)
      (List.replicate j c1 ++ r)
    refine ReachesLogD_trans h (reaches_single_logD ?_)
    simpa [List.replicate_succ, List.append_assoc, show 9 + (j + 1) = 9 + j + 1 from by omega]
      using hstep

/-- `replicate k a ++ [a] = replicate (k+1) a`。 -/
theorem rep_tail {α : Type} (a : α) (k : ℕ) :
    List.replicate k a ++ [a] = List.replicate (k + 1) a := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, ih, show m + 1 + 1 = m + 1 + 1 from rfl]
    rfl

/-- `c1 :: (replicate (d-2) c1 ++ [c1]) = replicate d c1`（`d ≥ 2`）。 -/
theorem rep_d (hd2 : 2 ≤ d) :
    c1 :: (List.replicate (d - 2) c1 ++ [c1]) = List.replicate d c1 := by
  have h1 : d - 1 = d - 2 + 1 := by omega
  have h2 : d = (d - 1) + 1 := by omega
  rw [rep_tail, ← h1, h2, List.replicate_succ,
    show d - 1 + 1 - 1 = d - 1 from by omega]

/-- 写 `d` 个记号后的左端形式换算。 -/
theorem stamp_rev (hd2 : 2 ≤ d) (rest : List Γ₅) :
    (List.replicate (d - 2) c1 ++ c1 :: rest).reverse ++ [c1] = rest.reverse ++ List.replicate d c1 := by
  have h1 : (List.replicate (d - 2) c1 ++ c1 :: rest).reverse
      = rest.reverse ++ c1 :: List.replicate (d - 2) c1 := by
    simp [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.singleton_append]
  rw [h1, List.append_assoc, List.cons_append, rep_d (d := d) hd2]

/-- 状态 4 在计数器最左空白：写 `d` 个记号，再回到最右空白（状态 0）。 -/
theorem stampD (rest : List Γ₅) (hrest : ∀ z ∈ rest, z ≠ 0) (hd1 : 1 ≤ d) :
    ReachesLogD (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 (rest ++ [0]))
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (rest.reverse ++ List.replicate d c1) 0 []) := by
  by_cases hd : d ≤ 1
  · have hde : d = 1 := by omega
    subst hde
    have h1 := LogStepd.step4_blank_one (d := 1) (l := ([] : List Γ₅)) (r := rest ++ [0]) (by omega)
    have h2 := walkR5' (d := 1) rest hrest [c1]
    refine ReachesLogD_trans (reaches_single_logD h1) ?_
    simpa using h2
  · have hd2 : 2 ≤ d := by omega
    have h1 : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 (rest ++ [0]))
        = Cfg.mk (Q := LogQd d) ⟨9, by omega⟩ [] 0 (c1 :: (rest ++ [0])) := by
      simpa using LogStepd.step4_blank_more (d := d) (l := ([] : List Γ₅)) (r := rest ++ [0]) hd
    have h2 := stampTo (d := d) hd2 (d - 2) (le_refl _) (c1 :: (rest ++ [0]))
    have h9 : 9 + (d - 2) = 7 + d := by omega
    have h3 := LogStepd.stepX_last (d := d) (k := 9 + (d - 2)) h9 hd2 ([] : List Γ₅)
      (List.replicate (d - 2) c1 ++ c1 :: rest ++ [0])
    have hnn : ∀ z ∈ (List.replicate (d - 2) c1 ++ c1 :: rest), z ≠ 0 := by
      intro z hz
      rcases List.mem_append.mp hz with hz1 | hz2
      · rw [List.eq_of_mem_replicate hz1]; exact c1_ne_blank
      · rcases List.mem_cons.mp hz2 with rfl | hz3
        · exact c1_ne_blank
        · exact hrest z hz3
    have h4 := walkR5' (d := d) (List.replicate (d - 2) c1 ++ c1 :: rest) hnn [c1]
    have h35 : ReachesLogD
        (Cfg.mk (Q := LogQd d) ⟨9 + (d - 2), by omega⟩ [] 0
          (List.replicate (d - 2) c1 ++ c1 :: (rest ++ [0])))
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
          ((List.replicate (d - 2) c1 ++ c1 :: rest).reverse ++ [c1]) 0 []) := by
      refine ReachesLogD_trans (reaches_single_logD ?_) h4
      simpa [List.append_assoc] using h3
    refine ReachesLogD_trans (reaches_single_logD h1) ?_
    refine ReachesLogD_trans h2 ?_
    simpa [stamp_rev (d := d) hd2 rest, rep_d (d := d) hd2] using h35

/-- 计数器加 `d`：从 `#` 出发，往左写 `d` 个 `1`，再回到最右空白。 -/
theorem bumpD (hd1 : 1 ≤ d) (L W2 : List Γ₅) (hL : ∀ x ∈ L, x = c1) (hW2 : ∀ x ∈ W2, x ≠ 0)
    (q : LogQd d) (hq : q.val = 2 ∨ q.val = 3) :
    ReachesLogD (Cfg.mk (Q := LogQd d) q L cH (W2 ++ [0]))
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (W2.reverse ++ cH :: L ++ List.replicate d c1) 0 []) := by
  -- `#` 及其右边都不含空白
  have hcW2 : ∀ z ∈ (cH :: W2), z ≠ 0 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · simp
    · exact hW2 z hz'
  rcases hq with h2 | h3
  · have hq2 : q = ⟨2, fin9 (by decide)⟩ := Fin.ext h2
    subst hq2
    cases L with
    | nil =>
      have h1 : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨2, by omega⟩ ([] : List Γ₅) cH (W2 ++ [0]))
          = Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 ((cH :: W2) ++ [0]) := by
        have h := LogStepd.step2_H (d := d) (l := ([] : List Γ₅)) (r := W2 ++ [0])
        simpa using h
      have h2' := stampD (d := d) (cH :: W2) hcW2 hd1
      refine ReachesLogD_trans (reaches_single_logD h1) ?_
      simpa [List.reverse_cons, List.append_assoc] using h2'
    | cons b L' =>
      have hb : b = c1 := hL b (by simp)
      have hL' : ∀ x ∈ L', x = c1 := fun x hx => hL x (by simp [hx])
      have hstep : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨2, by omega⟩ (b :: L') cH (W2 ++ [0]))
          = Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ L' b (cH :: W2 ++ [0]) := by
        have h := LogStepd.step2_H (d := d) (l := b :: L') (r := W2 ++ [0])
        simpa using h
      have hwalk := walkL4 (d := d) L' hL' b (cH :: W2 ++ [0]) hb
      have hmem : ∀ z ∈ (L'.reverse ++ b :: cH :: W2), z ≠ 0 := by
        intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · have hz' : z ∈ L' := List.mem_reverse.mp hz1
          have hzc : z = c1 := hL' z hz'
          rw [hzc]; exact c1_ne_blank
        · rcases List.mem_cons.mp hz2 with rfl | hz3
          · rw [hb]; exact c1_ne_blank
          · exact hcW2 z hz3
      have h5 := stampD (d := d) (L'.reverse ++ b :: cH :: W2) hmem hd1
      refine ReachesLogD_trans (ReachesLogD_trans (reaches_single_logD hstep) hwalk) ?_
      simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using h5
  · have hq3 : q = ⟨3, fin9 (by decide)⟩ := Fin.ext h3
    subst hq3
    cases L with
    | nil =>
      have h1 : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨3, by omega⟩ ([] : List Γ₅) cH (W2 ++ [0]))
          = Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ [] 0 ((cH :: W2) ++ [0]) := by
        have h := LogStepd.step3_H (d := d) (l := ([] : List Γ₅)) (r := W2 ++ [0])
        simpa using h
      have h2' := stampD (d := d) (cH :: W2) hcW2 hd1
      refine ReachesLogD_trans (reaches_single_logD h1) ?_
      simpa [List.reverse_cons, List.append_assoc] using h2'
    | cons b L' =>
      have hb : b = c1 := hL b (by simp)
      have hL' : ∀ x ∈ L', x = c1 := fun x hx => hL x (by simp [hx])
      have hstep : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨3, by omega⟩ (b :: L') cH (W2 ++ [0]))
          = Cfg.mk (Q := LogQd d) ⟨4, by omega⟩ L' b (cH :: W2 ++ [0]) := by
        have h := LogStepd.step3_H (d := d) (l := b :: L') (r := W2 ++ [0])
        simpa using h
      have hwalk := walkL4 (d := d) L' hL' b (cH :: W2 ++ [0]) hb
      have hmem : ∀ z ∈ (L'.reverse ++ b :: cH :: W2), z ≠ 0 := by
        intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · have hz' : z ∈ L' := List.mem_reverse.mp hz1
          have hzc : z = c1 := hL' z hz'
          rw [hzc]; exact c1_ne_blank
        · rcases List.mem_cons.mp hz2 with rfl | hz3
          · rw [hb]; exact c1_ne_blank
          · exact hcW2 z hz3
      have h5 := stampD (d := d) (L'.reverse ++ b :: cH :: W2) hmem hd1
      refine ReachesLogD_trans (ReachesLogD_trans (reaches_single_logD hstep) hwalk) ?_
      simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using h5


/-- 扫完的块仍然只含标记。 -/
theorem sweepFrom_clean (U : List Γ₅) (hU : ∀ y ∈ U, y = c1 ∨ y = cX) :
    ∀ (q : LogQd d), (q.val = 1 ∨ q.val = 2 ∨ q.val = 3) →
      ∀ x ∈ (sweepFrom q U).2, x = c1 ∨ x = cX := by
  induction U with
  | nil => intro q hq x hx; simp [sweepFrom] at hx
  | cons g U' ih =>
    intro q hq x hx
    have hg : g = c1 ∨ g = cX := hU g (by simp)
    have hU' : ∀ y ∈ U', y = c1 ∨ y = cX := fun y hy => hU y (by simp [hy])
    have hnext := markNext_state q hq g
    have hcell := markNext_clean q hq g hg
    have hrest := ih hU' (markNext (d := d) q g).1 hnext x
    simp only [sweepFrom, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hcell
    · exact hrest hx'

/-- 从状态 1 扫完，终态只可能是 1／2／3。 -/
theorem sweepFrom_state_123 (U : List Γ₅) (hU : ∀ y ∈ U, y = c1 ∨ y = cX) :
    (sweepFrom (d := d) ⟨1, by omega⟩ U).1.val = 1 ∨ (sweepFrom (d := d) ⟨1, by omega⟩ U).1.val = 2 ∨
      (sweepFrom (d := d) ⟨1, by omega⟩ U).1.val = 3 := by
  induction U with
  | nil => simp [sweepFrom]
  | cons g U' ih =>
    have hg : g = c1 ∨ g = cX := hU g (by simp)
    have hU' : ∀ y ∈ U', y = c1 ∨ y = cX := fun y hy => hU y (by simp [hy])
    rcases hg with rfl | rfl
    · have h23 := sweepFrom_live_state (d := d) U' hU' ⟨2, by omega⟩ (Or.inl rfl)
      simpa [sweepFrom, markNext] using Or.inr h23
    · simpa [sweepFrom, markNext] using ih hU'

/-- 终态是 1 说明这一轮没见到活格。 -/
theorem sweepFrom_state_one_dead (U : List Γ₅) (hU : ∀ y ∈ U, y = c1 ∨ y = cX)
    (h1 : (sweepFrom (d := d) ⟨1, by omega⟩ U).1.val = 1) : U.count c1 = 0 := by
  induction U with
  | nil => simp
  | cons g U' ih =>
    have hg : g = c1 ∨ g = cX := hU g (by simp)
    have hU' : ∀ y ∈ U', y = c1 ∨ y = cX := fun y hy => hU y (by simp [hy])
    rcases hg with rfl | rfl
    · have h23 := sweepFrom_live_state (d := d) U' hU' ⟨2, by omega⟩ (Or.inl rfl)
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
      ReachesLogD (Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ A ((rest ++ [0]).headD (0 : Γ₅)) ((rest ++ [0]).tail))
        (Cfg.mk (Q := LogQd d) ⟨7, by omega⟩ (List.replicate rest.length 0 ++ A) 0 []) := by
  induction rest with
  | nil =>
    intro hrest A
    have h : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ A 0 ([] : List Γ₅)) = Cfg.mk (Q := LogQd d) ⟨7, by omega⟩ A 0 [] := by
      have hb := LogStepd.step6_blank (d := d) A ([] : List Γ₅)
      simpa using hb
    exact reaches_single_logD h
  | cons c rest' ih =>
    intro hrest A
    have hc : c ≠ 0 := hrest c (by simp)
    have hrest' : ∀ z ∈ rest', z ≠ 0 := fun z hz => hrest z (by simp [hz])
    have hstep : (logTMd d).step
        (Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ A (((c :: rest') ++ [0]).headD (0 : Γ₅)) (((c :: rest') ++ [0]).tail))
        = Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ (0 :: A) ((rest' ++ [0]).headD (0 : Γ₅)) ((rest' ++ [0]).tail) := by
      have h := LogStepd.step6_other (d := d) (g := c) (l := A) (r := rest' ++ [0]) hc
      simpa using h
    have hrest2 := ih hrest' (0 :: A)
    refine ReachesLogD_trans (reaches_single_logD (by simpa using hstep)) ?_
    simpa [List.replicate_succ, List.append_assoc, replicate_blank_cons] using hrest2


/-! ## 两条轮出口 -/

/-- 这一轮已经没有活格：清场、接受。 -/
theorem round_dead (K U : List Γ₅) (hK : ∀ x ∈ K, x = c1)
    (hU : ∀ x ∈ U, x = c1 ∨ x = cX) (hne : U ≠ []) (hdead : U.count c1 = 0) :
    ReachesLogD (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 [])
      (Cfg.mk (Q := LogQd d) ⟨7, by omega⟩ (List.replicate U.length 0 ++ (cH :: K.reverse)) 0 []) := by
  have hUx : ∀ x ∈ U, x = cX := by
    intro x hx
    rcases hU x hx with h | h
    · subst h
      exact absurd hx (List.count_eq_zero.mp hdead)
    · exact h
  have hsw := sweepAll (d := d) K U [] hU hne
  have hdeadU : sweepFrom (d := d) ⟨1, by omega⟩ U = (⟨1, by omega⟩, U) := sweepFrom_dead U hUx
  have hH : (logTMd d).step (Cfg.mk (Q := LogQd d) ⟨1, by omega⟩ K.reverse cH (U.reverse ++ [0]))
      = Cfg.mk (Q := LogQd d) ⟨6, by omega⟩ (cH :: K.reverse) ((U.reverse ++ [0]).headD (0 : Γ₅))
          ((U.reverse ++ [0]).tail) := by
    have h := LogStepd.step1_H (d := d) (l := K.reverse) (r := U.reverse ++ [0])
    simpa using h
  have hrest : ∀ z ∈ U.reverse, z ≠ 0 := by
    intro z hz
    have hz' : z ∈ U := List.mem_reverse.mp hz
    rw [hUx z hz']; exact cX_ne_blank
  have h6 := walkR6' (d := d) U.reverse hrest (cH :: K.reverse)
  have hsw' : ReachesLogD (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 [])
      (Cfg.mk (Q := LogQd d) ⟨1, by omega⟩ K.reverse cH (U.reverse ++ [0])) := by
    rw [hdeadU] at hsw
    simpa using hsw
  have hstop := ReachesLogD_trans hsw' (ReachesLogD_trans (reaches_single_logD hH) h6)
  simpa [List.length_reverse] using hstop

/-- 这一轮还有活格：折半、计数器 +1。 -/
theorem round_live (hd1 : 1 ≤ d) (K U : List Γ₅) (hK : ∀ x ∈ K, x = c1)
    (hU : ∀ x ∈ U, x = c1 ∨ x = cX) (hne : U ≠ []) (hlive : 0 < U.count c1) :
    ReachesLogD (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 [])
      (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
        ((sweepFrom (d := d) ⟨1, by omega⟩ U).2 ++ cH :: (K.reverse ++ List.replicate d c1)) 0 []) := by
  have hsw := sweepAll (d := d) K U [] hU hne
  have hstate : (sweepFrom (d := d) ⟨1, by omega⟩ U).1.val = 2 ∨ (sweepFrom (d := d) ⟨1, by omega⟩ U).1.val = 3 := by
    rcases sweepFrom_state_123 U hU with h1 | h2 | h3
    · exact absurd (sweepFrom_state_one_dead U hU h1) (by omega)
    · exact Or.inl h2
    · exact Or.inr h3
  have hW2 : ∀ z ∈ (sweepFrom (d := d) ⟨1, by omega⟩ U).2.reverse, z ≠ 0 := by
    intro z hz
    have hz' : z ∈ (sweepFrom (d := d) ⟨1, by omega⟩ U).2 := List.mem_reverse.mp hz
    rcases sweepFrom_clean U hU ⟨1, by omega⟩ (Or.inl rfl) z hz' with h | h
    · rw [h]; exact c1_ne_blank
    · rw [h]; exact cX_ne_blank
  have hK' : ∀ x ∈ K.reverse, x = c1 := fun x hx => hK x (List.mem_reverse.mp hx)
  have hb := bumpD (d := d) hd1 K.reverse ((sweepFrom (d := d) ⟨1, by omega⟩ U).2.reverse) hK' hW2
    (sweepFrom (d := d) ⟨1, by omega⟩ U).1 hstate
  refine ReachesLogD_trans hsw ?_
  simpa [List.reverse_reverse] using hb


/-! ## 循环与主定理 -/

/-- 折半 `i` 轮之后的块（反序形式）。 -/
def halveIte (d : ℕ) : ℕ → List Γ₅ → List Γ₅
  | 0, U => U
  | i + 1, U => halveIte d i (sweepFrom (d := d) ⟨1, by omega⟩ U).2

/-- 块长度不变。 -/
theorem sweepFrom_length (U : List Γ₅) : ∀ (q : LogQd d), (sweepFrom q U).2.length = U.length := by
  induction U with
  | nil => intro q; rfl
  | cons g U' ih => intro q; simp [sweepFrom, ih]

theorem halveIte_length (i : ℕ) : ∀ (U : List Γ₅), (halveIte d i U).length = U.length := by
  induction i with
  | zero => intro U; rfl
  | succ k ih =>
    intro U
    exact (ih (sweepFrom (d := d) ⟨1, by omega⟩ U).2).trans (sweepFrom_length U ⟨1, by omega⟩)

theorem halveIte_clean (i : ℕ) :
    ∀ (U : List Γ₅), (∀ x ∈ U, x = c1 ∨ x = cX) →
      ∀ x ∈ halveIte d i U, x = c1 ∨ x = cX := by
  induction i with
  | zero => intro U hU x hx; exact hU x hx
  | succ k ih =>
    intro U hU x hx
    exact ih (sweepFrom (d := d) ⟨1, by omega⟩ U).2
      (sweepFrom_clean U hU ⟨1, by omega⟩ (Or.inl rfl)) x hx

/-- 活格数每轮减半。 -/
theorem halveIte_count (i : ℕ) :
    ∀ (U : List Γ₅), (∀ x ∈ U, x = c1 ∨ x = cX) →
      (halveIte d i U).count c1 = U.count c1 / 2 ^ i := by
  induction i with
  | zero => intro U hU; simp [halveIte]
  | succ k ih =>
    intro U hU
    have hclean := sweepFrom_clean (d := d) U hU ⟨1, by omega⟩ (Or.inl rfl)
    have hcnt := sweepFrom_count (d := d) U hU
    calc (halveIte d (k + 1) U).count c1
        = (halveIte d k (sweepFrom (d := d) ⟨1, by omega⟩ U).2).count c1 := rfl
      _ = ((sweepFrom (d := d) ⟨1, by omega⟩ U).2).count c1 / 2 ^ k := ih _ hclean
      _ = (U.count c1 / 2) / 2 ^ k := by rw [hcnt.1]
      _ = U.count c1 / (2 * 2 ^ k) := Nat.div_div_eq_div_mul _ _ _
      _ = U.count c1 / 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- 跑 `j` 轮：计数器涨到 `j * d`，块折半 `j` 次。 -/
theorem rounds (hd1 : 1 ≤ d) (j : ℕ) :
    ∀ (K U : List Γ₅), (∀ x ∈ K, x = c1) → (∀ x ∈ U, x = c1 ∨ x = cX) →
      (∀ i, i < j → halveIte d i U ≠ []) → (∀ i, i < j → 0 < (halveIte d i U).count c1) →
      ReachesLogD (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 [])
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
          (halveIte d j U ++ cH :: (List.replicate (j * d) c1 ++ K).reverse) 0 []) := by
  induction j with
  | zero =>
    intro K U hK hU hne hlive
    have h : ReachesLogD (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 [])
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (U ++ cH :: K.reverse) 0 []) := ReflTransGen.refl
    simpa [halveIte] using h
  | succ k ih =>
    intro K U hK hU hne hlive
    have hU1 : ∀ x ∈ halveIte d 1 U, x = c1 ∨ x = cX := halveIte_clean 1 U hU
    have hne0 : U ≠ [] := hne 0 (by omega)
    have hlive0 : 0 < U.count c1 := hlive 0 (by omega)
    have h1 := round_live (d := d) hd1 K U hK hU hne0 hlive0
    have hne' : ∀ i, i < k → halveIte d i (halveIte d 1 U) ≠ [] := by
      intro i hi
      have hh := hne (i + 1) (by omega)
      simpa [halveIte] using hh
    have hlive' : ∀ i, i < k → 0 < (halveIte d i (halveIte d 1 U)).count c1 := by
      intro i hi
      have hh := hlive (i + 1) (by omega)
      simpa [halveIte] using hh
    have hK' : ∀ x ∈ (List.replicate d c1 ++ K), x = c1 := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact List.eq_of_mem_replicate hx1
      · exact hK x hx2
    have h2 := ih (List.replicate d c1 ++ K) (halveIte d 1 U) hK' hU1 hne' hlive'
    have hh : ReachesLogD
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
          (halveIte d 1 U ++ cH :: (K.reverse ++ List.replicate d c1)) 0 [])
        (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
          (halveIte d k (halveIte d 1 U) ++ cH ::
            (List.replicate (k * d) c1 ++ (List.replicate d c1 ++ K)).reverse) 0 []) := by
      simpa [List.reverse_append, List.reverse_replicate] using h2
    have hinner : (List.replicate (k * d) c1 ++ (List.replicate d c1 ++ K))
        = (List.replicate ((k + 1) * d) c1 ++ K) := by
      rw [Nat.succ_mul, List.replicate_add, List.append_assoc]
    have hgoal : (halveIte d k (halveIte d 1 U) ++ cH ::
          (List.replicate (k * d) c1 ++ (List.replicate d c1 ++ K)).reverse)
        = (halveIte d (k + 1) U ++ cH :: (List.replicate ((k + 1) * d) c1 ++ K).reverse) := by
      rw [hinner, show halveIte d (k + 1) U = halveIte d k (halveIte d 1 U) from rfl]
    rw [hgoal] at hh
    exact ReachesLogD_trans h1 hh


/-! ## 带子内容与主定理 -/

/-- 不同的字符在 `replicate` 里数出来是 0。 -/
@[simp] theorem count_replicate_ne {a b : Γ₅} (h : a ≠ b) (n : ℕ) :
    (List.replicate n b).count a = 0 := by
  apply List.count_eq_zero.mpr
  intro hmem
  exact h (List.eq_of_mem_replicate hmem)

/-- 带子从左到右的内容。 -/
def lcontent (c : Cfg (LogQd d) Γ₅) : List Γ₅ := c.left.reverse ++ c.head :: c.right

/-- 一元计数（`1`、`X`、`C` 都算）。 -/
def luc (l : List Γ₅) : ℕ := l.count c1 + l.count cX + l.count cC

/-- 主定理：`1^n` 上停机，且带子一元计数正好 `d * (⌊log₂ n⌋ + 1)`（`n ≥ 1`、`d ≥ 1`）。 -/
theorem logTM_halt (n : ℕ) (hn : 1 ≤ n) (hd1 : 1 ≤ d) :
    ∃ c, ReachesLogD (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩ (List.replicate n c1 ++ cH :: ([] : List Γ₅)) 0 []) c ∧
      c.state = ⟨7, by omega⟩ ∧ luc (lcontent c) = d * (Nat.log 2 n + 1) := by
  set j := Nat.log 2 n + 1 with hj
  have hU : ∀ x ∈ List.replicate n c1, x = c1 ∨ x = cX := by
    intro x hx
    exact Or.inl (List.eq_of_mem_replicate hx)
  have hcnt0 : (List.replicate n c1).count c1 = n := by simp
  have hlen0 : (List.replicate n c1).length = n := List.length_replicate
  have hK0 : ∀ x ∈ ([] : List Γ₅), x = c1 := by intro x hx; simp at hx
  have hKrep : ∀ x ∈ List.replicate (j * d) c1, x = c1 := by
    intro x hx
    exact List.eq_of_mem_replicate hx
  have hne : ∀ i, i < j → halveIte d i (List.replicate n c1) ≠ [] := by
    intro i hi hnil
    have hlen := halveIte_length (d := d) i (List.replicate n c1)
    rw [hnil, hlen0] at hlen
    simp at hlen
    omega
  have hlive : ∀ i, i < j → 0 < (halveIte d i (List.replicate n c1)).count c1 := by
    intro i hi
    have hc := halveIte_count (d := d) i (List.replicate n c1) hU
    rw [hc, hcnt0]
    have hi' : i ≤ Nat.log 2 n := by omega
    have h1 : 2 ^ i ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hi'
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    exact Nat.div_pos (by omega) (Nat.two_pow_pos i)
  have hrun := rounds (d := d) hd1 j [] (List.replicate n c1) hK0 hU hne hlive
  have hdead : (halveIte d j (List.replicate n c1)).count c1 = 0 := by
    have hc := halveIte_count (d := d) j (List.replicate n c1) hU
    rw [hc, hcnt0, Nat.div_eq_of_lt]
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    simpa [hj, Nat.succ_eq_add_one] using hlt
  have hUj : ∀ x ∈ halveIte d j (List.replicate n c1), x = c1 ∨ x = cX :=
    halveIte_clean (d := d) j (List.replicate n c1) hU
  have hneU : halveIte d j (List.replicate n c1) ≠ [] := by
    intro hnil
    have hlen := halveIte_length (d := d) j (List.replicate n c1)
    rw [hnil, hlen0] at hlen
    simp at hlen
    omega
  have hfin := round_dead (d := d) (List.replicate (j * d) c1) (halveIte d j (List.replicate n c1))
    hKrep hUj hneU hdead
  have hrun' := hrun
  rw [show (List.replicate (j * d) c1 ++ ([] : List Γ₅)).reverse
      = (List.replicate (j * d) c1).reverse from by simp] at hrun'
  refine ⟨_, ReachesLogD_trans hrun' hfin, rfl, ?_⟩
  -- 最终带子上只剩下计数器 `1^j`（加上 `#` 和空白）
  have hlenU : (halveIte d j (List.replicate n c1)).length = n := by
    rw [halveIte_length (d := d), hlen0]
  have hjd : j * d = d * (Nat.log 2 n + 1) := by rw [hj, Nat.mul_comm]
  rw [← hjd]
  simp [luc, lcontent, hlenU, List.reverse_append, List.append_assoc, List.count_append]

end LogProofD
end PvsNP
