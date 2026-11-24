import PvsNP.DupTM2

/-!
# 一元加倍机（brick 2）：单步语义与扫描引理

这一层只做「机器怎么走」的硬事实，不做整体正确性：
* 各状态下非空/空白符号的单步结果
* 状态 3「往左扫」走完一整段相同符号的结果

整体正确性（`1^a` → `2a`）依赖上面的引理逐段拼，见 `DupCycle.lean`。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

namespace DupProof2

theorem halted_0 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ dupTM2.halted (Cfg.mk ⟨0, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [dupTM2])

theorem halted_1 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ dupTM2.halted (Cfg.mk ⟨1, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [dupTM2])

theorem halted_2 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ dupTM2.halted (Cfg.mk ⟨2, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [dupTM2])

theorem halted_3 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ dupTM2.halted (Cfg.mk ⟨3, by decide⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [dupTM2])

/-- 状态 0、非空：右移。 -/
theorem step0_right {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅) :
    dupTM2.step (Cfg.mk ⟨0, by decide⟩ l g r) =
      Cfg.mk ⟨0, by decide⟩ (g :: l) (r.headD 0) r.tail := by
  have hnh := halted_0 (l := l) (g := g) (r := r)
  rw [TM.step, if_neg hnh]
  simp [dupTM2, ↓reduceIte, hg, if_false, TM.move]
  cases r <;> rfl

/-- 状态 0、空白：写 `#`、右移、转状态 6。 -/
theorem step0_blank (l r : List Γ₅) :
    dupTM2.step (Cfg.mk ⟨0, by decide⟩ l 0 r) =
      Cfg.mk ⟨6, by decide⟩ (cH :: l) (r.headD 0) r.tail := by
  have hnh := halted_0 (l := l) (g := 0) (r := r)
  rw [TM.step, if_neg hnh]
  simp [dupTM2, ↓reduceIte, TM.move]
  cases r <;> rfl

/-- 状态 1、非空：右移。 -/
theorem step1_right {g : Γ₅} (hg : g ≠ 0) (l r : List Γ₅) :
    dupTM2.step (Cfg.mk ⟨1, by decide⟩ l g r) =
      Cfg.mk ⟨1, by decide⟩ (g :: l) (r.headD 0) r.tail := by
  have hnh := halted_1 (l := l) (g := g) (r := r)
  have h0 : (⟨1, by decide⟩ : Fin 7) ≠ ⟨0, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  rw [TM.step, if_neg hnh]
  simp [dupTM2, ↓reduceIte, h0, if_false, hg, TM.move]
  cases r <;> rfl

/-- 状态 1、空白：写一个拷贝 `C`、右移、转状态 6。 -/
theorem step1_blank (l r : List Γ₅) :
    dupTM2.step (Cfg.mk ⟨1, by decide⟩ l 0 r) =
      Cfg.mk ⟨6, by decide⟩ (cC :: l) (r.headD 0) r.tail := by
  have hnh := halted_1 (l := l) (g := 0) (r := r)
  have h0 : (⟨1, by decide⟩ : Fin 7) ≠ ⟨0, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  rw [TM.step, if_neg hnh]
  simp [dupTM2, ↓reduceIte, h0, if_false, TM.move]
  cases r <;> rfl

/-- 状态 2、记号 `1`：标成 `X`、右移、转状态 1。 -/
theorem step2_mark (l r : List Γ₅) :
    dupTM2.step (Cfg.mk ⟨2, by decide⟩ l c1 r) =
      Cfg.mk ⟨1, by decide⟩ (cX :: l) (r.headD 0) r.tail := by
  have hnh := halted_2 (l := l) (g := c1) (r := r)
  have h1 : (⟨2, by decide⟩ : Fin 7) ≠ ⟨0, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  rw [TM.step, if_neg hnh]
  simp [dupTM2, ↓reduceIte, h1, if_false, TM.move]
  cases r <;> rfl

/-- 状态 3、记号 `1`：转状态 2，不动。 -/
theorem step3_one (l r : List Γ₅) :
    dupTM2.step (Cfg.mk ⟨3, by decide⟩ l c1 r) =
      Cfg.mk ⟨2, by decide⟩ l c1 r := by
  have hnh := halted_3 (l := l) (g := c1) (r := r)
  have h0 : (⟨3, by decide⟩ : Fin 7) ≠ ⟨0, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have h1 : (⟨3, by decide⟩ : Fin 7) ≠ ⟨1, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have h2 : (⟨3, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  rw [TM.step, if_neg hnh]
  simp [dupTM2, ↓reduceIte, h0, h1, h2, if_false, TM.move]

/-- 状态 3、空白：接受，不动。 -/
theorem step3_blank (l r : List Γ₅) :
    dupTM2.step (Cfg.mk ⟨3, by decide⟩ l 0 r) =
      Cfg.mk ⟨4, by decide⟩ l 0 r := by
  have hnh := halted_3 (l := l) (g := 0) (r := r)
  have h0 : (⟨3, by decide⟩ : Fin 7) ≠ ⟨0, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have h1 : (⟨3, by decide⟩ : Fin 7) ≠ ⟨1, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have h2 : (⟨3, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have h01 : (0 : Γ₅) ≠ c1 := by decide
  rw [TM.step, if_neg hnh]
  simp [dupTM2, ↓reduceIte, h0, h1, h2, h01, if_false, TM.move]

/-- 状态 3、别的符号（`X`、`#`、`C`）：左移。 -/
theorem step3_left {g : Γ₅} (hg1 : g ≠ c1) (hg0 : g ≠ 0) (l r : List Γ₅) :
    dupTM2.step (Cfg.mk ⟨3, by decide⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨3, by decide⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨3, by decide⟩ l' b (g :: r)) := by
  have hnh := halted_3 (l := l) (g := g) (r := r)
  have h0 : (⟨3, by decide⟩ : Fin 7) ≠ ⟨0, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have h1 : (⟨3, by decide⟩ : Fin 7) ≠ ⟨1, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have h2 : (⟨3, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  rw [TM.step, if_neg hnh]
  simp [dupTM2, ↓reduceIte, h0, h1, h2, hg1, hg0, if_false, TM.move]
  cases l <;> rfl

/-- 状态 6：左退一格，交回状态 3。 -/
theorem step6_left (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    dupTM2.step (Cfg.mk ⟨6, by decide⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨3, by decide⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨3, by decide⟩ l' b (g :: r)) := by
  have hnh : ¬ dupTM2.halted (Cfg.mk ⟨6, by decide⟩ l g r) := by
    intro h
    unfold TM.halted at h
    rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [dupTM2])
  have h0 : (⟨6, by decide⟩ : Fin 7) ≠ ⟨0, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have h1 : (⟨6, by decide⟩ : Fin 7) ≠ ⟨1, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have h2 : (⟨6, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have h3 : (⟨6, by decide⟩ : Fin 7) ≠ ⟨3, by decide⟩ := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  rw [TM.step, if_neg hnh]
  simp [dupTM2, ↓reduceIte, h0, h1, h2, h3, TM.move]
  cases l <;> rfl

end DupProof2

end PvsNP

#print axioms PvsNP.DupProof2.step0_right
#print axioms PvsNP.DupProof2.step0_blank
#print axioms PvsNP.DupProof2.step1_blank
#print axioms PvsNP.DupProof2.step2_mark
#print axioms PvsNP.DupProof2.step3_one
#print axioms PvsNP.DupProof2.step3_blank
#print axioms PvsNP.DupProof2.step3_left
