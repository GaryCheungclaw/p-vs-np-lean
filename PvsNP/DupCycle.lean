import PvsNP.DupSteps

/-!
# 一元加倍机（brick 2）：扫描引理

两条通用扫描，都是「走到头」型，跟具体块内容无关：

* `walkL`：状态 3 往左扫，跨完一段「既不是 `1` 也不是空白」的符号，停在左邻那个 `1` 上
* `walkR`：状态 0/1 往右扫，跨完一段非空白符号，停在右端空白

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Relation

/-- 单步关系。 -/
def DupStep2 (c c' : Cfg (Fin 7) Γ₅) : Prop := dupTM2.step c = c'

/-- 单步可达闭包。 -/
def Reaches2 (c c' : Cfg (Fin 7) Γ₅) : Prop := ReflTransGen DupStep2 c c'

namespace DupProof2

theorem reaches_single {c c' : Cfg (Fin 7) Γ₅} (h : dupTM2.step c = c') : Reaches2 c c' :=
  ReflTransGen.single h

theorem Reaches2_trans {a b c : Cfg (Fin 7) Γ₅} (h1 : Reaches2 a b) (h2 : Reaches2 b c) :
    Reaches2 a c := ReflTransGen.trans h1 h2

/-- 状态 3 往左扫：跨完 `zs`（全不是 `1`、全不是空白），停在左邻的 `1` 上。 -/
theorem walkL (zs : List Γ₅) :
    (∀ x ∈ zs, x ≠ c1) → (∀ x ∈ zs, x ≠ 0) → ∀ (L0 R : List Γ₅) (g : Γ₅),
      g ≠ c1 → g ≠ 0 →
      Reaches2 (Cfg.mk ⟨3, by decide⟩ (zs ++ c1 :: L0) g R)
        (Cfg.mk ⟨3, by decide⟩ L0 c1 (zs.reverse ++ g :: R)) := by
  induction zs with
  | nil =>
    intro _ _ L0 R g hg1 hg0
    exact reaches_single (step3_left hg1 hg0 (c1 :: L0) R)
  | cons x xs ih =>
    intro h1 h0 L0 R g hg1 hg0
    have hx1 : x ≠ c1 := h1 x (by simp)
    have hx0 : x ≠ 0 := h0 x (by simp)
    have hxs1 : ∀ y ∈ xs, y ≠ c1 := fun y hy => h1 y (by simp [hy])
    have hxs0 : ∀ y ∈ xs, y ≠ 0 := fun y hy => h0 y (by simp [hy])
    have hstep : Reaches2 (Cfg.mk ⟨3, by decide⟩ ((x :: xs) ++ c1 :: L0) g R)
        (Cfg.mk ⟨3, by decide⟩ (xs ++ c1 :: L0) x (g :: R)) :=
      reaches_single (step3_left hg1 hg0 (x :: (xs ++ c1 :: L0)) R)
    simpa [List.reverse_cons, List.append_assoc] using
      Reaches2_trans hstep (ih hxs1 hxs0 L0 (g :: R) x hx1 hx0)

/-- 状态 0/1 往右扫：跨完 `R`（全非空白），停在右端空白。 -/
theorem walkR {s : Fin 7}
    (hstep : ∀ (l : List Γ₅) (g : Γ₅) (r : List Γ₅), g ≠ 0 →
      dupTM2.step (Cfg.mk s l g r) = Cfg.mk s (g :: l) (r.headD 0) r.tail)
    (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      Reaches2 (Cfg.mk s L g R) (Cfg.mk s (R.reverse ++ g :: L) 0 []) := by
  induction R with
  | nil =>
    intro _ L g hg
    exact reaches_single (hstep L g [] hg)
  | cons x xs ih =>
    intro hR L g hg
    have hx0 : x ≠ 0 := hR x (by simp)
    have hxs0 : ∀ y ∈ xs, y ≠ 0 := fun y hy => hR y (by simp [hy])
    have hstep1 : Reaches2 (Cfg.mk s L g (x :: xs)) (Cfg.mk s (g :: L) x xs) :=
      reaches_single (hstep L g (x :: xs) hg)
    simpa [List.reverse_cons, List.append_assoc] using
      Reaches2_trans hstep1 (ih hxs0 (g :: L) x hx0)

/-- 状态 0 往右扫的实例。 -/
theorem walkR0 (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      Reaches2 (Cfg.mk ⟨0, by decide⟩ L g R) (Cfg.mk ⟨0, by decide⟩ (R.reverse ++ g :: L) 0 []) :=
  walkR (s := ⟨0, by decide⟩) (fun l g r hg => step0_right (g := g) hg l r) R

/-- 状态 1 往右扫的实例。 -/
theorem walkR1 (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      Reaches2 (Cfg.mk ⟨1, by decide⟩ L g R) (Cfg.mk ⟨1, by decide⟩ (R.reverse ++ g :: L) 0 []) :=
  walkR (s := ⟨1, by decide⟩) (fun l g r hg => step1_right (g := g) hg l r) R

end DupProof2

#print axioms PvsNP.DupProof2.walkL
#print axioms PvsNP.DupProof2.walkR

end PvsNP

#print axioms PvsNP.DupProof2.walkR0
#print axioms PvsNP.DupProof2.walkR1
