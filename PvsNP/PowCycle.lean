import PvsNP.PowTM

/-!
# 幂打印机（brick 3）：主定理

带子形状（从左到右），`H` = 计数器记号，`1` = 块，`X`/`C` = 本轮标记：

    H^s ++ 1^b                     （一轮开头，头在最右空白）
    H^s ++ 1^(b-k) ++ X^k ++ C^k   （跑了 k 趟）
    H^s ++ X^b ++ C^b              （块耗尽，撞到 H）
    H^(s-1) ++ 1^(2b+1)            （复位 + 消费一个 H）

块长递推 `b ↦ 2b + 1`，跑满 `m` 轮后 `b = 2^m (n+1) - 1`。

判据：零报错、无 sorryAx。
-/

namespace PvsNP
open Relation

/-- 幂打印机的单步关系。 -/
def PowStepRel (c c' : Cfg PowQ Γ₅) : Prop := powTM.step c = c'

/-- 幂打印机的可达闭包。 -/
def ReachesPow (c c' : Cfg PowQ Γ₅) : Prop := ReflTransGen PowStepRel c c'

namespace PowProof

theorem reaches_single {c c' : Cfg PowQ Γ₅} (h : powTM.step c = c') : ReachesPow c c' :=
  ReflTransGen.single h

theorem ReachesPow_trans {a b c : Cfg PowQ Γ₅} (h1 : ReachesPow a b) (h2 : ReachesPow b c) :
    ReachesPow a c := ReflTransGen.trans h1 h2

/-- 带子内容（从左到右）。 -/
def content (c : Cfg PowQ Γ₅) : List Γ₅ := c.left.reverse ++ c.head :: c.right

/-- 一元计数：记号 + 标记 + 拷贝。 -/
def uc (l : List Γ₅) : ℕ := l.count c1 + l.count cX + l.count cC

/-- 本轮标记区：`C^i ++ X^i`。 -/
def marks (i : ℕ) : List Γ₅ := List.replicate i cC ++ List.replicate i cX

theorem marks_succ (i : ℕ) : marks (i + 1) = cC :: (marks i ++ [cX]) := by
  unfold marks
  rw [List.replicate_succ (n := i) (a := cC), List.replicate_succ' (n := i) (a := cX)]
  simp [List.append_assoc]

/-- 规范格局：一轮开头，读头在最右空白，块 `1^k`，计数器 `H^s`，标记 `marks i`。 -/
def Pcfg (s k i : ℕ) : Cfg PowQ Γ₅ :=
  Cfg.mk ⟨0, by decide⟩
    (marks i ++ List.replicate k c1 ++ List.replicate s cH) 0 []

/-! ## 扫描引理 -/

/-- 状态 1/2 等「标记符号左移」的一步。 -/
theorem step1_markL {g : Γ₅} (hg : g = cX ∨ g = cC) (l r : List Γ₅) :
    powTM.step (Cfg.mk ⟨1, by decide⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨1, by decide⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨1, by decide⟩ l' b (g :: r)) := by
  have hg1 : g ≠ c1 := by rcases hg with h | h <;> rw [h] <;> decide
  have hg0 : g ≠ 0 := by rcases hg with h | h <;> rw [h] <;> decide
  have hgH : g ≠ cH := by rcases hg with h | h <;> rw [h] <;> decide
  exact PowStep.step1_other hg1 hgH hg0 l r

/-- 状态 1 往左扫过一串标记，停在最近的任意符号 `x` 上。 -/
theorem walkLeft1 (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (x : Γ₅) (L0 R : List Γ₅) (g : Γ₅),
      (g = cX ∨ g = cC) →
      ReachesPow (Cfg.mk ⟨1, by decide⟩ (zs ++ x :: L0) g R)
        (Cfg.mk ⟨1, by decide⟩ L0 x (zs.reverse ++ g :: R)) := by
  induction zs with
  | nil =>
    intro _ x L0 R g hg
    exact reaches_single (step1_markL hg (x :: L0) R)
  | cons y ys ih =>
    intro hM x L0 R g hg
    have hy : y = cX ∨ y = cC := hM y (by simp)
    have hys : ∀ z ∈ ys, z = cX ∨ z = cC := fun z hz => hM z (by simp [hz])
    have hstep : ReachesPow (Cfg.mk ⟨1, by decide⟩ ((y :: ys) ++ x :: L0) g R)
        (Cfg.mk ⟨1, by decide⟩ (ys ++ x :: L0) y (g :: R)) :=
      reaches_single (step1_markL hg (y :: (ys ++ x :: L0)) R)
    simpa [List.reverse_cons, List.append_assoc] using
      ReachesPow_trans hstep (ih hys x L0 (g :: R) y hy)

/-- 状态 1 往左扫过一串标记，一直扫到最左端空白。 -/
theorem walkLeft1Blank (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (R : List Γ₅) (g : Γ₅), (g = cX ∨ g = cC) →
      ReachesPow (Cfg.mk ⟨1, by decide⟩ zs g R)
        (Cfg.mk ⟨1, by decide⟩ [] 0 (zs.reverse ++ g :: R)) := by
  induction zs with
  | nil =>
    intro _ R g hg
    exact reaches_single (step1_markL hg [] R)
  | cons y ys ih =>
    intro hM R g hg
    have hy : y = cX ∨ y = cC := hM y (by simp)
    have hys : ∀ z ∈ ys, z = cX ∨ z = cC := fun z hz => hM z (by simp [hz])
    have hstep : ReachesPow (Cfg.mk ⟨1, by decide⟩ (y :: ys) g R)
        (Cfg.mk ⟨1, by decide⟩ ys y (g :: R)) :=
      reaches_single (step1_markL hg (y :: ys) R)
    simpa [List.reverse_cons, List.append_assoc] using
      ReachesPow_trans hstep (ih hys (g :: R) y hy)

/-- 状态 `s` 往右扫：跨完 `R`（全非空白），停在后面的空白上。 -/
theorem walkRightB {s : PowQ}
    (hstep : ∀ (l : List Γ₅) (g : Γ₅) (r : List Γ₅), g ≠ 0 →
      powTM.step (Cfg.mk s l g r) = Cfg.mk s (g :: l) (r.headD 0) r.tail)
    (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      ReachesPow (Cfg.mk s L g (R ++ [0])) (Cfg.mk s (R.reverse ++ g :: L) 0 []) := by
  induction R with
  | nil =>
    intro _ L g hg
    simpa using reaches_single (hstep L g [0] hg)
  | cons x xs ih =>
    intro hR L g hg
    have hx0 : x ≠ 0 := hR x (by simp)
    have hxs0 : ∀ y ∈ xs, y ≠ 0 := fun y hy => hR y (by simp [hy])
    have hstep1 : ReachesPow (Cfg.mk s L g ((x :: xs) ++ [0])) (Cfg.mk s (g :: L) x (xs ++ [0])) :=
      reaches_single (hstep L g ((x :: xs) ++ [0]) hg)
    simpa [List.reverse_cons, List.append_assoc] using
      ReachesPow_trans hstep1 (ih hxs0 (g :: L) x hx0)

/-- 状态 2 往右扫的实例。 -/
theorem walkRight2 (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      ReachesPow (Cfg.mk ⟨2, by decide⟩ L g (R ++ [0])) (Cfg.mk ⟨2, by decide⟩ (R.reverse ++ g :: L) 0 []) :=
  walkRightB (s := ⟨2, by decide⟩) (fun l g r hg => PowStep.step2_right hg l r) R

/-- 状态 3 往右扫的实例。 -/
theorem walkRight3 (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      ReachesPow (Cfg.mk ⟨3, by decide⟩ L g (R ++ [0])) (Cfg.mk ⟨3, by decide⟩ (R.reverse ++ g :: L) 0 []) :=
  walkRightB (s := ⟨3, by decide⟩) (fun l g r hg => PowStep.step3_right hg l r) R

/-- 状态 5 往右扫的实例。 -/
theorem walkRight5 (R : List Γ₅) :
    (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
      ReachesPow (Cfg.mk ⟨5, by decide⟩ L g (R ++ [0])) (Cfg.mk ⟨5, by decide⟩ (R.reverse ++ g :: L) 0 []) :=
  walkRightB (s := ⟨5, by decide⟩) (fun l g r hg => PowStep.step5_right hg l r) R

/-- 状态 4 复位：往左把一串标记改回 `1`，停在最近的 `H` 上。 -/
theorem resetSweep (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (L0 R : List Γ₅) (g : Γ₅), (g = cX ∨ g = cC) →
      ReachesPow (Cfg.mk ⟨4, by decide⟩ (zs ++ cH :: L0) g R)
        (Cfg.mk ⟨4, by decide⟩ L0 cH (List.replicate (zs.length + 1) c1 ++ R)) := by
  induction zs with
  | nil =>
    intro _ L0 R g hg
    have hstep : powTM.step (Cfg.mk ⟨4, by decide⟩ (cH :: L0) g R)
        = (match cH :: L0 with
            | [] => Cfg.mk ⟨4, by decide⟩ [] 0 (c1 :: R)
            | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b (c1 :: R)) := by
      rcases hg with h | h
      · rw [h]; exact PowStep.step4_X (cH :: L0) R
      · rw [h]; exact PowStep.step4_C (cH :: L0) R
    have := reaches_single hstep
    simpa using this
  | cons y ys ih =>
    intro hM L0 R g hg
    have hy : y = cX ∨ y = cC := hM y (by simp)
    have hys : ∀ z ∈ ys, z = cX ∨ z = cC := fun z hz => hM z (by simp [hz])
    have hstep : powTM.step (Cfg.mk ⟨4, by decide⟩ ((y :: ys) ++ cH :: L0) g R)
        = (match (y :: ys) ++ cH :: L0 with
            | [] => Cfg.mk ⟨4, by decide⟩ [] 0 (c1 :: R)
            | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b (c1 :: R)) := by
      rcases hg with h | h
      · rw [h]; exact PowStep.step4_X ((y :: ys) ++ cH :: L0) R
      · rw [h]; exact PowStep.step4_C ((y :: ys) ++ cH :: L0) R
    have hstep' : ReachesPow (Cfg.mk ⟨4, by decide⟩ ((y :: ys) ++ cH :: L0) g R)
        (Cfg.mk ⟨4, by decide⟩ (ys ++ cH :: L0) y (c1 :: R)) := by
      simpa using reaches_single hstep
    have hlen : (y :: ys).length + 1 = (ys.length + 1) + 1 := by simp
    rw [hlen]
    refine ReachesPow_trans hstep' ?_
    have hh := ih hys L0 (c1 :: R) y hy
    simpa [List.replicate_succ', List.append_assoc] using hh

end PowProof

end PvsNP

namespace PvsNP
open Relation
namespace PowProof

/-- 从一轮开头扫到最近的 `1`：读头停在那个 `1` 上，右侧是 `zs.reverse ++ [0]`。 -/
theorem scanTo1 (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (j s : ℕ),
      ReachesPow (Cfg.mk ⟨0, by decide⟩ (zs ++ List.replicate (j + 1) c1 ++ List.replicate s cH) 0 [])
        (Cfg.mk ⟨1, by decide⟩ (List.replicate j c1 ++ List.replicate s cH) c1 (zs.reverse ++ [0])) := by
  intro hM j s
  cases zs with
  | nil =>
    simpa [List.replicate_succ] using
      reaches_single (PowStep.step0 (c1 :: (List.replicate j c1 ++ List.replicate s cH)) 0 ([] : List Γ₅))
  | cons y ys =>
    have hy : y = cX ∨ y = cC := hM y (by simp)
    have hys : ∀ z ∈ ys, z = cX ∨ z = cC := fun z hz => hM z (by simp [hz])
    have hs1 : ReachesPow
        (Cfg.mk ⟨0, by decide⟩ ((y :: ys) ++ List.replicate (j + 1) c1 ++ List.replicate s cH) 0 [])
        (Cfg.mk ⟨1, by decide⟩ (ys ++ List.replicate (j + 1) c1 ++ List.replicate s cH) y [0]) :=
      reaches_single (PowStep.step0 (y :: (ys ++ List.replicate (j + 1) c1 ++ List.replicate s cH)) 0 [])
    have hs2 := walkLeft1 ys hys c1 (List.replicate j c1 ++ List.replicate s cH) [0] y hy
    exact ReachesPow_trans (by simpa [List.replicate_succ, List.append_assoc] using hs1)
      (by simpa [List.reverse_cons, List.append_assoc] using hs2)

/-- **一趟**：消费一个 `1`，`X` 和 `C` 各加一个。 -/
theorem passGen (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (j s : ℕ),
      ReachesPow (Cfg.mk ⟨0, by decide⟩ (zs ++ List.replicate (j + 1) c1 ++ List.replicate s cH) 0 [])
        (Cfg.mk ⟨0, by decide⟩ (cC :: (zs ++ [cX]) ++ List.replicate j c1 ++ List.replicate s cH) 0 []) := by
  intro hM j s
  have hmark := ReachesPow_trans (scanTo1 zs hM j s)
    (reaches_single (PowStep.step1_one (List.replicate j c1 ++ List.replicate s cH) (zs.reverse ++ [0])))
  cases zs with
  | nil =>
    have hnil : (([].reverse : List Γ₅) ++ ([(0 : Γ₅)])).headD (0 : Γ₅) = (0 : Γ₅) := rfl
    have hnil2 : (([].reverse : List Γ₅) ++ ([(0 : Γ₅)])).tail = ([] : List Γ₅) := rfl
    rw [hnil, hnil2] at hmark
    refine ReachesPow_trans hmark ?_
    simpa using reaches_single (PowStep.step2_blank (cX :: (List.replicate j c1 ++ List.replicate s cH)) ([] : List Γ₅))
  | cons y ys =>
    have hne : ((y :: ys) : List Γ₅).reverse ≠ [] := by simp
    obtain ⟨g, zs', hzsq⟩ := List.exists_cons_of_ne_nil hne
    have hg : g = cX ∨ g = cC := by
      have hmem : g ∈ ((y :: ys) : List Γ₅) := by
        rw [← List.mem_reverse, hzsq]; simp
      exact hM g hmem
    have hg0 : g ≠ 0 := by rcases hg with h | h <;> rw [h] <;> decide
    have hzs'0 : ∀ x ∈ zs', x ≠ 0 := by
      intro x hx
      have hmem : x ∈ ((y :: ys) : List Γ₅) := by
        rw [← List.mem_reverse, hzsq]; simp [hx]
      rcases hM x hmem with h | h <;> rw [h] <;> decide
    have hMform : ((y :: ys) : List Γ₅).reverse ++ [0] = g :: (zs' ++ [0]) := by
      rw [hzsq]; rfl
    rw [hMform] at hmark
    refine ReachesPow_trans hmark ?_
    have hwalk := walkRight2 zs' hzs'0 (cX :: (List.replicate j c1 ++ List.replicate s cH)) g hg0
    refine ReachesPow_trans hwalk ?_
    -- 写 C：左 = C^i' ++ X^i' 已就位；端点形状归一化
    have h2 : zs'.reverse ++ [g] = ((y :: ys) : List Γ₅) := by
      have h3 : ((g :: zs') : List Γ₅).reverse = zs'.reverse ++ [g] := List.reverse_cons
      rw [← h3, ← hzsq, List.reverse_reverse]
    have hrev : zs'.reverse ++ g :: (cX :: (List.replicate j c1 ++ List.replicate s cH))
        = (y :: ys) ++ cX :: (List.replicate j c1 ++ List.replicate s cH) := by
      rw [show g :: (cX :: (List.replicate j c1 ++ List.replicate s cH))
          = [g] ++ cX :: (List.replicate j c1 ++ List.replicate s cH) from rfl]
      rw [← List.append_assoc, h2]
    rw [hrev]
    simpa using reaches_single (PowStep.step2_blank ((y :: ys) ++ cX :: (List.replicate j c1 ++ List.replicate s cH)) ([] : List Γ₅))

/-- **一趟**（`Pcfg` 版）：`Pcfg s (k+1) i → Pcfg s k (i+1)`。 -/
theorem pass (s k i : ℕ) : ReachesPow (Pcfg s (k + 1) i) (Pcfg s k (i + 1)) := by
  have hM : ∀ y ∈ marks i, y = cX ∨ y = cC := by
    intro y hy
    simp only [marks, List.mem_append] at hy
    rcases hy with h | h
    · exact Or.inr (List.eq_of_mem_replicate h)
    · exact Or.inl (List.eq_of_mem_replicate h)
  have := passGen (marks i) hM k s
  unfold Pcfg
  rw [marks_succ i]
  exact this

/-- **跑 `k` 趟**：`Pcfg s k 0 → Pcfg s 0 k`。 -/
theorem passIter (s k : ℕ) : ∀ j, j ≤ k → ReachesPow (Pcfg s k 0) (Pcfg s (k - j) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ReflTransGen.refl
  | succ n ih =>
    intro hj
    have hn : n ≤ k := by omega
    have hlt : n < k := by omega
    have h1 := ih hn
    have h2 := pass s (k - n - 1) n
    have he : k - n = (k - n - 1) + 1 := by omega
    rw [he] at h1
    have h3 := ReachesPow_trans h1 h2
    rwa [show k - (n + 1) = k - n - 1 from by omega]

end PowProof
end PvsNP

namespace PvsNP
open Relation
namespace PowProof
