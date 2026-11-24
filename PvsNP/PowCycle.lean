import PvsNP.PowTM
set_option linter.dupNamespace false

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

/-- 复位区（按带子顺序）：`X^i ++ C^i ++ [空白]`。 -/
def Mx (i : ℕ) : List Γ₅ := List.replicate i cX ++ List.replicate i cC ++ [(0 : Γ₅)]

theorem Mx_eq (i : ℕ) : Mx i = (marks i).reverse ++ [(0 : Γ₅)] := by
  simp [Mx, marks, List.reverse_append]

theorem Mx_zero : Mx 0 = [(0 : Γ₅)] := rfl

theorem Mx_succ (i : ℕ) :
    Mx (i + 1) = cX :: (List.replicate i cX ++ List.replicate (i + 1) cC ++ [(0 : Γ₅)]) := by
  unfold Mx
  rw [List.replicate_succ (n := i) (a := cX)]
  rfl

/-- 同符号的 `cons` 与 `replicate` 可以换位（一律右侧化）。 -/
theorem rep_cons_shift (m : ℕ) (a : Γ₅) (R : List Γ₅) :
    a :: (List.replicate m a ++ R) = List.replicate m a ++ a :: R := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [ih]

/-- 从一轮开头扫到最近的 `H`（此时块已空）。 -/
theorem scanToH (zs : List Γ₅) :
    (∀ y ∈ zs, y = cX ∨ y = cC) → ∀ (t : ℕ),
      ReachesPow (Cfg.mk ⟨0, by decide⟩ (zs ++ List.replicate (t + 1) cH) 0 [])
        (Cfg.mk ⟨1, by decide⟩ (List.replicate t cH) cH (zs.reverse ++ [(0 : Γ₅)])) := by
  intro hM t
  cases zs with
  | nil =>
    have hs : powTM.step (Cfg.mk ⟨0, by decide⟩ (List.replicate (t + 1) cH) 0 [])
        = (match List.replicate (t + 1) cH with
            | [] => Cfg.mk ⟨1, by decide⟩ [] 0 ((0 : Γ₅) :: [])
            | b :: l' => Cfg.mk ⟨1, by decide⟩ l' b ((0 : Γ₅) :: [])) :=
      PowStep.step0 _ 0 _
    simpa [List.replicate_succ] using reaches_single hs
  | cons y ys =>
    have hy : y = cX ∨ y = cC := hM y (by simp)
    have hys : ∀ z ∈ ys, z = cX ∨ z = cC := fun z hz => hM z (by simp [hz])
    have hs1 : ReachesPow (Cfg.mk ⟨0, by decide⟩ ((y :: ys) ++ List.replicate (t + 1) cH) 0 [])
        (Cfg.mk ⟨1, by decide⟩ (ys ++ List.replicate (t + 1) cH) y [(0 : Γ₅)]) := by
      have hs : powTM.step (Cfg.mk ⟨0, by decide⟩ ((y :: ys) ++ List.replicate (t + 1) cH) 0 [])
          = (match (y :: ys) ++ List.replicate (t + 1) cH with
              | [] => Cfg.mk ⟨1, by decide⟩ [] 0 ((0 : Γ₅) :: [])
              | b :: l' => Cfg.mk ⟨1, by decide⟩ l' b ((0 : Γ₅) :: [])) :=
        PowStep.step0 _ 0 _
      simpa using reaches_single hs
    have hs2 := walkLeft1 ys hys cH (List.replicate t cH) [(0 : Γ₅)] y hy
    exact ReachesPow_trans (by simpa [List.replicate_succ, List.append_assoc] using hs1)
      (by simpa [List.reverse_cons, List.append_assoc] using hs2)

/-- 标记串的每个元素都是标记。 -/
theorem marks_clean (i : ℕ) : ∀ y ∈ marks i, y = cX ∨ y = cC := by
  intro y hy
  simp only [marks, List.mem_append] at hy
  rcases hy with h | h
  · exact Or.inr (List.eq_of_mem_replicate h)
  · exact Or.inl (List.eq_of_mem_replicate h)

/-- 扫描段：一轮开头 → 撞到 `H` 后跑到最右端（状态 3）。 -/
theorem exitScan (t i : ℕ) : ReachesPow (Pcfg (t + 1) 0 i)
    (Cfg.mk ⟨3, by decide⟩ (marks i ++ List.replicate (t + 1) cH) 0 []) := by
  have h0 : ReachesPow (Pcfg (t + 1) 0 i)
      (Cfg.mk ⟨1, by decide⟩ (List.replicate t cH) cH (Mx i)) := by
    have hz : Pcfg (t + 1) 0 i
        = Cfg.mk ⟨0, by decide⟩ (marks i ++ List.replicate (t + 1) cH) 0 [] := by
      unfold Pcfg
      simp
    rw [hz]
    have hsc := scanToH (marks i) (marks_clean i) t
    rw [← Mx_eq i] at hsc
    exact hsc
  cases i with
  | zero =>
    refine ReachesPow_trans h0 ?_
    have hs := reaches_single (PowStep.step1_H (List.replicate t cH) (Mx 0))
    simpa [Mx_zero, List.replicate_succ, marks] using hs
  | succ j =>
    have h1 : ReachesPow (Cfg.mk ⟨1, by decide⟩ (List.replicate t cH) cH (Mx (j + 1)))
        (Cfg.mk ⟨3, by decide⟩ (cH :: List.replicate t cH) cX
          (List.replicate j cX ++ List.replicate (j + 1) cC ++ [(0 : Γ₅)])) := by
      have hs := reaches_single (PowStep.step1_H (List.replicate t cH) (Mx (j + 1)))
      simpa [Mx_succ] using hs
    have h2 := walkRight3 (List.replicate j cX ++ List.replicate (j + 1) cC)
      (fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with h | h
        · rw [List.eq_of_mem_replicate h]; decide
        · rw [List.eq_of_mem_replicate h]; decide)
      (cH :: List.replicate t cH) cX (by decide)
    refine ReachesPow_trans h0 (ReachesPow_trans h1 ?_)
    have hconv : Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨3, by decide⟩
          (marks (j + 1) ++ List.replicate (t + 1) cH) 0 []
        = Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨3, by decide⟩
          (List.replicate (j + 1) cC ++ List.replicate j cX ++ cX :: cH :: List.replicate t cH) 0 [] := by
      simp only [marks, List.append_assoc, List.replicate_succ, List.cons_append, rep_cons_shift]
    rw [hconv]
    simpa [List.reverse_append, List.append_assoc, rep_cons_shift] using h2

/-- 复位段：状态 3 在最右端 → 消费一个 `H`、回到一轮开头。 -/
theorem exitReset (t i : ℕ) :
    ReachesPow (Cfg.mk ⟨3, by decide⟩ (marks i ++ List.replicate (t + 1) cH) 0 [])
      (Pcfg t (2 * i + 1) 0) := by
  cases i with
  | zero =>
    have h1 : ReachesPow (Cfg.mk ⟨3, by decide⟩ (marks 0 ++ List.replicate (t + 1) cH) 0 [])
        (Cfg.mk ⟨4, by decide⟩ (List.replicate t cH) cH [(0 : Γ₅)]) := by
      have hs : powTM.step (Cfg.mk ⟨3, by decide⟩ (marks 0 ++ List.replicate (t + 1) cH) 0 [])
          = (match marks 0 ++ List.replicate (t + 1) cH with
              | [] => Cfg.mk ⟨4, by decide⟩ [] 0 ((0 : Γ₅) :: [])
              | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b ((0 : Γ₅) :: [])) :=
        PowStep.step3_blank _ _
      simpa [marks, List.replicate_succ] using reaches_single hs
    have h2 : ReachesPow (Cfg.mk ⟨4, by decide⟩ (List.replicate t cH) cH [(0 : Γ₅)])
        (Cfg.mk ⟨5, by decide⟩ (c1 :: List.replicate t cH) 0 []) := by
      simpa using reaches_single (PowStep.step4_H (List.replicate t cH) [(0 : Γ₅)])
    have h3 : ReachesPow (Cfg.mk ⟨5, by decide⟩ (c1 :: List.replicate t cH) 0 [])
        (Pcfg t (2 * 0 + 1) 0) := by
      have hs := reaches_single (PowStep.step5_blank (c1 :: List.replicate t cH) [])
      simpa [Pcfg, marks, List.replicate_succ] using hs
    exact ReachesPow_trans h1 (ReachesPow_trans h2 h3)
  | succ j =>
    have h1 : ReachesPow (Cfg.mk ⟨3, by decide⟩ (marks (j + 1) ++ List.replicate (t + 1) cH) 0 [])
        (Cfg.mk ⟨4, by decide⟩
          ((List.replicate j cC ++ List.replicate (j + 1) cX) ++ cH :: List.replicate t cH) cC [(0 : Γ₅)]) := by
      have hs : powTM.step (Cfg.mk ⟨3, by decide⟩ (marks (j + 1) ++ List.replicate (t + 1) cH) 0 [])
          = (match marks (j + 1) ++ List.replicate (t + 1) cH with
              | [] => Cfg.mk ⟨4, by decide⟩ [] 0 ((0 : Γ₅) :: [])
              | b :: l' => Cfg.mk ⟨4, by decide⟩ l' b ((0 : Γ₅) :: [])) :=
        PowStep.step3_blank _ _
      simpa [marks, List.replicate_succ, List.append_assoc] using reaches_single hs
    have h2 : ReachesPow (Cfg.mk ⟨4, by decide⟩
        ((List.replicate j cC ++ List.replicate (j + 1) cX) ++ cH :: List.replicate t cH) cC [(0 : Γ₅)])
        (Cfg.mk ⟨4, by decide⟩ (List.replicate t cH) cH (List.replicate (2 * (j + 1)) c1 ++ [(0 : Γ₅)])) := by
      have hs := resetSweep (List.replicate j cC ++ List.replicate (j + 1) cX)
        (fun y hy => by
          simp only [List.mem_append] at hy
          rcases hy with h | h
          · exact Or.inr (List.eq_of_mem_replicate h)
          · exact Or.inl (List.eq_of_mem_replicate h))
        (List.replicate t cH) [(0 : Γ₅)] cC (Or.inr rfl)
      have hlen : (List.replicate j cC ++ List.replicate (j + 1) cX).length + 1 = 2 * (j + 1) := by
        simp
        omega
      rw [hlen] at hs
      exact hs
    have h3 : ReachesPow (Cfg.mk ⟨4, by decide⟩ (List.replicate t cH) cH (List.replicate (2 * (j + 1)) c1 ++ [(0 : Γ₅)]))
        (Cfg.mk ⟨5, by decide⟩ (c1 :: List.replicate t cH) c1 (List.replicate (2 * (j + 1) - 1) c1 ++ [(0 : Γ₅)])) := by
      have hs := reaches_single (PowStep.step4_H (List.replicate t cH) (List.replicate (2 * (j + 1)) c1 ++ [(0 : Γ₅)]))
      rw [show 2 * (j + 1) = (2 * (j + 1) - 1) + 1 from by omega, List.replicate_succ] at hs
      exact hs
    have h4 : ReachesPow (Cfg.mk ⟨5, by decide⟩ (c1 :: List.replicate t cH) c1 (List.replicate (2 * (j + 1) - 1) c1 ++ [(0 : Γ₅)]))
        (Cfg.mk ⟨5, by decide⟩ (List.replicate (2 * (j + 1) - 1) c1 ++ c1 :: c1 :: List.replicate t cH) 0 []) := by
      have hs := walkRight5 (List.replicate (2 * (j + 1) - 1) c1)
        (fun x hx => by rw [List.eq_of_mem_replicate hx]; decide)
        (c1 :: List.replicate t cH) c1 (by decide)
      simpa [List.reverse_append, List.append_assoc, rep_cons_shift] using hs
    have h5 : ReachesPow (Cfg.mk ⟨5, by decide⟩ (List.replicate (2 * (j + 1) - 1) c1 ++ c1 :: c1 :: List.replicate t cH) 0 [])
        (Pcfg t (2 * (j + 1) + 1) 0) := by
      have hs := reaches_single (PowStep.step5_blank
        (List.replicate (2 * (j + 1) - 1) c1 ++ c1 :: c1 :: List.replicate t cH) [])
      have hrep : Pcfg t (2 * (j + 1) + 1) 0
          = Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨0, by decide⟩
            (List.replicate (2 * (j + 1) - 1) c1 ++ c1 :: c1 :: List.replicate t cH) 0 [] := by
        unfold Pcfg
        simp only [marks, List.replicate_zero, List.nil_append]
        rw [show 2 * (j + 1) + 1 = (2 * (j + 1) - 1) + 1 + 1 from by omega,
          List.replicate_succ', List.replicate_succ']
        simp [List.append_assoc, List.singleton_append]
      rw [hrep]
      simpa using hs
    exact ReachesPow_trans h1 (ReachesPow_trans h2 (ReachesPow_trans h3 (ReachesPow_trans h4 h5)))

/-- 一轮：`Pcfg (t+1) k 0 → Pcfg t (2k+1) 0`。 -/
theorem exit (t i : ℕ) : ReachesPow (Pcfg (t + 1) 0 i) (Pcfg t (2 * i + 1) 0) :=
  ReachesPow_trans (exitScan t i) (exitReset t i)

/-- 一整轮：`Pcfg (t+1) k 0 → Pcfg t (2k+1) 0`（含计数器递减）。 -/
theorem round (t k : ℕ) : ReachesPow (Pcfg (t + 1) k 0) (Pcfg t (2 * k + 1) 0) := by
  have h1 : ReachesPow (Pcfg (t + 1) k 0) (Pcfg (t + 1) 0 k) := by
    simpa using passIter (t + 1) k k (le_refl k)
  exact ReachesPow_trans h1 (exit t k)

/-- 跑满 `m` 轮后的块长：`2^m (b+1) - 1`。 -/
def blk (m b : ℕ) : ℕ := 2 ^ m * (b + 1) - 1

theorem blk_zero (b : ℕ) : blk 0 b = b := by
  unfold blk
  simp

theorem blk_succ (m b : ℕ) : blk m (2 * b + 1) = blk (m + 1) b := by
  unfold blk
  have hp : 2 ^ m * ((2 * b + 1) + 1) = 2 ^ (m + 1) * (b + 1) := by
    rw [Nat.pow_succ]
    ring
  rw [hp]

/-- 跑满 `m` 轮：`Pcfg m b 0 → Pcfg 0 (blk m b) 0`。 -/
theorem rounds (m b : ℕ) : ReachesPow (Pcfg m b 0) (Pcfg 0 (blk m b) 0) := by
  induction m generalizing b with
  | zero =>
    rw [blk_zero]
    exact ReflTransGen.refl
  | succ m ih =>
    have h1 : ReachesPow (Pcfg (m + 1) b 0) (Pcfg m (2 * b + 1) 0) := round m b
    have h2 := ih (2 * b + 1)
    rw [blk_succ] at h2
    exact ReachesPow_trans h1 h2

/-- 收尾：计数器空了以后把标记全部扫完就接受，带子计数 `2k`。 -/
theorem finish (k : ℕ) : ∃ c, ReachesPow (Pcfg 0 k 0) c ∧
    c.state = ⟨6, by decide⟩ ∧ uc (content c) = 2 * k := by
  cases k with
  | zero =>
    have hP : Pcfg 0 0 0 = Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨0, by decide⟩ [] (0 : Γ₅) [] := by
      simp [Pcfg, marks]
    have hs : ReachesPow (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨0, by decide⟩ [] (0 : Γ₅) [])
        (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨1, by decide⟩ [] (0 : Γ₅) [(0 : Γ₅)]) := by
      simpa using reaches_single (PowStep.step0 [] (0 : Γ₅) [])
    have hb : ReachesPow (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨1, by decide⟩ [] (0 : Γ₅) [(0 : Γ₅)])
        (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨6, by decide⟩ [] (0 : Γ₅) [(0 : Γ₅)]) := by
      simpa using reaches_single (PowStep.step1_blank [] [(0 : Γ₅)])
    refine ⟨_, ReachesPow_trans (by rw [hP]; exact ReflTransGen.refl) (ReachesPow_trans hs hb), rfl, ?_⟩
    simp [uc, content, c1, cX, cC, List.count_cons, List.count_nil]
  | succ j =>
    have h1 := passIter 0 (j + 1) (j + 1) (le_refl (j + 1))
    simp only [Nat.sub_self] at h1
    have hP : Pcfg 0 0 (j + 1) = Cfg.mk ⟨0, by decide⟩ (marks (j + 1)) 0 [] := by
      unfold Pcfg
      simp
    rw [hP] at h1
    have h2 : ReachesPow (Cfg.mk ⟨0, by decide⟩ (marks (j + 1)) 0 [])
        (Cfg.mk ⟨1, by decide⟩ (List.replicate j cC ++ List.replicate (j + 1) cX) cC [(0 : Γ₅)]) := by
      have hs : powTM.step (Cfg.mk ⟨0, by decide⟩ (marks (j + 1)) 0 [])
          = (match marks (j + 1) with
              | [] => Cfg.mk ⟨1, by decide⟩ [] 0 ((0 : Γ₅) :: [])
              | b :: l' => Cfg.mk ⟨1, by decide⟩ l' b ((0 : Γ₅) :: [])) :=
        PowStep.step0 _ 0 _
      simpa [marks, List.replicate_succ, List.append_assoc] using reaches_single hs
    have h3 : ReachesPow (Cfg.mk ⟨1, by decide⟩ (List.replicate j cC ++ List.replicate (j + 1) cX) cC [(0 : Γ₅)])
        (Cfg.mk ⟨6, by decide⟩ [] 0
          (List.replicate (j + 1) cX ++ List.replicate j cC ++ cC :: [(0 : Γ₅)])) := by
      have hw := walkLeft1Blank (List.replicate j cC ++ List.replicate (j + 1) cX)
        (fun y hy => by
          simp only [List.mem_append] at hy
          rcases hy with h | h
          · exact Or.inr (List.eq_of_mem_replicate h)
          · exact Or.inl (List.eq_of_mem_replicate h))
        [(0 : Γ₅)] cC (Or.inr rfl)
      refine ReachesPow_trans hw ?_
      have hb := reaches_single (PowStep.step1_blank []
        ((List.replicate j cC ++ List.replicate (j + 1) cX).reverse ++ cC :: [(0 : Γ₅)]))
      simpa [List.reverse_append, List.append_assoc, rep_cons_shift] using hb
    refine ⟨_, ReachesPow_trans h1 (ReachesPow_trans h2 h3), rfl, ?_⟩
    simp [uc, content, List.count_append, List.count_replicate, List.count_nil, c1, cX, cC]
    omega

/-- 主定理：`Pcfg m b 0` 跑到接受，带子一元计数正好 `2 · blk m b`。 -/
theorem powTM_budget (m b : ℕ) :
    ∃ c, ReachesPow (Pcfg m b 0) c ∧ c.state = ⟨6, by decide⟩ ∧
      uc (content c) = 2 * blk m b := by
  obtain ⟨c, h1, h2, h3⟩ := finish (blk m b)
  exact ⟨c, ReachesPow_trans (rounds m b) h1, h2, h3⟩

/-- 推论：一元计数至少 `b · 2^m`（幂打印机的预算下界）。 -/
theorem powTM_budget_ge (m b : ℕ) :
    ∃ c, ReachesPow (Pcfg m b 0) c ∧ c.state = ⟨6, by decide⟩ ∧
      b * 2 ^ m ≤ uc (content c) := by
  obtain ⟨c, h1, h2, h3⟩ := powTM_budget m b
  refine ⟨c, h1, h2, ?_⟩
  rw [h3]
  have hX : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
  unfold blk
  have h1 : b * 2 ^ m + 2 ≤ 2 * (2 ^ m * (b + 1)) := by nlinarith [hX]
  omega

end PowProof
end PvsNP

#print axioms PvsNP.PowProof.pass
#print axioms PvsNP.PowProof.passIter
#print axioms PvsNP.PowProof.exit
#print axioms PvsNP.PowProof.round
#print axioms PvsNP.PowProof.rounds
#print axioms PvsNP.PowProof.finish
#print axioms PvsNP.PowProof.powTM_budget
#print axioms PvsNP.PowProof.powTM_budget_ge
