import PvsNP.DupCycle2

/-!
# 一元加倍机（brick 2）：主定理

* `cycle`：`i → i+1` 一轮
* `iterate`：从 `0` 走到 `a`
* `dupTM2_accepts`：`1^a` 起步必然到达接受态
* `unaryCount_Tap_self`：接受时带上一元计数 `= 2a`

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Relation

namespace DupProof2

/-- 接受态判定。 -/
def IsAccept (c : Cfg (Fin 7) Γ₅) : Prop := c.state = ⟨4, by decide⟩

theorem replicate_append_cons {α : Type} (a : α) (n : ℕ) (rest : List α) :
    List.replicate n a ++ a :: rest = a :: (List.replicate n a ++ rest) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih]; rfl

/-- 一轮里往左扫的那一段：`C^i ++ [#] ++ X^i`。 -/
def zsOf (i : ℕ) : List Γ₅ := List.replicate i cC ++ [cH] ++ List.replicate i cX

theorem zsOf_mem (i : ℕ) : ∀ x ∈ zsOf i, x = cC ∨ x = cH ∨ x = cX := by
  intro x hx
  simp only [zsOf, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact Or.inl (List.eq_of_mem_replicate hx)
  · exact Or.inr (Or.inl (by simpa using hx))
  · exact Or.inr (Or.inr (List.eq_of_mem_replicate hx))

theorem zsOf_ne (i : ℕ) : zsOf i ≠ [] := by
  intro h
  have hc : cH ∈ zsOf i := by simp [zsOf]
  rw [h] at hc
  exact List.not_mem_nil hc

theorem zsOf_one (i : ℕ) : ∀ x ∈ zsOf i, x ≠ c1 := by
  intro x hx
  rcases zsOf_mem i x hx with h | h | h <;> rw [h] <;> decide

theorem zsOf_blk (i : ℕ) : ∀ x ∈ zsOf i, x ≠ 0 := by
  intro x hx
  rcases zsOf_mem i x hx with h | h | h <;> rw [h] <;> decide

theorem Tap_rev' (a i : ℕ) : (Tap a i).reverse = zsOf i ++ List.replicate (a - i) c1 := by
  simp [zsOf, Tap, List.reverse_append]

theorem Tap_succ_rev (a i : ℕ) :
    (Tap a (i + 1)).reverse =
      cC :: (zsOf i ++ cX :: List.replicate (a - i - 1) c1) := by
  have h1 : a - (i + 1) = a - i - 1 := by omega
  rw [Tap, h1]
  simp [zsOf, List.reverse_append, List.replicate_succ, List.singleton_append,
    replicate_append_cons]

/-- 规范起点形式 + 一个 `1` 块（非空 `zs` 版）。 -/
theorem sweep6' (zs : List Γ₅) (h1 : ∀ x ∈ zs, x ≠ c1) (h0 : ∀ x ∈ zs, x ≠ 0)
    (hne : zs ≠ []) (bb : ℕ) (hbb : 0 < bb) :
    Reaches2 (Cfg.mk ⟨6, by decide⟩ (zs ++ List.replicate bb c1) 0 [])
      (Cfg.mk ⟨2, by decide⟩ (List.replicate (bb - 1) c1) c1 (zs.reverse ++ [0])) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simpa [List.reverse_cons, List.append_assoc] using
    sweep6 x xs (h1 x (by simp)) (h0 x (by simp))
      (fun y hy => h1 y (by simp [hy])) (fun y hy => h0 y (by simp [hy])) bb hbb

/-- 标记 + 追加拷贝（非空 `W` 版）。 -/
theorem markAppend' (L W : List Γ₅) (h0 : ∀ z ∈ W, z ≠ 0) (hne : W ≠ []) :
    Reaches2 (Cfg.mk ⟨2, by decide⟩ L c1 (W ++ [0]))
      (Cfg.mk ⟨6, by decide⟩ (cC :: (W.reverse ++ cX :: L)) 0 []) := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
  simpa [List.reverse_cons, List.append_assoc] using
    markAppend L y ys (h0 y (by simp)) (fun z hz => h0 z (by simp [hz]))

/-- **一轮**：`i → i+1`。 -/
theorem cycle (a i : ℕ) (hi : i < a) :
    Reaches2 (Cfg.mk ⟨6, by decide⟩ (Tap a i).reverse 0 [])
      (Cfg.mk ⟨6, by decide⟩ (Tap a (i + 1)).reverse 0 []) := by
  have hbb : 0 < a - i := by omega
  have hWne : (zsOf i).reverse ≠ [] := by
    simpa using zsOf_ne i
  have hW0 : ∀ z ∈ (zsOf i).reverse, z ≠ 0 := fun z hz => zsOf_blk i z (by simpa using hz)
  have s1 : Reaches2 (Cfg.mk ⟨6, by decide⟩ (Tap a i).reverse 0 [])
      (Cfg.mk ⟨2, by decide⟩ (List.replicate (a - i - 1) c1) c1 ((zsOf i).reverse ++ [0])) := by
    rw [Tap_rev']
    exact sweep6' (zsOf i) (zsOf_one i) (zsOf_blk i) (zsOf_ne i) (a - i) hbb
  have s2 : Reaches2 (Cfg.mk ⟨2, by decide⟩ (List.replicate (a - i - 1) c1) c1 ((zsOf i).reverse ++ [0]))
      (Cfg.mk ⟨6, by decide⟩
        (cC :: ((zsOf i).reverse.reverse ++ cX :: List.replicate (a - i - 1) c1)) 0 []) :=
    markAppend' (List.replicate (a - i - 1) c1) (zsOf i).reverse hW0 hWne
  simpa [Tap_succ_rev, List.reverse_reverse] using Reaches2_trans s1 s2

/-- **迭代**：从 `i = 0` 走到 `i = a`。 -/
theorem iterate (a : ℕ) : ∀ i, i ≤ a →
    Reaches2 (Cfg.mk ⟨6, by decide⟩ (Tap a 0).reverse 0 [])
      (Cfg.mk ⟨6, by decide⟩ (Tap a i).reverse 0 []) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ReflTransGen.refl
  | succ k ih =>
    intro hk
    exact Reaches2_trans (ih (by omega)) (cycle a k (by omega))

/-- 状态 3 往左走到左端空白并接受。 -/
theorem finish_aux (zs : List Γ₅) :
    (∀ x ∈ zs, x ≠ c1) → (∀ x ∈ zs, x ≠ 0) → ∀ (R : List Γ₅) (g : Γ₅), g ≠ c1 → g ≠ 0 →
      ∃ c, Reaches2 (Cfg.mk ⟨3, by decide⟩ zs g R) c ∧ IsAccept c := by
  induction zs with
  | nil =>
    intro _ _ R g hg1 hg0
    have s1 : Reaches2 (Cfg.mk ⟨3, by decide⟩ ([] : List Γ₅) g R)
        (Cfg.mk ⟨3, by decide⟩ [] 0 (g :: R)) :=
      reaches_single (step3_left hg1 hg0 [] R)
    have s2 : Reaches2 (Cfg.mk ⟨3, by decide⟩ [] 0 (g :: R))
        (Cfg.mk ⟨4, by decide⟩ [] 0 (g :: R)) :=
      reaches_single (step3_blank [] (g :: R))
    exact ⟨_, Reaches2_trans s1 s2, rfl⟩
  | cons x xs ih =>
    intro h1 h0 R g hg1 hg0
    have hx1 : x ≠ c1 := h1 x (by simp)
    have hx0 : x ≠ 0 := h0 x (by simp)
    have hxs1 : ∀ y ∈ xs, y ≠ c1 := fun y hy => h1 y (by simp [hy])
    have hxs0 : ∀ y ∈ xs, y ≠ 0 := fun y hy => h0 y (by simp [hy])
    have s1 : Reaches2 (Cfg.mk ⟨3, by decide⟩ (x :: xs) g R)
        (Cfg.mk ⟨3, by decide⟩ xs x (g :: R)) :=
      reaches_single (step3_left hg1 hg0 (x :: xs) R)
    obtain ⟨c, hc, hacc⟩ := ih hxs1 hxs0 (g :: R) x hx1 hx0
    exact ⟨c, Reaches2_trans s1 hc, hacc⟩

/-- **收尾**：`i = a` 的规范格局必然接受。 -/
theorem finish_reaches_accept (a : ℕ) :
    ∃ c, Reaches2 (Cfg.mk ⟨6, by decide⟩ (Tap a a).reverse 0 []) c ∧ IsAccept c := by
  have e : (Tap a a).reverse = zsOf a := by
    rw [Tap_rev']
    simp
  obtain ⟨x, xs, hxs_eq⟩ := List.exists_cons_of_ne_nil (zsOf_ne a)
  have s0 : Reaches2 (Cfg.mk ⟨6, by decide⟩ (zsOf a) 0 [])
      (Cfg.mk ⟨3, by decide⟩ xs x [0]) := by
    rw [hxs_eq]
    exact reaches_single (step6_left (x :: xs) 0 [])
  obtain ⟨c, hc, hacc⟩ := finish_aux xs
    (fun y hy => zsOf_one a y (by rw [hxs_eq]; simp [hy]))
    (fun y hy => zsOf_blk a y (by rw [hxs_eq]; simp [hy])) [0] x
    (zsOf_one a x (by rw [hxs_eq]; simp)) (zsOf_blk a x (by rw [hxs_eq]; simp))
  exact ⟨c, by rw [e]; exact Reaches2_trans s0 hc, hacc⟩

/-- **主定理**：`1^a` 起步（`a ≥ 1`）必然到达接受态。 -/
theorem dupTM2_accepts (a : ℕ) (ha : 0 < a) :
    ∃ c, Reaches2 (Cfg.mk ⟨0, by decide⟩ [] c1 (List.replicate (a - 1) c1)) c ∧ IsAccept c := by
  have s1 := init_reaches a ha
  have s2 : Reaches2 (Cfg.mk ⟨6, by decide⟩ (Tap a 0).reverse 0 [])
      (Cfg.mk ⟨6, by decide⟩ (Tap a a).reverse 0 []) :=
    iterate a a (by omega)
  obtain ⟨c, hc, hacc⟩ := finish_reaches_accept a
  exact ⟨c, Reaches2_trans s1 (Reaches2_trans s2 hc), hacc⟩

/-- **计数**：接受时带上 `X^a ++ [#] ++ C^a`，一元计数 `= 2a`。 -/
theorem unaryCount_Tap_self (a : ℕ) : unaryCount (Tap a a) = 2 * a := by
  simp [unaryCount, Tap, show a - a = 0 from by omega, List.count_append, List.count_replicate,
    c1, cX, cH, cC]
  omega

end DupProof2

#print axioms PvsNP.DupProof2.dupTM2_accepts
#print axioms PvsNP.DupProof2.unaryCount_Tap_self

end PvsNP

namespace PvsNP

open Relation

namespace DupProof2

/-- **单趟可重入**：前缀 `P` 只含 `X`/`C`/`#`（既不是 `1` 也不是空白）时，
从状态 6 的右端空白出发跑一趟，把前缀扩成 `cC :: P ++ [cX]`，`1` 块少一个。

这就是「反复加倍」需要的可重入性：前缀里出现 `X`/`C`/`#` 都不影响下一趟。 -/
theorem pass (P : List Γ₅) (h1 : ∀ x ∈ P, x ≠ c1) (h0 : ∀ x ∈ P, x ≠ 0)
    (hne : P ≠ []) (bb : ℕ) (hbb : 0 < bb) :
    Reaches2 (Cfg.mk ⟨6, by decide⟩ (P ++ List.replicate bb c1) 0 [])
      (Cfg.mk ⟨6, by decide⟩ (cC :: (P ++ [cX]) ++ List.replicate (bb - 1) c1) 0 []) := by
  have hPne : P.reverse ≠ [] := by simpa using hne
  have hP0 : ∀ z ∈ P.reverse, z ≠ 0 := fun z hz => h0 z (by simpa using hz)
  have s1 : Reaches2 (Cfg.mk ⟨6, by decide⟩ (P ++ List.replicate bb c1) 0 [])
      (Cfg.mk ⟨2, by decide⟩ (List.replicate (bb - 1) c1) c1 (P.reverse ++ [0])) :=
    sweep6' P h1 h0 hne bb hbb
  have s2 : Reaches2 (Cfg.mk ⟨2, by decide⟩ (List.replicate (bb - 1) c1) c1 (P.reverse ++ [0]))
      (Cfg.mk ⟨6, by decide⟩
        (cC :: (P.reverse.reverse ++ cX :: List.replicate (bb - 1) c1)) 0 []) :=
    markAppend' (List.replicate (bb - 1) c1) P.reverse hP0 hPne
  simpa [List.reverse_reverse] using Reaches2_trans s1 s2

/-- 加倍 `i` 趟之后的前缀形状：`C^i ++ X^i ++ [#]`。 -/
def pref (i : ℕ) : List Γ₅ := List.replicate i cC ++ List.replicate i cX ++ [cH]

theorem pref_mem (i : ℕ) : ∀ x ∈ pref i, x = cC ∨ x = cX ∨ x = cH := by
  intro x hx
  simp only [pref, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact Or.inl (List.eq_of_mem_replicate hx)
  · exact Or.inr (Or.inl (List.eq_of_mem_replicate hx))
  · exact Or.inr (Or.inr (by simpa using hx))

theorem pref_one (i : ℕ) : ∀ x ∈ pref i, x ≠ c1 := by
  intro x hx
  rcases pref_mem i x hx with h | h | h <;> rw [h] <;> decide

theorem pref_blk (i : ℕ) : ∀ x ∈ pref i, x ≠ 0 := by
  intro x hx
  rcases pref_mem i x hx with h | h | h <;> rw [h] <;> decide

theorem pref_ne (i : ℕ) : pref i ≠ [] := by
  intro h
  have hc : cH ∈ pref i := by simp [pref]
  rw [h] at hc
  exact List.not_mem_nil hc

end DupProof2

#print axioms PvsNP.DupProof2.pass

end PvsNP

namespace PvsNP

open Relation

namespace DupProof2

/-- 加倍 `i` 趟后的前缀：`C^i ++ X^i`（不含 `#`，`#` 只是分隔符，形状里不需要）。 -/
def pref2 (i : ℕ) : List Γ₅ := List.replicate i cC ++ List.replicate i cX

theorem pref2_mem (i : ℕ) : ∀ x ∈ pref2 i, x = cC ∨ x = cX := by
  intro x hx
  simp only [pref2, List.mem_append] at hx
  rcases hx with hx | hx
  · exact Or.inl (List.eq_of_mem_replicate hx)
  · exact Or.inr (List.eq_of_mem_replicate hx)

theorem pref2_one (i : ℕ) : ∀ x ∈ pref2 i, x ≠ c1 := by
  intro x hx
  rcases pref2_mem i x hx with h | h <;> rw [h] <;> decide

theorem pref2_blk (i : ℕ) : ∀ x ∈ pref2 i, x ≠ 0 := by
  intro x hx
  rcases pref2_mem i x hx with h | h <;> rw [h] <;> decide

theorem pref2_one_ne (i : ℕ) : pref2 (i + 1) ≠ [] := by
  intro h
  have hc : cC ∈ pref2 (i + 1) := by simp [pref2]
  rw [h] at hc
  exact List.not_mem_nil hc

theorem pref2_step (i : ℕ) : cC :: (pref2 i ++ [cX]) = pref2 (i + 1) := by
  simp [pref2, List.replicate_succ, replicate_append_cons, List.cons_append, List.append_assoc]

/-- **加倍 `n` 趟**：从 `C X ++ 1^n` 出发，得到 `C^(n+1) ++ X^(n+1)`。 -/
theorem pass_iter (n : ℕ) :
    ∀ i, i ≤ n →
      Reaches2 (Cfg.mk ⟨6, by decide⟩ (pref2 1 ++ List.replicate n c1) 0 [])
        (Cfg.mk ⟨6, by decide⟩ (pref2 (i + 1) ++ List.replicate (n - i) c1) 0 []) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ReflTransGen.refl
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := by omega
    have hbb : 0 < n - k := by omega
    have s1 := ih hk'
    have s2 : Reaches2
        (Cfg.mk ⟨6, by decide⟩ (pref2 (k + 1) ++ List.replicate (n - k) c1) 0 [])
        (Cfg.mk ⟨6, by decide⟩
          (cC :: (pref2 (k + 1) ++ [cX]) ++ List.replicate (n - k - 1) c1) 0 []) :=
      pass (pref2 (k + 1)) (pref2_one (k + 1)) (pref2_blk (k + 1)) (pref2_one_ne k)
        (n - k) hbb
    have e2 : n - k - 1 = n - (k + 1) := by omega
    rw [pref2_step, e2] at s2
    exact Reaches2_trans s1 s2

/-- **加倍收尾**：`n` 趟跑完，带上是 `C^(n+1) ++ X^(n+1)`，一元计数 `= 2(n+1)`。 -/
theorem pass_iter_done (n : ℕ) :
    Reaches2 (Cfg.mk ⟨6, by decide⟩ (pref2 1 ++ List.replicate n c1) 0 [])
      (Cfg.mk ⟨6, by decide⟩ (pref2 (n + 1)) 0 []) := by
  have h := pass_iter n n (by omega)
  simpa using h

theorem pref2_count (i : ℕ) : unaryCount (pref2 i) = 2 * i := by
  simp [unaryCount, pref2, List.count_append, List.count_replicate, c1, cX, cC]
  omega

end DupProof2

#print axioms PvsNP.DupProof2.pass_iter_done
#print axioms PvsNP.DupProof2.pref2_count

end PvsNP
