import PvsNP.RenameTM

/-!
# 改写机（brick 7a）：行走引理

三段走法：

* `walkA`：状态 0 从右往左跨过一串死格（全空白），停在分隔符上
* `walkB`：状态 1 从右往左把计数器 `1` 改写成 `H`，停在左端空白
* `walkC`：状态 2 从左往右走到底，停在右端空白

再加「跨分隔符」和「掉头」两个单步，拼出

`ren_full (n m) (hm : 1 ≤ m)`：`1^m # 0^{n+1}` → `H^{m+2} 1^{n+1}`
（带子 = `powTM` 的 `Pcfg (m+2) (n+1) 0`，读头紧贴末端）。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Relation

/-- 单步关系。 -/
def RenRel (c c' : Cfg RenQ Γ₅) : Prop := renTM.step c = c'

/-- 单步可达闭包。 -/
def ReachesRen (c c' : Cfg RenQ Γ₅) : Prop := ReflTransGen RenRel c c'

namespace RenProof

theorem reaches_single {c c' : Cfg RenQ Γ₅} (h : renTM.step c = c') : ReachesRen c c' :=
  ReflTransGen.single h

theorem ReachesRen_trans {a b c : Cfg RenQ Γ₅} (h1 : ReachesRen a b) (h2 : ReachesRen b c) :
    ReachesRen a c := ReflTransGen.trans h1 h2

/-- `a^k ++ (a :: R) = a^{k+1} ++ R`。 -/
theorem rep_cons {α : Type} (a : α) (k : ℕ) (R : List α) :
    List.replicate k a ++ a :: R = List.replicate (k + 1) a ++ R := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-- `replicate` 反转不变。 -/
theorem rep_rev {α : Type} (a : α) (k : ℕ) :
    (List.replicate k a).reverse = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.reverse_cons, ih, ← List.replicate_succ', List.replicate_succ]

/-- `a^m ++ a^n = a^{m+n}`。 -/
theorem rep_add {α : Type} (a : α) (m n : ℕ) :
    List.replicate m a ++ List.replicate n a = List.replicate (m + n) a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]

/-- 阶段 A：从右往左跨过一串死格（全空白），停在分隔符上。 -/
theorem walkA (BS : List Γ₅) : (∀ x ∈ BS, x = 0) → ∀ (rest R : List Γ₅),
    ReachesRen (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ (BS ++ cH :: rest) 0 R)
      (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ rest cH
        (List.replicate (BS.length + 1) c1 ++ R)) := by
  induction BS with
  | nil =>
    intro _ rest R
    simpa using reaches_single (RenStep.step0_blank (cH :: rest) R)
  | cons b BS' ih =>
    intro hBS rest R
    have hb : b = 0 := hBS b (by simp)
    subst hb
    have hBS' : ∀ x ∈ BS', x = 0 := fun x hx => hBS x (by simp [hx])
    have h1 : ReachesRen (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ (0 :: (BS' ++ cH :: rest)) 0 R)
        (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ (BS' ++ cH :: rest) 0 (c1 :: R)) :=
      reaches_single (RenStep.step0_blank (0 :: (BS' ++ cH :: rest)) R)
    refine ReachesRen_trans h1 ?_
    have h2 := ih hBS' rest (c1 :: R)
    have key : List.replicate (BS'.length + 1) c1 ++ (c1 :: R) =
        List.replicate ((0 :: BS').length + 1) c1 ++ R := by
      rw [List.length_cons]
      exact rep_cons c1 (BS'.length + 1) R
    rw [key] at h2
    exact h2

/-- 跨过分隔符，进阶段 B。 -/
theorem crossSep (rest R : List Γ₅) :
    ReachesRen (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ rest cH R)
      (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ rest.tail (rest.headD 0) (cH :: R)) :=
  reaches_single (RenStep.step0_sep rest R)

/-- 阶段 B：从右往左把计数器 `1` 改写成 `H`，停在左端空白。 -/
theorem walkB (U : List Γ₅) : (∀ x ∈ U, x = c1) → ∀ (R : List Γ₅),
    ReachesRen (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ U c1 R)
      (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ [] 0 (List.replicate (U.length + 1) cH ++ R)) := by
  induction U with
  | nil =>
    intro _ R
    simpa using reaches_single (RenStep.step1_one [] R)
  | cons a U' ih =>
    intro hU R
    have ha : a = c1 := hU a (by simp)
    subst ha
    have hU' : ∀ x ∈ U', x = c1 := fun x hx => hU x (by simp [hx])
    have h1 : ReachesRen (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ (c1 :: U') c1 R)
        (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ U' c1 (cH :: R)) :=
      reaches_single (RenStep.step1_one (c1 :: U') R)
    refine ReachesRen_trans h1 ?_
    have h2 := ih hU' (cH :: R)
    have key : List.replicate (U'.length + 1) cH ++ (cH :: R) =
        List.replicate ((c1 :: U').length + 1) cH ++ R := by
      rw [List.length_cons]
      exact rep_cons cH (U'.length + 1) R
    rw [key] at h2
    exact h2

/-- 阶段 C：从左往右走到底，停在右端空白。 -/
theorem walkC (R : List Γ₅) : (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
    ReachesRen (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ L g R)
      (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ (R.reverse ++ g :: L) 0 []) := by
  induction R with
  | nil =>
    intro _ L g hg
    simpa using reaches_single (RenStep.step2_right (g := g) hg L [])
  | cons x xs ih =>
    intro hR L g hg
    have hx : x ≠ 0 := hR x (by simp)
    have hxs : ∀ y ∈ xs, y ≠ 0 := fun y hy => hR y (by simp [hy])
    have h1 : ReachesRen (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ L g (x :: xs))
        (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ (g :: L) x xs) :=
      reaches_single (RenStep.step2_right (g := g) hg L (x :: xs))
    refine ReachesRen_trans h1 ?_
    have h2 := ih hxs (g :: L) x hx
    simpa [List.reverse_cons, List.append_assoc] using h2

/-- 计数器带子的 tail。 -/
theorem tailT (k n : ℕ) :
    (List.replicate (k + 1) cH ++ cH :: List.replicate (n + 1) c1).tail =
      List.replicate k cH ++ cH :: List.replicate (n + 1) c1 := by
  rw [List.replicate_succ, List.cons_append, List.tail_cons]

/-- 计数器带子的头符号。 -/
theorem headT (k n : ℕ) :
    (List.replicate (k + 1) cH ++ cH :: List.replicate (n + 1) c1).headD 0 = cH := by
  rw [List.replicate_succ, List.cons_append, List.headD_cons]

/-- 收尾带子形状：`1^{n+1} H^{k+3}`。 -/
theorem finalShape (k n : ℕ) :
    ((List.replicate (k + 1) cH ++ cH :: List.replicate (n + 1) c1).tail).reverse
        ++ (List.replicate (k + 1) cH ++ cH :: List.replicate (n + 1) c1).headD 0 :: [cH]
      = List.replicate (n + 1) c1 ++ List.replicate (k + 3) cH := by
  rw [tailT, headT, List.reverse_append, List.reverse_cons, rep_rev, rep_rev]
  have h1 : ([cH] : List Γ₅) = List.replicate 1 cH := rfl
  have h2 : (cH :: [cH] : List Γ₅) = List.replicate 2 cH := rfl
  rw [h2, h1, List.append_assoc, List.append_assoc, rep_add cH k 2, rep_add cH 1 (k + 2)]
  congr 1
  congr 1
  omega

/-- **主定理**：`1^m # 0^{n+1}` → `H^{m+2} 1^{n+1}`，读头紧贴末端。 -/
theorem ren_full (n m : ℕ) (hm : 1 ≤ m) :
    ReachesRen
      (Cfg.mk (Q := RenQ) ⟨0, by decide⟩
        (List.replicate n 0 ++ cH :: List.replicate m c1) 0 [])
      (Cfg.mk (Q := RenQ) ⟨3, by decide⟩
        (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) 0 []) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let T : List Γ₅ := List.replicate (k + 1) cH ++ cH :: List.replicate (n + 1) c1
  have hA := walkA (List.replicate n 0) (fun x hx => List.eq_of_mem_replicate hx)
    (List.replicate (k + 1) c1) []
  rw [List.replicate_succ] at hA
  simp only [List.length_replicate, List.append_nil] at hA
  have hB := crossSep (c1 :: List.replicate k c1) (List.replicate (n + 1) c1)
  simp only [List.tail_cons, List.headD_cons] at hB
  have hC := walkB (List.replicate k c1) (fun x hx => List.eq_of_mem_replicate hx)
    (cH :: List.replicate (n + 1) c1)
  simp only [List.length_replicate] at hC
  have hD : ReachesRen (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ [] 0 T)
      (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ [cH] (T.headD 0) T.tail) :=
    reaches_single (RenStep.step1_blank [] T)
  have hne : ∀ x ∈ T.tail, x ≠ 0 := by
    intro x hx
    have hmem : x ∈ T := List.mem_of_mem_tail hx
    rcases List.mem_append.mp hmem with h1 | h2
    · rw [List.eq_of_mem_replicate h1]; decide
    · rcases List.mem_cons.mp h2 with h3 | h4
      · rw [h3]; decide
      · rw [List.eq_of_mem_replicate h4]; decide
  have hhead : T.headD 0 = cH := headT k n
  have hE : ReachesRen (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ [cH] (T.headD 0) T.tail)
      (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ (T.tail.reverse ++ T.headD 0 :: [cH]) 0 []) :=
    walkC T.tail hne [cH] (T.headD 0) (by rw [hhead]; decide)
  have hF : ReachesRen
      (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ (T.tail.reverse ++ T.headD 0 :: [cH]) 0 [])
      (Cfg.mk (Q := RenQ) ⟨3, by decide⟩ (T.tail.reverse ++ T.headD 0 :: [cH]) 0 []) :=
    reaches_single (RenStep.step2_blank _ [])
  have hall := ReachesRen_trans hA (ReachesRen_trans hB (ReachesRen_trans hC
    (ReachesRen_trans hD (ReachesRen_trans hE hF))))
  have hshape : T.tail.reverse ++ T.headD 0 :: [cH] =
      List.replicate (n + 1) c1 ++ List.replicate (k + 3) cH := finalShape k n
  rw [hshape] at hall
  exact hall

end RenProof

end PvsNP
