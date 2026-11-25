import PvsNP.Counted
import PvsNP.RenameCycle

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-!
# 改写段的显式步数（`renTM`）

`RenProof.ren_full` 只说「能跑到」，不说「几步」。这里重做一遍，把
`ReachesRen` 换成 `TM.RunWithin`：

| 段 | 步数 |
|---|---|
| `walkA`（跨 `n` 个死格） | `n + 1` |
| `crossSep` | `1` |
| `walkB`（改写 `k` 个计数器格） | `k + 1` |
| `step1_blank`（掉头） | `1` |
| `walkC`（走 `T.tail.length` 格） | `T.tail.length + 1` |
| `step2_blank`（接受） | `1` |

合计 `2n + 2m + 6`（`m = k+1`）。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

namespace RenCounted


/-- 单步（`step` → `RunWithin 1`）。 -/
theorem rw_one {c c' : Cfg RenQ Γ₅} (h : renTM.step c = c') :
    renTM.RunWithin 1 c c' :=
  ⟨1, le_rfl, Eq.trans (by rfl : renTM.run 1 c = renTM.step c) h⟩

/-- 拼两段（预算相加）。 -/
theorem rw_trans {P P' : ℕ} {a b c : Cfg RenQ Γ₅} (h1 : renTM.RunWithin P a b)
    (h2 : renTM.RunWithin P' b c) : renTM.RunWithin (P + P') a c :=
  TM.RunWithin.trans (M := renTM) h1 h2

/-- 放宽预算。 -/
theorem rw_mono {P P' : ℕ} {a b : Cfg RenQ Γ₅} (h : renTM.RunWithin P a b) (hP : P ≤ P') :
    renTM.RunWithin P' a b :=
  TM.RunWithin.mono (M := renTM) h hP

/-- 阶段 A（带计数）：跨过 `BS` 个死格共 `BS.length + 1` 步。 -/
theorem walkA_within (BS : List Γ₅) : (∀ x ∈ BS, x = 0) → ∀ (rest R : List Γ₅),
    renTM.RunWithin (BS.length + 1)
      (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ (BS ++ cH :: rest) 0 R)
      (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ rest cH
        (List.replicate (BS.length + 1) c1 ++ R)) := by
  induction BS with
  | nil =>
    intro _ rest R
    simpa using (rw_one (RenStep.step0_blank (cH :: rest) R))
  | cons b BS' ih =>
    intro hBS rest R
    have hb : b = 0 := hBS b (by simp)
    subst hb
    have hBS' : ∀ x ∈ BS', x = 0 := fun x hx => hBS x (by simp [hx])
    have h1 : renTM.RunWithin 1
        (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ (0 :: (BS' ++ cH :: rest)) 0 R)
        (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ (BS' ++ cH :: rest) 0 (c1 :: R)) :=
      rw_one (RenStep.step0_blank (0 :: (BS' ++ cH :: rest)) R)
    have h2 := ih hBS' rest (c1 :: R)
    have key : List.replicate (BS'.length + 1) c1 ++ (c1 :: R) =
        List.replicate ((0 :: BS').length + 1) c1 ++ R := by
      rw [List.length_cons]
      exact RenProof.rep_cons c1 (BS'.length + 1) R
    rw [key] at h2
    exact rw_mono (rw_trans h1 h2) (by rw [List.length_cons]; omega)

/-- 跨分隔符（带计数）：1 步。 -/
theorem crossSep_within (rest R : List Γ₅) :
    renTM.RunWithin 1
      (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ rest cH R)
      (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ rest.tail (rest.headD 0) (cH :: R)) :=
  rw_one (RenStep.step0_sep rest R)

/-- 阶段 B（带计数）：改写 `U` 个计数器格共 `U.length + 1` 步。 -/
theorem walkB_within (U : List Γ₅) : (∀ x ∈ U, x = c1) → ∀ (R : List Γ₅),
    renTM.RunWithin (U.length + 1)
      (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ U c1 R)
      (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ [] 0
        (List.replicate (U.length + 1) cH ++ R)) := by
  induction U with
  | nil =>
    intro _ R
    simpa using (rw_one (RenStep.step1_one [] R))
  | cons a U' ih =>
    intro hU R
    have ha : a = c1 := hU a (by simp)
    subst ha
    have hU' : ∀ x ∈ U', x = c1 := fun x hx => hU x (by simp [hx])
    have h1 : renTM.RunWithin 1
        (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ (c1 :: U') c1 R)
        (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ U' c1 (cH :: R)) :=
      rw_one (RenStep.step1_one (c1 :: U') R)
    have h2 := ih hU' (cH :: R)
    have key : List.replicate (U'.length + 1) cH ++ (cH :: R) =
        List.replicate ((c1 :: U').length + 1) cH ++ R := by
      rw [List.length_cons]
      exact RenProof.rep_cons cH (U'.length + 1) R
    rw [key] at h2
    exact rw_mono (rw_trans h1 h2) (by rw [List.length_cons]; omega)

/-- 阶段 C（带计数）：走 `R` 个非空格共 `R.length + 1` 步。 -/
theorem walkC_within (R : List Γ₅) : (∀ x ∈ R, x ≠ 0) → ∀ (L : List Γ₅) (g : Γ₅), g ≠ 0 →
    renTM.RunWithin (R.length + 1)
      (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ L g R)
      (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ (R.reverse ++ g :: L) 0 []) := by
  induction R with
  | nil =>
    intro _ L g hg
    simpa using (rw_one (RenStep.step2_right (g := g) hg L []))
  | cons x xs ih =>
    intro hR L g hg
    have hx : x ≠ 0 := hR x (by simp)
    have hxs : ∀ y ∈ xs, y ≠ 0 := fun y hy => hR y (by simp [hy])
    have h1 : renTM.RunWithin 1
        (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ L g (x :: xs))
        (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ (g :: L) x xs) :=
      rw_one (RenStep.step2_right (g := g) hg L (x :: xs))
    have h2 := ih hxs (g :: L) x hx
    have hbud : 1 + (xs.length + 1) ≤ (x :: xs).length + 1 := by
      rw [List.length_cons]; omega
    simpa [List.reverse_cons, List.append_assoc] using rw_mono (rw_trans h1 h2) hbud

/-- **主定理（带计数）**：`1^m # 0^{n+1}` → `H^{m+2} 1^{n+1}`，`2n + 2m + 6` 步。 -/
theorem ren_full_within (n m : ℕ) (hm : 1 ≤ m) :
    renTM.RunWithin (2 * n + 2 * m + 6)
      (Cfg.mk (Q := RenQ) ⟨0, by decide⟩
        (List.replicate n 0 ++ cH :: List.replicate m c1) 0 [])
      (Cfg.mk (Q := RenQ) ⟨3, by decide⟩
        (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) 0 []) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  show renTM.RunWithin (2 * n + 2 * (k + 1) + 6)
      (Cfg.mk (Q := RenQ) ⟨0, by decide⟩
        (List.replicate n 0 ++ cH :: (c1 :: List.replicate k c1)) 0 [])
      (Cfg.mk (Q := RenQ) ⟨3, by decide⟩
        (List.replicate (n + 1) c1 ++ List.replicate (k + 3) cH) 0 [])
  let T : List Γ₅ := List.replicate (k + 1) cH ++ cH :: List.replicate (n + 1) c1
  have hA := walkA_within (List.replicate n 0)
    (fun x hx => List.eq_of_mem_replicate hx) (c1 :: List.replicate k c1) []
  simp only [List.length_replicate, List.append_nil] at hA
  have hB : renTM.RunWithin 1
      (Cfg.mk (Q := RenQ) ⟨0, by decide⟩ (c1 :: List.replicate k c1) cH
        (List.replicate (n + 1) c1))
      (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ (List.replicate k c1) c1
        (cH :: List.replicate (n + 1) c1)) :=
    crossSep_within (c1 :: List.replicate k c1) (List.replicate (n + 1) c1)
  have hC := walkB_within (List.replicate k c1)
    (fun x hx => List.eq_of_mem_replicate hx) (cH :: List.replicate (n + 1) c1)
  simp only [List.length_replicate] at hC
  have hD : renTM.RunWithin 1 (Cfg.mk (Q := RenQ) ⟨1, by decide⟩ [] 0 T)
      (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ [cH] (T.headD 0) T.tail) :=
    rw_one (RenStep.step1_blank [] T)
  have hhead : T.headD 0 = cH := RenProof.headT k n
  have hne : ∀ x ∈ T.tail, x ≠ 0 := by
    intro x hx
    have hmem : x ∈ T := List.mem_of_mem_tail hx
    rcases List.mem_append.mp hmem with h1 | h2
    · rw [List.eq_of_mem_replicate h1]; decide
    · rcases List.mem_cons.mp h2 with h3 | h4
      · rw [h3]; decide
      · rw [List.eq_of_mem_replicate h4]; decide
  have hE : renTM.RunWithin (T.tail.length + 1)
      (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ [cH] (T.headD 0) T.tail)
      (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ (T.tail.reverse ++ T.headD 0 :: [cH]) 0 []) :=
    walkC_within T.tail hne [cH] (T.headD 0) (by rw [hhead]; decide)
  have hF : renTM.RunWithin 1
      (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ (T.tail.reverse ++ T.headD 0 :: [cH]) 0 [])
      (Cfg.mk (Q := RenQ) ⟨3, by decide⟩ (T.tail.reverse ++ T.headD 0 :: [cH]) 0 []) :=
    rw_one (RenStep.step2_blank _ [])
  have hshape : T.tail.reverse ++ T.headD 0 :: [cH] =
      List.replicate (n + 1) c1 ++ List.replicate (k + 3) cH := RenProof.finalShape k n
  have hF' : renTM.RunWithin 1
      (Cfg.mk (Q := RenQ) ⟨2, by decide⟩ (T.tail.reverse ++ T.headD 0 :: [cH]) 0 [])
      (Cfg.mk (Q := RenQ) ⟨3, by decide⟩
        (List.replicate (n + 1) c1 ++ List.replicate (k + 3) cH) 0 []) := by
    rw [← hshape]
    exact hF
  have hall := rw_trans hA (rw_trans hB (rw_trans hC (rw_trans hD (rw_trans hE hF'))))
  refine rw_mono hall ?_
  have hTlen : T.tail.length = k + n + 2 := by
    have hT : T = cH :: (List.replicate k cH ++ cH :: List.replicate (n + 1) c1) := by
      show List.replicate (k + 1) cH ++ cH :: List.replicate (n + 1) c1
          = cH :: (List.replicate k cH ++ cH :: List.replicate (n + 1) c1)
      rw [List.replicate_succ, List.cons_append]
    rw [hT, List.tail_cons, List.length_append, List.length_cons, List.length_replicate,
      List.length_replicate]
    omega
  omega

end RenCounted

end PvsNP

#print axioms PvsNP.RenCounted.walkA_within
#print axioms PvsNP.RenCounted.crossSep_within
#print axioms PvsNP.RenCounted.walkB_within
#print axioms PvsNP.RenCounted.walkC_within
#print axioms PvsNP.RenCounted.ren_full_within
