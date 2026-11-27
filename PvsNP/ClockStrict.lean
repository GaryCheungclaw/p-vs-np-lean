import PvsNP.Clock

/-!
# 严格空间口径（标准 `DSPACE`）与解释器迁移

`acceptsInSpace` 只约束接受侧：语言外的串允许永不停机（越界返回 `none` 也算「不接受」）。
标准 `DSPACE` 多要求一条「在预算内**真停机**」。本文件把两种口径写清楚，
并证明**严格性在表驱动模拟下不丢**：

* `runInSpace_castCfg`：读表机的 `runInSpace` = 原机器 `runInSpace` 的抹索引（引号内逐步一致）；
* `acceptsInSpaceBound_eq`：同一预算下两边接受判定完全相同；
* `tableTM_strict_decides`：严格见证机被解释后，仍在同样的步数上界 `configCount` 内真停机，
  空间逐点 `≤ S`，且语言判定不变。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

/-! ## §1 两种口径 -/

/-- 现行弱口径（`PSPACE` 用的）：只要求「接受 ⟺ 在预算内接受」。 -/
def InSpaceWeakly {k m : ℕ} (M : TM (Fin k) (Fin m)) (L : Language)
    (S : ℕ → ℕ) : Prop :=
  ∀ x, x ∈ L ↔ acceptsInSpace M x (S x.length) = true

/-- 标准 `DSPACE` 口径：还要在预算内**真停机**（两个方向都不许永不停机）。 -/
def InSpaceStrictly {k m : ℕ} (M : TM (Fin k) (Fin m)) (L : Language)
    (S : ℕ → ℕ) : Prop :=
  ∀ x, HaltsInSpace M x (S x.length) ∧
    (x ∈ L ↔ acceptsInSpace M x (S x.length) = true)

/-- 严格 ⇒ 弱（单向）。反方向在同一台见证机上就假。 -/
theorem strictly_imp_weakly {k m : ℕ} {M : TM (Fin k) (Fin m)} {L : Language}
    {S : ℕ → ℕ} (h : InSpaceStrictly M L S) : InSpaceWeakly M L S :=
  fun x => (h x).2

/-- 标准空间类：`DSPACEStrict := ⋃ₛ DSPACE(n^d + d)`。 -/
def DSPACEStrict : Set Language :=
  {L | ∃ s : SpaceDecider, InSpaceStrictly s.M L (fun n => n ^ s.d + s.d)}

theorem DSPACEStrict_subset_PSPACE : DSPACEStrict ⊆ PSPACE := by
  rintro L ⟨s, hs⟩
  exact ⟨s, fun x => (strictly_imp_weakly hs) x⟩

/-! ## §2 `runInSpace` 在表驱动模拟下的逐步一致 -/

/-- **`runInSpace` 交换图**：读表机的 `runInSpace` 正好是原机器 `runInSpace` 的抹索引。

证明只用两件事：`space_castCfg`（空间逐点相等）与 `tableTM_halted_iff`（停机一致）。
于是「预算内跑」这条语义对模拟器与真机**完全一样**。 -/
theorem runInSpace_castCfg {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (S t : ℕ)
    (c : Cfg (Fin k) (Fin m)) :
    (tableTMOf M d).runInSpace S t (castCfg c)
      = (M.runInSpace S t c).map castCfg := by
  induction t generalizing c with
  | zero =>
    by_cases hs : c.space ≤ S
    · simp [TM.runInSpace, space_castCfg, hs]
    · simp [TM.runInSpace, space_castCfg, hs]
  | succ t ih =>
    by_cases hs : c.space ≤ S
    · by_cases hh : M.halted c
      · have hth : (tableTMOf M d).halted (castCfg c) := (tableTM_halted_iff M d c).2 hh
        simp [TM.runInSpace, space_castCfg, hs, hh, hth]
      · have hth : ¬ (tableTMOf M d).halted (castCfg c) :=
          fun h => hh ((tableTM_halted_iff M d c).1 h)
        have hstep : (tableTMOf M d).step (castCfg c) = castCfg (M.step c) :=
          tableTM_step M d c hh
        simp [TM.runInSpace, space_castCfg, hs, hh, hth, hstep, ih (M.step c)]
    · have hsn : ¬ (castCfg c).space ≤ S := by simpa [space_castCfg] using hs
      simp [TM.runInSpace, hs, hsn]

/-! ## §3 接受判定与语言不变 -/

/-- **接受判定不变**：同一预算下，读表机与真机给出同一个 `Bool`。 -/
theorem acceptsInSpaceBound_eq {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (x : List Bool) (S T : ℕ) :
    (tableTMOf M d).acceptsInSpaceBound x S T = M.acceptsInSpaceBound x S T := by
  unfold TM.acceptsInSpaceBound
  rw [tableTM_init M d x, runInSpace_castCfg]
  cases h : M.runInSpace S T (M.init x) with
  | none => simp
  | some c =>
    have hiff : ((castCfg c).state = (tableTMOf M d).accept) ↔ (c.state = M.accept) := by
      constructor
      · intro hc
        exact Fin.ext hc
      · intro hc
        exact congrArg Fin.val hc
    simp [hiff]

/-- **严格口径迁移（主定理）**：若 `M` 严格决定 `L`（标准 `DSPACE` 见证机），
则读表机在**同样的步数上界**内真停机、全程空间 `≤ S`，且判定同一个 `L`。

这就是「严格见证机被解释后仍然严格」：`SliceGapStrictFor` 那头吃的正是这一条。 -/
theorem tableTM_strict_decides {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ)
    (L : Language) (S : ℕ → ℕ) (h : InSpaceStrictly M L S) (x : List Bool) :
    (∃ t ≤ configCount k m (S x.length),
        (tableTMOf M d).halted ((tableTMOf M d).run t ((tableTMOf M d).init x)) ∧
        ∀ i ≤ t, ((tableTMOf M d).run i ((tableTMOf M d).init x)).space ≤ S x.length) ∧
      (x ∈ L ↔
        (tableTMOf M d).acceptsInSpaceBound x (S x.length)
          (configCount k m (S x.length)) = true) := by
  refine ⟨tableTM_haltsInSpace_transfer M d x (h x).1, ?_⟩
  rw [acceptsInSpaceBound_eq M d x]
  exact (h x).2

end PvsNP
