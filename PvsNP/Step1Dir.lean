import PvsNP.Step1Run
import PvsNP.ReadDir

/-!
# T3 · 缺件 A 接线：命中之后读 `dir`（`q' | g' | dir` 三段接上）

`step1Lt_run_hit` 停在 `q'` 段第一个 `o`（`Rest` 任意）。本文件把 `dir` 接上去：

* **`dirPipe := skipF 1 ▸ readDir`**：`skipF 1` 跳过 `q'` 段落在 `g'` 段第一个 `o`
  （正好是 `readDir` 的入口），`readDir` 再 `skipZ 1` 跨过 `g'` 读 `dir` 段：
  `dir = 0` → **拒绝态**（向左）、`dir = 1` → **接受态**（向右）。
  入口 `⟨Sum.inl (st 1 0), L, o, o^kq z :: o :: (o^vg z :: o :: z :: R)⟩`，
  步数 `(kq+2) + 1 + ((vg+2) + 1 + 2)`（左）/ `(kq+2) + 1 + ((vg+2) + 1 + 3)`（右）。
* **`step1Lt_hit_safe`**：命中路径的前缀安全（`BranchLoop` 的 `bl_*` 原来只有 miss 版）。
* **`hitDir := step1Lt ▸ dirPipe`**：命中入口 → 方向在状态里，步数
  `costHit γ g1 + 1 + dirPipe 步数`，全程不停机。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace Step1Dir

open PvsNP Lookup Lookup5 SkipK SkipFin CmpUnary CmpSafe BackSeg BackSegGt RoundBranch
open Step1 Step1Run ReadDir RoundFinal

set_option maxHeartbeats 4000000

/-! ## 0. 小工具 -/

theorem groups_single_rev (k : ℕ) : (SkipK.groups [k]).reverse = z :: List.replicate (k + 1) o := by
  rw [SkipK.groups_rev_eq]
  rfl

theorem groups_single_tail (k : ℕ) : (SkipK.groups [k]).tail = List.replicate k o ++ z :: [] := by
  simp [SkipK.groups, Lookup.encU, List.replicate_succ]

/-! ## 1. `dirPipe = skipF 1 ▸ readDir` -/

/-- 跳过 `q'` 段（`skipF 1`）后直接读 `dir`（`readDir`）。 -/
def dirPipe : TM (Fin 3 ⊕ (ℕ ⊕ Fin 5)) ΓL := (SkipFin.skipF 1).seq ReadDir.readDir

theorem dirPipe_start : dirPipe.start = Sum.inl (SkipFin.st 1 0) := rfl
theorem dirPipe_accept : dirPipe.accept = Sum.inr (Sum.inr (3 : Fin 5)) := rfl
theorem dirPipe_reject : dirPipe.reject = Sum.inr (Sum.inr (4 : Fin 5)) := rfl

theorem skipF1_safe (kq : ℕ) (L : List ΓL) (X : List ΓL) (i : ℕ) (hi : i < kq + 2) :
    ((SkipFin.skipF 1).run i ⟨SkipFin.st 1 0, L, o,
        List.replicate kq o ++ z :: X⟩).state ≠ (SkipFin.skipF 1).accept ∧
    ((SkipFin.skipF 1).run i ⟨SkipFin.st 1 0, L, o,
        List.replicate kq o ++ z :: X⟩).state ≠ (SkipFin.skipF 1).reject := by
  have h := SkipFin.skipF_safe 1 [kq] rfl L X i (by simpa using hi)
  simpa [groups_single_tail kq, List.append_assoc] using h

theorem skipF1_run (kq : ℕ) (L : List ΓL) (c : ΓL) (R : List ΓL) :
    (SkipFin.skipF 1).run (kq + 2) ⟨SkipFin.st 1 0, L, o,
        List.replicate kq o ++ z :: (c :: R)⟩
      = ⟨SkipFin.st 1 1, z :: (List.replicate (kq + 1) o ++ L), c, R⟩ := by
  have h := SkipFin.skipF_run 1 kq [] rfl L c R
  rw [groups_single_rev kq] at h
  simpa [SkipK.groups, List.append_assoc] using h

/-- **`dirPipe` · `dir = 0`（向左）**：`(kq+2) + 1 + ((vg+2)+1+2)` 步 → 拒绝态。 -/
theorem dirPipe_run_left (kq vg : ℕ) (L : List ΓL) (R2 : List ΓL) :
    dirPipe.run ((kq + 2) + 1 + ((vg + 2) + 1 + 2))
      ⟨Sum.inl (SkipFin.st 1 0), L, o,
        List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))⟩
      = ⟨Sum.inr (Sum.inr (4 : Fin 5)),
          o :: (z :: (List.replicate (vg + 1) o ++
            (z :: (List.replicate (kq + 1) o ++ L)))), z, R2⟩ :=
  (Search5Run.seq_round (SkipFin.skipF 1) ReadDir.readDir (rfl : z = z)
    ⟨SkipFin.st 1 0, L, o,
      List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))⟩
    (kq + 2)
    ⟨SkipFin.st 1 1, z :: (List.replicate (kq + 1) o ++ L), o,
      List.replicate vg o ++ z :: (o :: (z :: R2))⟩
    (skipF1_run kq L o (List.replicate vg o ++ z :: (o :: (z :: R2))))
    (fun i hi => skipF1_safe kq L (o :: (List.replicate vg o ++ z :: (o :: (z :: R2)))) i hi)
    rfl ((vg + 2) + 1 + 2)
    ⟨Sum.inr (4 : Fin 5),
      o :: (z :: (List.replicate (vg + 1) o ++ (z :: (List.replicate (kq + 1) o ++ L)))), z, R2⟩
    (readDir_run_left vg (z :: (List.replicate (kq + 1) o ++ L)) R2)
    (fun i hi => readDir_run_state_left vg (z :: (List.replicate (kq + 1) o ++ L)) R2 i hi)).1

/-- **`dirPipe` · `dir = 1`（向右）**：`(kq+2) + 1 + ((vg+2)+1+3)` 步 → 接受态。 -/
theorem dirPipe_run_right (kq vg : ℕ) (L : List ΓL) (R2 : List ΓL) :
    dirPipe.run ((kq + 2) + 1 + ((vg + 2) + 1 + 3))
      ⟨Sum.inl (SkipFin.st 1 0), L, o,
        List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))⟩
      = ⟨Sum.inr (Sum.inr (3 : Fin 5)),
          o :: (o :: (z :: (List.replicate (vg + 1) o ++
            (z :: (List.replicate (kq + 1) o ++ L))))), z, R2⟩ :=
  (Search5Run.seq_round (SkipFin.skipF 1) ReadDir.readDir (rfl : z = z)
    ⟨SkipFin.st 1 0, L, o,
      List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))⟩
    (kq + 2)
    ⟨SkipFin.st 1 1, z :: (List.replicate (kq + 1) o ++ L), o,
      List.replicate vg o ++ z :: (o :: (o :: z :: R2))⟩
    (skipF1_run kq L o (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))
    (fun i hi => skipF1_safe kq L (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2)))) i hi)
    rfl ((vg + 2) + 1 + 3)
    ⟨Sum.inr (3 : Fin 5),
      o :: (o :: (z :: (List.replicate (vg + 1) o ++ (z :: (List.replicate (kq + 1) o ++ L))))), z, R2⟩
    (readDir_run_right vg (z :: (List.replicate (kq + 1) o ++ L)) R2)
    (fun i hi => readDir_run_state_right vg (z :: (List.replicate (kq + 1) o ++ L)) R2 i hi)).1

theorem dirPipe_nohalt_left (kq vg : ℕ) (L : List ΓL) (R2 : List ΓL) (i : ℕ)
    (hi : i < (kq + 2) + 1 + ((vg + 2) + 1 + 2)) :
    (dirPipe.run i ⟨Sum.inl (SkipFin.st 1 0), L, o,
        List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))⟩).state
        ≠ dirPipe.accept ∧
    (dirPipe.run i ⟨Sum.inl (SkipFin.st 1 0), L, o,
        List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))⟩).state
        ≠ dirPipe.reject :=
  (Search5Run.seq_round (SkipFin.skipF 1) ReadDir.readDir (rfl : z = z)
    ⟨SkipFin.st 1 0, L, o,
      List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))⟩
    (kq + 2)
    ⟨SkipFin.st 1 1, z :: (List.replicate (kq + 1) o ++ L), o,
      List.replicate vg o ++ z :: (o :: (z :: R2))⟩
    (skipF1_run kq L o (List.replicate vg o ++ z :: (o :: (z :: R2))))
    (fun i hi' => skipF1_safe kq L (o :: (List.replicate vg o ++ z :: (o :: (z :: R2)))) i hi')
    rfl ((vg + 2) + 1 + 2)
    ⟨Sum.inr (4 : Fin 5),
      o :: (z :: (List.replicate (vg + 1) o ++ (z :: (List.replicate (kq + 1) o ++ L)))), z, R2⟩
    (readDir_run_left vg (z :: (List.replicate (kq + 1) o ++ L)) R2)
    (fun i hi' => readDir_run_state_left vg (z :: (List.replicate (kq + 1) o ++ L)) R2 i hi')).2 i hi

theorem dirPipe_nohalt_right (kq vg : ℕ) (L : List ΓL) (R2 : List ΓL) (i : ℕ)
    (hi : i < (kq + 2) + 1 + ((vg + 2) + 1 + 3)) :
    (dirPipe.run i ⟨Sum.inl (SkipFin.st 1 0), L, o,
        List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))⟩).state
        ≠ dirPipe.accept ∧
    (dirPipe.run i ⟨Sum.inl (SkipFin.st 1 0), L, o,
        List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))⟩).state
        ≠ dirPipe.reject :=
  (Search5Run.seq_round (SkipFin.skipF 1) ReadDir.readDir (rfl : z = z)
    ⟨SkipFin.st 1 0, L, o,
      List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))⟩
    (kq + 2)
    ⟨SkipFin.st 1 1, z :: (List.replicate (kq + 1) o ++ L), o,
      List.replicate vg o ++ z :: (o :: (o :: z :: R2))⟩
    (skipF1_run kq L o (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))
    (fun i hi' => skipF1_safe kq L (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2)))) i hi')
    rfl ((vg + 2) + 1 + 3)
    ⟨Sum.inr (3 : Fin 5),
      o :: (o :: (z :: (List.replicate (vg + 1) o ++ (z :: (List.replicate (kq + 1) o ++ L))))), z, R2⟩
    (readDir_run_right vg (z :: (List.replicate (kq + 1) o ++ L)) R2)
    (fun i hi' => readDir_run_state_right vg (z :: (List.replicate (kq + 1) o ++ L)) R2 i hi')).2 i hi

/-! ## 2. 命中路径的前缀安全（`bl_*` 原来只有 miss 版） -/

/-- `cmpU` 在命中路径上的步数。 -/
def tcmp (γ : ℕ) : ℕ := (γ + 4) + (γ * (2 * γ + 9) + (2 * γ + 10))

/-- 命中分支（`hitFin`）的步数。 -/
def shit (g1 : ℕ) : ℕ := 1 + 1 + (g1 + 2)

theorem costHit_eq (γ g1 : ℕ) : costHit γ g1 = tcmp γ + 1 + shit g1 := rfl

/-- 命中入口在 `cmpU` 状态空间里的样子。 -/
def cmpIn (γ g1 : ℕ) (L Rest : List ΓL) : Cfg (Fin 13) ΓL :=
  ⟨(0 : Fin 13), L, o,
    List.replicate γ o ++ z :: o :: (List.replicate γ o ++ z ::
      (List.replicate (g1 + 1) o ++ z :: (o :: Rest)))⟩

/-- 命中入口（`step1Lt` 状态空间）。 -/
def hitIn (γ g1 : ℕ) (L Rest : List ΓL) : Cfg StepQ ΓL :=
  ⟨Sum.inl (0 : Fin 13), L, o,
    List.replicate γ o ++ z :: o :: (List.replicate γ o ++ z ::
      (List.replicate (g1 + 1) o ++ z :: (o :: Rest)))⟩

theorem hitIn_state (γ g1 : ℕ) (L Rest : List ΓL) :
    (hitIn γ g1 L Rest).state = Step1.step1Lt.start := rfl

/-- **命中路径全程不停机**（`step1Lt` 的前缀安全）。 -/
theorem step1Lt_hit_safe (γ g1 : ℕ) (L Rest : List ΓL) (i : ℕ) (hi : i < costHit γ g1) :
    (step1Lt.run i (hitIn γ g1 L Rest)).state ≠ step1Lt.accept ∧
    (step1Lt.run i (hitIn γ g1 L Rest)).state ≠ step1Lt.reject := by
  have hbl : Step1.step1Lt =
      (CmpUnary.cmpU).branchLoop Step1.hitFin Step1.advLt CmpUnary.cmpU.start := rfl
  set Rsh : List ΓL := List.replicate (g1 + 1) o ++ z :: (o :: Rest) with hRsh
  -- 段 1：`cmpU` 一路到 `tcmp`
  have hinl : ∀ j ≤ tcmp γ,
      step1Lt.run j (hitIn γ g1 L Rest)
        = ⟨Sum.inl (CmpUnary.cmpU.run j (cmpIn γ g1 L Rest)).state,
            (CmpUnary.cmpU.run j (cmpIn γ g1 L Rest)).left,
            (CmpUnary.cmpU.run j (cmpIn γ g1 L Rest)).head,
            (CmpUnary.cmpU.run j (cmpIn γ g1 L Rest)).right⟩ := by
    intro j hj
    rw [hbl]
    exact TM.bl_run_inl (CmpUnary.cmpU) Step1.hitFin Step1.advLt (CmpUnary.cmpU.start)
      (cmpIn γ g1 L Rest) j (fun k hk => cmpU_safe_eq γ L Rsh k (lt_of_lt_of_le hk hj))
  -- 段 2：一步交接给 `hitFin`
  have hstep : step1Lt.run (tcmp γ + 1) (hitIn γ g1 L Rest) =
      ⟨Sum.inr (Sum.inl Step1.hitFin.start),
        List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z, Rsh⟩ := by
    rw [hbl, show tcmp γ + 1 = tcmp γ + 1 + 0 by omega]
    exact TM.bl_run_ok_from' (CmpUnary.cmpU) Step1.hitFin Step1.advLt (CmpUnary.cmpU.start)
      (rfl : z = z) (cmpIn γ g1 L Rest)
      ⟨(11 : Fin 13), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z, Rsh⟩
      (cmpU_eq_explicit γ L Rsh) (fun k hk => cmpU_safe_eq γ L Rsh k hk) rfl 0 (by omega)
  rcases Nat.lt_or_ge i (tcmp γ + 1) with hcase | hcase
  · -- `i ≤ tcmp`：还在 `cmpU` 里（`Sum.inl`，不可能是 `Sum.inr` 的接受/拒绝）
    rw [hinl i (Nat.lt_succ_iff.mp hcase)]
    exact ⟨fun h => Sum.inl_ne_inr h, fun h => Sum.inl_ne_inr h⟩
  · -- `i ≥ tcmp+1`：交给 `hitFin`，用 `hitFin_safe`
    obtain ⟨m, hm⟩ : ∃ m, i = tcmp γ + 1 + m := ⟨i - (tcmp γ + 1), by omega⟩
    have hmS : m < 1 + 1 + (g1 + 2) := by
      have hi' : (tcmp γ + 1) + m < (tcmp γ + 1) + shit g1 := by
        rw [costHit_eq, hm] at hi
        exact hi
      exact Nat.lt_of_add_lt_add_left hi'
    have hok : step1Lt.run i (hitIn γ g1 L Rest) =
        ⟨Sum.inr (Sum.inl (Step1.hitFin.run m
            ⟨Step1.hitFin.start, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L),
              z, Rsh⟩).state),
          (Step1.hitFin.run m
            ⟨Step1.hitFin.start, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L),
              z, Rsh⟩).left,
          (Step1.hitFin.run m
            ⟨Step1.hitFin.start, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L),
              z, Rsh⟩).head,
          (Step1.hitFin.run m
            ⟨Step1.hitFin.start, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L),
              z, Rsh⟩).right⟩ := by
      rw [hm, TM.run_add, hstep]
      exact TM.bl_run_ok (CmpUnary.cmpU) Step1.hitFin Step1.advLt (CmpUnary.cmpU.start)
        (rfl : z = z) _ _ _ m
        (fun k hk => hitFin_safe γ g1 L Rest k (by omega))
    rw [hok]
    constructor
    · intro h
      exact (hitFin_safe γ g1 L Rest m (by simpa using hmS)).1 (Sum.inl.inj (Sum.inr.inj h))
    · intro h
      exact Sum.inl_ne_inr (Sum.inr.inj h)

/-! ## 3. 总机 `hitDir = step1Lt ▸ dirPipe`：命中 → 方向在状态里 -/

abbrev HitDirQ : Type := StepQ ⊕ (Fin 3 ⊕ (ℕ ⊕ Fin 5))

/-- 命中后直读方向。接受态 = 向右（`dir = 1`），拒绝态 = 向左（`dir = 0`）。 -/
def hitDir : TM HitDirQ ΓL := Step1.step1Lt.seq dirPipe

/-- 命中入口在 `hitDir` 状态空间里的样子。 -/
def hitDirIn (γ g1 : ℕ) (L Rest : List ΓL) : Cfg HitDirQ ΓL :=
  ⟨Sum.inl Step1.step1Lt.start, L, o,
    List.replicate γ o ++ z :: o :: (List.replicate γ o ++ z ::
      (List.replicate (g1 + 1) o ++ z :: (o :: Rest)))⟩

theorem hitDirIn_eq (γ g1 : ℕ) (L Rest : List ΓL) :
    hitDirIn γ g1 L Rest = ⟨Sum.inl (hitIn γ g1 L Rest).state,
      (hitIn γ g1 L Rest).left, (hitIn γ g1 L Rest).head, (hitIn γ g1 L Rest).right⟩ := rfl

theorem hitDir_start : hitDir.start = Sum.inl Step1.step1Lt.start := rfl
theorem hitDir_accept : hitDir.accept = Sum.inr (Sum.inr (Sum.inr (3 : Fin 5))) := rfl
theorem hitDir_reject : hitDir.reject = Sum.inr (Sum.inr (Sum.inr (4 : Fin 5))) := rfl

/-- **命中 → `dir = 0`（向左）**：`costHit γ g1 + 1 + ((kq+2)+1+((vg+2)+1+2))` 步，落拒绝态。 -/
theorem hitDir_run_left (γ g1 kq vg : ℕ) (L : List ΓL) (R2 : List ΓL) :
    hitDir.run (costHit γ g1 + 1 + ((kq + 2) + 1 + ((vg + 2) + 1 + 2)))
      (hitDirIn γ g1 L (List.replicate kq o ++ z ::
        (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))))
      = ⟨Sum.inr (Sum.inr (Sum.inr (4 : Fin 5))),
          o :: (z :: (List.replicate (vg + 1) o ++ (z :: (List.replicate (kq + 1) o ++
            (z :: (List.replicate (g1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
              z :: (List.replicate (γ + 1) o ++ L))))))))), z, R2⟩ := by
  rw [hitDirIn_eq]
  exact (Search5Run.seq_round Step1.step1Lt dirPipe (rfl : z = z)
    (hitIn γ g1 L (List.replicate kq o ++ z ::
      (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))))
    (costHit γ g1)
    ⟨Step1.step1Lt.accept,
      z :: (List.replicate (g1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
        z :: (List.replicate (γ + 1) o ++ L)))), o,
      List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))⟩
    (step1Lt_run_hit γ g1 L (List.replicate kq o ++ z ::
      (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))))
    (fun i hi => step1Lt_hit_safe γ g1 L (List.replicate kq o ++ z ::
      (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))) i hi)
    rfl ((kq + 2) + 1 + ((vg + 2) + 1 + 2))
    ⟨Sum.inr (Sum.inr (4 : Fin 5)),
      o :: (z :: (List.replicate (vg + 1) o ++ (z :: (List.replicate (kq + 1) o ++
        (z :: (List.replicate (g1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
          z :: (List.replicate (γ + 1) o ++ L))))))))), z, R2⟩
    (dirPipe_run_left kq vg (z :: (List.replicate (g1 + 1) o ++ (z ::
      (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L))))) R2)
    (fun i hi => dirPipe_nohalt_left kq vg (z :: (List.replicate (g1 + 1) o ++ (z ::
      (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L))))) R2 i hi)).1

/-- **命中 → `dir = 1`（向右）**：`costHit γ g1 + 1 + ((kq+2)+1+((vg+2)+1+3))` 步，落接受态。 -/
theorem hitDir_run_right (γ g1 kq vg : ℕ) (L : List ΓL) (R2 : List ΓL) :
    hitDir.run (costHit γ g1 + 1 + ((kq + 2) + 1 + ((vg + 2) + 1 + 3)))
      (hitDirIn γ g1 L (List.replicate kq o ++ z ::
        (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))))
      = ⟨Sum.inr (Sum.inr (Sum.inr (3 : Fin 5))),
          o :: (o :: (z :: (List.replicate (vg + 1) o ++ (z :: (List.replicate (kq + 1) o ++
            (z :: (List.replicate (g1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
              z :: (List.replicate (γ + 1) o ++ L)))))))))), z, R2⟩ := by
  rw [hitDirIn_eq]
  exact (Search5Run.seq_round Step1.step1Lt dirPipe (rfl : z = z)
    (hitIn γ g1 L (List.replicate kq o ++ z ::
      (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))))
    (costHit γ g1)
    ⟨Step1.step1Lt.accept,
      z :: (List.replicate (g1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
        z :: (List.replicate (γ + 1) o ++ L)))), o,
      List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))⟩
    (step1Lt_run_hit γ g1 L (List.replicate kq o ++ z ::
      (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))))
    (fun i hi => step1Lt_hit_safe γ g1 L (List.replicate kq o ++ z ::
      (o :: (List.replicate vg o ++ z :: (o :: (o :: z :: R2))))) i hi)
    rfl ((kq + 2) + 1 + ((vg + 2) + 1 + 3))
    ⟨Sum.inr (Sum.inr (3 : Fin 5)),
      o :: (o :: (z :: (List.replicate (vg + 1) o ++ (z :: (List.replicate (kq + 1) o ++
        (z :: (List.replicate (g1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
          z :: (List.replicate (γ + 1) o ++ L)))))))))), z, R2⟩
    (dirPipe_run_right kq vg (z :: (List.replicate (g1 + 1) o ++ (z ::
      (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L))))) R2)
    (fun i hi => dirPipe_nohalt_right kq vg (z :: (List.replicate (g1 + 1) o ++ (z ::
      (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L))))) R2 i hi)).1

/-- **`hitDir` 全程不停机（向左那条）**。 -/
theorem hitDir_nohalt_left (γ g1 kq vg : ℕ) (L : List ΓL) (R2 : List ΓL) (i : ℕ)
    (hi : i < costHit γ g1 + 1 + ((kq + 2) + 1 + ((vg + 2) + 1 + 2))) :
    (hitDir.run i (hitDirIn γ g1 L (List.replicate kq o ++ z ::
        (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))))).state ≠ hitDir.accept ∧
    (hitDir.run i (hitDirIn γ g1 L (List.replicate kq o ++ z ::
        (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))))).state ≠ hitDir.reject := by
  rw [hitDirIn_eq]
  exact (Search5Run.seq_round Step1.step1Lt dirPipe (rfl : z = z)
    (hitIn γ g1 L (List.replicate kq o ++ z ::
      (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))))
    (costHit γ g1)
    ⟨Step1.step1Lt.accept,
      z :: (List.replicate (g1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
        z :: (List.replicate (γ + 1) o ++ L)))), o,
      List.replicate kq o ++ z :: (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))⟩
    (step1Lt_run_hit γ g1 L (List.replicate kq o ++ z ::
      (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))))
    (fun i hi' => step1Lt_hit_safe γ g1 L (List.replicate kq o ++ z ::
      (o :: (List.replicate vg o ++ z :: (o :: (z :: R2))))) i hi')
    rfl ((kq + 2) + 1 + ((vg + 2) + 1 + 2))
    ⟨Sum.inr (Sum.inr (4 : Fin 5)),
      o :: (z :: (List.replicate (vg + 1) o ++ (z :: (List.replicate (kq + 1) o ++
        (z :: (List.replicate (g1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
          z :: (List.replicate (γ + 1) o ++ L))))))))), z, R2⟩
    (dirPipe_run_left kq vg (z :: (List.replicate (g1 + 1) o ++ (z ::
      (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L))))) R2)
    (fun i hi' => dirPipe_nohalt_left kq vg (z :: (List.replicate (g1 + 1) o ++ (z ::
      (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L))))) R2 i hi')).2 i hi

#print axioms PvsNP.Step1Dir.dirPipe_run_left
#print axioms PvsNP.Step1Dir.dirPipe_run_right
#print axioms PvsNP.Step1Dir.step1Lt_hit_safe
#print axioms PvsNP.Step1Dir.hitDir_run_left
#print axioms PvsNP.Step1Dir.hitDir_run_right
#print axioms PvsNP.Step1Dir.hitDir_nohalt_left

end Step1Dir
end PvsNP
